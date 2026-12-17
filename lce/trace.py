"""Run generated models in Lean on random inputs and record every state bit.

`run` drives several models (R and G, say) with the same inputs. `signatures` turns a
trace into one integer per state bit: bit t is its value after event t. Traces only
suggest pairings and invariants; the Lean proofs decide.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import random
import re
import subprocess
from pathlib import Path

from . import proofkit as pk

RESET = re.compile(r"(^|_)(rst|reset|clr|clear)(_|$)|rst_?n$|reset_?n$|resetn$", re.I)


def _width(t: str) -> int | None:
    m = re.fullmatch(r"BitVec (\d+)", t)
    return int(m.group(1)) if m else None


def _memshape(t: str) -> tuple[int, int] | None:
    m = re.fullmatch(r"Hw\.Mem (\d+) (\d+)", t)
    return (int(m.group(1)), int(m.group(2))) if m else None


def _active_low(port: str) -> bool:
    return bool(re.search(r"(_n|n)$", port, re.I))


KEEP = (0.5, 0.9, 0.97, 0.995)
STIM_VERSION = 2


def stimulus(man: dict, steps: int, seed: int, keep: float | None = None,
             reset_steps: int = 6) -> list[tuple[tuple[str, int], dict[str, int]]]:
    """Random (event, port values) per step. Data ports keep their value with probability
    `keep`. Resets (ports and async reset events) are held for the first `reset_steps`
    steps while the clocks run, then released, then pulsed briefly and rarely."""
    r = random.Random(seed)
    keep = KEEP[seed % len(KEEP)] if keep is None else keep
    ports = [x for x in man["inputs"] if x["kind"] == "port"]
    events = [(e["port"], e["bit"]) for e in man["events"]]
    if not events:
        raise ValueError("the model has no events")
    resets = [e for e in events if RESET.search(e[0])]
    clocks = [e for e in events if e not in resets] or events
    level = {e: 0 for e in events}  # event inputs start at 0, like the model's default state
    held = lambda e: level[e] == (0 if _active_low(e[0]) else 1)  # noqa: E731
    cur = {x["port"]: 0 for x in ports}
    out = []
    for k in range(steps):
        for x in ports:
            p, w = x["port"], x["width"]
            if RESET.search(p) and w == 1:
                active = k < reset_steps or r.random() < 0.002
                cur[p] = (0 if active else 1) if _active_low(p) else (1 if active else 0)
            elif r.random() >= keep:
                cur[p] = r.getrandbits(w)
        on = [e for e in resets if held(e)]
        if k < reset_steps:
            ev = clocks[r.randrange(len(clocks))]
        elif on and r.random() < 0.3:
            ev = on[0]
        elif resets and not on and r.random() < 0.005:
            ev = resets[r.randrange(len(resets))]
        else:
            ev = clocks[r.randrange(len(clocks))]
        level[ev] ^= 1
        out.append((ev, dict(cur)))
    return out


def _dump(man: dict, name: str, ns: str, chunk: int = 64) -> list[str]:
    """Lean code printing a state's values, split into chunks for large states."""
    parts = []
    for s in man["state"]:
        f, t = s["field"], s["type"]
        if _width(t) is not None:
            parts.append(f"toString s.{f}.toNat")
        else:
            parts += [f"toString (Hw.Mem.at s.{f} {k}).toNat" for k in range(_memshape(t)[0])]
    groups = [parts[k:k + chunk] for k in range(0, len(parts), chunk)] or [['""']]
    out = [f"def {name}_{c} (s : {ns}.State) : String := String.intercalate \" \" [{', '.join(g)}]"
           for c, g in enumerate(groups)]
    out.append(f"def {name} (s : {ns}.State) : String := String.intercalate \" \" "
               f"[{', '.join(f'{name}_{c} s' for c in range(len(groups)))}]")
    return out


def _ones(x: dict) -> str:
    m = _memshape(x.get("type", ""))
    return f"Vector.replicate {m[0]} (BitVec.allOnes {m[1]})" if m else f"BitVec.allOnes {x['width']}"


def _free(x: dict, r: random.Random) -> str:
    m = _memshape(x.get("type", ""))
    if m:
        return "#v[" + ", ".join(f"{r.getrandbits(m[1])}#{m[1]}" for _ in range(m[0])) + "]"
    return f"{r.getrandbits(x['width'])}#{x['width']}"


def run(models: list[tuple[str, dict]], root: Path, workdir: Path, steps: int = 400,
        seed: int = 1, free: bool = False) -> list[dict[str, list[int]]]:
    """Run each (module, manifest) on the same inputs; return every state value after
    each step. With `free`, crossing masks and `x` inputs are random; otherwise masks
    are all ones and `x` is 0."""
    workdir.mkdir(parents=True, exist_ok=True)
    stim = stimulus(models[0][1], steps, seed)
    rf = random.Random(f"free:{seed}")
    L = [f"import {mod}" for mod, _ in models] + ["", "set_option maxRecDepth 100000", ""]
    for j, (_, man) in enumerate(models):
        ns = man["namespace"]
        ports = {x["port"]: x for x in man["inputs"] if x["kind"] == "port"}
        evs = {(e["port"], e["bit"]): e["name"] for e in man["events"]}
        masks = [f"{x['field']} := {_ones(x)}" for x in man["inputs"] if x["kind"] == "mask"]
        L += _dump(man, f"dump{j}", ns)
        L.append(f"def i{j}_0 : {ns}.Input := " +
                 ("{ (default : " + ns + ".Input) with " + ", ".join(masks) + " }" if masks else "default"))
        prev: dict[str, int] = {}
        for k, (_, vals) in enumerate(stim, 1):
            ch = [f"{ports[p]['field']} := {v}#{ports[p]['width']}" for p, v in vals.items()
                  if p in ports and prev.get(p) != v]
            if free:
                ch += [f"{x['field']} := {_free(x, rf)}" for x in man["inputs"] if x["kind"] in ("mask", "x")]
            L.append(f"def i{j}_{k} : {ns}.Input := " + ("{ i" + f"{j}_{k - 1} with " + ", ".join(ch) + " }"
                                                       if ch else f"i{j}_{k - 1}"))
            prev = vals
        L.append(f"def stim{j} : List ({ns}.Event × {ns}.Input) := [")
        L += [f"  (.{evs[ev]}, i{j}_{k})," for k, (ev, _) in enumerate(stim, 1)]
        L[-1] = L[-1].rstrip(",")
        L.append("]")
        L += [f"def run{j} : IO Unit := do",
              f"  let mut s : {ns}.State := default",
              f'  IO.println s!"{j} 0 {{dump{j} s}}"',
              "  let mut k := 1",
              f"  for (e, i) in stim{j} do",
              f"    s := {ns}.step s e i",
              f'    IO.println s!"{j} {{k}} {{dump{j} s}}"',
              "    k := k + 1",
              f"#eval run{j}", ""]
    drv = workdir / "Trace.lean"
    drv.write_text("\n".join(L), encoding="utf-8", newline="\n")
    p = subprocess.run(["lake", "env", "lean", str(drv)], cwd=root, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    (workdir / "trace.log").write_text(p.stdout[-4000:] + p.stderr[-20000:], encoding="utf-8")
    rows: list[dict[int, list[int]]] = [dict() for _ in models]
    for line in p.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0].isdigit() and parts[1].isdigit():
            rows[int(parts[0])][int(parts[1])] = [int(v) for v in parts[2:]]
    result = []
    for j, (_, man) in enumerate(models):
        if len(rows[j]) != steps + 1:
            raise RuntimeError(f"trace of {models[j][0]} incomplete ({len(rows[j])} of {steps + 1} rows); "
                               f"see {workdir / 'trace.log'}")
        names = []
        for s in man["state"]:
            m = _memshape(s["type"])
            names += [f"{s['field']}[{k}]" for k in range(m[0])] if m else [s["field"]]
        cols: dict[str, list[int]] = {n: [] for n in names}
        for k in range(steps + 1):
            for n, v in zip(names, rows[j][k]):
                cols[n].append(v)
        result.append(cols)
    return result


def signatures(trace: dict[str, list[int]], man: dict) -> dict[tuple, int]:
    """One integer per state bit. Keys: ("field", f) for 1-bit fields, ("bit", f, b) for
    bits of wider fields, ("mem", f, word, b) for memory bits."""
    out: dict[tuple, int] = {}
    for s in man["state"]:
        f, t = s["field"], s["type"]
        m = _memshape(t)
        if m:
            n, w = m
            for k in range(n):
                vals = trace[f"{f}[{k}]"]
                for b in range(w):
                    out[("mem", f, k, b)] = _pack(vals, b)
        else:
            w = _width(t)
            vals = trace[f]
            if w == 1:
                out[("field", f)] = _pack(vals, 0)
            else:
                for b in range(w):
                    out[("bit", f, b)] = _pack(vals, b)
    return out


def _pack(vals: list[int], b: int) -> int:
    sig = 0
    for t, v in enumerate(vals):
        if (v >> b) & 1:
            sig |= 1 << t
    return sig


def constant(sig: int, length: int) -> bool:
    return sig == 0 or sig == (1 << length) - 1


def distinctive(sig: int, length: int, toggles: int = 6) -> bool:
    """A signature with enough changes that an equal one is unlikely by chance."""
    return bin(sig ^ (sig >> 1)).count("1") >= toggles and not constant(sig, length)


def run_many(models: list[tuple[str, dict]], root: Path, workdir: Path, steps: int, seeds: list[int],
             free: bool = False) -> list[dict[str, list[int]]]:
    """`run` once per seed, results joined. Builds the models first; cached by input hash."""
    h = hashlib.sha256(json.dumps([steps, seeds, free, STIM_VERSION]).encode())
    for mod, _ in models:
        h.update(mod.encode())
        for f in pk.sources(root, mod):
            h.update(f.read_bytes())
    cache = workdir / "trace.json.gz"
    if cache.exists():
        saved = json.loads(gzip.decompress(cache.read_bytes()))
        if saved.get("key") == h.hexdigest():
            return saved["trace"]
    workdir.mkdir(parents=True, exist_ok=True)
    b = subprocess.run(["lake", "build", *[m for m, _ in models]], cwd=root, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if b.returncode != 0:
        (workdir / "build.log").write_text(b.stdout + b.stderr, encoding="utf-8")
        raise RuntimeError(f"building the models failed; see {workdir / 'build.log'}")
    out: list[dict[str, list[int]]] | None = None
    for sd in seeds:
        tr = run(models, root, workdir / f"seed{sd}", steps, sd, free)
        if out is None:
            out = tr
        else:
            for acc, t in zip(out, tr):
                for k, v in t.items():
                    acc[k] += v
    workdir.mkdir(parents=True, exist_ok=True)
    cache.write_bytes(gzip.compress(json.dumps({"key": h.hexdigest(), "trace": out or []}).encode()))
    return out or []
