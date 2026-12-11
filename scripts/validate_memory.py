"""Validation of the memory rule (lce/memory.py + Hw/Mem.lean) against simlib's `$mem_v2`.

    /usr/bin/python3 scripts/validate_memory.py [--configs 40] [--steps 150] [--seed 2026]

For each random configuration (1 or 2 clocks with random polarities; 1 or 2
write ports with per-bit enables; 1 to 3 read ports, combinational or clocked,
with or without read enable, transparency and collision-x):
  1. Write an RTLIL module holding one `$mem_v2` cell; Yosys turns it into a JSON
     netlist, which the engine compiles.
  2. Write a reference Verilog module that instantiates simlib's own `$mem_v2`
     with the same parameters and connections.
  3. Run scripts/lockstep.py against that reference: every output bit after every
     input change and every clock toggle must agree (bits simlib leaves `x`, such
     as collision-x reads, are skipped and counted).
Two write ports on the same clock edge get disjoint address halves (top address
bit tied to 0 and 1): a same-address collision is undefined in Yosys, and the
model leaves it free on purpose.
Outputs go to build/validate_memory/.
"""

from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from lockstep import run_lockstep  # noqa: E402

OUT = ROOT / "build" / "validate_memory"


def bits(vals: list[int]) -> str:
    """MSB-first bit string of a list of 0/1 values given LSB first."""
    return "".join(str(v) for v in reversed(vals))


def gen(r: random.Random) -> dict:
    nclk = r.randint(1, 2)
    nwr, nrd = r.randint(1, 2), r.randint(1, 3)
    wr = [{"clk": r.randrange(nclk), "pol": r.randint(0, 1)} for _ in range(nwr)]
    same_edge = nwr == 2 and wr[0]["clk"] == wr[1]["clk"] and wr[0]["pol"] == wr[1]["pol"]
    abits = r.randint(2 if same_edge else 1, 3)
    rd = []
    for _ in range(nrd):
        clocked = r.random() < 0.65
        p = {"clocked": clocked, "clk": r.randrange(nclk), "pol": r.randint(0, 1),
             "en": clocked and r.random() < 0.5, "trans": [0] * nwr, "colx": [0] * nwr}
        if clocked:
            for j, w in enumerate(wr):
                if w["clk"] == p["clk"] and w["pol"] == p["pol"]:
                    if r.random() < 0.45:
                        p["trans"][j] = 1
                    elif r.random() < 0.25:
                        p["colx"][j] = 1
        rd.append(p)
    return {"nclk": nclk, "abits": abits, "width": r.randint(1, 6), "wr": wr, "rd": rd, "same_edge": same_edge}


def build(cfg: dict, name: str, d: Path) -> tuple[Path, Path]:
    A, W = cfg["abits"], cfg["width"]
    size, nwr, nrd = 2 ** A, len(cfg["wr"]), len(cfg["rd"])
    ports: list[tuple[str, str, int]] = [(f"c{k}", "input", 1) for k in range(cfg["nclk"])]
    wa_w = A - 1 if cfg["same_edge"] else A
    for j in range(nwr):
        ports += [(f"wa{j}", "input", wa_w), (f"wd{j}", "input", W), (f"we{j}", "input", W)]
    for i, p in enumerate(cfg["rd"]):
        ports.append((f"ra{i}", "input", A))
        if p["en"]:
            ports.append((f"re{i}", "input", 1))
        ports.append((f"rd{i}", "output", W))

    def waddr(j: int, rtlil: bool) -> str:
        if not cfg["same_edge"]:
            return f"\\wa{j}" if rtlil else f"wa{j}"
        return "{ 1'" + str(j) + f" \\wa{j} }}" if rtlil else f"{{1'b{j}, wa{j}}}"

    rd_clk = [f"c{p['clk']}" if p["clocked"] else None for p in cfg["rd"]]
    rd_en = [f"re{i}" if p["en"] else None for i, p in enumerate(cfg["rd"])]
    par = {
        "SIZE": str(size), "OFFSET": "0", "ABITS": str(A), "WIDTH": str(W),
        "RD_PORTS": str(nrd), "WR_PORTS": str(nwr),
        "RD_CLK_ENABLE": (nrd, bits([int(p["clocked"]) for p in cfg["rd"]])),
        "RD_CLK_POLARITY": (nrd, bits([p["pol"] if p["clocked"] else 1 for p in cfg["rd"]])),
        "RD_TRANSPARENCY_MASK": (nrd * nwr, bits([t for p in cfg["rd"] for t in p["trans"]])),
        "RD_COLLISION_X_MASK": (nrd * nwr, bits([c for p in cfg["rd"] for c in p["colx"]])),
        "RD_WIDE_CONTINUATION": (nrd, "0" * nrd), "RD_CE_OVER_SRST": (nrd, "0" * nrd),
        "RD_ARST_VALUE": (nrd * W, "0" * (nrd * W)), "RD_SRST_VALUE": (nrd * W, "0" * (nrd * W)),
        "RD_INIT_VALUE": (nrd * W, "0" * (nrd * W)),
        "WR_CLK_ENABLE": (nwr, "1" * nwr), "WR_CLK_POLARITY": (nwr, bits([w["pol"] for w in cfg["wr"]])),
        "WR_PRIORITY_MASK": (nwr * nwr, "0" * (nwr * nwr)), "WR_WIDE_CONTINUATION": (nwr, "0" * nwr),
    }

    # RTLIL (Yosys input)
    il = [f"module \\{name}"]
    for k, (pn, dirn, w) in enumerate(ports, 1):
        il.append(f"  wire width {w} {dirn} {k} \\{pn}")
    il.append("  cell $mem_v2 \\mem0")
    il.append('    parameter \\MEMID "\\\\mem0"')
    il.append(f"    parameter \\INIT {size * W}'" + "x" * (size * W))
    for k, v in par.items():
        il.append(f"    parameter \\{k} {v if isinstance(v, str) else str(v[0]) + chr(39) + v[1]}")
    cat = lambda xs: "{ " + " ".join(reversed(xs)) + " }"  # noqa: E731  RTLIL concat is MSB first
    il.append("    connect \\RD_CLK " + cat([f"\\{c}" if c else "1'0" for c in rd_clk]))
    il.append("    connect \\RD_EN " + cat([f"\\{e}" if e else "1'1" for e in rd_en]))
    il.append(f"    connect \\RD_ARST {nrd}'" + "0" * nrd)
    il.append(f"    connect \\RD_SRST {nrd}'" + "0" * nrd)
    il.append("    connect \\RD_ADDR " + cat([f"\\ra{i}" for i in range(nrd)]))
    il.append("    connect \\RD_DATA " + cat([f"\\rd{i}" for i in range(nrd)]))
    il.append("    connect \\WR_CLK " + cat([f"\\c{w['clk']}" for w in cfg["wr"]]))
    il.append("    connect \\WR_EN " + cat([f"\\we{j}" for j in range(nwr)]))
    il.append("    connect \\WR_ADDR " + cat([waddr(j, True) for j in range(nwr)]))
    il.append("    connect \\WR_DATA " + cat([f"\\wd{j}" for j in range(nwr)]))
    il += ["  end", "end"]
    (d / "mem.il").write_text("\n".join(il) + "\n")
    p = subprocess.run(f"yosys -q -p 'read_rtlil mem.il; write_json mem.json'", shell=True, cwd=d,
                       capture_output=True, text=True)
    (d / "yosys_build.log").write_text(p.stdout + p.stderr)
    if p.returncode:
        raise RuntimeError(f"yosys rejected {d / 'mem.il'}")

    # Reference: simlib's $mem_v2 instantiated directly
    vcat = lambda xs: "{" + ", ".join(reversed(xs)) + "}"  # noqa: E731
    v = [f"module {name}({', '.join(pn for pn, _, _ in ports)});"]
    v += [f"  {dirn} [{w - 1}:0] {pn};" for pn, dirn, w in ports]
    pv = [f'.MEMID("mem0")'] + [f".{k}({val})" if isinstance(val, str) else f".{k}({val[0]}'b{val[1]})"
                                for k, val in par.items()]
    v.append(f"  \\$mem_v2 #({', '.join(pv)}) mem0 (")
    v.append("    .RD_CLK(" + vcat([c if c else "1'b0" for c in rd_clk]) + "),")
    v.append("    .RD_EN(" + vcat([e if e else "1'b1" for e in rd_en]) + "),")
    v.append(f"    .RD_ARST({nrd}'b0), .RD_SRST({nrd}'b0),")
    v.append("    .RD_ADDR(" + vcat([f"ra{i}" for i in range(nrd)]) + "),")
    v.append("    .RD_DATA(" + vcat([f"rd{i}" for i in range(nrd)]) + "),")
    v.append("    .WR_CLK(" + vcat([f"c{w['clk']}" for w in cfg["wr"]]) + "),")
    v.append("    .WR_EN(" + vcat([f"we{j}" for j in range(nwr)]) + "),")
    v.append("    .WR_ADDR(" + vcat([waddr(j, False) for j in range(nwr)]) + "),")
    v.append("    .WR_DATA(" + vcat([f"wd{j}" for j in range(nwr)]) + "));")
    v.append("endmodule")
    (d / "ref_mem.v").write_text("\n".join(v) + "\n")
    return d / "mem.json", d / "ref_mem.v"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--configs", type=int, default=40)
    ap.add_argument("--steps", type=int, default=150)
    ap.add_argument("--seed", type=int, default=2026)
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    r = random.Random(f"{args.seed}:memory")
    results = []
    for k in range(args.configs):
        cfg = gen(r)
        name = f"mem{k:02d}"
        d = OUT / name
        d.mkdir(parents=True, exist_ok=True)
        (d / "config.json").write_text(json.dumps(cfg, indent=1))
        js, ref = build(cfg, name, d)
        res = run_lockstep(js, name, None, args.steps, args.seed, 0.5, ref, outdir=d)
        res["config"] = cfg
        results.append(res)
    (OUT / "report.json").write_text(json.dumps(results, indent=1))
    n_pass = sum(1 for x in results if x["status"] == "PASS")
    bits_ok = sum(x.get("bits_compared", 0) for x in results)
    bits_x = sum(x.get("bits_x_in_sim", 0) for x in results)
    print(f"TOTAL: {n_pass}/{len(results)} configurations PASS, {bits_ok} output bits agree, "
          f"{bits_x} skipped (x in simlib)")


if __name__ == "__main__":
    main()
