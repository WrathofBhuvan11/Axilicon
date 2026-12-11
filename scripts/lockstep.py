"""Lockstep test: a generated Lean DUT model against a simulation of the same netlist.

    /usr/bin/python3 scripts/lockstep.py NETLIST.json [--name N] [--steps 200] [--seed 2026] [--top T]

1. The engine compiles the netlist into a Lean model plus a port map (manifest).
2. Yosys writes the same netlist back as Verilog (`write_verilog -noexpr
   -norename`): every combinational cell and flip-flop is an instance of its
   simlib module, memories become Verilog arrays. iverilog simulates it with
   Yosys's simlib.v. This reference shares nothing with the engine but the netlist.
3. One random stimulus drives both. Each step sets new data inputs, then toggles
   one event input (clock or asynchronous control). The outputs are printed after
   the data change and after the toggle, by the simulation and by `#eval` of the
   Lean model.
4. Both start from all-zero state (registers, memories, event-input levels). Lean's
   free inputs: `x_...` = 0, crossing masks all ones (plain Verilog semantics).
   Output bits the simulation leaves `x` are skipped and counted; every other bit
   must agree.
Outputs go to build/lockstep/<name>/.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(100000)

from lce.emit import compile_netlist  # noqa: E402
from lce.netlist import load  # noqa: E402
from lce import cells as lc  # noqa: E402

SIMLIB = "/usr/share/yosys/simlib.v"


def vname(name: str) -> str:
    """A Yosys object name as a Verilog identifier (escaped when needed)."""
    if name.startswith("\\"):
        name = name[1:]
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", name):
        return name
    return "\\" + name + " "


def run(cmd: str, cwd: Path, log: Path, timeout: int = 3600) -> subprocess.CompletedProcess:
    p = subprocess.run(cmd, shell=True, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    log.write_text(p.stdout + p.stderr)
    return p


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("netlist")
    ap.add_argument("--name")
    ap.add_argument("--top")
    ap.add_argument("--steps", type=int, default=200)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--keep", type=float, default=0.5, help="chance a data input keeps its value in a step")
    ap.add_argument("--ref", help="reference Verilog to use instead of Yosys's write_verilog; it must instantiate "
                                  "every flip-flop and memory as its simlib module, named after the netlist cell")
    args = ap.parse_args()
    res = run_lockstep(args.netlist, args.name, args.top, args.steps, args.seed, args.keep, args.ref)
    return {"PASS": 0, "FAIL": 1}.get(res["status"], 2)


def _error(name: str, msg: str) -> dict:
    print(f"{name}: {msg}")
    return {"name": name, "status": "ERROR", "detail": msg}


def run_lockstep(netlist: str | Path, name: str | None = None, top: str | None = None, n_steps: int = 200,
                 seed: int = 2026, keep: float = 0.5, ref: str | Path | None = None,
                 outdir: Path | None = None) -> dict:
    netlist = Path(netlist).resolve()
    mod = load(netlist, top)
    name = name or mod.name
    d = outdir or ROOT / "build" / "lockstep" / name
    d.mkdir(parents=True, exist_ok=True)

    man: dict = {}
    model = compile_netlist(mod, None, netlist.name, man)
    (d / "Model.lean").write_text(model, encoding="utf-8")
    (d / "manifest.json").write_text(json.dumps(man, indent=1))
    ports = {p.name: p for p in mod.ports.values()}

    # Reference netlist as Verilog, original cell names kept.
    if ref:
        (d / "ref.v").write_text(Path(ref).read_text())
    else:
        p = run(f"yosys -q -p 'read_json {netlist}; setundef -zero; write_verilog -noexpr -norename -noattr ref.v'", d,
                d / "yosys.log")
        if p.returncode:
            return _error(name, f"yosys failed, see {d / 'yosys.log'}")

    r = random.Random(f"{seed}:{name}")
    data = [x for x in man["inputs"] if x["kind"] == "port"]
    events = man["events"]
    if not events:
        return _error(name, "no events (combinational design); nothing to step")
    cur = {x["field"]: 0 for x in data}
    steps = []
    for _ in range(n_steps):
        for x in data:
            if r.random() >= keep:
                cur[x["field"]] = r.getrandbits(x["width"])
        steps.append((r.randrange(len(events)), dict(cur)))

    # Test bench.
    flops = [c for c in mod.cells.values() if c.type in lc.interface()["cells"]
             and lc.info(c.type)["edge_ports"]]
    mems = [c for c in mod.cells.values() if c.type == "$mem_v2"]
    tb = ["`timescale 1ns/1ns", "module tb;"]
    for pn, pt in ports.items():
        w = len(pt.bits)
        kind = "reg" if pt.direction == "input" else "wire"
        tb.append(f"  {kind} [{w - 1}:0] {vname(pn)};")
    conn = ", ".join(f".{vname(pn).strip()}({vname(pn)})" for pn in ports)
    tb.append(f"  {vname(mod.name)} dut ({conn});")
    tb.append("  integer k;")
    tb.append("  initial begin")
    for pn, pt in ports.items():
        if pt.direction == "input":
            tb.append(f"    {vname(pn)} = 0;")
    tb.append("    #1;")
    for c in flops:
        tb.append(f"    dut.{vname(c.name)}.Q = 0;")
    for c in mems:
        memid = str(c.params.get("MEMID", c.name))
        arr = f"{vname(c.name)}.memory" if ref else vname(memid)  # simlib instance, or write_verilog's array
        tb.append(f"    for (k = 0; k < {c.p('SIZE')}; k = k + 1) dut.{arr}[k] = 0;")
    tb.append("    #1;")
    outs = man["outputs"]
    fmt = " ".join(["%b"] * len(outs))
    oargs = ", ".join(vname(o["port"]) for o in outs)
    field_port = {x["field"]: x["port"] for x in data}
    for k, (ev, vals) in enumerate(steps):
        for f, v in vals.items():
            if k == 0 or steps[k - 1][1][f] != v:
                tb.append(f"    {vname(field_port[f])} = {v};")
        tb.append("    #1;")
        tb.append(f'    $display("A {k} {fmt}", {oargs});')
        e = events[ev]
        pn = vname(e["port"])
        tgt = pn if len(ports[e["port"]].bits) == 1 else f"{pn}[{e['bit']}]"
        tb.append(f"    {tgt} = ~{tgt};")
        tb.append("    #1;")
        tb.append(f'    $display("B {k} {fmt}", {oargs});')
    tb += ["    $finish;", "  end", "endmodule"]
    (d / "tb.v").write_text("\n".join(tb) + "\n")
    p = run(f"iverilog -g2012 -DSIMLIB_NOCHECKS -o tb.vvp {SIMLIB} ref.v tb.v && vvp -n tb.vvp", d,
            d / "iverilog.log")
    sim = {}
    for ph, k, rest in re.findall(r"^([AB]) (\d+) (.*)$", p.stdout, re.M):
        sim[(ph, int(k))] = rest.split()
    if len(sim) != 2 * len(steps):
        return _error(name, f"simulation failed ({len(sim)} of {2 * len(steps)} lines), see {d / 'iverilog.log'}")

    # Lean driver: the model (engine output, unchanged) followed by the stimulus.
    ns = man["namespace"]
    L = [model, f"namespace {ns}", "", "def bin (v : BitVec n) : String :=",
         "  String.ofList ((List.range n).reverse.map fun k => if v.getLsbD k then '1' else '0')", ""]
    def ones(x: dict) -> str:
        m = re.fullmatch(r"Hw\.Mem (\d+) (\d+)", x.get("type", ""))
        return f"Vector.replicate {m.group(1)} (BitVec.allOnes {m.group(2)})" if m else f"BitVec.allOnes {x['width']}"
    base = [f"{x['field']} := {ones(x)}" for x in man["inputs"] if x["kind"] == "mask"]
    L.append("def i_0 : Input := " + ("{ (default : Input) with " + ", ".join(base) + " }" if base else "default"))
    prev = {f: 0 for f in cur}
    for k, (ev, vals) in enumerate(steps, 1):
        ch = [f"{f} := {v}#{next(x['width'] for x in data if x['field'] == f)}"
              for f, v in vals.items() if v != prev[f]]
        L.append(f"def i_{k} : Input := " + ("{ i_" + str(k - 1) + " with " + ", ".join(ch) + " }" if ch
                                             else f"i_{k - 1}"))
        prev = vals
    L.append("def stim : List (Event × Input) := [")
    L += [f"  (.{events[ev]['name']}, i_{k})," for k, (ev, _) in enumerate(steps, 1)]
    L[-1] = L[-1].rstrip(",")
    L.append("]")
    L.append("def showOut (o : Output) : String :=")
    L.append("  " + " ++ \" \" ++ ".join(f"bin o.{o['field']}" for o in outs) if outs else '  ""')
    L += ["def runAll : IO Unit := do",
          "  let mut s : State := default",
          "  let mut k := 0",
          "  for (e, i) in stim do",
          '    IO.println s!"A {k} {showOut (rtlOut s i)}"',
          "    s := step s e i",
          '    IO.println s!"B {k} {showOut (rtlOut s i)}"',
          "    k := k + 1",
          "",
          "#eval runAll",
          "",
          f"end {ns}", ""]
    (d / "Driver.lean").write_text("\n".join(L), encoding="utf-8")
    p = run(f"cd {ROOT / 'lean'} && lake env lean {d / 'Driver.lean'}", d, d / "lean.log")
    lean = {}
    for ph, k, rest in re.findall(r"^([AB]) (\d+) (.*)$", p.stdout, re.M):
        lean[(ph, int(k))] = rest.split()
    if len(lean) != 2 * len(steps):
        return _error(name, f"Lean run failed ({len(lean)} of {2 * len(steps)} lines), see {d / 'lean.log'}")

    checked = skipped = 0
    bad = []
    for key in sorted(sim, key=lambda t: (t[1], t[0])):
        for o, sv, lv in zip(outs, sim[key], lean[key]):
            for sb, lb in zip(sv, lv):
                if sb in "xX":
                    skipped += 1
                elif sb == lb:
                    checked += 1
                else:
                    bad.append(f"step {key[1]}{key[0]} {o['port']}: sim {sv} lean {lv}")
                    break
    status = "PASS" if not bad else "FAIL"
    summary = {"name": name, "status": status, "steps": len(steps), "events": [e["name"] for e in events],
               "bits_compared": checked, "bits_x_in_sim": skipped, "mismatches": len(bad), "first": bad[:10]}
    (d / "result.json").write_text(json.dumps(summary, indent=1))
    print(f"{name:12} {status}  {len(steps)} steps, {len(events)} event input(s), {checked} output bits agree, "
          f"{skipped} skipped (x in simulation), {len(bad)} mismatching outputs")
    for b in bad[:5]:
        print("   ", b)
    return summary


if __name__ == "__main__":
    sys.exit(main())
