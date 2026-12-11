<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo/axilicon-dark.svg">
    <img src="docs/logo/axilicon.svg" alt="Axilicon" width="560">
  </picture>
</p>

Axilicon turns a chip's SystemVerilog-HDL into Lean 4 models, so you can write its specification
in Lean and prove it, with Lean's kernel checking every proof. Its compiler is the
Lean Chip Engine (`lce/`).

* **R**: the RTL model, from Yosys.
* **G**: the gate model, from the sky130 netlist that synthesis produces.
* **Proof 1**: R meets your specification. Its Functional Formal Verification 
* **Proof 2**: G refines R and is a gate-level cross-check.

## 1. Install

Use Linux, or WSL on Windows.

**Lean 4** (through elan; the version in `lean/lean-toolchain` installs itself):

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
source ~/.elan/env
```

**Yosys, Icarus Verilog, Python 3.10+:**

```bash
sudo apt install yosys iverilog python3
```

**OpenROAD, through LibreLane** (needed only for gate models). LibreLane runs Yosys
synthesis and OpenROAD with the sky130 PDK. Follow its install guide (Nix):
https://github.com/librelane/librelane

Note- I choose OpenROAD because it's opensource, we can build similar connector layer for any EDA Flow. You can use this repo internally with any other Tool but this version
doesnt support the mapping YET. 

**Build the engine's Lean libraries:**

```bash
cd lean && lake build && cd ..
```

## 2. Run a chip

Example: a chip `mychip` with top module `mytop` and sources in `rtl/`.

**R, the RTL model:**

```bash
scripts/elaborate.sh mytop mychip.json rtl/*.v
python3 run_lce.py mychip.json --namespace Dut.Mychip -o Rtl.lean --manifest rtl_manifest.json
```

**G, the gate model.** Make a LibreLane `config.json` (no retiming, undefined values
tied low):

```json
{
  "DESIGN_NAME": "mytop",
  "VERILOG_FILES": ["dir::rtl/*.v"],
  "CLOCK_PORT": "clk",
  "CLOCK_PERIOD": 20,
  "SYNTH_ABC_DFF": false,
  "SYNTH_TIE_UNDEFINED": "low"
}
```

then synthesize and compile the netlist:

```bash
# inside your LibreLane clone; use the full path to config.json
nix-shell --run "librelane --run-tag synth --to Yosys.Synthesis /path/to/config.json"

# back in this folder; LibreLane writes runs/ next to config.json
scripts/gates_from_netlist.sh mychip mytop Dut.MychipGates /path/to/runs/synth/06-yosys-synthesis/mytop.nl.v
```

The gate model and its manifest land in `build/gates/mychip/`.

## 3. Write the spec and prove it

Put the chip in its own Lean package next to this folder:

```
chips/
├── lakefile.toml
└── mychip/
    ├── rtl_lean/Rtl.lean      R (generated; never edit)
    ├── rtl_lean/Gates.lean    G (generated; never edit)
    └── lean_tb/
        ├── Spec.lean          the specification, written from the documentation
        ├── BindR.lean         spec signals bound to R's ports
        └── Proof1.lean        Proof 1
```

`chips/lakefile.toml`:

```toml
name = "chips"

[[require]]
name = "silean_dut"
path = "../lean_chip_engine/lean"

[[lean_lib]]
name = "mychip"
globs = ["mychip.+"]
```

**Proof 1.** Write the spec as a monitor over the chip's pins with `Spec.Trace`
(`Spec.Monitor`, `Spec.Always`), bind it to R in `BindR.lean`, and prove each
property with `Spec.always_of_inv` from `Spec.Lift`.

**Proof 2** is generated: one cut per gate flip-flop and output.

```bash
python3 scripts/gen_proof2.py rtl_manifest.json build/gates/mychip/manifest.json \
  --rtl-module mychip.rtl_lean.Rtl --gates-module mychip.rtl_lean.Gates \
  --out-module mychip.lean_tb.Proof2 --out-root ../chips
```

If synthesis renamed or merged flip-flops, give the pairs in a JSON file with
`--hints`; every cut checks them.

**Check everything:**

```bash
cd ../chips && lake build
```

`#print axioms` on a theorem lists everything it rests on.

## More

* `CELLS.md`: how each Yosys cell maps to Lean, and which cells are refused.
* `EVENT_MODEL.md`: clocks, resets and the clock-crossing rule.
* `examples/counter/`: the smallest example. `python3 -m unittest discover -s tests` runs the tests.
