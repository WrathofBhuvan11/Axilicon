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
* **Proof 3**: P refines G
  
<img width="731" height="321" alt="image" src="https://github.com/user-attachments/assets/aa60f52e-442e-486d-bfd4-fc922e464490" />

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

## 2. Set up a chip

Chips live in their own Lean package, `chip_datasets/`, next to this folder:

```
chip_datasets/
├── lakefile.toml
├── librelane/mychip/config.json    LibreLane settings
└── mychip/
    ├── axilicon.env                 what the driver needs to know
    ├── rtl_lean/                    R, G, P (generated; never edit)
    └── lean_tb/
        ├── Spec.lean                the specification, written from the documentation
        ├── BindR.lean               spec signals bound to R's ports
        └── Proof1.lean              Proof 1
```

`chip_datasets/lakefile.toml`:

```toml
name = "chips"

[[require]]
name = "silean_dut"
path = "../lean_chip_engine/lean"

[[lean_lib]]
name = "mychip"
globs = ["mychip.+"]
```

`mychip/axilicon.env` (paths relative to `chip_datasets/`):

```bash
TOP=mytop
NAME=Mychip
SOURCES="mychip/rtl/a.v mychip/rtl/b.v"
LIBRELANE_CONFIG=librelane/mychip/config.json
```

`librelane/mychip/config.json` (no retiming, undefined values tied low):

```json
{
  "DESIGN_NAME": "mytop",
  "VERILOG_FILES": ["dir::../../mychip/rtl/*.v"],
  "CLOCK_PORT": "clk",
  "CLOCK_PERIOD": 20,
  "SYNTH_ABC_DFF": false,
  "SYNTH_TIE_UNDEFINED": "low"
}
```

## 3. Run it

One command builds the models and checks the proofs you ask for:

```bash
scripts/axilicon.sh mychip --levels R,G,P            # build the models
scripts/axilicon.sh mychip --proofs 1,2,3            # generate and check the proofs
scripts/axilicon.sh mychip --levels R,G --proofs 2   # only R and G, then Proof 2
```

* `R` runs Yosys and the engine; `G` and `P` run LibreLane (synthesis, or the full flow
  for `P`) and the engine. An existing LibreLane run is reused unless you pass `--fresh`.
* A model is replaced only when its logic changes, and the driver says which proofs then
  need rechecking.
* Proofs 2 and 3 are generated (one cut per flip-flop and output). If synthesis renamed
  or merged flip-flops, list the pairs in `lean_tb/proof2_hints.json` (or
  `proof3_hints.json`); every cut checks them.
* `--jobs N` checks N proof files at once (default 1; large cut files need several GB).
  `--chunks N` splits each generated proof into N files (default 8); more files use less
  memory each.

It ends with a summary: each step, PASS or FAIL, time, and the axioms each proof rests
on. Logs go to `build/axilicon/mychip/`.

## 4. Write the spec (Proof 1)

Proof 1 is yours to write. Express the spec as a monitor over the chip's pins with
`Spec.Trace` (`Spec.Monitor`, `Spec.Always`), bind it to R in `BindR.lean`, and prove
each property with `Spec.always_of_inv` from `Spec.Lift`. `#print axioms` on a theorem
lists everything it rests on.

## More

* `CELLS.md`: how each Yosys cell maps to Lean, and which cells are refused.
* `EVENT_MODEL.md`: clocks, resets and the clock-crossing rule.
* `examples/counter/`: the smallest example. `python3 -m unittest discover -s tests` runs the tests.
