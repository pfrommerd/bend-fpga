# bend-fpga

Hardware designed in [Bend](https://github.com/bendlang/bend), with laws
that state what a circuit must do and proofs that it does it.

A design is written in a hardware DSL of plain Bend functions and compiled
to Verilog. Its laws are about the compiled Verilog as an IEEE 1364 simulator runs it, so
a proof about the design is a proof about the file that ships. LC4, the
16-bit ISA of UPenn's CIS 240/371/5710, is the first large testbed.

## A design

```python
# testbeds/counter/design.bend
def en() -> H.W:
  H.input("en", 1n)

def clr() -> H.W:
  H.input("clr", 1n)

def count() -> H.W:
  H.reg("count", 4n)

# 0 on clr, else one more on en (wrapping from 15 to 0), else the same
def next() -> H.W:
  H.cond([(clr(), H.k(4n, 0n)), (en(), H.inc(count()))], count())

def design() -> H.Design:
  H.design("counter", [H.port(en()), H.port(clr()), H.next(count(), 0n, next()),
    H.out("q", count()), H.out("wrap", H.eq(count(), H.k(4n, 15n)))])
```

A wire (`H.W`) is a pure value: a constant, an input, a register, a memory
read, or an operator over wires. Each signal is a top-level def, used as
often as needed. There is no monad and no statement: a design lists what
drives each register, memory write and output, once each, and conditionals
are wires (`mux`, `cond`, `table`). Operator sugar works on wires:
`(pc + H.k(16n, 1n) : H.W)`, `.&. .|. .^.`, `<< >>` by a constant, and the
unsigned comparisons. `H.name("x", e)` computes e once, into the Verilog
wire x; names are invisible to the semantics.

## The law a design states

```python
# testbeds/counter/LAWS.bend
law implements_counter_if_compiled:
  for hc: Spec.HwCompiled(Counter.design())
  Spec.Implements(~Nat, ~S.Env, ~G.Vec, ~CS.to_env, ~CS.step, ~CS.view, 0n, Co.module(H.lower_design(Counter.design())), H.observed(Counter.design()))
```

`Implements(to_env, step, view, init, module, observed)`
(hdl/spec/implements.bend) says: for every input sequence a bench can
drive, every event order IEEE 1364 allows (a schedule), and any fuel, the
simulated module shows through `view` only outputs that agree with the spec
`step` run from `init`. A run that runs out of fuel claims nothing; a
module the simulator refuses makes the claim false.

The hypothesis `HwCompiled(d)` says the design, lowered and compiled, runs
in the simulator as the hw semantics says: the open `hw_compiled`
(hdl/OPEN.bend), which follows from `compile_correct` and `lower_correct`.
Once those are proven, `implements_counter` (testbeds/counter/OPEN.bend)
follows.

## The proof a design gives

`hdl/hw/refine.bend`'s `implements` turns the claim into one cycle: give
`regs` (the registers holding a spec state), an invariant, and a proof that
one cycle of the hw semantics shows the spec's output and leaves the
registers holding the spec's next state. The induction over cycles and the
bridge from the simulator's run to the semantics are proven there, once.
The hw semantics (hdl/hw/sem.bend) evaluates wires by structural recursion
into the same Word operators specs are written with, so a cycle is mostly
computation (the counter's proof is 64 one-line cases), and a component's
law is an equation over open subwires that rewrites inside any design.

## How it fits

```
hw DSL (hdl/hw)        <-- hw sem    wires as Bend values: proofs compute here
   | lower                           names and sliced wires become signals
Core IR (hdl/core/ir)  <-- Sem       Amaranth's statement semantics
   | compile (hdl/compile)           one driver per signal: drive_correct
Verilog AST (hdl/verilog)
   | run by
IEEE 1364 simulator (hdl/sim)        what a design's laws are about
```

- **The DSL** (`hdl/hw/`): wires (`hw.bend`), their semantics (`sem.bend`),
  the checker (`check.bend`: the lowered design passes `Check.ok`, and each
  name names one wire), and the refinement theorem (`refine.bend`). Widths
  ride on the wires; a binary operator wants operands of one width and wraps
  at it, and the checker rejects a design whose widths disagree.
- **The core** (`hdl/core/`): untyped expressions over two-state bit vectors,
  Amaranth statements (`Assign`, `If`, `Seq`), and designs (signals with roles
  and init values, a comb block, a sync block). `Sem` gives each cycle's
  values. `Check.ok` accepts designs whose widths agree and that have no comb
  loops.
- **The compiler** (`hdl/compile/compile.bend`): each comb signal becomes an
  `assign` and each register an `always @(posedge clk)` with one nonblocking
  assignment, from the signal's driver. Every operand is as wide as its
  operator, and the two signed operators are wrapped in
  `$signed`/`$unsigned`, so Verilog's context-dependent widths and signs
  never change a value.
- **The simulator** (`hdl/sim/`): four-state values with IEEE's operator
  tables; expression widths and signedness by section 5.4/5.5; the
  stratified event scheduler of section 11 (active and NBA regions, NBA
  updates in order, inertial replacement of a net's pending update). Where
  the standard leaves the order open, a schedule decides. It refuses
  modules outside its subset rather than guess.

## What is proven

`make check` (`bend PROOF.bend`) checks every law:

| Law | File | Claim |
|---|---|---|
| `frame` | hdl/LAWS.bend | a block that never assigns x leaves x as it was |
| `drive_correct` | hdl/LAWS.bend | the driver the compiler builds for x computes what x's block leaves in it |
| `counter_ok` | testbeds/counter/LAWS.bend | the checker accepts the counter |
| `implements_counter_if_compiled` | testbeds/counter/LAWS.bend | given hw_compiled, the compiled counter in the IEEE simulator implements its spec under every schedule |
| `decode_encode` | testbeds/lc4/isa/LAWS.bend | decoding an encoded instruction gives it back, fields included |
| `priv_unobservable` | testbeds/lc4/isa/LAWS.bend | the privilege bit PSR[15] never changes what a step computes |
| `implements_lc4` | chips/lc4_single/LAWS.bend | one cycle of the single-cycle chip is one LC4 instruction, from every state |
| `implements_lc4` | chips/lc4_multi/LAWS.bend | two cycles of the multi-cycle chip are one LC4 instruction, from every fetch state |

`make open` lists what is stated but not yet proven:

| Law | File | Claim |
|---|---|---|
| `compile_correct` | hdl/OPEN.bend | a design the checker accepts runs, compiled, in the IEEE simulator exactly as Sem says, under every schedule |
| `lower_correct` | hdl/OPEN.bend | the hw semantics is the core semantics of the lowered design |
| `hw_compiled` | hdl/OPEN.bend | a hw design the checker accepts runs, lowered and compiled, in the IEEE simulator as the hw semantics says (from the two above) |
| `implements_counter` | testbeds/counter/OPEN.bend | the compiled counter implements its spec |

hdl/OPEN.bend sketches the parts of the `compile_correct` proof:
`drive_correct` (done), `emit_correct`, settling, the clock edge, and no x.

## What is tested

- `make simcheck`: the testbeds (a counter, an ALU using every core
  operator, a register file, and the single-cycle LC4) run three ways:
  through the hw semantics, through Sem on the lowered design, and through
  the compiled Verilog in hdl/sim under a FIFO schedule and random ones.
  The inputs, registers and outputs agree in every cycle (a test of
  `lower_correct` and `hw_compiled`).
- `make xcheck`: the same testbeds in iverilog against Sem: every signal,
  every cycle, 3 random benches each. This is the check that hdl/sim reads
  Verilog as an independent simulator does.
- `make simlab`: the single-cycle LC4 testbed, exported, runs the CIS 371
  testbench in iverilog against the PennSim traces of the 7 lab programs.
- `make traces`: the LC4 spec reproduces PennSim's traces for the 7 lab
  programs (229,917 instructions), field by field.
- `make sim`: each LC4 chip's exported Verilog runs the CIS 371 testbench in
  iverilog against the same traces.
- `make roundtrip`: every exported chip, and Nbit_reg, parses, prints, and
  parses back to the same AST.

## Trusted, not proven

- The Bend kernel.
- `hdl/sim`, a transcription of IEEE 1364-2005 for its subset. It models an
  always block as running to its end in one event, which the standard does
  not require; the compiled blocks only read values that are stable in
  their time slot.
- `hdl/spec/implements.bend`, the meaning of `Implements`.
- The Verilog printer (the law is about the AST it prints; `make roundtrip`
  tests it).
- Each law's spec, view and bench.
- For the LC4 chips under `chips/`, which still use the first, dual-rail
  DSL (`hdl/dsl.bend`): that each operator's value is what its Verilog
  computes.

## LC4 chips (first DSL)

| Chip | Design | Proven |
|---|---|---|
| `lc4_single` | single-cycle, word-level datapath | yes |
| `lc4_multi` | fetch / execute, reusing lc4_single's datapath | yes |
| `lc4_lab3` | the CIS 371 lab 3 processor (Duhamel, Pfrommer) ported to the DSL | not yet |

Porting them to the hw DSL turns their laws into laws about the simulated
Verilog; `testbeds/lc4/single` is `lc4_single` ported. The test programs
and the testbench in `testbeds/lc4/tests` come from the CIS 371 lab
materials.

## Layout

See AGENTS.md.

## Running

    make check       # the proofs
    make open        # the laws still open
    make simcheck    # testbeds: hw semantics vs Sem vs hdl/sim, several schedules
    make xcheck      # testbeds: Sem vs iverilog
    make simlab      # the hw LC4 testbed in iverilog, against PennSim
    make traces      # the LC4 spec vs PennSim
    make roundtrip   # the Verilog front end on the lab files
    make sim         # the LC4 chips in iverilog
    make all
