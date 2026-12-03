# AGENTS

bend-fpga designs hardware in Bend and proves it correct. `bend` is on the
PATH (packaged in `.jail.nix`, pinned to bendlang/bend 0e2f38f).

When using Bend:
- run `bend guide` to learn it (and `bend base <Name>` for Base)
- laws live in `LAWS.bend` files, proofs in the `PROOF.bend` beside them;
  claims stated but not yet proven live in `OPEN.bend` files, outside the
  gate (`make open` lists them)
- run `make check` (`bend PROOF.bend`) before committing: it must print
  ALL PROOFS CHECK
- never edit a `LAWS.bend` to make a proof go through; fix the code
- the infrastructure (`hdl/`) is generic: nothing in it may name an ISA,
  a chip or a testbed. LC4 and the designs under `testbeds/` are clients;
  tools name them only in their registries (tools/designs.bend).

Layout:

    LAWS.bend, PROOF.bend   every law, and the gate that proves them all
    hdl/                    the generic infrastructure
      hw/                   the hardware DSL designs are written in: hw
                            (wires as Bend values, operators and their
                            sugar, designs, lower to the core), sem (what
                            proofs compute: eval, a cycle, trace), check
                            (what the compiler accepts), refine (a design
                            implements a spec if every cycle does: the
                            theorem design proofs go through)
      core/                 the core the DSL lowers to: bits (two-state
                            vectors), ir (expressions, Amaranth statements,
                            designs), sem (their semantics), check (what
                            the compiler accepts)
      compile/              core designs to the Verilog AST
      sim/                  the IEEE 1364 simulator: four-state logic, the
                            expression rules of section 5, elaboration of
                            the supported subset, the event scheduler of
                            section 11 (schedules resolve its choices)
      spec/                 the words laws are written in: Implements (a
                            compiled module, simulated, agrees with a spec),
                            Compiled and HwCompiled (it runs as the core
                            and hw semantics say)
      verilog/              Verilog AST, tokens, lexer, parser, printer
      LAWS.bend, OPEN.bend  the compiler's laws, proven and open
      bits.bend, mem.bend,  the first DSL (dual-rail signals), still used by
      dsl.bend              the LC4 chips until they are ported
    testbeds/<design>/      designs in the hw DSL (design.bend), their
                            specs and laws
    testbeds/lc4/           LC4: isa/ (the ISA spec, its laws, trace.bend:
                            the spec against PennSim traces), lab.bend (LC4
                            behind the CIS 371 lab's interface, a spec
                            machine), datapath.bend, single/ (the
                            single-cycle processor), tests/ (the CIS 371
                            test programs and testbench)
    chips/<chip>/           LC4 chips in the first DSL: chip.bend, LAWS.bend,
                            PROOF.bend, export.bend
    tools/designs.bend      the registry of testbed designs, by name
    tools/simcheck.bend     testbeds three ways (hw sem, Sem of the lowered
                            design, hdl/sim), under several schedules
    tools/xcheck.*          testbeds in iverilog against Sem
    tools/export.bend       a testbed's Verilog
    tools/vtool.bend        Verilog files: print, roundtrip
    tools/simlab.sh         the CIS 371 lab testbench in iverilog
    tools/gen/              generators of mechanical proofs, and defsort

What is trusted: the Bend kernel, hdl/sim (a transcription of IEEE
1364-2005 for its subset, checked against iverilog by `make xcheck`),
hdl/spec/implements.bend, the printer, and each law's spec and view.
Everything else (the DSL, its lowering, Sem, the compiler) is proven or
untrusted; hdl/OPEN.bend states what is not proven yet (compile_correct,
lower_correct, hw_compiled), and simcheck and xcheck test it.

Writing a design (see testbeds/counter, testbeds/lc4/single):
- each input, register and memory is a def (H.input, H.reg, H.mem); a
  design is H.design(name, [declarations]): H.port each input, H.next each
  register (once), H.write each memory (once), H.out each output
- conditionals are wires: H.mux, H.cond, H.table; there are no statements
- operator sugar: `(a + b : H.W)`, `.&. .|. .^.`, `<< >>` by a Nat, and
  `< <= > >=` (unsigned); operands of a binary operator share a width
- H.name("x", e) shares e (one Verilog wire); use it for any wire used
  twice, and never for two different wires under one name (HC.ok checks)
- avoid Verilog keywords as names (Check.ok refuses them)

Proving a design: state `implements_X_if_compiled` with
`for hc: Spec.HwCompiled(design())` and prove it with refine.bend's
`implements`: give regs (the registers holding a spec state), an
invariant, boot ({==}), and one cycle (R.CycleOf). Split the cycle on what
the hw semantics branches on until both sides compute; an input word read
whole by the spec but bit by bit by the chip must be split into its bits.
Also state `X_ok: {HC.ok(design()) == True{}}`, proven by {==}.

Bend pitfalls met here (all from `bend guide`, restated):
- defs are checked in file order: a def may call only defs above it (and
  itself). Write in reading order, then run `bun tools/gen/defsort.ts
  <file>` to put every helper above its callers.
- a `match` scrutinizes a parameter or a pattern variable, never a computed
  value (not even in a destructuring let); pass the value to a helper.
  Params are matched in binder order, and a field can't be matched after a
  later sibling was, nor a param after a let.
- recursion must shrink the first argument that changes; no mutual
  recursion. A helper that must recurse takes the recursive results as
  arguments, or thunks (`u => f(t)`) when only one is needed.
- variables are affine: mark reused ones `+x` (params, pattern fields,
  lambdas `+x =>`, and law hypotheses `for +h`). Closures are called at
  most once; pass functions that are called many times as templates (`~f`,
  leading params, closed arguments).
- `A & B` is a Type, not Data: a copyable record needs its own `type`.
- constructor names must not clash with Base's (`Done`, `Fail`, ..).
- `bend file.bend` runs IO on the JS backend, whose stack is small; build
  native binaries (`-o build/x`) for real inputs
- Nat.div / Nat.mod are machine division at runtime; don't recurse on a
  Nat's value; a runtime Nat is below 2^48
- refuting `{True{} == False{}}`: see true_ne_false in hdl/PROOF.bend
- the shell tool's timeout is in milliseconds

Proof generators: `bun tools/gen/lc4_proofs.ts` (testbeds/lc4/isa/PROOF.bend),
`bun tools/gen/lc4_chip_proof.ts <chip-dir> ...` (chips/ PROOF.bend files),
`bun tools/gen/lc4_proof.ts testbeds/lc4/single` (its PROOF.bend),
`bun tools/gen/counter_proof.ts` (testbeds/counter/PROOF.bend).
Regenerate, never hand-edit, a generated file.
