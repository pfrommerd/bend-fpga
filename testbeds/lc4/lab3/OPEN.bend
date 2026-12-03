# testbeds/lc4/lab3/OPEN.bend: the lab 3 processor's laws, still to prove
# (not part of the gate; `bend testbeds/lc4/lab3/OPEN.bend` lists them).
#
# The processor is the single-cycle one with the lab's own arithmetic: a
# gate-level carry-lookahead adder, a 16-step restoring divider, and a
# compare unit yielding 1/0/-1. Its proof needs lemmas about each: that
# cla16 computes a + b + cin, that the divider computes the quotient and
# remainder, that NZP of 1/0/-1 is the comparison's. Its hw semantics
# computes a named wire at each use, which the divider's shared steps make
# exponential, so these lemmas must be proven over open wires (eval of the
# divider in terms of eval of its inputs), not by computing the design.

import Base
import ../../../hdl/mem.bend as M
import ../../../hdl/compile/compile.bend as Co
import ../../../hdl/hw/hw.bend as H
import ../../../hdl/hw/check.bend as HC
import ../../../hdl/spec/implements.bend as Spec
import ../isa/spec.bend as L
import ../lab.bend as Lab
import ./design.bend as Chip

# LAW: the compiler accepts the processor (what hw_compiled assumes)
law lc4_lab3_ok:
  {HC.ok(Chip.design()) == True{} : Bool}

# LAW: as testbeds/lc4/single's implements_lc4_if_compiled, for the lab 3
# processor
law implements_lc4_if_compiled:
  for mem: M.Mem<16n>
  for hc: Spec.HwCompiled(Chip.design())
  Spec.Implements(~L.Machine, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.step, ~Lab.view, Lab.boot(mem), Co.module(H.lower_design(Chip.design())), H.observed(Chip.design()))
