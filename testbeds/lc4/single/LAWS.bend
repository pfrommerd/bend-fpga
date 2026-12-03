# testbeds/lc4/single/LAWS.bend: the single-cycle processor implements LC4.
# Proven in PROOF.bend.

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
law lc4_ok:
  {HC.ok(Chip.design()) == True{} : Bool}

# LAW: if the processor, lowered and compiled, runs as the hw semantics
# says (hw_compiled, hdl/OPEN.bend), then the compiled processor, simulated
# by the IEEE 1364 simulator under any schedule, from power-up with any
# memory contents mem, implements LC4 behind the lab's interface (lab.bend):
# in every cycle it shows (gwe high), it shows a reset, or the instruction
# at its PC and the writes LC4 makes executing it, for as long as the bench
# answers as the machine's memory.
law implements_lc4_if_compiled:
  for mem: M.Mem<16n>
  for hc: Spec.HwCompiled(Chip.design())
  Spec.Implements(~L.Machine, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.step, ~Lab.view, Lab.boot(mem), Co.module(H.lower_design(Chip.design())), H.observed(Chip.design()))
