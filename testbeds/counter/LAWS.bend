# testbeds/counter/LAWS.bend: the counter's laws, proven in PROOF.bend.
#
# What the counter must do is its spec (spec.bend). Its laws are about the
# compiled Verilog as the IEEE simulator runs it (hdl/spec/implements.bend).
# implements_counter (testbeds/counter/OPEN.bend) awaits hw_compiled
# (hdl/OPEN.bend): that a hw design, lowered and compiled, runs as the hw
# semantics says. Until then, this law proves it from that.

import Base
import ../../hdl/core/sem.bend as S
import ../../hdl/compile/compile.bend as Co
import ../../hdl/hw/hw.bend as H
import ../../hdl/hw/check.bend as HC
import ../../hdl/sim/logic.bend as G
import ../../hdl/spec/implements.bend as Spec
import ./design.bend as Counter
import ./spec.bend as CS

# LAW: if the counter, lowered and compiled, runs as the hw semantics says,
# then the compiled counter, simulated by the IEEE simulator under any
# schedule, shows on q in every cycle the count of the spec: the cycles
# with en high since power-up or the last cycle with clr high, modulo 16
law implements_counter_if_compiled:
  for hc: Spec.HwCompiled(Counter.design())
  Spec.Implements(~Nat, ~S.Env, ~G.Vec, ~CS.to_env, ~CS.step, ~CS.view, 0n, Co.module(H.lower_design(Counter.design())), H.observed(Counter.design()))

# LAW: the compiler accepts the counter (what hw_compiled assumes)
law counter_ok:
  {HC.ok(Counter.design()) == True{} : Bool}
