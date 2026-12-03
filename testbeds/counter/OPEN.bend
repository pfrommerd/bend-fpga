# testbeds/counter/OPEN.bend: the counter's laws still to prove (not part of
# the gate; `bend testbeds/counter/OPEN.bend` lists them). implements_counter
# follows from implements_counter_if_compiled (LAWS.bend, proven) once
# hw_compiled (hdl/OPEN.bend) is proven.

import Base
import ../../hdl/core/sem.bend as S
import ../../hdl/compile/compile.bend as Co
import ../../hdl/hw/hw.bend as H
import ../../hdl/sim/logic.bend as G
import ../../hdl/spec/implements.bend as Spec
import ./design.bend as Counter
import ./spec.bend as CS

# LAW: the compiled counter, simulated by the IEEE simulator under any
# schedule, shows on q in every cycle the count of the spec: the cycles
# with en high since power-up or the last cycle with clr high, modulo 16
law implements_counter:
  Spec.Implements(~Nat, ~S.Env, ~G.Vec, ~CS.to_env, ~CS.step, ~CS.view, 0n, Co.module(H.lower_design(Counter.design())), H.observed(Counter.design()))
