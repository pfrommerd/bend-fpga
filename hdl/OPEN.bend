# hdl/OPEN.bend: the compiler's laws still to prove. Not part of the gate
# (`bend hdl/OPEN.bend` lists them as open); each moves to hdl/LAWS.bend
# once proven.
#
# A design's law is about its compiled Verilog in the IEEE simulator
# (Implements, hdl/spec/implements.bend). Its proof computes on the hw
# semantics (hdl/hw/sem.bend), and assumes hw_compiled: that the design,
# lowered and compiled, runs in the simulator as the hw semantics says.
# hw_compiled is the end-to-end law; the other two are the layered route to
# it (hw semantics = core semantics of the lowered design = simulator).
#
# What is proven toward them (hdl/PROOF.bend imports it):
# - drive_correct (hdl/LAWS.bend): each core signal's driver means what its
#   block does
# - lower_good (hdl/proof/lower.bend): lowering keeps values. When every
#   name met was the wire it named first, a lowered expression's core value
#   is the hw value of the wire it came from, in any environment where the
#   wires lowering made hold their sources' hw values; and each wire's own
#   expression computes its source's value from the wires made before it
#   (Sound). With the soundness of the checkers' equality tests
#   (hdl/proof/eq.bend), this is the heart of lower_correct.
#
# What remains, for hw_compiled (the route that skips the core semantics):
# - elaboration: the compiled module of a design ok accepts elaborates
#   (hdl/sim/elab.bend) to the model with one continuous assignment per
#   wire and output (its driver: the wire's lowered expression), one
#   always block per register and memory, and the initializers
# - emit: a core expression the checker types, compiled and evaluated by
#   the IEEE rules (hdl/sim/expr.bend) on two-state values, is the core
#   value (each four-state operator on known operands is hdl/core/bits.bend's;
#   the widths Check.ok gives make Verilog's widening never change an
#   operand)
# - settle: under any schedule, the events of a time slot end, when they
#   end, with every net equal to its driver over the others: an invariant
#   on the event queue (a net is consistent, or its evaluation or its
#   update is pending), kept by each event
# - fixpoint: a settled slot's wires hold their sources' hw values, oldest
#   first, by Sound (the checker's order makes each read only older ones),
#   so the outputs are the hw semantics'; with two-state inputs and
#   registers, no x or z survives
# - edge: at the rising edge each register and memory takes its next value
#   (the always blocks run on the settled values; their nonblocking
#   updates apply in the NBA region), and at time zero the initializers
#   give the hw semantics' boot

import Base
import ./core/ir.bend as I
import ./core/check.bend as C
import ./core/sem.bend as S
import ./spec/implements.bend as Spec
import ./hw/hw.bend as H
import ./hw/sem.bend as HS
import ./hw/check.bend as HC

# LAW: a design the checker accepts runs, compiled, in the IEEE simulator
# exactly as the core semantics says, under every schedule
law compile_correct:
  for +d: I.Design
  for ok: {C.ok(d) == True{} : Bool}
  Spec.Compiled(d)

# LAW: the hw semantics (hdl/hw/sem.bend) is the core semantics of the
# lowered design: in every cycle, the inputs, registers and outputs of a hw
# design the checker accepts have the values the core semantics gives them.
# Its proof: by induction on the cycles; in a cycle, each wire lowering
# names settles to the hw value of the wire it names (lower_good, Sound:
# the wires are sorted so each reads earlier ones), so each lowered
# expression evaluates to its hw value; the registers and memories then
# take the same writes.
law lower_correct:
  for +d: H.Design
  for ok: {HC.ok(d) == True{} : Bool}
  for ins: List<&2, S.Env>
  {HS.core_trace(d, ins) == HS.trace(d, ins) : List<&2, S.Env>}

# LAW: a hw design the checker accepts runs, lowered and compiled, in the
# IEEE simulator as the hw semantics says, under every schedule
law hw_compiled:
  for +d: H.Design
  for ok: {HC.ok(d) == True{} : Bool}
  Spec.HwCompiled(d)
