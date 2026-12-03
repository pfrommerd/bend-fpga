# hdl/LAWS.bend: the laws of the compiler, proven in hdl/PROOF.bend.
#
# The compiler (hdl/compile/compile.bend) turns each signal's block of
# statements into one driver expression. These laws say the driver means
# what the block does, under the DSL semantics (hdl/core/sem.bend): Amaranth
# statements, read in the settled cycle r and assigning over w.
#
# hdl/OPEN.bend states the laws still to prove, which carry this to the
# compiled Verilog as the IEEE simulator (hdl/sim) runs it.

import Base
import ./core/bits.bend as B
import ./core/ir.bend as I
import ./core/sem.bend as S
import ./compile/compile.bend as Co

# LAW: a block that never assigns x leaves x as it was
law frame:
  for s: I.Stmt
  for +x: String
  for +r: S.Env
  for +w: S.Env
  for +h: {I.assigns(x, s) == False{} : Bool}
  {S.get(S.run(s, r, w), x) == S.get(w, x) : B.Bits}

# LAW: x's driver computes what the block leaves in x. If d is what x was
# before the block, the driver of x through s, evaluated in the settled
# cycle r, is the value s leaves in x.
law drive_correct:
  for s: I.Stmt
  for +x: String
  for +d: I.Expr
  for +r: S.Env
  for +w: S.Env
  for +hd: {S.eval(r, d) == S.get(w, x) : B.Bits}
  {S.eval(r, Co.drive(s, x, d)) == S.get(S.run(s, r, w), x) : B.Bits}
