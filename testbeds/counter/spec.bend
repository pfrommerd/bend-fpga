# testbeds/counter/spec.bend: what the counter must do, as a spec machine
# (hdl/spec/implements.bend).
#
# The state is the count, a number below 16. Each cycle the counter shows
# its count on q; then, if the bench drives clr high, the count becomes 0;
# else if it drives en high, the count goes up by one, wrapping from 15 to
# 0; else the count holds.

import Base
import ../../hdl/core/bits.bend as B
import ../../hdl/core/sem.bend as S
import ../../hdl/sim/logic.bend as G
import ../../hdl/sim/expr.bend as E
import ../../hdl/spec/implements.bend as Spec

# does the bench drive the 1-bit input x high this cycle?
def high(+i: S.Env, x: String) -> Bool:
  B.get_bit(0n, S.get(i, x))

def pick(c: Bool, a: Nat, b: Nat) -> Nat:
  match c:
    case True{}:
      a
    case False{}:
      b

# a cycle's inputs are the values the bench drives on en and clr, by name
def to_env(+i: S.Env) -> S.Env:
  i

def step(+n: Nat, +i: S.Env) -> Spec.Step<Nat, G.Vec>:
  Spec.Go{pick(high(i, "clr"), 0n, pick(high(i, "en"), Nat.mod(1n+n, 16n), n)), G.of_nat(4n, n)}

# the counter shows an output every cycle: its q
def view(+e: E.Env) -> Maybe<&2, G.Vec>:
  Some{E.get(e, "q")}
