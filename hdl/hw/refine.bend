# hdl/hw/refine.bend: a design implements a spec if every cycle does.
#
# The theorem every hw design's law goes through. To show that a design d,
# compiled, implements a spec machine (step, view; hdl/spec/implements.bend),
# give:
#
# - R: when the design's registers and memories (an S.Env, hdl/hw/sem.bend's
#   state) stand for a spec state. A design whose registers hold exactly
#   the spec's state uses implements_fn below, with a function regs from
#   spec states to registers and an invariant inv; R is for designs with
#   state the spec does not see (a phase, an instruction register)
# - boot: at power-up the registers stand for the initial state
# - cycle: one cycle, by computation. From registers env standing for s, a
#   cycle with inputs i either shows nothing (then the registers still
#   stand for s), or shows the spec's output for (s, i), after which they
#   stand for the spec's next state, or the spec has stopped (then anything
#   goes): RCycle, below.
#
# implements then shows the claim for every bench, schedule and fuel, given
# that the compiled design runs as the hw semantics says (HwCompiled). The
# induction over cycles, and the bridge from the simulator's run to the
# semantics, are here, once: a design's proof is its cycle.

import Base
import ../core/sem.bend as S
import ../compile/compile.bend as Co
import ../sim/expr.bend as E
import ../sim/sim.bend as Sim
import ../spec/implements.bend as Spec
import ./hw.bend as H
import ./sem.bend as HS

# One cycle
# ---------

# a shown cycle where the spec stepped by r, showing x: the spec's output
# is x, and the registers nx stand for the spec's next state
def RCycle.shown(~St: Data, ~O: Data, ~R: @+env: S.Env -> @+s: St -> Type, r: Spec.Step<St, O>, +x: O, +nx: S.Env) -> Type:
  match r:
    case Spec.Stop{}:
      Unit
    case Spec.Go{+s2, y}:
      {x == y : O} & R(nx, s2)

# a cycle from spec state s that showed o, after which the registers are
# nx, while the spec steps by r
def RCycle(~St: Data, ~O: Data, ~R: @+env: S.Env -> @+s: St -> Type, o: Maybe<&2, O>, r: Spec.Step<St, O>, +nx: S.Env, +s: St) -> Type:
  match o:
    case None{}:
      R(nx, s)
    case Some{+x}:
      RCycle.shown(~St, ~O, ~R, r, x, nx)

# the cycle of design d from registers env, spec state s, with inputs i
def RCycleOf(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, +env: S.Env, +s: St, +i: In) -> Type:
  RCycle(~St, ~O, ~R, view(Spec.bench.env(HS.shown(d, HS.now(d, env, to_env(i))))), step(s, i), HS.next(d, HS.now(d, env, to_env(i)), env), s)

# Runs
# ----

# the run of d on ins, from registers env, agrees with the spec from s
def GoalAt(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~d: H.Design, +ins: List<&2, In>, +env: S.Env, +s: St) -> Type:
  Spec.Agrees(~St, ~In, ~O, ~step, ins, Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, ins), d, env))), Some{s})

# a shown cycle, by the spec's step r
def shown_r(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, r: Spec.Step<St, O>, +x: O, +nx: S.Env, +rest: List<&2, In>, ih: @s2: St -> R(nx, s2) -> GoalAt(~St, ~In, ~O, ~to_env, ~step, ~view, ~d, rest, nx, s2), c: RCycle.shown(~St, ~O, ~R, r, x, nx)) ->
  Spec.Agrees.step(~St, ~O, r, x) & Spec.Agrees(~St, ~In, ~O, ~step, rest, Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, rest), d, nx))), Spec.after.go(~St, ~O, r)):
  match r:
    case Spec.Stop{}:
      (Unit{}, Spec.agrees_none(~St, ~In, ~O, ~step, rest, Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, rest), d, nx)))))
    case Spec.Go{+s2, y}:
      (exy, h2) = c
      (exy, ih(s2, h2))

# a shown cycle: the spec's step (s, i) is r
def shown(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, +i: In, +s: St, r: Spec.Step<St, O>, er: {r == step(s, i) : Spec.Step<St, O>}, +x: O, +nx: S.Env, +rest: List<&2, In>, ih: @s2: St -> R(nx, s2) -> GoalAt(~St, ~In, ~O, ~to_env, ~step, ~view, ~d, rest, nx, s2), c: RCycle.shown(~St, ~O, ~R, r, x, nx)) ->
  Spec.Agrees.step(~St, ~O, step(s, i), x) & Spec.Agrees(~St, ~In, ~O, ~step, rest, Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, rest), d, nx))), Spec.after.go(~St, ~O, step(s, i))):
  %er : Spec.Agrees.step(~St, ~O, _, x) & Spec.Agrees(~St, ~In, ~O, ~step, rest, Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, rest), d, nx))), Spec.after.go(~St, ~O, _))
  shown_r(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, r, x, nx, rest, ih, c)

# one cycle that showed o, then the rest by ih
def cycle_one(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, +i: In, +s: St, o: Maybe<&2, O>, r: Spec.Step<St, O>, er: {r == step(s, i) : Spec.Step<St, O>}, +nx: S.Env, +rest: List<&2, In>, ih: @s2: St -> R(nx, s2) -> GoalAt(~St, ~In, ~O, ~to_env, ~step, ~view, ~d, rest, nx, s2)) ->
  RCycle(~St, ~O, ~R, o, r, nx, s) -> Spec.Agrees(~St, ~In, ~O, ~step, i <> rest, o <> Spec.views(~O, ~view, Spec.bench(HS.trace.go(Spec.envs(~In, ~to_env, rest), d, nx))), Some{s}):
  match o:
    case None{}:
      c => (Unit{}, ih(s, c))
    case Some{+x}:
      c => shown(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, i, s, r, er, x, nx, rest, ih, c)

# the run from registers env, standing for s, agrees with the spec from s,
# cycle by cycle
def run(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, ~cycle: @+env: S.Env -> @+s: St -> @+i: In -> @h: R(env, s) -> RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, env, s, i), ins: List<&2, In>, +env: S.Env, +s: St, h: R(env, s)) -> GoalAt(~St, ~In, ~O, ~to_env, ~step, ~view, ~d, ins, env, s):
  match ins:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      cycle_one(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, i, s,
        view(Spec.bench.env(HS.shown(d, HS.now(d, env, to_env(i))))), step(s, i), {==},
        HS.next(d, HS.now(d, env, to_env(i)), env), rest,
        s2 => h2 => run(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, ~cycle, rest, HS.next(d, HS.now(d, env, to_env(i)), env), s2, h2))(cycle(env, s, i, h))

# The theorem
# -----------

# a run showing the hw semantics' trace agrees with the spec
def transfer(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, ~cycle: @+env: S.Env -> @+s: St -> @+i: In -> @h: R(env, s) -> RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, env, s, i), +init: St, +ins: List<&2, In>, obs: List<&2, E.Env>, e: {obs == Spec.bench(HS.trace(d, Spec.envs(~In, ~to_env, ins))) : List<&2, E.Env>}, h0: R(HS.boot(d), init)) -> Spec.Agrees(~St, ~In, ~O, ~step, ins, Spec.views(~O, ~view, obs), Some{init}):
  %Equal.sym(List<&2, E.Env>, obs, Spec.bench(HS.trace(d, Spec.envs(~In, ~to_env, ins))), e) : Spec.Agrees(~St, ~In, ~O, ~step, ins, Spec.views(~O, ~view, _), Some{init})
  run(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, ~cycle, ins, HS.boot(d), init, h0)

# d, compiled, implements the spec from init: if the registers at power-up
# stand for init, every cycle is an RCycle, and the compiled design runs as
# the hw semantics says
def implements_rel(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~R: @+env: S.Env -> @+s: St -> Type, ~d: H.Design, ~cycle: @+env: S.Env -> @+s: St -> @+i: In -> @h: R(env, s) -> RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, env, s, i), +init: St, h0: R(HS.boot(d), init), hc: Spec.HwCompiled(d)) -> Spec.Implements(~St, ~In, ~O, ~to_env, ~step, ~view, init, Co.module(H.lower_design(d)), H.observed(d)):
  +ins => +sch => +fuel =>
    Spec.observed_map(Sim.trace(fuel, sch, Co.module(H.lower_design(d)), "clk", H.observed(d), Spec.bench(Spec.envs(~In, ~to_env, ins))),
      obs => {obs == Spec.bench(HS.trace(d, Spec.envs(~In, ~to_env, ins))) : List<&2, E.Env>},
      obs => Spec.Agrees(~St, ~In, ~O, ~step, ins, Spec.views(~O, ~view, obs), Some{init}),
      hc(Spec.envs(~In, ~to_env, ins), sch, fuel),
      obs => e => transfer(~St, ~In, ~O, ~to_env, ~step, ~view, ~R, ~d, ~cycle, init, ins, obs, e, h0))

# Registers that hold the spec's state
# ------------------------------------
#
# The common case: the registers are a function of the spec state, regs,
# and the spec states reached satisfy inv.

# the registers env hold s, and inv holds of it
def Fn(~St: Data, ~regs: @+s: St -> S.Env, ~inv: @+s: St -> Type, +env: S.Env, +s: St) -> Type:
  {env == regs(s) : S.Env} & inv(s)

# a cycle from spec state s that showed o, after which the registers are
# nx, while the spec steps by r
def Cycle(~St: Data, ~O: Data, ~regs: @+s: St -> S.Env, ~inv: @+s: St -> Type, o: Maybe<&2, O>, r: Spec.Step<St, O>, +nx: S.Env, +s: St) -> Type:
  RCycle(~St, ~O, ~(+env => +s => Fn(~St, ~regs, ~inv, env, s)), o, r, nx, s)

# the cycle of design d from spec state s (registers regs(s)) with inputs i
def CycleOf(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~regs: @+s: St -> S.Env, ~inv: @+s: St -> Type, ~d: H.Design, +s: St, +i: In) -> Type:
  RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~(+env => +s => Fn(~St, ~regs, ~inv, env, s)), ~d, regs(s), s, i)

# a cycle of the relation Fn, from a cycle of regs
def fn_cycle(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~regs: @+s: St -> S.Env, ~inv: @+s: St -> Type, ~d: H.Design, ~cycle: @+s: St -> @+i: In -> @h: inv(s) -> CycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~regs, ~inv, ~d, s, i), +env: S.Env, +s: St, +i: In, h: Fn(~St, ~regs, ~inv, env, s)) -> RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~(+env => +s => Fn(~St, ~regs, ~inv, env, s)), ~d, env, s, i):
  (e, hi) = h
  %Equal.sym(S.Env, env, regs(s), e) : RCycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~(+env => +s => Fn(~St, ~regs, ~inv, env, s)), ~d, _, s, i)
  cycle(s, i, hi)

# d, compiled, implements the spec from init: if the registers hold init at
# power-up, every cycle is a Cycle, and the compiled design runs as the hw
# semantics says
def implements(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Spec.Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, ~regs: @+s: St -> S.Env, ~inv: @+s: St -> Type, ~d: H.Design, ~cycle: @+s: St -> @+i: In -> @h: inv(s) -> CycleOf(~St, ~In, ~O, ~to_env, ~step, ~view, ~regs, ~inv, ~d, s, i), +init: St, boot: {HS.boot(d) == regs(init) : S.Env}, h0: inv(init), hc: Spec.HwCompiled(d)) -> Spec.Implements(~St, ~In, ~O, ~to_env, ~step, ~view, init, Co.module(H.lower_design(d)), H.observed(d)):
  implements_rel(~St, ~In, ~O, ~to_env, ~step, ~view, ~(+env => +s => Fn(~St, ~regs, ~inv, env, s)), ~d,
    ~(+env => +s => +i => h => fn_cycle(~St, ~In, ~O, ~to_env, ~step, ~view, ~regs, ~inv, ~d, ~cycle, env, s, i, h)),
    init, (boot, h0), hc)
