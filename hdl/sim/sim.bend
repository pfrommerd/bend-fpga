# hdl/sim/sim.bend: an event-driven Verilog simulator, after the scheduling
# semantics of IEEE 1364-2005 section 11.
#
# Simulation advances through time slots. Within a slot, events wait in
# regions (11.3): the active region holds update events (a net or variable
# taking a new value) and evaluation events (a process to run); the
# nonblocking assignment (NBA) region holds the updates nonblocking
# assignments scheduled. The scheduler (11.4) repeatedly takes an event
# from the active region; when the active region is empty it moves the NBA
# region's events into it; when both are empty the slot is over.
#
# Processing an event:
# - an update changes the value; if the value changed, it schedules an
#   evaluation of every process sensitive to it: each continuous
#   assignment reading it, each always @* block reading it, each always
#   block waiting on an edge the change makes (9.7.2, on the least
#   significant bit)
# - evaluating a continuous assignment computes its right side and
#   schedules an update of its net (11.6.1)
# - evaluating an always block runs its body: a blocking assignment updates
#   its variable at once (and schedules the processes sensitive to it); a
#   nonblocking assignment computes its value at once and schedules the
#   update in the NBA region (9.2.2)
#
# The standard leaves the order of active events open (11.4: "events can
# be added to any of the regions, and taken from the active region, in any
# order"), except that nonblocking updates take effect in the order they
# were scheduled (11.4.1). A schedule resolves the choices: each time the
# scheduler takes an event, it takes the next number k from the schedule
# (0 once the schedule runs out) and takes event k modulo the number of
# events it may take. A law stated for every schedule holds whatever order
# a conforming simulator picks among the orders modeled here.
#
# Modeled more narrowly than the standard allows:
# - an always block runs to its end as one event (the standard lets a
#   simulator suspend a block between statements, 11.4.2); the blocks the
#   compiler emits only read values that do not change in their time slot
# - each time slot gets fuel: a slot that takes more events than its fuel
#   ends the run as OutOfFuel, which a law reads as saying nothing
#
# At time zero, nets are z (no driver has acted yet) and variables and
# array words x (4.2.2, 4.3); every continuous assignment is evaluated,
# every variable declaration assignment and initial block runs (6.1.2,
# 6.2.1, 9.9.1), and the bench drives the clock and inputs to 0.

import Base
import ../core/bits.bend as B
import ../verilog/ast.bend as A
import ./logic.bend as G
import ./expr.bend as E
import ./elab.bend as M

# Results
# -------

# what a run of the simulator gives
type Run<-T: Data> is Data:
  Ran{v: T}
  OutOfFuel{}
  Unsupported{why: String}

# Events and state
# ----------------

type Ev is Data:
  Upd{x: String, v: G.Vec}    # x takes the value v
  Asg{k: Nat}                 # evaluate continuous assignment k
  Blk{k: Nat}                 # run always block k
  Ini{k: Nat}                 # run variable declaration assignment k
  UpdA{x: String, k: Nat, v: G.Vec}  # word k of array x takes the value v
  Ivl{k: Nat}                 # run initial block k

type Status is Data:
  Running{}
  Fuel{}
  Refused{why: String}

# the values, the active events, the nonblocking updates being performed
# (in order), the NBA region (newest first), the rest of the schedule, and
# whether the run is still going
type St is Data:
  St{vals: E.Env, active: List<&2, Ev>, nbaq: List<&2, Ev>, nba: List<&2, Ev>, sched: List<&2, Nat>, status: Status}

# Fan-out
# -------

def nth_asg(xs: List<&2, M.Asg>, k: Nat) -> M.Asg:
  match xs:
    case Nil{}:
      M.Asg{"", A.VNil{}}
    case Con{h, t}:
      match k:
        case 0n:
          h
        case 1n+p:
          nth_asg(t, p)

def nth_stmt(xs: List<&2, A.Stmt>, k: Nat) -> A.Stmt:
  match xs:
    case Nil{}:
      A.TSkip{}
    case Con{h, t}:
      match k:
        case 0n:
          h
        case 1n+p:
          nth_stmt(t, p)

def nth_proc(xs: List<&2, M.Proc>, k: Nat) -> M.Proc:
  match xs:
    case Nil{}:
      M.Proc{Nil{}, A.TSkip{}}
    case Con{h, t}:
      match k:
        case 0n:
          h
        case 1n+p:
          nth_proc(t, p)

# the names a statement reads (its right sides and conditions)
def stmt_reads(s: A.Stmt) -> List<&2, String>:
  match s:
    case A.TBlock{b}:
      stmt_reads(b)
    case A.TIf{c, t, e}:
      List.append(&2, String, E.reads(c), List.append(&2, String, stmt_reads(t), stmt_reads(e)))
    case A.TSet{_, rhs}:
      E.reads(rhs)
    case A.TSetNb{_, rhs}:
      E.reads(rhs)
    case A.TSkip{}:
      Nil{}
    case A.TNil{}:
      Nil{}
    case A.TCon{h, t}:
      List.append(&2, String, stmt_reads(h), stmt_reads(t))

def wakes1(s: A.Sens, +body: A.Stmt, +x: String, +old: G.L, +new: G.L) -> Bool:
  match s:
    case A.SPos{y}:
      Bool.and(String.eq(x, y), G.posedge(old, new))
    case A.SNeg{y}:
      Bool.and(String.eq(x, y), G.negedge(old, new))
    case A.SAll{}:
      M.has(stmt_reads(body), x)

# does x changing from old to new wake a block waiting on ss?
def wakes(ss: List<&2, A.Sens>, +body: A.Stmt, +x: String, +old: G.L, +new: G.L) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{s, t}:
      Bool.or(wakes1(s, body, x, old, new), wakes(t, body, x, old, new))

def put_if(c: Bool, e: Ev, rest: List<&2, Ev>) -> List<&2, Ev>:
  match c:
    case True{}:
      e <> rest
    case False{}:
      rest

def fan_asg(xs: List<&2, M.Asg>, +x: String, +k: Nat) -> List<&2, Ev>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{M.Asg{_, e}, t}:
      put_if(M.has(E.reads(e), x), Asg{k}, fan_asg(t, x, 1n+k))

def fan_proc(xs: List<&2, M.Proc>, +x: String, +old: G.L, +new: G.L, +k: Nat) -> List<&2, Ev>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{M.Proc{ss, body}, t}:
      put_if(wakes(ss, body, x, old, new), Blk{k}, fan_proc(t, x, old, new, 1n+k))

# the evaluation events x changing from old to new schedules
def fanout(+m: M.Model, +x: String, old: G.Vec, new: G.Vec) -> List<&2, Ev>:
  match m:
    case M.Model{_, _, asg, ps, _, _, _}:
      List.append(&2, Ev, fan_asg(asg, x, 0n), fan_proc(ps, x, G.hd(old), G.hd(new), 0n))

# Processing events
# -----------------

def St.vals(s: St) -> E.Env:
  match s:
    case St{v, _, _, _, _, _}:
      v

def vars(m: M.Model) -> List<&2, E.Var>:
  M.Model.vars(m)

def width_of(+m: M.Model, +x: String) -> Nat:
  E.var_width(E.find(vars(m), x))

def update.go(changed: Bool, +m: M.Model, +x: String, old: G.Vec, +v: G.Vec, s: St) -> St:
  match changed:
    case False{}:
      s
    case True{}:
      match s:
        case St{vals, act, q, nba, sch, st}:
          St{E.set(vals, x, v), List.append(&2, Ev, act, fanout(m, x, old, v)), q, nba, sch, st}

# x takes the value v now: if it changed, the processes sensitive to it
# are scheduled
def update(+m: M.Model, +x: String, +v: G.Vec, +s: St) -> St:
  +old = E.get(St.vals(s), x)
  update.go(Bool.not(G.same(old, v)), m, x, old, v, s)

def schedule(e: Ev, s: St) -> St:
  match s:
    case St{vals, act, q, nba, sch, st}:
      St{vals, List.append(&2, Ev, act, [e]), q, nba, sch, st}

def schedule_nba(e: Ev, s: St) -> St:
  match s:
    case St{vals, act, q, nba, sch, st}:
      St{vals, act, q, e <> nba, sch, st}

def target(e: A.Expr) -> String:
  match e:
    case A.VId{x}:
      x
    case _:
      ""

def exec.if(c: Bool, t: Unit -> St, e: Unit -> St) -> St:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def depth_of(+m: M.Model, +x: String) -> Nat:
  E.var_depth(E.find(vars(m), x))

def aupdate.go(changed: Bool, +m: M.Model, +x: String, +k: Nat, old: G.Vec, +v: G.Vec, s: St) -> St:
  match changed:
    case False{}:
      s
    case True{}:
      match s:
        case St{+vals, act, q, nba, sch, st}:
          St{E.aset(vals, x, E.wset(E.levels(64n, depth_of(m, x)), k, v, E.aget(vals, x))), List.append(&2, Ev, act, fanout(m, x, old, v)), q, nba, sch, st}

# word k of array x takes the value v now: if it changed, the processes
# reading x are scheduled
def aupdate(+m: M.Model, +x: String, +k: Nat, +v: G.Vec, +s: St) -> St:
  +old = E.wget(E.levels(64n, depth_of(m, x)), k, E.aget(St.vals(s), x), width_of(m, x))
  aupdate.go(Bool.not(G.same(old, v)), m, x, k, old, v, s)

def assign.scalar(nb: Bool, +x: String, +v: G.Vec, +m: M.Model, +st: St) -> St:
  match nb:
    case True{}:
      schedule_nba(Upd{x, v}, st)
    case False{}:
      update(m, x, v, st)

def assign.word(ok: Bool, nb: Bool, +x: String, +k: Nat, +v: G.Vec, +m: M.Model, +st: St) -> St:
  match ok:
    case False{}:
      st
    case True{}:
      match nb:
        case True{}:
          schedule_nba(UpdA{x, k, v}, st)
        case False{}:
          aupdate(m, x, k, v, st)

# a procedural assignment: blocking (the value now) or nonblocking (nb: in
# the NBA region), to a variable or to a word of an array. A write to an
# array at an unknown index, or outside it, does nothing.
def assign(lhs: A.Expr, +rhs: A.Expr, +nb: Bool, +m: M.Model, +st: St) -> St:
  match lhs:
    case A.VId{+x}:
      assign.scalar(nb, x, E.assigned(vars(m), St.vals(st), rhs, width_of(m, x)), m, st)
    case A.VIdx{A.VId{+x}, +i}:
      +iv = E.eval(vars(m), St.vals(st), i, E.swidth(vars(m), i), E.ssigned(vars(m), i))
      +lo = E.var_lo(E.find(vars(m), x))
      assign.word(E.in_array(iv, lo, depth_of(m, x)), nb, x, Nat.sub(B.to_nat(G.to_bits(iv)), lo), E.assigned(vars(m), St.vals(st), rhs, width_of(m, x)), m, st)
    case _:
      st

# runs a procedural statement, to its end
def exec(s: A.Stmt, +m: M.Model, +st: St) -> St:
  match s:
    case A.TBlock{b}:
      exec(b, m, st)
    case A.TIf{+c, t, e}:
      exec.if(E.holds(vars(m), St.vals(st), c), u => exec(t, m, st), u => exec(e, m, st))
    case A.TSet{lhs, +rhs}:
      assign(lhs, rhs, False{}, m, st)
    case A.TSetNb{lhs, +rhs}:
      assign(lhs, rhs, True{}, m, st)
    case A.TSkip{}:
      st
    case A.TNil{}:
      st
    case A.TCon{h, t}:
      exec(t, m, exec(h, m, st))

def is_upd_of(+x: String, e: Ev) -> Bool:
  match e:
    case Upd{y, _}:
      String.eq(x, y)
    case _:
      False{}

def drop_upd.put(drop: Bool, e: Ev, rest: List<&2, Ev>) -> List<&2, Ev>:
  match drop:
    case True{}:
      rest
    case False{}:
      e <> rest

# the events, less the pending updates of x
def drop_upd(es: List<&2, Ev>, +x: String) -> List<&2, Ev>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, t}:
      drop_upd.put(is_upd_of(x, e), e, drop_upd(t, x))

# a continuous assignment's update of x replaces the one it scheduled
# before, if that one has not taken effect yet (6.1.3: when the right side
# changes again before a change has propagated, only the latest change is
# applied); a net has one driver, so every pending update of x is its
def schedule_net(+x: String, v: G.Vec, s: St) -> St:
  match s:
    case St{vals, act, q, nba, sch, st}:
      St{vals, List.append(&2, Ev, drop_upd(act, x), [Upd{x, v}]), q, nba, sch, st}

def process.asg(a: M.Asg, +m: M.Model, +s: St) -> St:
  match a:
    case M.Asg{+x, +e}:
      schedule_net(x, E.assigned(vars(m), St.vals(s), e, width_of(m, x)), s)

def process.blk(p: M.Proc, +m: M.Model, +s: St) -> St:
  match p:
    case M.Proc{_, body}:
      exec(body, m, s)

def process.ini(a: M.Asg, +m: M.Model, +s: St) -> St:
  match a:
    case M.Asg{+x, +e}:
      update(m, x, E.assigned(vars(m), St.vals(s), e, width_of(m, x)), s)

# processes one event
def process(e: Ev, +m: M.Model, +s: St) -> St:
  match e:
    case Upd{x, v}:
      update(m, x, v, s)
    case Asg{k}:
      process.asg(nth_asg(M.Model.assigns(m), k), m, s)
    case Blk{k}:
      process.blk(nth_proc(M.Model.procs(m), k), m, s)
    case Ini{k}:
      process.ini(nth_asg(M.Model.inits(m), k), m, s)
    case UpdA{x, k, v}:
      aupdate(m, x, k, v, s)
    case Ivl{k}:
      exec(nth_stmt(M.Model.initials(m), k), m, s)

def take.go(h: Ev, r: Ev & List<&2, Ev>) -> Ev & List<&2, Ev>:
  (e, rest) = r
  (e, h <> rest)

# Choosing events
# ---------------

def take(xs: List<&2, Ev>, k: Nat) -> Ev & List<&2, Ev>:
  match xs:
    case Nil{}:
      (Upd{"", G.VNil{}}, Nil{})
    case Con{h, t}:
      match k:
        case 0n:
          (h, t)
        case 1n+p:
          take.go(h, take(t, p))

def head_or_0(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, _}:
      h

def tail(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def nonempty(xs: List<&2, Ev>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def count_q(q: List<&2, Ev>) -> Nat:
  match q:
    case Nil{}:
      0n
    case Con{_, _}:
      1n

def pick.act(er: Ev & List<&2, Ev>, q: List<&2, Ev>, +m: M.Model, vals: E.Env, nba: List<&2, Ev>, sch: List<&2, Nat>, st: Status) -> St:
  (e, rest) = er
  process(e, m, St{vals, rest, q, nba, sch, st})

def pick.q(q: List<&2, Ev>, act: List<&2, Ev>, +m: M.Model, vals: E.Env, nba: List<&2, Ev>, sch: List<&2, Nat>, st: Status) -> St:
  match q:
    case Nil{}:
      St{vals, act, Nil{}, nba, sch, st}
    case Con{e, rest}:
      process(e, m, St{vals, act, rest, nba, sch, st})

# the event the schedule picks: one of the active events, or the oldest
# nonblocking update being performed
def pick.go(lt: Bool, +k: Nat, act: List<&2, Ev>, q: List<&2, Ev>, +m: M.Model, vals: E.Env, nba: List<&2, Ev>, sch: List<&2, Nat>, st: Status) -> St:
  match lt:
    case True{}:
      pick.act(take(act, k), q, m, vals, nba, sch, st)
    case False{}:
      pick.q(q, act, m, vals, nba, sch, st)

# One step of the scheduler
# -------------------------

type Phase is Data:
  Busy{s: St}
  Quiet{s: St}

def step.go(has_act: Bool, has_nba: Bool, +m: M.Model, s: St) -> Phase:
  match has_act:
    case True{}:
      match s:
        case St{vals, +act, +q, nba, +sch, st}:
          +n = Nat.add(List.length(&2, Ev, act), count_q(q))
          +k = Nat.mod(head_or_0(sch), n)
          Busy{pick.go(Nat.is_lt(k, List.length(&2, Ev, act)), k, act, q, m, vals, nba, tail(sch), st)}
    case False{}:
      match has_nba:
        case True{}:
          match s:
            case St{vals, act, q, nba, sch, st}:
              Busy{St{vals, act, List.reverse(&2, Ev, nba), Nil{}, sch, st}}
        case False{}:
          Quiet{s}

# takes one event; or opens the NBA region when the active one is empty;
# or finds the slot over
def step(+m: M.Model, s: St) -> Phase:
  match s:
    case St{vals, +act, +q, +nba, sch, st}:
      step.go(Bool.or(nonempty(act), nonempty(q)), nonempty(nba), m, St{vals, act, q, nba, sch, st})

def out_of_fuel(s: St) -> St:
  match s:
    case St{vals, act, q, nba, sch, _}:
      St{vals, act, q, nba, sch, Fuel{}}

# runs the scheduler until the slot is over, or the fuel runs out
def settle(fuel: Nat, +m: M.Model, ph: Phase) -> St:
  match fuel ph:
    case _ Quiet{s}:
      s
    case 0n Busy{s}:
      out_of_fuel(s)
    case 1n+p Busy{s}:
      settle(p, m, step(m, s))

# Time slots
# ----------

def running(s: Status) -> Bool:
  match s:
    case Running{}:
      True{}
    case _:
      False{}

def St.running(s: St) -> Bool:
  match s:
    case St{_, _, _, _, _, st}:
      running(st)

def evs.go(mk: Nat, k: Nat) -> Ev:
  match mk:
    case 0n:
      Ini{k}
    case _:
      Asg{k}

# events k, k+1, .., of kind mk (0: Ini, else Asg), n of them
def evs(n: Nat, +mk: Nat, +k: Nat) -> List<&2, Ev>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      evs.go(mk, k) <> evs(p, mk, 1n+k)

def with_events(evs: List<&2, Ev>, s: St) -> St:
  match s:
    case St{vals, act, q, nba, sch, st}:
      St{vals, List.append(&2, Ev, act, evs), q, nba, sch, st}

def slot.go(go: Bool, +fuel: Nat, +m: M.Model, evs: List<&2, Ev>, s: St) -> St:
  match go:
    case True{}:
      settle(fuel, m, Busy{with_events(evs, s)})
    case False{}:
      s

# a new time slot, opened by the events evs, run until it is over
def slot(+fuel: Nat, +m: M.Model, evs: List<&2, Ev>, +s: St) -> St:
  slot.go(St.running(s), fuel, m, evs, s)

def drive.go(is_clock: Bool, x: String, v: G.Vec, rest: List<&2, Ev>) -> List<&2, Ev>:
  match is_clock:
    case True{}:
      rest
    case False{}:
      Upd{x, v} <> rest

# The bench
# ---------

def drive(+m: M.Model, xs: List<&2, String>, +clock: String, +ins: E.Env) -> List<&2, Ev>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      drive.go(String.eq(x, clock), x, G.ext(width_of(m, x), G.L0{}, E.get(ins, x)), drive(m, t, clock, ins))

def init_vals.go(net: Bool, w: Nat) -> G.Vec:
  match net:
    case True{}:
      G.fill(w, G.LZ{})
    case False{}:
      G.xs(w)

def init_vals.var(d: Nat, x: String, v: G.Vec, rest: E.Env) -> E.Env:
  match d:
    case 0n:
      E.ECon{x, v, rest}
    case _:
      E.EArr{x, E.WZ{}, rest}

def init_vals(vs: List<&2, E.Var>, +nets: List<&2, String>) -> E.Env:
  match vs:
    case Nil{}:
      E.ENil{}
    case Con{E.Var{+x, w, _, _, d}, t}:
      init_vals.var(d, x, init_vals.go(M.has(nets, x), w), init_vals(t, nets))

def ivls(n: Nat, +k: Nat) -> List<&2, Ev>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Ivl{k} <> ivls(p, 1n+k)

# time zero: every variable declaration assignment, initial block and
# continuous assignment, and the bench driving the clock and every input
# to 0
def boot(+fuel: Nat, +m: M.Model, +clock: String, sch: List<&2, Nat>) -> St:
  match m:
    case M.Model{+vs, +nets, +asg, _, +its, +ins, +ini}:
      slot(fuel, m, List.append(&2, Ev, List.append(&2, Ev, List.append(&2, Ev, evs(List.length(&2, M.Asg, its), 0n, 0n), ivls(List.length(&2, A.Stmt, ini), 0n)), evs(List.length(&2, M.Asg, asg), 1n, 0n)), Upd{clock, G.bit(G.L0{})} <> drive(m, ins, clock, E.ENil{})), St{init_vals(vs, nets), Nil{}, Nil{}, Nil{}, sch, Running{}})

def project(xs: List<&2, String>, +env: E.Env) -> E.Env:
  match xs:
    case Nil{}:
      E.ENil{}
    case Con{+x, t}:
      E.ECon{x, E.get(env, x), project(t, env)}

def trace.cons(e: E.Env, r: List<&2, E.Env> & St) -> List<&2, E.Env> & St:
  (es, s) = r
  (e <> es, s)

# one clock cycle per input: the bench drives the clock low and the inputs,
# the slot settles and the names xs are observed, then the bench drives
# the clock high and the slot settles
def trace.go(ins: List<&2, E.Env>, +fuel: Nat, +m: M.Model, +clock: String, +xs: List<&2, String>, +s: St) -> List<&2, E.Env> & St:
  match ins:
    case Nil{}:
      (Nil{}, s)
    case Con{+i, rest}:
      +low = slot(fuel, m, Upd{clock, G.bit(G.L0{})} <> drive(m, M.Model.inputs(m), clock, i), s)
      trace.cons(project(xs, St.vals(low)), trace.go(rest, fuel, m, clock, xs, slot(fuel, m, [Upd{clock, G.bit(G.L1{})}], low)))

def result(r: List<&2, E.Env> & St) -> Run<List<&2, E.Env>>:
  (es, s) = r
  match s:
    case St{_, _, _, _, _, st}:
      match st:
        case Running{}:
          Ran{es}
        case Fuel{}:
          OutOfFuel{}
        case Refused{w}:
          Unsupported{w}

def trace.elab(e: M.Elab, +fuel: Nat, sch: List<&2, Nat>, +clock: String, +xs: List<&2, String>, ins: List<&2, E.Env>) -> Run<List<&2, E.Env>>:
  match e:
    case M.Ok{+m}:
      result(trace.go(ins, fuel, m, clock, xs, boot(fuel, m, clock, sch)))
    case M.Bad{w}:
      Unsupported{w}

# simulates the module, clocked by clock: one cycle per element of ins (the
# values the bench drives the inputs to; an input absent from it is 0),
# observing the names xs once the inputs have settled in each cycle; sch
# picks the order of events, fuel bounds each time slot
def trace(+fuel: Nat, sch: List<&2, Nat>, mod: A.Module, +clock: String, +xs: List<&2, String>, ins: List<&2, E.Env>) -> Run<List<&2, E.Env>>:
  trace.elab(M.elaborate(mod), fuel, sch, clock, xs, ins)
