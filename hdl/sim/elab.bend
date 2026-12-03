# hdl/sim/elab.bend: a Verilog module as the simulator runs it: its nets and
# variables, and its processes (IEEE 1364-2005 section 12 for modules, 6
# for continuous assignments, 9 for procedural blocks).
#
# The simulator runs a subset of Verilog, and refuses any module outside it
# rather than guess (so a law about a refused module is false, never
# vacuous). The subset:
# - one module, no parameters; ports input or output, nets or variables
#   (inout and the other port kinds are refused)
# - nets declared wire, variables declared reg, unsigned or signed, with a
#   constant range [hi:lo] (hi >= lo) or none (one bit)
# - continuous assignments to a whole net (assign x = e, or a net
#   declaration's wire x = e), at most one per net (no wired logic)
# - variable declaration assignments (reg x = e), which run at time zero
#   as an initial block would (6.2.1)
# - always blocks on a list of edges (@(posedge a or negedge b)) or on @*,
#   whose statements are begin-end blocks, if-else, and blocking and
#   nonblocking assignments to whole variables or to words of arrays
# - arrays (reg [w-1:0] x [lo:hi]), read and written a word at a time
# - initial blocks, of the same statements
# - expressions: identifiers, literals, bit-selects and constant
#   part-selects of identifiers, unary, binary and conditional operators,
#   concatenations, constant replications, $signed and $unsigned

import Base
import ../verilog/ast.bend as A
import ./expr.bend as E

# The model
# ---------

# a continuous assignment, or a variable declaration assignment: x = e
type Asg is Data:
  Asg{x: String, e: A.Expr}

# an always block: what it waits for, and its body
type Proc is Data:
  Proc{sens: List<&2, A.Sens>, body: A.Stmt}

# the module's declarations (nets is the names of its nets), its continuous
# assignments, its always blocks, its variable declaration assignments,
# its input ports, and its initial blocks
type Model is Data:
  Model{vars: List<&2, E.Var>, nets: List<&2, String>, assigns: List<&2, Asg>, procs: List<&2, Proc>, inits: List<&2, Asg>, inputs: List<&2, String>, initials: List<&2, A.Stmt>}

type Elab is Data:
  Ok{m: Model}
  Bad{why: String}

def empty() -> Model:
  Model{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}}

# Ranges

# a declared width, and the index of the lowest bit
type WL is Data:
  WL{w: Nat, lo: Nat}
# ------

def range.ok(ok: Bool, h: Nat, +l: Nat) -> Maybe<&2, WL>:
  match ok:
    case True{}:
      Some{WL{1n+Nat.sub(h, l), l}}
    case False{}:
      None{}

def range.go(hi: Maybe<&2, Nat>, lo: Maybe<&2, Nat>) -> Maybe<&2, WL>:
  match hi lo:
    case Some{+h} Some{+l}:
      range.ok(Nat.is_le(l, h), h, l)
    case _ _:
      None{}

def lit(e: A.Expr) -> Maybe<&2, Nat>:
  match e:
    case A.VNum{_, _, v}:
      Some{v}
    case _:
      None{}

# the width and lowest index a range declares; one bit at 0 for none
def range(r: Maybe<&2, A.Range>) -> Maybe<&2, WL>:
  match r:
    case None{}:
      Some{WL{1n, 0n}}
    case Some{A.Range{hi, lo}}:
      range.go(lit(hi), lit(lo))

# Building the model
# ------------------

def add_vars(xs: List<&2, String>, +w: Nat, +lo: Nat, +s: Bool, vs: List<&2, E.Var>) -> List<&2, E.Var>:
  match xs:
    case Nil{}:
      vs
    case Con{x, t}:
      E.Var{x, w, lo, s, 0n} <> add_vars(t, w, lo, s, vs)

def declare.pick(c: Bool, +xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match c:
    case True{}:
      List.append(&2, String, xs, ys)
    case False{}:
      ys

# declares the names xs; net: they are nets; input: they are input ports
def declare(m: Model, +xs: List<&2, String>, wl: WL, +s: Bool, net: Bool, input: Bool) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      match wl:
        case WL{+w, +lo}:
          Model{add_vars(xs, w, lo, s, vs), declare.pick(net, xs, ns), asg, ps, its, declare.pick(input, xs, ins), ini}

def add_assign(m: Model, a: Asg) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      Model{vs, ns, a <> asg, ps, its, ins, ini}

def add_init(m: Model, a: Asg) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      Model{vs, ns, asg, ps, a <> its, ins, ini}

def add_initial(m: Model, b: A.Stmt) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      Model{vs, ns, asg, ps, its, ins, b <> ini}

# declares the array x: depth words, the first at index lo
def add_array(m: Model, +x: String, wl: WL, +s: Bool, +lo: Nat, +depth: Nat) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      match wl:
        case WL{w, _}:
          Model{E.Var{x, w, lo, s, depth} <> vs, ns, asg, ps, its, ins, ini}

def add_proc(m: Model, p: Proc) -> Model:
  match m:
    case Model{vs, ns, asg, ps, its, ins, ini}:
      Model{vs, ns, asg, p <> ps, its, ins, ini}

def decl_names(ds: List<&2, A.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{A.Decl{x, _}, t}:
      x <> decl_names(t)

def decl_inits.go(x: String, init: Maybe<&2, A.Expr>, rest: List<&2, Asg>) -> List<&2, Asg>:
  match init:
    case Some{e}:
      Asg{x, e} <> rest
    case None{}:
      rest

# the assignments a declaration list's initializers make
def decl_inits(ds: List<&2, A.Decl>) -> List<&2, Asg>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{A.Decl{x, init}, t}:
      decl_inits.go(x, init, decl_inits(t))

def add_all.go(assign: Bool, a: Asg, m: Model) -> Model:
  match assign:
    case True{}:
      add_assign(m, a)
    case False{}:
      add_init(m, a)

def add_all(xs: List<&2, Asg>, m: Model, +assign: Bool) -> Model:
  match xs:
    case Nil{}:
      m
    case Con{a, t}:
      add_all.go(assign, a, add_all(t, m, assign))

def with_range.go(r: Maybe<&2, WL>, f: (WL) -> Elab) -> Elab:
  match r:
    case Some{wl}:
      f(wl)
    case None{}:
      Bad{"a range whose bounds are not literals with hi >= lo"}

def with_range(r: Maybe<&2, A.Range>, f: (WL) -> Elab) -> Elab:
  with_range.go(range(r), f)

def port.go(d: A.Dir, n: A.Net, +r: Maybe<&2, A.Range>, +xs: List<&2, String>, m: Model) -> Elab:
  match d n:
    case A.DIn{} A.NReg{}:
      Bad{"an input declared reg"}
    case A.DIn{} _:
      with_range(r, wl => Ok{declare(m, xs, wl, False{}, True{}, True{})})
    case A.DOut{} A.NReg{}:
      with_range(r, wl => Ok{declare(m, xs, wl, False{}, False{}, False{})})
    case A.DOut{} _:
      with_range(r, wl => Ok{declare(m, xs, wl, False{}, True{}, False{})})
    case A.DInout{} _:
      Bad{"an inout port"}

def port(p: A.Port, e: Elab) -> Elab:
  match p e:
    case A.Port{d, n, +r, +xs} Ok{m}:
      port.go(d, n, r, xs, m)
    case _ Bad{w}:
      Bad{w}

def ports(ps: List<&2, A.Port>, e: Elab) -> Elab:
  match ps:
    case Nil{}:
      e
    case Con{p, t}:
      ports(t, port(p, e))

def net.go(n: A.Net, s: Bool, +r: Maybe<&2, A.Range>, +ds: List<&2, A.Decl>, m: Model) -> Elab:
  match n:
    case A.NWire{}:
      with_range(r, wl => Ok{add_all(decl_inits(ds), declare(m, decl_names(ds), wl, s, True{}, False{}), True{})})
    case A.NReg{}:
      with_range(r, wl => Ok{add_all(decl_inits(ds), declare(m, decl_names(ds), wl, s, False{}, False{}), False{})})
    case A.NNone{}:
      Bad{"a declaration with no net or variable keyword"}

def mem.ok(ok: Bool, +l: Nat, +d: Nat, +s: Bool, +r: Maybe<&2, A.Range>, +x: String, m: Model) -> Elab:
  match ok:
    case True{}:
      with_range(r, wl => Ok{add_array(m, x, wl, s, l, 1n+d)})
    case False{}:
      Bad{"an array declared [hi:lo] (only [lo:hi] is supported)"}

def mem.go(lo: Maybe<&2, Nat>, hi: Maybe<&2, Nat>, +s: Bool, +r: Maybe<&2, A.Range>, +x: String, m: Model) -> Elab:
  match lo hi:
    case Some{+l} Some{+h}:
      mem.ok(Nat.is_le(l, h), l, Nat.sub(h, l), s, r, x, m)
    case _ _:
      Bad{"an array whose index bounds are not literals"}

def lhs_name(e: A.Expr) -> Maybe<&2, String>:
  match e:
    case A.VId{x}:
      Some{x}
    case _:
      None{}

def assign.go(x: Maybe<&2, String>, rhs: A.Expr, m: Model) -> Elab:
  match x:
    case Some{y}:
      Ok{add_assign(m, Asg{y, rhs})}
    case None{}:
      Bad{"an assignment to something other than a whole net or variable"}

def item.go(i: A.Item, m: Model) -> Elab:
  match i:
    case A.INet{n, s, +r, +ds}:
      net.go(n, s, r, ds, m)
    case A.IAssign{None{}, lhs, rhs}:
      assign.go(lhs_name(lhs), rhs, m)
    case A.IAssign{Some{_}, _, _}:
      Bad{"a delayed continuous assignment"}
    case A.IAlways{ss, body}:
      Ok{add_proc(m, Proc{ss, body})}
    case A.IInitial{body}:
      Ok{add_initial(m, body)}
    case A.IMem{s, +r, +x, lo, hi}:
      mem.go(lit(lo), lit(hi), s, r, x, m)
    case A.IInst{_, _, _, _}:
      Bad{"a module instance (hierarchy is not supported yet)"}
    case A.IFor{_, _, _, _, _, _}:
      Bad{"a generate loop"}
    case A.IGenvar{_}:
      Bad{"a genvar"}
    case A.IParam{_, _, _}:
      Bad{"a parameter"}
    case A.INil{}:
      Ok{m}
    case A.ICon{_, _}:
      Bad{"a nested item list"}

def item(i: A.Item, e: Elab) -> Elab:
  match e:
    case Ok{m}:
      item.go(i, m)
    case Bad{w}:
      Bad{w}

def items(i: A.Item, e: Elab) -> Elab:
  match i:
    case A.ICon{h, t}:
      items(t, item(h, e))
    case A.INil{}:
      e
    case _:
      item(i, e)

# Checking the subset
# -------------------

def has(xs: List<&2, String>, +x: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, t}:
      Bool.or(String.eq(x, y), has(t, x))

def declared(vs: List<&2, E.Var>, +x: String) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{v, t}:
      Bool.or(String.eq(x, E.Var.name(v)), declared(t, x))

def is_lit(e: A.Expr) -> Bool:
  match e:
    case A.VNum{_, _, _}:
      True{}
    case _:
      False{}

def scalar(vs: List<&2, E.Var>, +x: String) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{E.Var{y, _, _, _, d}, t}:
      Bool.or(Bool.and(String.eq(x, y), Nat.is_eq(d, 0n)), scalar(t, x))

def array(vs: List<&2, E.Var>, +x: String) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{E.Var{y, _, _, _, d}, t}:
      Bool.or(Bool.and(String.eq(x, y), Bool.not(Nat.is_eq(d, 0n))), array(t, x))

def is_scalar(+vs: List<&2, E.Var>, e: A.Expr) -> Bool:
  match e:
    case A.VId{x}:
      scalar(vs, x)
    case _:
      False{}

def is_id(+vs: List<&2, E.Var>, e: A.Expr) -> Bool:
  match e:
    case A.VId{x}:
      declared(vs, x)
    case _:
      False{}

def one_arg(e: A.Expr) -> Bool:
  match e:
    case A.VCon{_, A.VNil{}}:
      True{}
    case _:
      False{}

def sys_ok(+f: String) -> Bool:
  Bool.or(String.eq(f, "signed"), String.eq(f, "unsigned"))

# e is in the subset; list: e is a part of a concatenation (a VCon list)
def expr_ok(e: A.Expr, +vs: List<&2, E.Var>, list: Bool) -> Bool:
  match e:
    case A.VId{x}:
      Bool.and(Bool.not(list), scalar(vs, x))
    case A.VNum{_, _, _}:
      Bool.not(list)
    case A.VIdx{x, i}:
      Bool.and(Bool.and(Bool.not(list), is_id(vs, x)), expr_ok(i, vs, False{}))
    case A.VSli{x, hi, lo}:
      Bool.and(Bool.and(Bool.not(list), is_scalar(vs, x)), Bool.and(is_lit(hi), is_lit(lo)))
    case A.VUn{_, a}:
      Bool.and(Bool.not(list), expr_ok(a, vs, False{}))
    case A.VBin{_, a, b}:
      Bool.and(Bool.not(list), Bool.and(expr_ok(a, vs, False{}), expr_ok(b, vs, False{})))
    case A.VCond{c, a, b}:
      Bool.and(Bool.not(list), Bool.and(expr_ok(c, vs, False{}), Bool.and(expr_ok(a, vs, False{}), expr_ok(b, vs, False{}))))
    case A.VCat{es}:
      Bool.and(Bool.not(list), expr_ok(es, vs, True{}))
    case A.VRep{n, es}:
      Bool.and(Bool.and(Bool.not(list), is_lit(n)), expr_ok(es, vs, True{}))
    case A.VSys{+f, +args}:
      Bool.and(Bool.and(Bool.not(list), sys_ok(f)), Bool.and(one_arg(args), expr_ok(args, vs, True{})))
    case A.VNil{}:
      list
    case A.VCon{h, t}:
      Bool.and(list, Bool.and(expr_ok(h, vs, False{}), expr_ok(t, vs, True{})))

def Model.vars(m: Model) -> List<&2, E.Var>:
  match m:
    case Model{vs, _, _, _, _, _, _}:
      vs

def Model.nets(m: Model) -> List<&2, String>:
  match m:
    case Model{_, ns, _, _, _, _, _}:
      ns

# a procedural assignment's target: a declared variable, or a word of an
# array
def var_ok(+m: Model, e: A.Expr) -> Bool:
  match e:
    case A.VId{+x}:
      Bool.and(scalar(Model.vars(m), x), Bool.not(has(Model.nets(m), x)))
    case A.VIdx{A.VId{x}, i}:
      Bool.and(array(Model.vars(m), x), expr_ok(i, Model.vars(m), False{}))
    case _:
      False{}

def stmt_ok(s: A.Stmt, +m: Model) -> Bool:
  match s:
    case A.TBlock{b}:
      stmt_ok(b, m)
    case A.TIf{c, t, e}:
      Bool.and(expr_ok(c, Model.vars(m), False{}), Bool.and(stmt_ok(t, m), stmt_ok(e, m)))
    case A.TSet{lhs, rhs}:
      Bool.and(var_ok(m, lhs), expr_ok(rhs, Model.vars(m), False{}))
    case A.TSetNb{lhs, rhs}:
      Bool.and(var_ok(m, lhs), expr_ok(rhs, Model.vars(m), False{}))
    case A.TSkip{}:
      True{}
    case A.TNil{}:
      True{}
    case A.TCon{h, t}:
      Bool.and(stmt_ok(h, m), stmt_ok(t, m))

def sens1_ok(s: A.Sens, +m: Model) -> Bool:
  match s:
    case A.SPos{x}:
      declared(Model.vars(m), x)
    case A.SNeg{x}:
      declared(Model.vars(m), x)
    case A.SAll{}:
      True{}

def sens_ok(ss: List<&2, A.Sens>, +m: Model) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, t}:
      Bool.and(sens1_ok(s, m), sens_ok(t, m))

def has_all(ss: List<&2, A.Sens>) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{A.SAll{}, _}:
      True{}
    case Con{_, t}:
      has_all(t)

# @* alone, or edges alone
def sens_shape(ss: List<&2, A.Sens>) -> Bool:
  match ss:
    case Con{A.SAll{}, Nil{}}:
      True{}
    case _:
      Bool.not(has_all(ss))

def procs_ok(ps: List<&2, Proc>, +m: Model) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Proc{+ss, b}, t}:
      Bool.and(Bool.and(Bool.and(sens_ok(ss, m), sens_shape(ss)), stmt_ok(b, m)), procs_ok(t, m))

# continuous assignments drive whole, declared nets, each at most once
def assigns_ok(xs: List<&2, Asg>, +m: Model, +seen: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Asg{+x, e}, t}:
      Bool.and(Bool.and(Bool.and(has(Model.nets(m), x), Bool.not(has(seen, x))), expr_ok(e, Model.vars(m), False{})), assigns_ok(t, m, x <> seen))

def initials_ok(bs: List<&2, A.Stmt>, +m: Model) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, t}:
      Bool.and(stmt_ok(b, m), initials_ok(t, m))

def inits_ok(xs: List<&2, Asg>, +m: Model) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Asg{x, e}, t}:
      Bool.and(expr_ok(e, Model.vars(m), False{}), inits_ok(t, m))

def names_of(vs: List<&2, E.Var>) -> List<&2, String>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, t}:
      E.Var.name(v) <> names_of(t)

def unique(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +t}:
      Bool.and(Bool.not(has(t, x)), unique(t))

def check.go(ok: Bool, m: Model, why: String) -> Elab:
  match ok:
    case True{}:
      Ok{m}
    case False{}:
      Bad{why}

def check(e: Elab) -> Elab:
  match e:
    case Ok{+m}:
      match m:
        case Model{+vs, _, +asg, +ps, +its, _, +ini}:
          check.go(Bool.and(unique(names_of(vs)), Bool.and(assigns_ok(asg, m, Nil{}), Bool.and(procs_ok(ps, m), Bool.and(inits_ok(its, m), initials_ok(ini, m))))), m, "a construct outside the supported subset (see hdl/sim/elab.bend)")
    case Bad{w}:
      Bad{w}

def reverse_lists(e: Elab) -> Elab:
  match e:
    case Ok{Model{vs, ns, asg, ps, its, ins, ini}}:
      Ok{Model{vs, ns, List.reverse(&2, Asg, asg), List.reverse(&2, Proc, ps), List.reverse(&2, Asg, its), List.reverse(&2, String, ins), List.reverse(&2, A.Stmt, ini)}}
    case Bad{w}:
      Bad{w}

# the model of a module, or why the simulator refuses it
def elaborate(m: A.Module) -> Elab:
  match m:
    case A.Module{_, Nil{}, ps, body}:
      check(reverse_lists(items(body, ports(ps, Ok{empty()}))))
    case A.Module{_, _, _, _}:
      Bad{"a module with parameters"}

def Model.assigns(m: Model) -> List<&2, Asg>:
  match m:
    case Model{_, _, a, _, _, _, _}:
      a

def Model.procs(m: Model) -> List<&2, Proc>:
  match m:
    case Model{_, _, _, p, _, _, _}:
      p

def Model.inits(m: Model) -> List<&2, Asg>:
  match m:
    case Model{_, _, _, _, i, _, _}:
      i

def Model.inputs(m: Model) -> List<&2, String>:
  match m:
    case Model{_, _, _, _, _, i, _}:
      i

def Model.initials(m: Model) -> List<&2, A.Stmt>:
  match m:
    case Model{_, _, _, _, _, _, b}:
      b
