# hdl/proof/lower.bend: lowering a wire keeps its value.
#
# lower(e, st) (hdl/hw/hw.bend) turns the hw wire e into a core expression
# and adds to st the wires it names. The lemma lower_good: when every name
# met was the wire it named first (the ok flag), the core value of the
# lowered expression (hdl/core/sem.bend's eval) is the hw value of e
# (hdl/hw/sem.bend's eval), in any environment where the wires lowering
# made hold the hw values of the wires they compute (Agree), and the
# inputs, registers and memories e reads read the same (LeafEq).
#
# The invariant on the lowering state (Good): each wire's core expression
# computes its source's hw value, given that the wires made before it hold
# theirs (Sound). The ok flag only ever falls (Mono), and the wires only
# ever grow at the front (Ext).

import Base
import ../lemmas.bend as Lm
import ../core/bits.bend as B
import ../core/ir.bend as I
import ../core/sem.bend as S
import ../hw/hw.bend as H
import ../hw/sem.bend as HS
import ./eq.bend as Q

# Booleans
# --------

# a pair of Data, itself Data (A & B is a Type)
type Both<-A: Data, -B: Data> is Data:
  Both{a: A, b: B}

# a is true whenever a and b is: a == a and b
def mono_trans(a: Bool, b: Bool, c: Bool, h1: {a == Bool.and(a, b) : Bool}, h2: {b == Bool.and(b, c) : Bool}) -> {a == Bool.and(a, c) : Bool}:
  match a b c:
    case False{} _ _:
      {==}
    case True{} True{} True{}:
      {==}
    case True{} False{} _:
      Empty.absurd({True{} == Bool.and(True{}, c) : Bool}, Lm.true_ne_false(h1))
    case True{} True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, Lm.true_ne_false(h2))

def mono_ok(a: Bool, b: Bool, h1: {a == Bool.and(a, b) : Bool}, h2: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({False{} == True{} : Bool}, Lm.true_ne_false(h1))
    case False{} _:
      Empty.absurd({b == True{} : Bool}, Lm.false_ne_true(h2))

def mono_again(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(Bool.and(a, b), a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def mono_refl(a: Bool) -> {a == Bool.and(a, a) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def again_ok(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  Q.and_true.r(a, b, h)

# Lists of wires
# --------------

def app(xs: List<&2, H.Wire>, ys: List<&2, H.Wire>) -> List<&2, H.Wire>:
  List.append(&2, H.Wire, xs, ys)

def app_assoc(xs: List<&2, H.Wire>, +ys: List<&2, H.Wire>, +zs: List<&2, H.Wire>) -> {app(app(xs, ys), zs) == app(xs, app(ys, zs)) : List<&2, H.Wire>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      %app_assoc(t, ys, zs) : {Con{h, app(app(t, ys), zs)} == Con{h, _} : List<&2, H.Wire>}
      {==}

def L.ws(st: H.L) -> List<&2, H.Wire>:
  match st:
    case H.L{ws, _, _}:
      ws

# The relations
# -------------

# the wires ws hold, in env, the hw values (in henv) of the wires they compute
def Agree(ws: List<&2, H.Wire>, +env: S.Env, +henv: S.Env) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{H.Wire{x, _, _, src}, t}:
      Both<{S.get(env, x) == HS.eval(henv, src) : B.Bits}, Agree(t, env, henv)>

# the inputs, registers and memories e reads read the same in env and henv
def LeafEq(e: H.W, +env: S.Env, +henv: S.Env) -> Type:
  match e:
    case H.Lit{_, _}:
      Unit
    case H.In{x, _}:
      {S.get(env, x) == S.get(henv, x) : B.Bits}
    case H.Reg{x, _}:
      {S.get(env, x) == S.get(henv, x) : B.Bits}
    case H.Un{_, a}:
      LeafEq(a, env, henv)
    case H.Bin{_, a, b}:
      LeafEq(a, env, henv) & LeafEq(b, env, henv)
    case H.Mux{c, a, b}:
      LeafEq(c, env, henv) & (LeafEq(a, env, henv) & LeafEq(b, env, henv))
    case H.Cat{lo, hi}:
      LeafEq(lo, env, henv) & LeafEq(hi, env, henv)
    case H.Slice{_, _, a}:
      LeafEq(a, env, henv)
    case H.Zext{_, a}:
      LeafEq(a, env, henv)
    case H.Sext{_, a}:
      LeafEq(a, env, henv)
    case H.MRead{m, _, a}:
      (@ad: B.Bits -> {S.mread(env, m, ad) == S.mread(henv, m, ad) : B.Bits}) & LeafEq(a, env, henv)
    case H.Name{_, a}:
      LeafEq(a, env, henv)

# each wire computes its source's hw value, given that the wires made before
# it hold theirs
def Sound(ws: List<&2, H.Wire>) -> Type:
  match ws:
    case Nil{}:
      Unit
    case Con{H.Wire{_, _, +e, +src}, +t}:
      Sound(t) & (@env: S.Env -> @henv: S.Env -> Agree(t, env, henv) -> LeafEq(src, env, henv) -> {S.eval(env, e) == HS.eval(henv, src) : B.Bits})

# a state whose names all were consistent has sound wires
def Good(+st: H.L) -> Type:
  {H.L.ok(st) == True{} : Bool} -> Sound(L.ws(st))

# the ok flag only falls from st to st2
def Mono(+st: H.L, +st2: H.L) -> Data:
  {H.L.ok(st2) == Bool.and(H.L.ok(st2), H.L.ok(st)) : Bool}

# the wires only grow at the front
def Ext(+ws: List<&2, H.Wire>, +ws2: List<&2, H.Wire>) -> Data:
  +Sigma<List<&2, H.Wire>, new => {ws2 == app(new, ws) : List<&2, H.Wire>}>

# with consistent names, the lowered expression ie computes e's hw value
def EvalEq(e: H.W, ie: I.Expr, +st2: H.L) -> Type:
  {H.L.ok(st2) == True{} : Bool} -> @env: S.Env -> @henv: S.Env -> Agree(L.ws(st2), env, henv) -> LeafEq(e, env, henv) -> {S.eval(env, ie) == HS.eval(henv, e) : B.Bits}

# what lowering e from st to r gives
def Res(e: H.W, +st: H.L, r: H.Lo) -> Type:
  match r:
    case H.Lo{ie, +st2}:
      Good(st2) & (Both<Mono(st, st2), Ext(L.ws(st), L.ws(st2))> & EvalEq(e, ie, st2))

# Lemmas on the relations
# -----------------------

def agree_app(new: List<&2, H.Wire>, -ws: List<&2, H.Wire>, -env: S.Env, -henv: S.Env, h: Agree(app(new, ws), env, henv)) -> Agree(ws, env, henv):
  match new:
    case Nil{}:
      h
    case Con{H.Wire{_, _, _, _}, t}:
      match h:
        case Both{_, r}:
          agree_app(t, ws, env, henv, r)

def ext_agree(+ws: List<&2, H.Wire>, +ws2: List<&2, H.Wire>, x: Ext(ws, ws2), -env: S.Env, -henv: S.Env, h: Agree(ws2, env, henv)) -> Agree(ws, env, henv):
  (new, e) = x
  agree_app(new, ws, env, henv, (%e : Agree(_, env, henv); h))

def ext_refl(ws: List<&2, H.Wire>) -> Ext(ws, ws):
  (Nil{}, {==})

def ext_trans(+ws1: List<&2, H.Wire>, +ws2: List<&2, H.Wire>, +ws3: List<&2, H.Wire>, x12: Ext(ws1, ws2), x23: Ext(ws2, ws3)) -> Ext(ws1, ws3):
  (+n12, e12) = x12
  (+n23, e23) = x23
  (app(n23, n12), Equal.trans(List<&2, H.Wire>, ws3, app(n23, ws2), app(app(n23, n12), ws1), e23,
    Equal.trans(List<&2, H.Wire>, app(n23, ws2), app(n23, app(n12, ws1)), app(app(n23, n12), ws1),
      Equal.cong(List<&2, H.Wire>, List<&2, H.Wire>, y => app(n23, y), ws2, app(n12, ws1), e12),
      Equal.sym(List<&2, H.Wire>, app(app(n23, n12), ws1), app(n23, app(n12, ws1)), app_assoc(n23, n12, ws1)))))

def Both.fst(-A: Data, -B: Data, p: Both<A, B>) -> A:
  match p:
    case Both{a, _}:
      a

def Both.snd(-A: Data, -B: Data, p: Both<A, B>) -> B:
  match p:
    case Both{_, b}:
      b

# Mono and Ext compose
def both_trans(+st: H.L, +s1: H.L, +s2: H.L, b01: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, b12: Both<Mono(s1, s2), Ext(L.ws(s1), L.ws(s2))>) -> Both<Mono(st, s2), Ext(L.ws(st), L.ws(s2))>:
  match b01 b12:
    case Both{m01, x01} Both{m12, x12}:
      Both{mono_trans(H.L.ok(s2), H.L.ok(s1), H.L.ok(st), m12, m01), ext_trans(L.ws(st), L.ws(s1), L.ws(s2), x01, x12)}

def both_refl(+st: H.L) -> Both<Mono(st, st), Ext(L.ws(st), L.ws(st))>:
  Both{mono_refl(H.L.ok(st)), ext_refl(L.ws(st))}

# from the later state's ok, the earlier's
def ok_back(+st: H.L, +s2: H.L, +b: Both<Mono(st, s2), Ext(L.ws(st), L.ws(s2))>, h: {H.L.ok(s2) == True{} : Bool}) -> {H.L.ok(st) == True{} : Bool}:
  mono_ok(H.L.ok(s2), H.L.ok(st), Both.fst(Mono(st, s2), Ext(L.ws(st), L.ws(s2)), b), h)

# from the later state's wires agreeing, the earlier's
def agree_back(+st: H.L, +s2: H.L, +b: Both<Mono(st, s2), Ext(L.ws(st), L.ws(s2))>, -env: S.Env, -henv: S.Env, h: Agree(L.ws(s2), env, henv)) -> Agree(L.ws(st), env, henv):
  ext_agree(L.ws(st), L.ws(s2), Both.snd(Mono(st, s2), Ext(L.ws(st), L.ws(s2)), b), env, henv, h)

def from_some(m: Maybe<&2, H.W>, d: H.W) -> H.W:
  match m:
    case Some{v}:
      v
    case None{}:
      d

# the wire find_src finds under x holds its source's value
def find_agree.if(+x: String, +y: String, c: Bool, ec: {I.name_eq(x, y) == c : Bool}, +s: H.W, -t: List<&2, H.Wire>, -src: H.W, -env: S.Env, -henv: S.Env, ef: {H.find_src.if(c, s, H.find_src.go(t, x)) == Some{src} : Maybe<&2, H.W>}, hy: {S.get(env, y) == HS.eval(henv, s) : B.Bits}, ih: {H.find_src.go(t, x) == Some{src} : Maybe<&2, H.W>} -> {S.get(env, x) == HS.eval(henv, src) : B.Bits}) -> {S.get(env, x) == HS.eval(henv, src) : B.Bits}:
  match c:
    case True{}:
      %Equal.sym(String, x, y, Q.name_eq_sound(x, y, ec)) : {S.get(env, _) == HS.eval(henv, src) : B.Bits}
      %Equal.cong(Maybe<&2, H.W>, H.W, m => from_some(m, s), Some{s}, Some{src}, ef) : {S.get(env, y) == HS.eval(henv, _) : B.Bits}
      hy
    case False{}:
      ih(ef)

def is_some_e(m: Maybe<&2, H.W>) -> Type:
  match m:
    case Some{_}:
      Empty
    case None{}:
      Unit

def none_ne_some(-src: H.W, e: {None{} == Some{src} : Maybe<&2, H.W>}) -> Empty:
  %e : is_some_e(_)
  Unit{}

def find_agree(ws: List<&2, H.Wire>, +x: String, -src: H.W, -env: S.Env, -henv: S.Env, ef: {H.find_src.go(ws, x) == Some{src} : Maybe<&2, H.W>}, ag: Agree(ws, env, henv)) -> {S.get(env, x) == HS.eval(henv, src) : B.Bits}:
  match ws:
    case Nil{}:
      Empty.absurd({S.get(env, x) == HS.eval(henv, src) : B.Bits}, none_ne_some(src, ef))
    case Con{H.Wire{+y, _, _, +s}, +t}:
      match ag:
        case Both{hy, rest}:
          find_agree.if(x, y, I.name_eq(x, y), {==}, s, t, src, env, henv, ef, hy, e => find_agree(t, x, src, env, henv, e, rest))

# Cases
# -----

def ev_un(op: I.Op1, -x: B.Bits, -y: B.Bits, e: {x == y : B.Bits}) -> {S.eval1(op, x) == S.eval1(op, y) : B.Bits}:
  %e : {S.eval1(op, x) == S.eval1(op, _) : B.Bits}
  {==}

def ev_bin(op: I.Op2, -x1: B.Bits, -y1: B.Bits, -x2: B.Bits, -y2: B.Bits, e1: {x1 == y1 : B.Bits}, e2: {x2 == y2 : B.Bits}) -> {S.eval2(op, x1, x2) == S.eval2(op, y1, y2) : B.Bits}:
  %e1 : {S.eval2(op, x1, x2) == S.eval2(op, _, y2) : B.Bits}
  %e2 : {S.eval2(op, x1, x2) == S.eval2(op, x1, _) : B.Bits}
  {==}

def ev_mux(-x1: B.Bits, -y1: B.Bits, -x2: B.Bits, -y2: B.Bits, -x3: B.Bits, -y3: B.Bits, e1: {x1 == y1 : B.Bits}, e2: {x2 == y2 : B.Bits}, e3: {x3 == y3 : B.Bits}) -> {B.pick(B.truth(x1), x2, x3) == B.pick(B.truth(y1), y2, y3) : B.Bits}:
  %e1 : {B.pick(B.truth(x1), x2, x3) == B.pick(B.truth(_), y2, y3) : B.Bits}
  %e2 : {B.pick(B.truth(x1), x2, x3) == B.pick(B.truth(x1), _, y3) : B.Bits}
  %e3 : {B.pick(B.truth(x1), x2, x3) == B.pick(B.truth(x1), x2, _) : B.Bits}
  {==}

def ev_cat(-x1: B.Bits, -y1: B.Bits, -x2: B.Bits, -y2: B.Bits, e1: {x1 == y1 : B.Bits}, e2: {x2 == y2 : B.Bits}) -> {B.cat(x1, x2) == B.cat(y1, y2) : B.Bits}:
  %e1 : {B.cat(x1, x2) == B.cat(_, y2) : B.Bits}
  %e2 : {B.cat(x1, x2) == B.cat(x1, _) : B.Bits}
  {==}

def ev_zext(+k: Nat, -x: B.Bits, -y: B.Bits, e: {x == y : B.Bits}) -> {B.zext(k, x) == B.zext(k, y) : B.Bits}:
  %e : {B.zext(k, x) == B.zext(k, _) : B.Bits}
  {==}

def ev_sext(+k: Nat, -x: B.Bits, -y: B.Bits, e: {x == y : B.Bits}) -> {B.sext(k, x) == B.sext(k, y) : B.Bits}:
  %e : {B.sext(k, x) == B.sext(k, _) : B.Bits}
  {==}

def ev_slice(+lo: Nat, +len: Nat, -x: B.Bits, -y: B.Bits, e: {x == y : B.Bits}) -> {B.slice(lo, len, x) == B.slice(lo, len, y) : B.Bits}:
  %e : {B.slice(lo, len, x) == B.slice(lo, len, _) : B.Bits}
  {==}

def ev_mread(+m: String, -env: S.Env, -henv: S.Env, +x: B.Bits, -y: B.Bits, e: {x == y : B.Bits}, lm: @ad: B.Bits -> {S.mread(env, m, ad) == S.mread(henv, m, ad) : B.Bits}) -> {S.mread(env, m, x) == S.mread(henv, m, y) : B.Bits}:
  %e : {S.mread(env, m, x) == S.mread(henv, m, _) : B.Bits}
  lm(x)

# a wire added in front: the state's ok is the same, its wires one more
def both_new(+st: H.L, +w: H.Wire, +ws: List<&2, H.Wire>, -c: Nat, -c2: Nat, +ok1: Bool, b1: Both<Mono(st, H.L{ws, c, ok1}), Ext(L.ws(st), ws)>) -> Both<Mono(st, H.L{w <> ws, c2, ok1}), Ext(L.ws(st), w <> ws)>:
  match b1:
    case Both{m, x}:
      (new, e) = x
      Both{m, (w <> new, Equal.cong(List<&2, H.Wire>, List<&2, H.Wire>, v => Con{w, v}, ws, app(new, L.ws(st)), e))}

# leaves
def leaf_res(+st: H.L, g: Good(st), -e: H.W, +ie: I.Expr, ev: EvalEq(e, ie, st)) -> Res(e, st, H.Lo{ie, st}):
  (g, (both_refl(st), ev))

# one operand
def un_case(+op: I.Op1, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.Un{op, a}, st, H.lower.un(op, r)):
  match r:
    case H.Lo{+ea, +s1}:
      (g1, rest) = h
      (b1, ev1) = rest
      (g1, (b1, ok => +env => +henv => ag => lq => ev_un(op, S.eval(env, ea), HS.eval(henv, a), ev1(ok, env, henv, ag, lq))))

def zext_case(+k: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.Zext{k, a}, st, H.lower.zext(k, r)):
  match r:
    case H.Lo{+ea, +s1}:
      (g1, rest) = h
      (b1, ev1) = rest
      (g1, (b1, ok => +env => +henv => ag => lq => ev_zext(k, S.eval(env, ea), HS.eval(henv, a), ev1(ok, env, henv, ag, lq))))

def mread_lq(+m: String, +a: H.W, +ea: I.Expr, +env: S.Env, +henv: S.Env, lq: (@ad: B.Bits -> {S.mread(env, m, ad) == S.mread(henv, m, ad) : B.Bits}) & LeafEq(a, env, henv), f: LeafEq(a, env, henv) -> {S.eval(env, ea) == HS.eval(henv, a) : B.Bits}) -> {S.mread(env, m, S.eval(env, ea)) == S.mread(henv, m, HS.eval(henv, a)) : B.Bits}:
  (lm, la) = lq
  ev_mread(m, env, henv, S.eval(env, ea), HS.eval(henv, a), f(la), lm)

def mread_case(+m: String, +w: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.MRead{m, w, a}, st, H.lower.mread(m, r)):
  match r:
    case H.Lo{+ea, +s1}:
      (g1, rest) = h
      (b1, ev1) = rest
      (g1, (b1, ok => +env => +henv => ag => lq => mread_lq(m, a, ea, env, henv, lq, l => ev1(ok, env, henv, ag, l))))

# two operands
def bin_lq(+op: I.Op2, +a: H.W, +b: H.W, +ea: I.Expr, +eb: I.Expr, +env: S.Env, +henv: S.Env, lq: LeafEq(a, env, henv) & LeafEq(b, env, henv), f1: LeafEq(a, env, henv) -> {S.eval(env, ea) == HS.eval(henv, a) : B.Bits}, f2: LeafEq(b, env, henv) -> {S.eval(env, eb) == HS.eval(henv, b) : B.Bits}) -> {S.eval2(op, S.eval(env, ea), S.eval(env, eb)) == S.eval2(op, HS.eval(henv, a), HS.eval(henv, b)) : B.Bits}:
  (la, lb) = lq
  ev_bin(op, S.eval(env, ea), HS.eval(henv, a), S.eval(env, eb), HS.eval(henv, b), f1(la), f2(lb))

def bin_go(+op: I.Op2, +a: H.W, +b: H.W, +st: H.L, +ea: I.Expr, +s1: H.L, +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1), rb: H.Lo, hb: Res(b, s1, rb)) -> Res(H.Bin{op, a, b}, st, H.lower.bin.go(op, ea, rb)):
  match rb:
    case H.Lo{+eb, +s2}:
      (g2, rest) = hb
      (+b2, ev2) = rest
      (g2, (both_trans(st, s1, s2, b1, b2), +ok => +env => +henv => +ag => lq => bin_lq(op, a, b, ea, eb, env, henv, lq, l => ev1(ok_back(s1, s2, b2, ok), env, henv, agree_back(s1, s2, b2, env, henv, ag), l), l => ev2(ok, env, henv, ag, l))))

def bin_case(+op: I.Op2, +a: H.W, +b: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r), kb: @s: H.L -> Good(s) -> Res(b, s, H.lower(b, s))) -> Res(H.Bin{op, a, b}, st, H.lower.bin(op, r, s => H.lower(b, s))):
  match r:
    case H.Lo{+ea, +s1}:
      (g1, rest) = h
      (+b1, ev1) = rest
      bin_go(op, a, b, st, ea, s1, b1, ev1, H.lower(b, s1), kb(s1, g1))

def cat_lq(+a: H.W, +b: H.W, +ea: I.Expr, +eb: I.Expr, +env: S.Env, +henv: S.Env, lq: LeafEq(a, env, henv) & LeafEq(b, env, henv), f1: LeafEq(a, env, henv) -> {S.eval(env, ea) == HS.eval(henv, a) : B.Bits}, f2: LeafEq(b, env, henv) -> {S.eval(env, eb) == HS.eval(henv, b) : B.Bits}) -> {B.cat(S.eval(env, ea), S.eval(env, eb)) == B.cat(HS.eval(henv, a), HS.eval(henv, b)) : B.Bits}:
  (la, lb) = lq
  ev_cat(S.eval(env, ea), HS.eval(henv, a), S.eval(env, eb), HS.eval(henv, b), f1(la), f2(lb))

def cat_go(+a: H.W, +b: H.W, +st: H.L, +ea: I.Expr, +s1: H.L, +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1), rb: H.Lo, hb: Res(b, s1, rb)) -> Res(H.Cat{a, b}, st, H.lower.cat.go(ea, rb)):
  match rb:
    case H.Lo{+eb, +s2}:
      (g2, rest) = hb
      (+b2, ev2) = rest
      (g2, (both_trans(st, s1, s2, b1, b2), +ok => +env => +henv => +ag => lq => cat_lq(a, b, ea, eb, env, henv, lq, l => ev1(ok_back(s1, s2, b2, ok), env, henv, agree_back(s1, s2, b2, env, henv, ag), l), l => ev2(ok, env, henv, ag, l))))

def cat_case(+a: H.W, +b: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r), kb: @s: H.L -> Good(s) -> Res(b, s, H.lower(b, s))) -> Res(H.Cat{a, b}, st, H.lower.cat(r, s => H.lower(b, s))):
  match r:
    case H.Lo{+ea, +s1}:
      (g1, rest) = h
      (+b1, ev1) = rest
      cat_go(a, b, st, ea, s1, b1, ev1, H.lower(b, s1), kb(s1, g1))

# three operands
def mux_lq(+c: H.W, +a: H.W, +b: H.W, +ec: I.Expr, +ea: I.Expr, +eb: I.Expr, +env: S.Env, +henv: S.Env, lq: LeafEq(c, env, henv) & (LeafEq(a, env, henv) & LeafEq(b, env, henv)), f0: LeafEq(c, env, henv) -> {S.eval(env, ec) == HS.eval(henv, c) : B.Bits}, f1: LeafEq(a, env, henv) -> {S.eval(env, ea) == HS.eval(henv, a) : B.Bits}, f2: LeafEq(b, env, henv) -> {S.eval(env, eb) == HS.eval(henv, b) : B.Bits}) -> {B.pick(B.truth(S.eval(env, ec)), S.eval(env, ea), S.eval(env, eb)) == B.pick(B.truth(HS.eval(henv, c)), HS.eval(henv, a), HS.eval(henv, b)) : B.Bits}:
  (lc, rest) = lq
  (la, lb) = rest
  ev_mux(S.eval(env, ec), HS.eval(henv, c), S.eval(env, ea), HS.eval(henv, a), S.eval(env, eb), HS.eval(henv, b), f0(lc), f1(la), f2(lb))

def mux_b(+c: H.W, +a: H.W, +b: H.W, +st: H.L, +ec: I.Expr, +s1: H.L, +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev0: EvalEq(c, ec, s1), +ea: I.Expr, +s2: H.L, +b2: Both<Mono(s1, s2), Ext(L.ws(s1), L.ws(s2))>, ev1: EvalEq(a, ea, s2), rb: H.Lo, hb: Res(b, s2, rb)) -> Res(H.Mux{c, a, b}, st, H.lower.mux.b(ec, ea, rb)):
  match rb:
    case H.Lo{+eb, +s3}:
      (g3, rest) = hb
      (+b3, ev2) = rest
      +b13 = both_trans(s1, s2, s3, b2, b3)
      (g3, (both_trans(st, s1, s3, b1, b13), +ok => +env => +henv => +ag => lq => mux_lq(c, a, b, ec, ea, eb, env, henv, lq,
        l => ev0(ok_back(s1, s3, b13, ok), env, henv, agree_back(s1, s3, b13, env, henv, ag), l),
        l => ev1(ok_back(s2, s3, b3, ok), env, henv, agree_back(s2, s3, b3, env, henv, ag), l),
        l => ev2(ok, env, henv, ag, l))))

def mux_a(+c: H.W, +a: H.W, +b: H.W, +st: H.L, +ec: I.Expr, +s1: H.L, +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev0: EvalEq(c, ec, s1), ra: H.Lo, ha: Res(a, s1, ra), kb: @s: H.L -> Good(s) -> Res(b, s, H.lower(b, s))) -> Res(H.Mux{c, a, b}, st, H.lower.mux.a(ec, ra, s => H.lower(b, s))):
  match ra:
    case H.Lo{+ea, +s2}:
      (g2, rest) = ha
      (+b2, ev1) = rest
      mux_b(c, a, b, st, ec, s1, b1, ev0, ea, s2, b2, ev1, H.lower(b, s2), kb(s2, g2))

def mux_case(+c: H.W, +a: H.W, +b: H.W, +st: H.L, r: H.Lo, h: Res(c, st, r), ka: @s: H.L -> Good(s) -> Res(a, s, H.lower(a, s)), kb: @s: H.L -> Good(s) -> Res(b, s, H.lower(b, s))) -> Res(H.Mux{c, a, b}, st, H.lower.mux(r, s => H.lower(a, s), s => H.lower(b, s))):
  match r:
    case H.Lo{+ec, +s1}:
      (g1, rest) = h
      (+b1, ev0) = rest
      mux_a(c, a, b, st, ec, s1, b1, ev0, H.lower(a, s1), ka(s1, g1), kb)

# slice: the operand's lowered expression is a fresh wire
def slice_fresh(+lo: Nat, +len: Nat, +n: Nat, +a: H.W, +st: H.L, +ea: I.Expr, s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(H.Slice{lo, len, a}, st, H.lower.slice.go(lo, len, H.fresh(n, ea, a, s1))):
  match s1:
    case H.L{+ws, +c, +ok1}:
      (+h => (g1(h), +env => +henv => ag => lq => ev1(h, env, henv, ag, lq)), (both_new(st, H.Wire{"_t" ++ Nat.show(c), n, ea, a}, ws, c, 1n+c, ok1, b1), ok => +env => +henv => ag => lq => ev_slice(lo, len, S.get(env, "_t" ++ Nat.show(c)), HS.eval(henv, a), Both.fst({S.get(env, "_t" ++ Nat.show(c)) == HS.eval(henv, a) : B.Bits}, Agree(ws, env, henv), ag))))

# slice: the operand's lowered expression, named
def slice_named(+lo: Nat, +len: Nat, +n: Nat, +a: H.W, +st: H.L, ea: I.Expr, +s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(H.Slice{lo, len, a}, st, H.lower.slice.go(lo, len, H.name_of(ea, n, a, s1))):
  match ea:
    case I.Lit{+f0}:
      slice_fresh(lo, len, n, a, st, I.Lit{f0}, s1, g1, b1, ev1)
    case I.Read{+f0}:
      (g1, (b1, ok => +env => +henv => ag => lq => ev_slice(lo, len, S.get(env, f0), HS.eval(henv, a), ev1(ok, env, henv, ag, lq))))
    case I.Un{+f0, +f1}:
      slice_fresh(lo, len, n, a, st, I.Un{f0, f1}, s1, g1, b1, ev1)
    case I.Bin{+f0, +f1, +f2}:
      slice_fresh(lo, len, n, a, st, I.Bin{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Mux{+f0, +f1, +f2}:
      slice_fresh(lo, len, n, a, st, I.Mux{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Cat{+f0, +f1}:
      slice_fresh(lo, len, n, a, st, I.Cat{f0, f1}, s1, g1, b1, ev1)
    case I.Slice{+f0, +f1, +f2}:
      slice_fresh(lo, len, n, a, st, I.Slice{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Zext{+f0, +f1}:
      slice_fresh(lo, len, n, a, st, I.Zext{f0, f1}, s1, g1, b1, ev1)
    case I.Sext{+f0, +f1, +f2}:
      slice_fresh(lo, len, n, a, st, I.Sext{f0, f1, f2}, s1, g1, b1, ev1)
    case I.MRead{+f0, +f1}:
      slice_fresh(lo, len, n, a, st, I.MRead{f0, f1}, s1, g1, b1, ev1)

def slice_case(+lo: Nat, +len: Nat, +n: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.Slice{lo, len, a}, st, H.lower.slice(lo, len, n, a, r)):
  match r:
    case H.Lo{ea, +s1}:
      (g1, rest) = h
      (+b1, ev1) = rest
      slice_named(lo, len, n, a, st, ea, s1, g1, b1, ev1)

# sext: the operand's lowered expression is a fresh wire
def sext_fresh(+k: Nat, +n: Nat, +a: H.W, +st: H.L, +ea: I.Expr, s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(H.Sext{k, a}, st, H.lower.sext.go(k, n, H.fresh(n, ea, a, s1))):
  match s1:
    case H.L{+ws, +c, +ok1}:
      (+h => (g1(h), +env => +henv => ag => lq => ev1(h, env, henv, ag, lq)), (both_new(st, H.Wire{"_t" ++ Nat.show(c), n, ea, a}, ws, c, 1n+c, ok1, b1), ok => +env => +henv => ag => lq => ev_sext(k, S.get(env, "_t" ++ Nat.show(c)), HS.eval(henv, a), Both.fst({S.get(env, "_t" ++ Nat.show(c)) == HS.eval(henv, a) : B.Bits}, Agree(ws, env, henv), ag))))

# sext: the operand's lowered expression, named
def sext_named(+k: Nat, +n: Nat, +a: H.W, +st: H.L, ea: I.Expr, +s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(H.Sext{k, a}, st, H.lower.sext.go(k, n, H.name_of(ea, n, a, s1))):
  match ea:
    case I.Lit{+f0}:
      sext_fresh(k, n, a, st, I.Lit{f0}, s1, g1, b1, ev1)
    case I.Read{+f0}:
      (g1, (b1, ok => +env => +henv => ag => lq => ev_sext(k, S.get(env, f0), HS.eval(henv, a), ev1(ok, env, henv, ag, lq))))
    case I.Un{+f0, +f1}:
      sext_fresh(k, n, a, st, I.Un{f0, f1}, s1, g1, b1, ev1)
    case I.Bin{+f0, +f1, +f2}:
      sext_fresh(k, n, a, st, I.Bin{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Mux{+f0, +f1, +f2}:
      sext_fresh(k, n, a, st, I.Mux{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Cat{+f0, +f1}:
      sext_fresh(k, n, a, st, I.Cat{f0, f1}, s1, g1, b1, ev1)
    case I.Slice{+f0, +f1, +f2}:
      sext_fresh(k, n, a, st, I.Slice{f0, f1, f2}, s1, g1, b1, ev1)
    case I.Zext{+f0, +f1}:
      sext_fresh(k, n, a, st, I.Zext{f0, f1}, s1, g1, b1, ev1)
    case I.Sext{+f0, +f1, +f2}:
      sext_fresh(k, n, a, st, I.Sext{f0, f1, f2}, s1, g1, b1, ev1)
    case I.MRead{+f0, +f1}:
      sext_fresh(k, n, a, st, I.MRead{f0, f1}, s1, g1, b1, ev1)

def sext_case(+k: Nat, +n: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.Sext{k, a}, st, H.lower.sext(k, n, a, r)):
  match r:
    case H.Lo{ea, +s1}:
      (g1, rest) = h
      (+b1, ev1) = rest
      sext_named(k, n, a, st, ea, s1, g1, b1, ev1)

def name_again.ev(+x: String, +a: H.W, +src: H.W, +ws: List<&2, H.Wire>, +env: S.Env, +henv: S.Env, ef: {H.find_src.go(ws, x) == Some{src} : Maybe<&2, H.W>}, ag: Agree(ws, env, henv), es: {a == src : H.W}) -> {S.get(env, x) == HS.eval(henv, a) : B.Bits}:
  %Equal.sym(H.W, a, src, es) : {S.get(env, x) == HS.eval(henv, _) : B.Bits}
  find_agree(ws, x, src, env, henv, ef, ag)

# a name met again: its first wire holds the value, and the same wire
def name_again(+x: String, +a: H.W, +src: H.W, +st: H.L, g: Good(st), ef: {H.find_src(st, x) == Some{src} : Maybe<&2, H.W>}) -> Res(H.Name{x, a}, st, H.Lo{I.Read{x}, H.again(a, src, st)}):
  match st:
    case H.L{+ws, +c, +ok0}:
      (h => g(Q.and_true.l(ok0, H.same(a, src), h)), (Both{mono_again(ok0, H.same(a, src)), ext_refl(ws)}, +ok => +env => +henv => ag => lq => name_again.ev(x, a, src, ws, env, henv, ef, ag, Q.same_sound(a, src, Q.and_true.r(ok0, H.same(a, src), ok)))))

# a name met first: lowered into a new wire
def name_new.go(+x: String, +n: Nat, +a: H.W, +st: H.L, +e: I.Expr, s1: H.L, g1: Good(s1), b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, e, s1)) -> Res(H.Name{x, a}, st, H.Lo{I.Read{x}, H.add_wire(H.Wire{x, n, e, a}, s1)}):
  match s1:
    case H.L{+ws, +c, +ok1}:
      (+h => (g1(h), +env => +henv => ag => lq => ev1(h, env, henv, ag, lq)), (both_new(st, H.Wire{x, n, e, a}, ws, c, c, ok1, b1), ok => +env => +henv => ag => lq => Both.fst({S.get(env, x) == HS.eval(henv, a) : B.Bits}, Agree(ws, env, henv), ag)))

def name_new(+x: String, +n: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(H.Name{x, a}, st, H.lower.name.go(x, n, a, r)):
  match r:
    case H.Lo{+e, +s1}:
      (g1, rest) = h
      (b1, ev1) = rest
      name_new.go(x, n, a, st, e, s1, g1, b1, ev1)

def name_case(+x: String, +a: H.W, +st: H.L, g: Good(st), m: Maybe<&2, H.W>, em: {H.find_src(st, x) == m : Maybe<&2, H.W>}, ka: @s: H.L -> Good(s) -> Res(a, s, H.lower(a, s))) -> Res(H.Name{x, a}, st, H.lower.name(m, x, H.width(a), a, s => H.lower(a, s), st)):
  match m:
    case Some{+src}:
      name_again(x, a, src, st, g, em)
    case None{}:
      name_new(x, H.width(a), a, st, H.lower(a, st), ka(st, g))

# Lowering keeps values
# ---------------------

# lowering e from a good state gives a good state, and an expression
# computing e's value
def lower_good(e: H.W, +st: H.L, g: Good(st)) -> Res(e, st, H.lower(e, st)):
  match e:
    case H.Lit{+n, +v}:
      leaf_res(st, g, H.Lit{n, v}, I.Lit{B.of_nat(n, v)}, ok => env => henv => ag => lq => {==})
    case H.In{+x, +n}:
      leaf_res(st, g, H.In{x, n}, I.Read{x}, ok => env => henv => ag => lq => lq)
    case H.Reg{+x, +n}:
      leaf_res(st, g, H.Reg{x, n}, I.Read{x}, ok => env => henv => ag => lq => lq)
    case H.Un{+op, +a}:
      un_case(op, a, st, H.lower(a, st), lower_good(a, st, g))
    case H.Bin{+op, +a, +b}:
      bin_case(op, a, b, st, H.lower(a, st), lower_good(a, st, g), s => gs => lower_good(b, s, gs))
    case H.Mux{+c, +a, +b}:
      mux_case(c, a, b, st, H.lower(c, st), lower_good(c, st, g), s => gs => lower_good(a, s, gs), s => gs => lower_good(b, s, gs))
    case H.Cat{+lo, +hi}:
      cat_case(lo, hi, st, H.lower(lo, st), lower_good(lo, st, g), s => gs => lower_good(hi, s, gs))
    case H.Slice{+lo, +len, +a}:
      slice_case(lo, len, H.width(a), a, st, H.lower(a, st), lower_good(a, st, g))
    case H.Zext{+k, +a}:
      zext_case(k, a, st, H.lower(a, st), lower_good(a, st, g))
    case H.Sext{+k, +a}:
      sext_case(k, H.width(a), a, st, H.lower(a, st), lower_good(a, st, g))
    case H.MRead{+m, +w, +a}:
      mread_case(m, w, a, st, H.lower(a, st), lower_good(a, st, g))
    case H.Name{+x, +a}:
      name_case(x, a, st, g, H.find_src(st, x), {==}, s => gs => lower_good(a, s, gs))

# end of cases
