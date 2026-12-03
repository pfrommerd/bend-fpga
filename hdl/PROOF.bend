# hdl/PROOF.bend: the proofs of hdl/LAWS.bend.

import Base
import ./core/bits.bend as B
import ./core/ir.bend as I
import ./core/sem.bend as S
import ./mem.bend as M
import ./compile/compile.bend as Co
import ./LAWS.bend as Laws
import ./proof/eq.bend as ProofEq
import ./proof/lower.bend as ProofLower

# Booleans
# --------

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# True is not False
def true_ne_false(h: {True{} == False{} : Bool}) -> Empty:
  %h : disc(_)
  Unit{}

# a or b is false: a is false
def or_false_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, true_ne_false(h))
    case False{}:
      {==}

# a or b is false: b is false
def or_false_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, true_ne_false(h))
    case False{}:
      h

# frame
# -----
#
# By induction on the block. An assignment to another signal keeps x (the
# lookup skips it); an If keeps x whichever branch runs; a sequence keeps x
# through both halves.

def frame.assign(b: Bool, +v: B.Bits, +w: S.Env, +x: String, h: {b == False{} : Bool}) -> {S.get.if(b, v, S.get(w, x)) == S.get(w, x) : B.Bits}:
  match b:
    case True{}:
      Empty.absurd({S.get.if(True{}, v, S.get(w, x)) == S.get(w, x) : B.Bits}, true_ne_false(h))
    case False{}:
      {==}

# whichever branch runs, x is as it was
def frame.pick(b: Bool, -wt: S.Env, -we: S.Env, -w: S.Env, -x: String, ht: {S.get(wt, x) == S.get(w, x) : B.Bits}, he: {S.get(we, x) == S.get(w, x) : B.Bits}) -> {S.get(S.pick_env(b, wt, we), x) == S.get(w, x) : B.Bits}:
  match b:
    case True{}:
      ht
    case False{}:
      he

# get_mset
# --------
#
# Writing a memory leaves every signal as it was: by induction on the
# environment, the write rebuilding it entry by entry.

def get_mset.ecom(b: Bool, -v: B.Bits, -r1: B.Bits, -r2: B.Bits, e: {r1 == r2 : B.Bits}) -> {S.get.if(b, v, r1) == S.get.if(b, v, r2) : B.Bits}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def get_mset.emem(b: Bool, +y: String, +w: Nat, +n: Nat, +a: B.Bits, +d: B.Bits, +m: M.Mem<w>, +rest: S.Env, +later: S.Env, +x: String, e: {S.get(later, x) == S.get(rest, x) : B.Bits}) -> {S.get(S.mset.if(b, y, w, n, a, d, m, rest, later), x) == S.get(rest, x) : B.Bits}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def get_mset(env: S.Env, +m: String, +a: B.Bits, +d: B.Bits, +x: String) -> {S.get(S.mset(env, m, a, d), x) == S.get(env, x) : B.Bits}:
  match env:
    case S.ENil{}:
      {==}
    case S.ECon{+y, +v, +rest}:
      get_mset.ecom(I.name_eq(x, y), v, S.get(S.mset(rest, m, a, d), x), S.get(rest, x), get_mset(rest, m, a, d, x))
    case S.EMem{+y, +w, +n, +mm, +rest}:
      get_mset.emem(I.name_eq(m, y), y, w, n, a, d, mm, rest, S.mset(rest, m, a, d), x, get_mset(rest, m, a, d, x))

def Laws.frame(s, x, r, w, h):
  match s:
    case I.Skip{}:
      {==}
    case I.Assign{y, e}:
      frame.assign(I.name_eq(x, y), S.eval(r, e), w, x, h)
    case I.If{c, +t, +e}:
      frame.pick(B.truth(S.eval(r, c)), S.run(t, r, w), S.run(e, r, w), w, x,
        Laws.frame(t, x, r, w, or_false_l(I.assigns(x, t), I.assigns(x, e), h)),
        Laws.frame(e, x, r, w, or_false_r(I.assigns(x, t), I.assigns(x, e), h)))
    case I.Seq{+a, +b}:
      Equal.trans(B.Bits, S.get(S.run(b, r, S.run(a, r, w)), x), S.get(S.run(a, r, w), x), S.get(w, x),
        Laws.frame(b, x, r, S.run(a, r, w), or_false_r(I.assigns(x, a), I.assigns(x, b), h)),
        Laws.frame(a, x, r, w, or_false_l(I.assigns(x, a), I.assigns(x, b), h)))
    case I.MWrite{m, a, d}:
      get_mset(w, m, S.eval(r, a), S.eval(r, d), x)

# drive_correct
# -------------
#
# By induction on the block, as the compiler builds the driver. An
# assignment to x gives its value, to another signal the driver so far. An
# If that assigns x becomes a conditional: whichever branch the condition
# picks, its driver computes what it leaves (the induction hypotheses);
# one that never assigns x keeps the driver so far, by frame. A sequence
# threads the first half's driver into the second.

def drive.assign_ok(b: Bool, -e: I.Expr, -d: I.Expr, +r: S.Env, -w: S.Env, -x: String, hd: {S.eval(r, d) == S.get(w, x) : B.Bits}) -> {S.eval(r, Co.drive.assign(b, e, d)) == S.get.if(b, S.eval(r, e), S.get(w, x)) : B.Bits}:
  match b:
    case True{}:
      {==}
    case False{}:
      hd

# whichever branch the condition picks, its driver computes what it leaves
def drive.pick(b: Bool, -va: B.Bits, -vb: B.Bits, -wt: S.Env, -we: S.Env, -x: String, ha: {va == S.get(wt, x) : B.Bits}, hb: {vb == S.get(we, x) : B.Bits}) -> {B.pick(b, va, vb) == S.get(S.pick_env(b, wt, we), x) : B.Bits}:
  match b:
    case True{}:
      ha
    case False{}:
      hb

def drive.if_ok(hit: Bool, +x: String, +c: I.Expr, +t: I.Stmt, +e: I.Stmt, -d: I.Expr, +r: S.Env, +w: S.Env,
    +eh: {Bool.or(I.assigns(x, t), I.assigns(x, e)) == hit : Bool},
    ht: {S.eval(r, Co.drive(t, x, d)) == S.get(S.run(t, r, w), x) : B.Bits},
    he: {S.eval(r, Co.drive(e, x, d)) == S.get(S.run(e, r, w), x) : B.Bits},
    hd: {S.eval(r, d) == S.get(w, x) : B.Bits}) ->
    {S.eval(r, Co.drive.if(hit, c, Co.drive(t, x, d), Co.drive(e, x, d), d)) == S.get(S.pick_env(B.truth(S.eval(r, c)), S.run(t, r, w), S.run(e, r, w)), x) : B.Bits}:
  match hit:
    case True{}:
      drive.pick(B.truth(S.eval(r, c)), S.eval(r, Co.drive(t, x, d)), S.eval(r, Co.drive(e, x, d)), S.run(t, r, w), S.run(e, r, w), x, ht, he)
    case False{}:
      Equal.trans(B.Bits, S.eval(r, d), S.get(w, x), S.get(S.pick_env(B.truth(S.eval(r, c)), S.run(t, r, w), S.run(e, r, w)), x), hd,
        Equal.sym(B.Bits, S.get(S.pick_env(B.truth(S.eval(r, c)), S.run(t, r, w), S.run(e, r, w)), x), S.get(w, x),
          frame.pick(B.truth(S.eval(r, c)), S.run(t, r, w), S.run(e, r, w), w, x,
            Laws.frame(t, x, r, w, or_false_l(I.assigns(x, t), I.assigns(x, e), eh)),
            Laws.frame(e, x, r, w, or_false_r(I.assigns(x, t), I.assigns(x, e), eh)))))

def Laws.drive_correct(s, x, d, r, w, hd):
  match s:
    case I.Skip{}:
      hd
    case I.Assign{y, e}:
      drive.assign_ok(I.name_eq(x, y), e, d, r, w, x, hd)
    case I.If{c, +t, +e}:
      drive.if_ok(Bool.or(I.assigns(x, t), I.assigns(x, e)), x, c, t, e, d, r, w, {==},
        Laws.drive_correct(t, x, d, r, w, hd), Laws.drive_correct(e, x, d, r, w, hd), hd)
    case I.Seq{+a, b}:
      Laws.drive_correct(b, x, Co.drive(a, x, d), r, S.run(a, r, w), Laws.drive_correct(a, x, d, r, w, hd))
    case I.MWrite{m, a, e}:
      Equal.trans(B.Bits, S.eval(r, d), S.get(w, x), S.get(S.mset(w, m, S.eval(r, a), S.eval(r, e)), x), hd,
        Equal.sym(B.Bits, S.get(S.mset(w, m, S.eval(r, a), S.eval(r, e)), x), S.get(w, x), get_mset(w, m, S.eval(r, a), S.eval(r, e), x)))
