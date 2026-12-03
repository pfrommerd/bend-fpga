# hdl/lemmas.bend: small lemmas about Bool and Word, for design proofs.

import Base
import ./bits.bend as W

# Booleans
# --------

def disc_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def disc_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

# True is not False
def true_ne_false(h: {True{} == False{} : Bool}) -> Empty:
  %h : disc_t(_)
  Unit{}

# False is not True
def false_ne_true(h: {False{} == True{} : Bool}) -> Empty:
  %h : disc_f(_)
  Unit{}

# Word equality
# -------------

def cmp_fin_eq.bits(ab: Bool, bb: Bool, h: {Cmp.is_eq(Bool.cmp(ab, bb)) == True{} : Bool}) -> {ab == bb : Bool}:
  match ab bb:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, false_ne_true(h))
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, false_ne_true(h))

# what Word.cmp.fin answering EQ says: the rest compared EQ, and the bits
# are equal
def cmp_fin_eq(ab: Bool, bb: Bool, t: Cmp, h: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}) -> {t == EQ{} : Cmp} & {ab == bb : Bool}:
  match t:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp} & {ab == bb : Bool}, false_ne_true(h))
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp} & {ab == bb : Bool}, false_ne_true(h))
    case EQ{}:
      ({==}, cmp_fin_eq.bits(ab, bb, h))

def is_eq_of(t: Cmp, e: {t == EQ{} : Cmp}) -> {Cmp.is_eq(t) == True{} : Bool}:
  %Equal.sym(Cmp, t, EQ{}, e) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def eq_sound.con(-p: Nat, +ab: Bool, +bb: Bool, +at: Word(p), +bt: Word(p), eb: {ab == bb : Bool}, et: {at == bt : Word(p)}) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
  %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
  {==}

def eq_sound.go(+p: Nat, +ab: Bool, +bb: Bool, +at: Word(p), +bt: Word(p), r: {Word.cmp(p, at, bt) == EQ{} : Cmp} & {ab == bb : Bool}, ih: {Cmp.is_eq(Word.cmp(p, at, bt)) == True{} : Bool} -> {at == bt : Word(p)}) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  (et, eb) = r
  eq_sound.con(p, ab, bb, at, bt, eb, ih(is_eq_of(Word.cmp(p, at, bt), et)))

# words W.eq finds equal are equal
def eq_sound(+n: Nat, a: Word(n), b: Word(n), h: {W.eq(n, a, b) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          eq_sound.go(p, ab, bb, at, bt, cmp_fin_eq(ab, bb, Word.cmp(p, at, bt), h), hh => eq_sound(p, at, bt, hh))
