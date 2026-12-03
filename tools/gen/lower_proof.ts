// tools/gen/lower_proof.ts: writes the cases of hdl/proof/lower.bend's
// lower_good (between the markers "# Cases" and "# end of cases").
//
//   bun tools/gen/lower_proof.ts
//
// One lemma per wire constructor. A wire with operands lowers each in turn,
// threading the state: the lemma for an operand gives its Res, and the
// states compose (both_trans). A slice or a sign extension names its
// operand's lowered expression: itself when it reads a signal, else a
// fresh wire; the lemma splits on the expression's constructor so that
// name_of computes.

import { readFileSync, writeFileSync } from "fs";

const exprs: [string, number][] = [
  ["Lit", 1], ["Read", 1], ["Un", 2], ["Bin", 3], ["Mux", 3], ["Cat", 2], ["Slice", 3], ["Zext", 2], ["Sext", 3], ["MRead", 2],
];

// the slice-like cases: Slice and Sext name their operand
function named(kind: "slice" | "sext") {
  const params = kind === "slice" ? "+lo: Nat, +len: Nat" : "+k: Nat";
  const args = kind === "slice" ? "lo, len" : "k";
  const core = (x: string) => (kind === "slice" ? `I.Slice{${x}, lo, len}` : `I.Sext{k, ${x}, n}`);
  const hw = kind === "slice" ? "H.Slice{lo, len, a}" : "H.Sext{k, a}";
  const go = kind === "slice" ? "H.lower.slice.go(lo, len, " : "H.lower.sext.go(k, n, ";
  const top = kind === "slice" ? "H.lower.slice(lo, len, n, a, r)" : "H.lower.sext(k, n, a, r)";
  const evf = (w: string, x: string) => (kind === "slice" ? `ev_slice(lo, len, S.get(env, ${w}), HS.eval(henv, a), ${x})` : `ev_sext(k, S.get(env, ${w}), HS.eval(henv, a), ${x})`);
  const L: string[] = [];
  L.push(`# ${kind}: the operand's lowered expression is a fresh wire`);
  L.push(`def ${kind}_fresh(${params}, +n: Nat, +a: H.W, +st: H.L, +ea: I.Expr, s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(${hw}, st, ${go}H.fresh(n, ea, a, s1))):`);
  L.push(`  match s1:`);
  L.push(`    case H.L{+ws, +c, +ok1}:`);
  L.push(`      (+h => (g1(h), +env => +henv => ag => lq => ev1(h, env, henv, ag, lq)), (both_new(st, H.Wire{"_t" ++ Nat.show(c), n, ea, a}, ws, c, 1n+c, ok1, b1), ok => +env => +henv => ag => lq => ${evf(`"_t" ++ Nat.show(c)`, `Both.fst({S.get(env, "_t" ++ Nat.show(c)) == HS.eval(henv, a) : B.Bits}, Agree(ws, env, henv), ag)`)}))`);
  L.push(``);
  L.push(`# ${kind}: the operand's lowered expression, named`);
  L.push(`def ${kind}_named(${params}, +n: Nat, +a: H.W, +st: H.L, ea: I.Expr, +s1: H.L, g1: Good(s1), +b1: Both<Mono(st, s1), Ext(L.ws(st), L.ws(s1))>, ev1: EvalEq(a, ea, s1)) -> Res(${hw}, st, ${go}H.name_of(ea, n, a, s1))):`);
  L.push(`  match ea:`);
  for (const [c, k] of exprs) {
    const vs = Array.from({ length: k }, (_, i) => `+f${i}`);
    const vt = Array.from({ length: k }, (_, i) => `f${i}`);
    L.push(`    case I.${c}{${vs.join(", ")}}:`);
    if (c === "Read") {
      L.push(`      (g1, (b1, ok => +env => +henv => ag => lq => ${evf(`f0`, `ev1(ok, env, henv, ag, lq)`)}))`);
    } else {
      L.push(`      ${kind}_fresh(${args}, n, a, st, I.${c}{${vt.join(", ")}}, s1, g1, b1, ev1)`);
    }
  }
  L.push(``);
  L.push(`def ${kind}_case(${params}, +n: Nat, +a: H.W, +st: H.L, r: H.Lo, h: Res(a, st, r)) -> Res(${hw}, st, ${top}):`);
  L.push(`  match r:`);
  L.push(`    case H.Lo{ea, +s1}:`);
  L.push(`      (g1, rest) = h`);
  L.push(`      (+b1, ev1) = rest`);
  L.push(`      ${kind}_named(${args}, n, a, st, ea, s1, g1, b1, ev1)`);
  return L.join("\n");
}

const body = `# Cases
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

${named("slice")}

${named("sext")}

# a name met again: its first wire holds the value, and the same wire
def name_again(+x: String, +a: H.W, +src: H.W, +st: H.L, g: Good(st), ef: {H.find_src(st, x) == Some{src} : Maybe<&2, H.W>}) -> Res(H.Name{x, a}, st, H.Lo{I.Read{x}, H.again(a, src, st)}):
  match st:
    case H.L{+ws, +c, +ok0}:
      (h => g(Q.and_true.l(ok0, H.same(a, src), h)), (Both{mono_again(ok0, H.same(a, src)), ext_refl(ws)}, +ok => +env => +henv => ag => lq => name_again.ev(x, a, src, ws, env, henv, ef, ag, Q.same_sound(a, src, Q.and_true.r(ok0, H.same(a, src), ok)))))

def name_again.ev(+x: String, +a: H.W, +src: H.W, +ws: List<&2, H.Wire>, +env: S.Env, +henv: S.Env, ef: {H.find_src.go(ws, x) == Some{src} : Maybe<&2, H.W>}, ag: Agree(ws, env, henv), es: {a == src : H.W}) -> {S.get(env, x) == HS.eval(henv, a) : B.Bits}:
  %Equal.sym(H.W, a, src, es) : {S.get(env, x) == HS.eval(henv, _) : B.Bits}
  find_agree(ws, x, src, env, henv, ef, ag)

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
`;

const p = "hdl/proof/lower.bend";
let s = readFileSync(p, "utf8");
const a = s.indexOf("# Cases\n");
if (a >= 0) {
  const b = s.indexOf("# end of cases\n");
  s = s.slice(0, a) + body + s.slice(b + "# end of cases\n".length);
} else {
  s = s.trimEnd() + "\n\n" + body;
}
writeFileSync(p, s);
