// tools/gen/lc4_multi_proof.ts: writes testbeds/lc4/multi/PROOF.bend.
//
//   bun tools/gen/lc4_multi_proof.ts
//
// The proof goes through hdl/hw/refine.bend's implements_rel. The relation
// (Rel): the chip's PC, NZP bits and register file hold the machine's, its
// phase bit (exec) is whether the spec has fetched, and its instruction
// register holds some word ir, which once fetched is the word at the PC.
//
// A cycle splits on the phase. In FETCH: on gwe and rst, then (a FETCH
// shown) on the bench's instruction's bits and on whether it is the word
// at the PC (the spec stops if not; if so, the instruction register now
// holds it: lemmas.bend's eq_sound). In EXECUTE: on rst and gwe; a retired
// cycle rewrites the spec's word at the PC to ir, then splits ir on the
// opcode and sub-opcode bits the decoder reads, as the single-cycle proof
// does (tools/gen/lc4_proof.ts), with the NZP bits for a branch, the PC's
// bits for JSR, and for LDR whether the bench's load data is the word at
// the address, then its bits.
//
// ONLY=0001,0110 (debugging) emits only those opcodes' cases, ?TODO elsewhere.

import { writeFileSync } from "fs";

const only = process.env.ONLY ? new Set(process.env.ONLY.split(",")) : null;
const B = (x: number) => (x ? "True{}" : "False{}");
const word = (xs: string[]) => xs.reduceRight((acc, x) => `WCon{${x}, ${acc}}`, "WNil{}");
const bits = (p: string, n: number) => Array.from({ length: n }, (_, k) => `${p}${k}`);
const ind = (n: number) => "  ".repeat(n);

const irW = word(bits("b", 16));
const MM = "L.Machine{pc, nzp, priv, rf, mem}";
const mget = "M.get(16n, 16n, pc, mem)";
const state = "+pc: Word(16n), +nzp: Word(3n), +priv: Bool, +rf: M.Mem<16n>, +mem: M.Mem<16n>, +insn: Word(16n), +ld: Word(16n), +sw: Word(8n)";
const stateArgs = "pc, nzp, priv, rf, mem, insn, ld, sw";

const splits: Record<string, string[][]> = {
  "0000": [["b11", "b10", "b9"]],
  "0001": [["b5"], ["b4", "b3"]],
  "0010": [["b8", "b7"]],
  "0100": [["b11"]],
  "0101": [["b5"], ["b4", "b3"]],
  "1010": [["b5", "b4"]],
  "1100": [["b11"]],
};
const invalid = new Set(["0011", "1011", "1110"]);

const out: string[] = [];
const emit = (d: number, s: string) => out.push(ind(d) + s);
const defs: string[] = [];
let caseN = 0;

// a retired cycle the spec steps: the record agrees, and the registers
// stand for the next machine, nothing fetched, ir still w
const okRetire = (w: string) => `({==}, (${w}, ({==}, Unit{})))`;

function leaf(d: number, op: string, path: Record<string, number>) {
  if (only && !only.has(op)) {
    emit(d, "?TODO");
    return;
  }
  const fixed: Record<string, number> = { ...path };
  op.split("").forEach((c, j) => (fixed["b" + (15 - j)] = +c));
  const free = bits("b", 16).filter((b) => !(b in fixed));
  const w = word(bits("b", 16).map((b) => (b in fixed ? B(fixed[b]) : b)));
  const fp = free.map((b) => `+${b}: Bool, `).join("");
  const fa = free.map((b) => `${b}, `).join("");
  const n = caseN++;
  emit(d, `case${n}(g, ${fa}${stateArgs}, ok)`);
  const desc = `opcode ${op}` + Object.entries(path).map(([k, v]) => ` ${k}=${v}`).join("");
  const goal = `GoalE(${w}, ${MM}, ${w}, g, insn, ld, sw)`;
  const L: string[] = [];
  const e = (k: number, t: string) => L.push(ind(k) + t);
  e(0, `# ${desc}: an EXECUTE cycle, rst low`);
  e(0, `def case${n}(g: Bool, ${fp}${state}, +ok: {${w} == ${mget} : Word(16n)}) ->`);
  e(1, `${goal}:`);
  e(1, "match g:");
  e(2, "case False{}:");
  e(3, `(${w}, ({==}, ok))`);
  e(2, "case True{}:");
  if (invalid.has(op)) {
    e(3, "Unit{}");
  } else if (op === "0000") {
    e(3, "match nzp:");
    for (let v = 0; v < 8; v++) {
      const nz = word([v & 1, (v >> 1) & 1, (v >> 2) & 1].map(B));
      e(4, `case ${nz}:`);
      e(5, okRetire(w));
    }
  } else if (op === "0100" && path["b11"] === 1) {
    const pw = word(bits("p", 16));
    e(3, "match pc:");
    e(4, `case ${pw}:`);
    e(5, okRetire(w));
  } else if (op === "0110") {
    e(3, `ldr${n}(Lab.load_ok(ins_of(${w}), ${MM}, ld), ${fa}${stateArgs})`);
  } else {
    e(3, okRetire(w));
  }
  if (op === "0110") {
    const D: string[] = [];
    D.push(`# ${desc}: LDR, the bench's load data checked (h)`);
    D.push(`def ldr${n}(h: Bool, ${fp}${state}) ->`);
    D.push(`  GoalL(Lab.step.load(h, ins_of(${w}), ${MM}, ${w}, ld), ${MM}, ${w}, insn, ld, sw):`);
    D.push("  match h:");
    D.push("    case True{}:");
    D.push("      match ld:");
    D.push(`        case ${word(bits("l", 16))}:`);
    D.push(`          ${okRetire(w)}`);
    D.push("    case False{}:");
    D.push("      Unit{}");
    defs.push(D.join("\n"));
  }
  defs.push(L.join("\n"));
}

function split(d: number, op: string, levels: string[][], path: Record<string, number>) {
  if (levels.length === 0) return leaf(d, op, path);
  const vars = levels[0];
  emit(d, `match ${vars.join(" ")}:`);
  for (let v = 0; v < 1 << vars.length; v++) {
    const vals = vars.map((_, j) => (v >> (vars.length - 1 - j)) & 1);
    emit(d + 1, `case ${vals.map(B).join(" ")}:`);
    const p = { ...path };
    vars.forEach((x, j) => (p[x] = vals[j]));
    if ((op === "0001" || op === "0101") && vars[0] === "b5" && vals[0] === 1) leaf(d + 2, op, p);
    else split(d + 2, op, levels.slice(1), p);
  }
}

emit(0, `# an EXECUTE cycle with rst low, by the bits of the instruction register`);
emit(0, `def by_bits(g: Bool, ${bits("b", 16).reverse().map((b) => `${b}: Bool`).join(", ")}, ${state}, +ok: {${irW} == ${mget} : Word(16n)}) ->`);
emit(1, `GoalE(${irW}, ${MM}, ${irW}, g, insn, ld, sw):`);
emit(1, "match b15 b14 b13 b12:");
for (let o = 0; o < 16; o++) {
  const op = o.toString(2).padStart(4, "0");
  emit(2, `case ${op.split("").map((c) => B(+c)).join(" ")}:`);
  split(3, op, splits[op] ?? [], {});
}

const head = `# testbeds/lc4/multi/PROOF.bend: GENERATED by tools/gen/lc4_multi_proof.ts; do
# not edit.
#
# implements_lc4_if_compiled, by hdl/hw/refine.bend's implements_rel. The
# relation (Rel): the chip's PC, NZP bits and register file hold the
# machine's, its phase bit is whether the spec has fetched, and its
# instruction register holds some word, which once fetched is the word at
# the PC. A cycle splits on the phase. In FETCH: on gwe and rst, then on the
# bench's instruction's bits and whether it is the word at the PC. In
# EXECUTE: on rst and gwe; a retired cycle rewrites the spec's word at the
# PC to the instruction register's, then splits it on the opcode and
# sub-opcode bits the decoder reads, on the NZP bits for a branch, the PC's
# bits for JSR, and for LDR on whether the bench's load data is the word at
# the address, then its bits. In every case the hw semantics and the spec
# compute the same record and registers standing for the same machine.

import Base
import ../../../hdl/bits.bend as W
import ../../../hdl/mem.bend as M
import ../../../hdl/lemmas.bend as Lm
import ../../../hdl/core/bits.bend as B
import ../../../hdl/core/sem.bend as S
import ../../../hdl/hw/sem.bend as HS
import ../../../hdl/hw/refine.bend as R
import ../../../hdl/spec/implements.bend as Spec
import ../isa/spec.bend as L
import ../lab.bend as Lab
import ./design.bend as Chip
import ./LAWS.bend as Laws

# the chip's registers and register file: the machine m's PC, NZP bits and
# registers, the phase f (exec), and the instruction register ir
def regs(+m: L.Machine, f: Bool, +ir: Word(16n)) -> S.Env:
  match m:
    case L.Machine{pc, nzp, _, rf, _}:
      S.append(S.ECon{"pc", B.BV{16n, pc}, S.ECon{"nzp", B.BV{3n, nzp}, S.ECon{"exec", B.bit(f), S.ECon{"ir", B.BV{16n, ir}, S.ENil{}}}}}, S.EMem{"rf", 16n, 3n, rf, S.ENil{}})

# once fetched, the instruction register holds the word at the PC
def IrOk(f: Bool, +ir: Word(16n), +m: L.Machine) -> Data:
  match f:
    case False{}:
      Unit
    case True{}:
      {ir == M.get(16n, 16n, Lab.Machine.pc(m), Lab.Machine.mem(m)) : Word(16n)}

def Rel.go(+env: S.Env, +m: L.Machine, +f: Bool) -> Type:
  &ir: Word(16n) -> ({env == regs(m, f, ir) : S.Env} & IrOk(f, ir, m))

# the registers env stand for the spec state s
def Rel(+env: S.Env, +s: Lab.MState) -> Type:
  match s:
    case Lab.MState{m, f}:
      Rel.go(env, m, f)

def ins_of.go(m: Maybe<&2, L.Insn>) -> L.Insn:
  match m:
    case Some{i}:
      i
    case None{}:
      L.RTI{}

# the instruction insn holds (RTI if none)
def ins_of(+insn: Word(16n)) -> L.Insn:
  ins_of.go(L.decode(insn))

# the cycle from registers env, spec state s, with inputs i
def Goal(+env: S.Env, +s: Lab.MState, +i: Lab.In) -> Type:
  R.RCycleOf(~Lab.MState, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.mstep, ~Lab.mview, ~Rel, ~Chip.design(), env, s, i)

# the values the cycle reads, from registers env with inputs i
def env_of(+env: S.Env, +i: Lab.In) -> S.Env:
  HS.now(Chip.design(), env, Lab.to_env(i))

# a cycle with rst low and gwe g in EXECUTE, the spec executing the word w
def GoalE(+w: Word(16n), +m: L.Machine, +ir: Word(16n), +g: Bool, +insn: Word(16n), +ld: Word(16n), +sw: Word(8n)) -> Type:
  R.RCycle(~Lab.MState, ~Lab.Obs, ~Rel, Lab.mview(Spec.bench.env(HS.shown(Chip.design(), env_of(regs(m, True{}, ir), Lab.In{False{}, g, insn, ld, sw})))), Lab.mstep.exec(w, m, ld), HS.next(Chip.design(), env_of(regs(m, True{}, ir), Lab.In{False{}, g, insn, ld, sw}), regs(m, True{}, ir)), Lab.MState{m, True{}})

# a retired LDR, the spec stepping by r
def GoalL(+r: Spec.Step<L.Machine, Lab.Obs>, +m: L.Machine, +ir: Word(16n), +insn: Word(16n), +ld: Word(16n), +sw: Word(8n)) -> Type:
  R.RCycle(~Lab.MState, ~Lab.Obs, ~Rel, Lab.mview(Spec.bench.env(HS.shown(Chip.design(), env_of(regs(m, True{}, ir), Lab.In{False{}, True{}, insn, ld, sw})))), Lab.mstep.lift(r), HS.next(Chip.design(), env_of(regs(m, True{}, ir), Lab.In{False{}, True{}, insn, ld, sw}), regs(m, True{}, ir)), Lab.MState{m, True{}})

# a FETCH cycle with gwe high and rst low, the bench's word w checked (h)
def GoalF(h: Bool, +m: L.Machine, +ir: Word(16n), +w: Word(16n), +ld: Word(16n), +sw: Word(8n)) -> Type:
  R.RCycle(~Lab.MState, ~Lab.Obs, ~Rel, Lab.mview(Spec.bench.env(HS.shown(Chip.design(), env_of(regs(m, False{}, ir), Lab.In{False{}, True{}, w, ld, sw})))), Lab.mstep.fetch(h, m), HS.next(Chip.design(), env_of(regs(m, False{}, ir), Lab.In{False{}, True{}, w, ld, sw}), regs(m, False{}, ir)), Lab.MState{m, False{}})
`;

const fetchDef = `
# a FETCH, the bench's word checked (h): if it is the word at the PC, the
# instruction register now holds it
def fetch_go(h: Bool, ${bits("b", 16).map((b) => `+${b}: Bool`).join(", ")}, +pc: Word(16n), +nzp: Word(3n), +priv: Bool, +rf: M.Mem<16n>, +mem: M.Mem<16n>, +ir: Word(16n), +ld: Word(16n), +sw: Word(8n), eh: {W.eq(16n, ${irW}, ${mget}) == h : Bool}) ->
  GoalF(h, ${MM}, ir, ${irW}, ld, sw):
  match h:
    case True{}:
      ({==}, (${irW}, ({==}, Lm.eq_sound(16n, ${irW}, ${mget}, eh))))
    case False{}:
      Unit{}

# a FETCH cycle
def fetch_c(+m: L.Machine, +ir: Word(16n), +i: Lab.In) -> Goal(regs(m, False{}, ir), Lab.MState{m, False{}}, i):
  match m i:
    case L.Machine{+pc, +nzp, +priv, +rf, +mem} Lab.In{r, g, insn, +ld, +sw}:
      match r g:
        case True{} False{}:
          (ir, ({==}, Unit{}))
        case False{} False{}:
          (ir, ({==}, Unit{}))
        case True{} True{}:
          ({==}, (ir, ({==}, Unit{})))
        case False{} True{}:
          match insn:
            case ${irW}:
              fetch_go(W.eq(16n, ${irW}, ${mget}), ${bits("b", 16).join(", ")}, pc, nzp, priv, rf, mem, ir, ld, sw, {==})

# an EXECUTE cycle with rst low: the spec executes the word at the PC,
# which the instruction register holds
def exec_r(g: Bool, +pc: Word(16n), +nzp: Word(3n), +priv: Bool, +rf: M.Mem<16n>, +mem: M.Mem<16n>, +ir: Word(16n), +insn: Word(16n), +ld: Word(16n), +sw: Word(8n), +ok: {ir == ${mget} : Word(16n)}) ->
  GoalE(${mget}, ${MM}, ir, g, insn, ld, sw):
  %ok : GoalE(_, ${MM}, ir, g, insn, ld, sw)
  exec_bits(g, pc, nzp, priv, rf, mem, ir, insn, ld, sw, ok)

# an EXECUTE cycle
def exec_c(+m: L.Machine, +ir: Word(16n), +i: Lab.In, +ok: IrOk(True{}, ir, m)) -> Goal(regs(m, True{}, ir), Lab.MState{m, True{}}, i):
  match m i:
    case L.Machine{+pc, +nzp, +priv, +rf, +mem} Lab.In{r, g, insn, +ld, +sw}:
      match r:
        case True{}:
          match g:
            case False{}:
              (ir, ({==}, ok))
            case True{}:
              ({==}, (ir, ({==}, Unit{})))
        case False{}:
          exec_r(g, pc, nzp, priv, rf, mem, ir, insn, ld, sw, ok)

def phase(f: Bool, +m: L.Machine, +ir: Word(16n), +i: Lab.In, +ok: IrOk(f, ir, m)) -> Goal(regs(m, f, ir), Lab.MState{m, f}, i):
  match f:
    case False{}:
      fetch_c(m, ir, i)
    case True{}:
      exec_c(m, ir, i, ok)

def cycle.eq(+env: S.Env, +m: L.Machine, +f: Bool, +i: Lab.In, +ir: Word(16n), r: {env == regs(m, f, ir) : S.Env} & IrOk(f, ir, m)) -> Goal(env, Lab.MState{m, f}, i):
  (e, ok) = r
  %Equal.sym(S.Env, env, regs(m, f, ir), e) : Goal(_, Lab.MState{m, f}, i)
  phase(f, m, ir, i, ok)

def cycle.go(+env: S.Env, +m: L.Machine, +f: Bool, +i: Lab.In, h: Rel.go(env, m, f)) -> Goal(env, Lab.MState{m, f}, i):
  (ir, r) = h
  cycle.eq(env, m, f, i, ir, r)

# a cycle, from registers standing for s
def cycle(+env: S.Env, +s: Lab.MState, +i: Lab.In, h: Rel(env, s)) -> Goal(env, s, i):
  match s:
    case Lab.MState{m, f}:
      cycle.go(env, m, f, i, h)

def Laws.lc4_multi_ok():
  {==}

def Laws.implements_lc4_if_compiled(mem, hc):
  R.implements_rel(~Lab.MState, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.mstep, ~Lab.mview, ~Rel, ~Chip.design(), ~cycle, Lab.mboot(mem), (W.of_nat(16n, 0n), ({==}, Unit{})), hc)
`;

const execBits = `
# an EXECUTE cycle with rst low, the instruction register split into its bits
def exec_bits(g: Bool, +pc: Word(16n), +nzp: Word(3n), +priv: Bool, +rf: M.Mem<16n>, +mem: M.Mem<16n>, +ir: Word(16n), +insn: Word(16n), +ld: Word(16n), +sw: Word(8n), +ok: {ir == ${mget} : Word(16n)}) ->
  GoalE(ir, ${MM}, ir, g, insn, ld, sw):
  match ir:
    case ${irW}:
      by_bits(g, ${bits("b", 16).reverse().join(", ")}, ${stateArgs}, ok)
`;

writeFileSync("testbeds/lc4/multi/PROOF.bend", [head, defs.join("\n\n"), "", out.join("\n"), execBits, fetchDef].join("\n"));
