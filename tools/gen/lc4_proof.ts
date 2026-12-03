// tools/gen/lc4_proof.ts: writes the PROOF.bend of an LC4 chip under
// testbeds/lc4 that runs one instruction per shown cycle (lc4_single).
//
//   bun tools/gen/lc4_proof.ts <chip-dir>     (e.g. testbeds/lc4/single)
//
// The proof goes through hdl/hw/refine.bend's implements: the chip's PC,
// NZP bits and register file hold the machine's (regs), and what is left is
// one cycle, by computation on the hw semantics (hdl/hw/sem.bend).
//
// A cycle first splits the instruction the bench drives on its opcode and
// the sub-opcode bits the decoder reads (so the chip's muxes all compute:
// on an unknown opcode its terms explode); each such case is its own def,
// which splits on gwe and rst, then on whether the instruction is the word
// at the PC (if not, the spec stops and claims nothing more), then on the
// NZP bits for a branch (they pick its target), the PC's bits for JSR (it
// reads PC[15]), and for LDR on whether the bench's load data is the word
// at the address (and then on its bits: the chip reads the bench's word
// bit by bit). In every case the hw semantics and the spec compute the
// same record and the same next machine.
//
// ONLY=0001,0110 (debugging) emits only those opcodes' cases, ?TODO elsewhere.

import { writeFileSync } from "fs";

const dir = process.argv[2] ?? "testbeds/lc4/single";
const only = process.env.ONLY ? new Set(process.env.ONLY.split(",")) : null;
const B = (x: number) => (x ? "True{}" : "False{}");
const word = (xs: string[]) => xs.reduceRight((acc, x) => `WCon{${x}, ${acc}}`, "WNil{}");
const bits = (p: string, n: number) => Array.from({ length: n }, (_, k) => `${p}${k}`);
const ind = (n: number) => "  ".repeat(n);

const insnW = word(bits("b", 16));
const MM = "L.Machine{pc, nzp, priv, rf, mem}";
const state = "+ld: Word(16n), +sw: Word(8n), +pc: Word(16n), +nzp: Word(3n), +priv: Bool, +rf: M.Mem<16n>, +mem: M.Mem<16n>";
const stateArgs = "ld, sw, pc, nzp, priv, rf, mem";
const shownIn = (w: string) => `Lab.In{False{}, True{}, ${w}, ld, sw}`;

// the bits to split under each opcode (b15 b14 b13 b12), in order
const splits: Record<string, string[][]> = {
  "0000": [["b11", "b10", "b9"]], // BR: n z p (and the NZP bits, in the case)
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

const mach = (pc: string, nzp: string) => `L.Machine{${pc}, ${nzp}, priv, rf, mem}`;
// a shown cycle that the spec steps
const ok = "({==}, ({==}, Unit{}))";

// a case: the defs proving a cycle whose instruction has the bits fixed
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
  emit(d, `case${n}(g, r, ${fa}${stateArgs})`);
  const desc = `opcode ${op}` + Object.entries(path).map(([k, v]) => ` ${k}=${v}`).join("");
  const L: string[] = [];
  const e = (k: number, t: string) => L.push(ind(k) + t);
  // the shown cycle, after the fetch check h
  e(0, `# ${desc}: a shown cycle, the bench's instruction checked (h)`);
  e(0, `def fetch${n}(h: Bool, ${fp}${state}) ->`);
  e(1, `GoalR(Lab.step.fetch(h, ${MM}, ${w}, ld), ${MM}, ${shownIn(w)}):`);
  e(1, "match h:");
  e(2, "case False{}:");
  e(3, "Unit{}");
  e(2, "case True{}:");
  if (invalid.has(op)) {
    e(3, "Unit{}");
  } else if (op === "0000") {
    e(3, "match nzp:");
    for (let v = 0; v < 8; v++) {
      const nz = word([v & 1, (v >> 1) & 1, (v >> 2) & 1].map(B));
      e(4, `case ${nz}:`);
      e(5, ok);
    }
  } else if (op === "0100" && path["b11"] === 1) {
    const pw = word(bits("p", 16));
    e(3, "match pc:");
    e(4, `case ${pw}:`);
    e(5, ok);
  } else if (op === "0110") {
    e(3, `ldr${n}(Lab.load_ok(ins_of(${w}), ${MM}, ld), ${fa}${stateArgs})`);
  } else {
    e(3, ok);
  }
  if (op === "0110") {
    const D: string[] = [];
    D.push(`# ${desc}: LDR, the bench's load data checked (h)`);
    D.push(`def ldr${n}(h: Bool, ${fp}${state}) ->`);
    D.push(`  GoalR(Lab.step.load(h, ins_of(${w}), ${MM}, ${w}, ld), ${MM}, ${shownIn(w)}):`);
    D.push("  match h:");
    D.push("    case True{}:");
    D.push("      match ld:");
    D.push(`        case ${word(bits("l", 16))}:`);
    D.push(`          ${ok}`);
    D.push("    case False{}:");
    D.push("      Unit{}");
    defs.push(D.join("\n"));
  }
  defs.push(L.join("\n"));
  // the whole cycle
  const C: string[] = [];
  C.push(`# ${desc}: a cycle`);
  C.push(`def case${n}(g: Bool, r: Bool, ${fp}${state}) ->`);
  C.push(`  Goal(${MM}, Lab.In{r, g, ${w}, ld, sw}):`);
  C.push("  match g r:");
  C.push("    case False{} _:");
  C.push("      ({==}, Unit{})");
  C.push("    case True{} True{}:");
  C.push(`      ${ok}`);
  C.push("    case True{} False{}:");
  C.push(`      fetch${n}(W.eq(16n, ${w}, M.get(16n, 16n, pc, mem)), ${fa}${stateArgs})`);
  defs.push(C.join("\n"));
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

// by_bits: the dispatch on the instruction's bits
emit(0, `# a cycle, by the bits of the bench's instruction`);
emit(0, `def by_bits(g: Bool, r: Bool, ${bits("b", 16).reverse().map((b) => `${b}: Bool`).join(", ")}, ${state}) ->`);
emit(1, `Goal(${MM}, Lab.In{r, g, ${insnW}, ld, sw}):`);
emit(1, "match b15 b14 b13 b12:");
for (let o = 0; o < 16; o++) {
  const op = o.toString(2).padStart(4, "0");
  emit(2, `case ${op.split("").map((c) => B(+c)).join(" ")}:`);
  split(3, op, splits[op] ?? [], {});
}

const head = `# ${dir}/PROOF.bend: GENERATED by tools/gen/lc4_proof.ts; do not edit.
#
# implements_lc4_if_compiled, by hdl/hw/refine.bend's implements: the
# chip's PC, NZP bits and register file hold the machine's (regs). What is
# left is one cycle, on the hw semantics: it splits on the opcode and
# sub-opcode bits of the bench's instruction, on gwe and rst, on whether
# the instruction is the word at the PC, on the NZP bits for a branch, the
# PC's bits for JSR, and for LDR on whether the bench's load data is the
# word at the address (then on its bits: the chip reads the bench's word
# bit by bit). In every case the hw semantics and the spec compute the
# same record and the same next machine.

import Base
import ../../../hdl/bits.bend as W
import ../../../hdl/mem.bend as M
import ../../../hdl/core/bits.bend as B
import ../../../hdl/core/sem.bend as S
import ../../../hdl/hw/sem.bend as HS
import ../../../hdl/hw/refine.bend as R
import ../../../hdl/spec/implements.bend as Spec
import ../isa/spec.bend as L
import ../lab.bend as Lab
import ./design.bend as Chip
import ./LAWS.bend as Laws

# the chip's registers and register file holding the machine m's PC, NZP
# bits and registers
def regs(+m: L.Machine) -> S.Env:
  match m:
    case L.Machine{pc, nzp, _, rf, _}:
      S.append(S.ECon{"pc", B.BV{16n, pc}, S.ECon{"nzp", B.BV{3n, nzp}, S.ENil{}}}, S.EMem{"rf", 16n, 3n, rf, S.ENil{}})

# nothing more needs to hold of the machine
def inv(+m: L.Machine) -> Type:
  Unit

def ins_of.go(m: Maybe<&2, L.Insn>) -> L.Insn:
  match m:
    case Some{i}:
      i
    case None{}:
      L.RTI{}

# the instruction insn holds (RTI if none)
def ins_of(+insn: Word(16n)) -> L.Insn:
  ins_of.go(L.decode(insn))

# the cycle from machine m with inputs i
def Goal(+m: L.Machine, +i: Lab.In) -> Type:
  R.CycleOf(~L.Machine, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.step, ~Lab.view, ~regs, ~inv, ~Chip.design(), m, i)

# the values the cycle reads
def env_of(+m: L.Machine, +i: Lab.In) -> S.Env:
  HS.now(Chip.design(), regs(m), Lab.to_env(i))

# the cycle from machine m with inputs i, the spec stepping by r
def GoalR(+r: Spec.Step<L.Machine, Lab.Obs>, +m: L.Machine, +i: Lab.In) -> Type:
  R.Cycle(~L.Machine, ~Lab.Obs, ~regs, ~inv, Lab.view(Spec.bench.env(HS.shown(Chip.design(), env_of(m, i)))), r, HS.next(Chip.design(), env_of(m, i), regs(m)), m)
`;

const tail = `
# a cycle, the bench's instruction split into its bits
def cycle(+m: L.Machine, +i: Lab.In, h: inv(m)) -> Goal(m, i):
  match m i:
    case L.Machine{pc, nzp, priv, rf, mem} Lab.In{r, g, insn, ld, sw}:
      match insn:
        case ${insnW}:
          by_bits(g, r, ${bits("b", 16).reverse().join(", ")}, ${stateArgs})

def Laws.lc4_ok():
  {==}

def Laws.implements_lc4_if_compiled(mem, hc):
  R.implements(~L.Machine, ~Lab.In, ~Lab.Obs, ~Lab.to_env, ~Lab.step, ~Lab.view, ~regs, ~inv, ~Chip.design(), ~cycle, Lab.boot(mem), {==}, Unit{}, hc)
`;

writeFileSync(`${dir}/PROOF.bend`, [head, defs.join("\n\n"), "", out.join("\n"), tail].join("\n"));
