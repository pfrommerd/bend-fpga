// tools/gen/defsort.ts: reorders a Bend file's paragraphs so every def comes
// after the defs (and types) of the same file it uses. Bend checks defs in
// file order, so a helper must precede its callers, and a type its
// constructors' uses.
//
//   bun tools/gen/defsort.ts file.bend [...]
//
// A paragraph is a run of non-blank lines. The prologue (up to the last
// import) stays on top; comment-only paragraphs travel with the def after
// them. A def uses another when it calls it (f(..)), passes it as a template
// (~f), or names one of its types or constructors. The sort is stable: a def
// moves only as far up as it must.

import { readFileSync, writeFileSync } from "fs";

for (const path of process.argv.slice(2)) {
  const text = readFileSync(path, "utf8");
  const paras = text.replace(/\n+$/, "").split(/\n\s*\n/);
  type P = { text: string; name: string | null; isType: boolean; body: string };
  const ps: P[] = paras.map((t) => {
    const m = t.match(/^(?:@unsafe\s+)?(def|type|law)\s+([A-Za-z_][\w.]*)/m);
    const body = t.replace(/^\s*#.*$/gm, "").replace(/"(?:[^"\\]|\\.)*"/g, '""');
    return { text: t, name: m ? m[2] : null, isType: !!m && m[1] === "type", body };
  });
  let pro = 0;
  ps.forEach((p, i) => {
    if (/^import /m.test(p.text)) pro = i + 1;
  });
  const head = ps.splice(0, pro);
  const prologue = head.filter((p) => !p.name);
  ps.unshift(...head.filter((p) => p.name));
  const groups: P[][] = [];
  let pending: P[] = [];
  for (const p of ps) {
    pending.push(p);
    if (p.name) {
      groups.push(pending);
      pending = [];
    }
  }
  const tail = pending;
  const defs = new Map<string, number>();
  const types = new Map<string, number>(); // type and constructor names
  groups.forEach((g, i) => {
    const me = g[g.length - 1];
    if (me.isType) {
      types.set(me.name!, i);
      for (const c of me.body.matchAll(/^\s+([A-Za-z_]\w*)\{/gm)) types.set(c[1], i);
    } else defs.set(me.name!, i);
  });
  const deps = groups.map((g, i) => {
    const d = new Set<number>();
    const me = g[g.length - 1];
    if (me.isType) return d; // types may name anything
    for (const m of me.body.matchAll(/(~?)([A-Za-z_][\w.]*)(\(?)/g)) {
      const [, tilde, name, paren] = m;
      const j = (tilde || paren) && defs.has(name) ? defs.get(name) : types.get(name);
      if (j !== undefined && j !== i) d.add(j);
    }
    return d;
  });
  const out: number[] = [];
  const state = new Array(groups.length).fill(0);
  const visit = (i: number) => {
    if (state[i] !== 0) return; // done, or a cycle (leave it)
    state[i] = 1;
    for (const j of [...deps[i]].sort((a, b) => a - b)) visit(j);
    state[i] = 2;
    out.push(i);
  };
  for (let i = 0; i < groups.length; i++) visit(i);
  const result = prologue
    .map((p) => p.text)
    .concat(out.flatMap((i) => groups[i].map((p) => p.text)))
    .concat(tail.map((p) => p.text));
  writeFileSync(path, result.join("\n\n") + "\n");
}
