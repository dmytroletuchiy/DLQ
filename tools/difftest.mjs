// Differential test: the engine against the verified reference evaluator in Lean.
//
//   node tools/difftest.mjs [--count N] [--seed S] [--mode strat|stable|both]
//                           [--dlq path] [--ref path] [--keep dir]
//
// Generates random programs of the language the reference covers — Datalog
// with negation (`~[ atom ]` over bound variables) — writes each one as DLQ
// text for the engine and as JSON for `dlqref`, runs both, and compares the
// models fact by fact:
//   strat:  stratified programs; the engine's computed model against M¬(S)
//           (`Ref.stratExec_spec`);
//   stable: any negation, cycles too; the engine's `--stable` models against
//           all stable models (`Ref.stableExec_spec`).
// A mismatch prints the program and both answers, and the exit code is 1.

import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, mkdirSync, existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const exe = process.platform === 'win32' ? '.exe' : '';
const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => {
  if (a.startsWith('--')) acc.push([a.slice(2), all[i + 1]]);
  return acc;
}, []));
const count = Number(args.count ?? 200);
const seed0 = Number(args.seed ?? 1);
const modes = (args.mode ?? 'both') === 'both' ? ['strat', 'stable'] : [args.mode];
const dlq = resolve(args.dlq ?? join(root, 'target', 'release', 'dlq' + exe));
const ref = resolve(args.ref ?? join(root, 'lean', '.lake', 'build', 'bin', 'dlqref' + exe));
for (const p of [dlq, ref]) if (!existsSync(p)) { console.error(`missing ${p}`); process.exit(2); }
const work = mkdtempSync(join(tmpdir(), 'dlq-difftest-'));

// ---- a seeded generator ----

function rng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function generate(seed, mode) {
  const r = rng(seed);
  const pick = (xs) => xs[Math.floor(r() * xs.length)];
  const chance = (p) => r() < p;
  const small = mode === 'stable';
  const consts = small ? ['a', 'b'] : ['a', 'b', 'c'];
  const ext = [{ name: 'e', arity: 2 }, { name: 'f', arity: 1 }];
  const idb = small
    ? [{ name: 'p', arity: 1 }, { name: 'q', arity: 1 }, { name: 's', arity: 1 }]
    : [{ name: 'p', arity: 1 }, { name: 'q', arity: 1 }, { name: 'r', arity: 2 }, { name: 's', arity: 1 }];
  const level = { e: 0, f: 0 };
  for (const p of idb) level[p.name] = 1 + Math.floor(r() * 3);

  const tuples = (arity) => arity === 1 ? consts.map((c) => [c]) : consts.flatMap((a) => consts.map((b) => [a, b]));
  const facts = [];
  for (const p of ext) for (const t of tuples(p.arity)) if (chance(0.45)) facts.push({ p: p.name, a: t });

  const rules = [];
  const nRules = small ? 1 + Math.floor(r() * 3) : 1 + Math.floor(r() * 5);
  for (let k = 0; k < nRules; k++) {
    const head = pick(idb);
    const lv = level[head.name];
    const allowPos = [...ext, ...idb].filter((p) => mode === 'stable' || level[p.name] <= lv);
    const allowNeg = [...ext, ...idb].filter((p) => mode === 'stable' || level[p.name] < lv);
    const vars = ['X', 'Y', 'Z'];
    const body = [];
    const bound = new Set();
    const nPos = 1 + Math.floor(r() * 2);
    for (let i = 0; i < nPos; i++) {
      const p = pick(allowPos);
      const a = Array.from({ length: p.arity }, () => (chance(0.15) ? pick(consts) : pick(vars)));
      a.filter((x) => /^[A-Z]/.test(x)).forEach((x) => bound.add(x));
      body.push({ pos: { p: p.name, a } });
    }
    const boundVars = [...bound];
    const term = () => (boundVars.length && !chance(0.15) ? pick(boundVars) : pick(consts));
    const nNeg = Math.floor(r() * (small ? 2 : 3));
    for (let i = 0; i < nNeg && allowNeg.length; i++) {
      const p = pick(allowNeg);
      body.push({ neg: { p: p.name, a: Array.from({ length: p.arity }, term) } });
    }
    rules.push({ h: { p: head.name, a: Array.from({ length: head.arity }, term) }, b: body });
  }
  return { mode, facts, rules, levels: Object.fromEntries(idb.map((p) => [p.name, level[p.name]])), preds: [...ext, ...idb] };
}

// ---- the program twice: DLQ text and JSON ----

const arg = (x) => (/^[A-Z]/.test(x) ? x : `'${x}'`);
const atomText = ({ p, a }) => `${p}(${a.map(arg).join(', ')})`;

function dlqText(prog) {
  const decl = prog.preds.map((p) =>
    `    ${p.name}(${Array.from({ length: p.arity }, (_, i) => `c${i} string`).join(', ')})${['e', 'f'].includes(p.name) ? ' ext' : ''};`);
  const facts = prog.facts.map((f) => `    ${atomText(f)};`);
  const rules = prog.rules.map((r) =>
    `    ${atomText(r.h)} :- ${r.b.map((l) => (l.pos ? atomText(l.pos) : `~[ ${atomText(l.neg)} ]`)).join(', ')};`);
  return ['declare', ...decl, ...(facts.length ? ['facts', ...facts] : []), 'rules', ...rules, ''].join('\n');
}

const key = (p, a) => `${p}(${a.join(',')})`;
const factKeys = (prog) => prog.facts.map((f) => key(f.p, f.a));

function engine(prog, file) {
  const flags = prog.mode === 'stable' ? ['--json', '--stable', '--max-models', '100000', '--max-states', '10000000'] : ['--json'];
  const out = spawnSync(dlq, [...flags, file], { encoding: 'utf8' });
  if (!out.stdout) return { error: `engine: ${out.stderr || out.error}` };
  const j = JSON.parse(out.stdout);
  if (!j.ok) return { error: 'engine: ' + j.diagnostics.map((d) => d.message).join('; ') };
  const rows = (rels) => rels.flatMap((rel) => rel.rows.map((row) => key(rel.name, row.map(String))));
  if (prog.mode === 'strat') return { model: new Set(rows(j.relations)) };
  if (j.search && !j.search.complete) return { error: 'engine: search incomplete' };
  return { models: j.models.map((m) => new Set([...factKeys(prog), ...rows(m.relations)])) };
}

function reference(prog, file) {
  const out = spawnSync(ref, [file], { encoding: 'utf8' });
  const j = JSON.parse(out.stdout || '{}');
  if (!j.ok) return { error: 'reference: ' + (j.error ?? out.stderr) };
  const set = (m) => new Set(m.map(([p, a]) => key(p, a)));
  return prog.mode === 'strat' ? { model: set(j.model) } : { models: j.models.map(set) };
}

const show = (s) => [...s].sort().join(' ');
const sameSet = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
const modelsKey = (ms) => ms.map(show).sort();

// ---- run ----

let failures = 0;
let checked = 0;
let skipped = 0;
for (const mode of modes) {
  for (let i = 0; i < count; i++) {
    const seed = seed0 + i;
    const prog = generate(seed * 2 + (mode === 'stable' ? 1 : 0), mode);
    const base = join(work, `${mode}-${seed}`);
    writeFileSync(base + '.dlq', dlqText(prog));
    writeFileSync(base + '.json', JSON.stringify({ mode, facts: prog.facts, rules: prog.rules, levels: prog.levels }));
    const e = engine(prog, base + '.dlq');
    const f = reference(prog, base + '.json');
    let diff = null;
    if (e.error || f.error) {
      // the engine refuses some programs the reference accepts (and back):
      // only a disagreement on a program both evaluate counts
      if (e.error && f.error) { skipped++; continue; }
      diff = e.error ?? f.error;
    } else if (mode === 'strat') {
      if (!sameSet(e.model, f.model)) diff = `engine:    ${show(e.model)}\nreference: ${show(f.model)}`;
    } else {
      const a = modelsKey(e.models);
      const b = modelsKey(f.models);
      if (a.length !== b.length || a.some((x, k) => x !== b[k])) diff = `engine:    ${JSON.stringify(a)}\nreference: ${JSON.stringify(b)}`;
    }
    checked++;
    if (diff) {
      failures++;
      console.log(`\n=== ${mode} seed ${seed}: MISMATCH\n${dlqText(prog)}${diff}`);
      if (args.keep) {
        mkdirSync(args.keep, { recursive: true });
        writeFileSync(join(args.keep, `${mode}-${seed}.dlq`), dlqText(prog));
      }
    }
  }
}
console.log(`\n${checked} programs compared, ${failures} mismatches, ${skipped} refused by both`);
process.exit(failures ? 1 : 0);
