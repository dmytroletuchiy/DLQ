// Runs every example through the WebAssembly build, the way the IDE does
// (honouring a `// mode: search|stable` line), plus data loading and export.
// usage: node tools/wasm-smoke.mjs   (after tools/build-web.mjs)
import { readFileSync, readdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const bytes = readFileSync(join(root, 'target', 'wasm32-unknown-unknown', 'release', 'dlq_wasm.wasm'));
const { instance } = await WebAssembly.instantiate(bytes, {});
const X = instance.exports;

function put(data) {
  const cap = Math.max(data.length, 1);
  const p = X.dlq_alloc(cap);
  new Uint8Array(X.memory.buffer, p, data.length).set(data);
  return [p, cap];
}
const out = (n) => JSON.parse(new TextDecoder().decode(new Uint8Array(X.memory.buffer, X.dlq_out_ptr(), n)));

function call(text, mode) {
  const enc = new TextEncoder().encode(text);
  const [p, cap] = put(enc);
  const n = X.dlq_run(p, enc.length, mode, 0);
  X.dlq_free(p, cap);
  return out(n);
}

function addData(name, data) {
  const nb = new TextEncoder().encode(name);
  const [np, ncap] = put(nb);
  const [p, cap] = put(data);
  const n = X.dlq_data_add(np, nb.length, p, data.length);
  X.dlq_free(np, ncap);
  X.dlq_free(p, cap);
  return out(n);
}

let failed = 0;
const check = (good, line) => {
  if (!good) failed++;
  console.log(`${good ? 'ok  ' : 'FAIL'} ${line}`);
};

for (const f of readdirSync(join(root, 'examples')).filter((f) => f.endsWith('.dlq')).sort()) {
  const text = readFileSync(join(root, 'examples', f), 'utf8');
  const pragma = /\/\/\s*mode:\s*(search|stable)/i.exec(text)?.[1]?.toLowerCase();
  const r = call(text, pragma === 'search' ? 2 : pragma === 'stable' ? 3 : 0);
  const errors = r.diagnostics.filter((d) => d.severity === 'error');
  const good = r.ok && r.ran && !r.stopped && r.violations.length === 0;
  const detail = r.search
    ? `${r.models.length} model(s), ${r.search.states} states`
    : `${r.steps} steps, ${r.facts} facts; ${r.relations.filter((x) => !x.ext).map((x) => `${x.name}=${x.rows.length}`).join(' ')}`;
  const answers = (r.search ? r.models[0]?.answers ?? [] : r.answers).map((a) => `${a.goal} -> ${a.rows.length} row(s)`).join('; ');
  check(good, `${f}${pragma ? ` [${pragma}]` : ''}: ${detail}${answers ? `; ${answers}` : ''}`);
  errors.forEach((d) => console.log(`     ${d.line}:${d.col} ${d.severity}: ${d.message}`));
}

const bad = call('declare p(x int);\nrules\np(X) :- q(X);\n', 1);
check(bad.diagnostics.some((d) => d.message.includes("'q' is not declared")), `check mode: ${bad.diagnostics[0]?.message}`);

const cyclic = readFileSync(join(root, 'examples', '04-network-search.dlq'), 'utf8');
check(call(cyclic, 1).ok === false && call(cyclic, 2 | 8).ok === true, 'analyse-only follows the mode (compute rejects, search accepts)');

// data: CSV and SQLite, then the minimal paths without a facts section
const graph = readFileSync(join(root, 'examples', '01-minpath.dlq'), 'utf8').replace(/facts[\s\S]*?(?=rules)/, '');
X.dlq_data_clear();
const db = addData('graph.db', readFileSync(join(root, 'crates', 'dlq-core', 'tests', 'data', 'graph.db')));
check(db.ok && db.tables.some((t) => t.name === 'arc' && t.rows === 6), `sqlite data: ${JSON.stringify(db.tables)}`);
const fromDb = call(graph, 0 | 4);
const mp = fromDb.relations.find((x) => x.name === 'minpath');
check(fromDb.ok && mp.rows.length === 15 && fromDb.sql.includes('CREATE TABLE minpath'), `minpath over SQLite data: ${mp.rows.length} rows, sql ${fromDb.sql.length} chars`);
X.dlq_data_clear();
addData('node.csv', new TextEncoder().encode('point\na\nb\nc\nd\ne\n'));
const csv = addData('arc.csv', new TextEncoder().encode('beg,end_,len\na,b,10\na,c,4\nc,b,4\nb,d,2\nc,d,9\nd,e,3\n'));
const fromCsv = call(graph, 0);
check(csv.ok && fromCsv.relations.find((x) => x.name === 'minpath').rows.length === 15, 'minpath over CSV data');
const junk = addData('x.bin', new Uint8Array([1, 2, 3]));
check(!junk.ok, `unknown data is refused: ${junk.message}`);

// graphs: program graphs with a run, and a derivation tree laid out on request
X.dlq_data_clear();
const withGraphs = call(readFileSync(join(root, 'examples', '01-minpath.dlq'), 'utf8'), 16);
const kinds = withGraphs.graphs.map((g) => g.kind);
const pdg = withGraphs.graphs.find((g) => g.kind === 'pdg');
check(
  ['pdg', 'goa', 'gza', 'vars:R1', 'vars:R2', 'vars:R3'].every((k) => kinds.includes(k)) && pdg.svg.startsWith('<svg') && pdg.dot.includes('"npa_2_0"') && !/NaN/.test(pdg.svg),
  `program graphs: ${kinds.join(', ')}`,
);
const pathRel = withGraphs.relations.find((x) => x.name === 'path');
check(JSON.stringify(pathRel.from[5]) === '[1,"path",0,"arc",0]', `provenance of path #6: ${JSON.stringify(pathRel.from[5])}`);
const tree = new TextEncoder().encode("G\tderivation\tWhy\tU\nN\ta\tnode('a')\tb\text\t\nN\tb\tpath(1, 0, 'a', 'a', 0)\tb\tidb target\tstep 1\nE\ta\tb\tR1\tpos\n");
const [tp, tcap] = put(tree);
const tn = X.dlq_render(tp, tree.length);
X.dlq_free(tp, tcap);
const rendered = out(tn);
check(rendered.svg?.includes('data-id="b"') && rendered.dot?.includes('"a" -> "b"'), 'dlq_render lays out a derivation tree');

process.exitCode = failed ? 1 : 0;
