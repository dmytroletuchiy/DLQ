// DLQ browser IDE: editor with highlighting and live diagnostics, runs the
// engine (WebAssembly, embedded by tools/build-web.mjs) and shows the model,
// the goal's answers, or the models a search found.
(() => {
  'use strict';

  const $ = (id) => document.getElementById(id);
  window.DLQi18n?.apply();
  // a text in the page's language (web/i18n.js); English when there is no table
  const t = (text, vars) => (window.DLQi18n ? window.DLQi18n.t(text, vars) : text.replace(/\{(\w+)\}/g, (all, k) => (vars && k in vars ? String(vars[k]) : all)));
  const src = $('src');
  const hl = $('hl');
  const gutter = $('gutter');
  const diagsEl = $('diags');
  const statusEl = $('status');
  const runBtn = $('run');
  const modeSel = $('mode');
  const LINE = 20; // must match --code-line
  const DRAFT_KEY = 'dlq.ide.draft';
  const TAB_KEY = 'dlq.ide.tab';
  const MODE_KEY = 'dlq.ide.mode';
  const GRAPH_KEY = 'dlq.ide.graph';
  const SEEN_KEY = 'dlq.ide.seen'; // the first visit's hint was shown
  const EXAMPLE_KEY = 'dlq.ide.example'; // the example the program is, unchanged, in any language

  let wasmBytes = null;
  let engine = null;
  let diags = [];
  let checkTimer = 0;
  let activeTab = readStore(TAB_KEY);
  let activeModel = 0;
  let dataFiles = []; // { name, bytes, report }

  function readStore(key) {
    try { return localStorage.getItem(key); } catch { return null; }
  }
  function writeStore(key, value) {
    try { localStorage.setItem(key, value); } catch { /* storage unavailable */ }
  }

  // ---- engine ----

  async function instantiate() {
    const { instance } = await WebAssembly.instantiate(wasmBytes, {});
    const X = instance.exports;
    for (const f of dataFiles) f.report = addData(X, f.name, f.bytes);
    return X;
  }

  function put(X, bytes) {
    const cap = Math.max(bytes.length, 1);
    const p = X.dlq_alloc(cap);
    new Uint8Array(X.memory.buffer, p, bytes.length).set(bytes);
    return [p, cap];
  }

  function out(X, n) {
    return JSON.parse(new TextDecoder().decode(new Uint8Array(X.memory.buffer, X.dlq_out_ptr(), n)));
  }

  function addData(X, name, bytes) {
    const [np, ncap] = put(X, new TextEncoder().encode(name));
    const [p, cap] = put(X, bytes);
    const n = X.dlq_data_add(np, new TextEncoder().encode(name).length, p, bytes.length);
    X.dlq_free(np, ncap);
    X.dlq_free(p, cap);
    return out(X, n);
  }

  function call(text, mode) {
    const X = engine;
    const enc = new TextEncoder().encode(text);
    const [p, cap] = put(X, enc);
    const steps = Math.max(0, parseInt($('maxSteps').value, 10) || 0);
    const n = X.dlq_run(p, enc.length, mode, steps);
    X.dlq_free(p, cap);
    return out(X, n);
  }

  // A trap leaves the instance unusable; start a fresh one.
  async function safeCall(text, mode) {
    try {
      return call(text, mode);
    } catch (e) {
      engine = await instantiate();
      throw e;
    }
  }

  // ---- editor ----

  const KEYWORDS = new Set(['declare', 'facts', 'rules', 'restrictions', 'weak', 'goal', 'ext', 'counter', 'int', 'integer', 'real', 'date', 'string']);
  const BUILTINS = new Set(['lt', 'gt', 'le', 'ge', 'eq', 'ne', 'incorr_db', 'abs', 'min', 'max', 'mod', 'str', 'len', 'concat', 'count', 'sum', 'avg']);
  const TOKEN = /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|'(?:[^'\n]|'')*'?|"(?:[^"\n]|"")*"?|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|[\p{L}_][\p{L}\p{N}_]*|:-|\?-|[~[\]{}()]|[,;+\-*/^?]/gu;

  function tokenize(text) {
    const toks = [];
    for (const m of text.matchAll(TOKEN)) {
      const t = m[0];
      let cls;
      if (t.startsWith('//') || t.startsWith('/*')) cls = 'c';
      else if (t[0] === "'" || t[0] === '"') cls = 's';
      else if (/^\d/.test(t)) cls = 'n';
      else if (/^[\p{Lu}_]/u.test(t)) cls = 'v';
      else if (/^\p{L}/u.test(t)) {
        const low = t.toLowerCase();
        cls = KEYWORDS.has(low) ? 'k' : BUILTINS.has(low) ? 'b' : '';
      } else if (t === '[' || t === ']') cls = 'af';
      else if (t === '{' || t === '}') cls = 'ap';
      else if (t === '~') cls = 'neg';
      else if (t === ':-' || t === '?-') cls = 'op';
      else cls = '';
      if (cls) toks.push([m.index, m.index + t.length, cls]);
    }
    return toks;
  }

  function lineStarts(text) {
    const starts = [0];
    for (let i = 0; i < text.length; i++) if (text.charCodeAt(i) === 10) starts.push(i + 1);
    return starts;
  }

  // Diagnostics carry 1-based line/column (columns in characters).
  function offsetOf(starts, text, line, col) {
    const base = starts[Math.min(Math.max(line, 1), starts.length) - 1];
    return Math.min(base + Math.max(col, 1) - 1, text.length);
  }

  function esc(s) {
    return String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
  }

  const RANK = { error: 3, warning: 2, note: 1 };

  function render() {
    const text = src.value;
    const starts = lineStarts(text);
    const toks = tokenize(text);
    const marks = diags.map((d) => {
      const a = offsetOf(starts, text, d.line, d.col);
      const b = Math.max(offsetOf(starts, text, d.endLine, d.endCol), a + 1);
      return [a, Math.min(b, text.length), d.severity];
    });
    // what a graph node led to: its name in bold, its other mentions shaded
    const shades = focus ? [...(focus.mark ? [[...focus.mark, 'fx']] : []), ...focus.mentions.map(([a, b]) => [a, b, 'mx'])] : [];
    const cuts = new Set([0, text.length]);
    toks.forEach(([a, b]) => { cuts.add(a); cuts.add(b); });
    marks.forEach(([a, b]) => { cuts.add(a); cuts.add(b); });
    shades.forEach(([a, b]) => { cuts.add(Math.min(a, text.length)); cuts.add(Math.min(b, text.length)); });
    const points = [...cuts].sort((x, y) => x - y);
    let html = '';
    let ti = 0;
    for (let i = 0; i + 1 < points.length; i++) {
      const a = points[i];
      const b = points[i + 1];
      while (ti < toks.length && toks[ti][1] <= a) ti++;
      const tok = ti < toks.length && toks[ti][0] <= a ? toks[ti][2] : '';
      let sev = '';
      for (const [ma, mb, s] of marks) if (ma <= a && a < mb && (RANK[s] || 0) > (RANK[sev] || 0)) sev = s;
      const shade = shades.find(([sa, sb]) => sa <= a && a < sb)?.[2] ?? '';
      const cls = [tok, sev && `sq-${sev}`, shade].filter(Boolean).join(' ');
      const seg = esc(text.slice(a, b));
      html += cls ? `<span class="${cls}">${seg}</span>` : seg;
    }
    hl.innerHTML = html + '\n ';
    const marked = new Map();
    diags.forEach((d) => { if ((RANK[d.severity] || 0) > (RANK[marked.get(d.line)] || 0)) marked.set(d.line, d.severity); });
    const bands = currentBands();
    const arrows = new Map(bands.map((x) => [x.from, x.cls]));
    let g = '';
    for (let i = 1; i <= starts.length; i++) {
      const cls = [marked.get(i) && `g-${marked.get(i)}`, breakpoints.has(i) && 'g-bp', arrows.has(i) && `g-at-${arrows.get(i)}`].filter(Boolean).join(' ');
      g += `<div data-l="${i}"${cls ? ` class="${cls}"` : ''}>${i}</div>`;
    }
    gutter.innerHTML = g;
    drawBands(bands);
    syncScroll();
  }

  // ---- bands: the lines a graph node led to, the rules of a debugger step ----

  let focus = null; // { key, targets: [{ a, b, from, to }], cur, mark, mentions, flash }
  const breakpoints = new Set(); // line numbers
  const bandsEl = $('bands');

  function currentBands() {
    const list = [];
    if (dbg && dbg.k === 0) {
      const at = factsLines(src.value);
      if (at) list.push({ from: at[0], to: at[1], cls: 'step' });
    }
    if (dbg) {
      for (const ri of dbg.steps[dbg.k].rules) {
        const rule = dbg.r.rules[ri];
        if (rule) list.push({ from: rule.line, to: rule.endLine ?? rule.line, cls: 'step' });
      }
    }
    if (focus) {
      const t = focus.targets[focus.cur];
      list.push({ from: t.from, to: t.to, cls: 'focus', flash: focus.flash });
    }
    return list;
  }

  /** The lines of the facts section - where step 0 stands - without its trailing blank lines. */
  function factsLines(text) {
    const lines = text.split('\n');
    const start = lines.findIndex((l) => /^\s*facts\b/.test(l));
    if (start < 0) return null;
    let end = start;
    for (let i = start + 1; i < lines.length && !/^\s*(declare|rules|restrictions|weak|goal)\b/.test(lines[i]); i++) {
      if (lines[i].trim()) end = i;
    }
    return [start + 1, end + 1];
  }

  function drawBands(bands) {
    const cs = getComputedStyle(src);
    const lh = parseFloat(cs.lineHeight) || LINE;
    const top = parseFloat(cs.paddingTop) || 0;
    bandsEl.innerHTML = bands.map((x) =>
      `<div class="band ${x.cls}${x.flash ? ' flash' : ''}" style="top:${top + (x.from - 1) * lh}px;height:${(x.to - x.from + 1) * lh}px"></div>`).join('');
    if (focus) focus.flash = false;
  }

  /** Scrolls the editor so that `line` stands a third of the way down, unless it is in view. */
  function revealLine(line, always) {
    const lh = parseFloat(getComputedStyle(src).lineHeight) || LINE;
    const y = (line - 1) * lh;
    if (always || y < src.scrollTop || y + lh > src.scrollTop + src.clientHeight) {
      src.scrollTop = Math.max(0, y - src.clientHeight / 3);
    }
    syncScroll();
  }

  function clearFocus() {
    if (!focus) return;
    focus = null;
    render();
  }

  function syncScroll() {
    hl.scrollTop = src.scrollTop;
    hl.scrollLeft = src.scrollLeft;
    gutter.scrollTop = src.scrollTop;
    bandsEl.style.transform = `translateY(${-src.scrollTop}px)`;
  }

  function showDiags(list) {
    diags = list || [];
    diagsEl.replaceChildren(...diags.map((d) => {
      const li = document.createElement('li');
      li.className = `d-${d.severity}`;
      li.innerHTML = `<span class="loc">${d.line}:${d.col}</span><span class="sev">${d.severity}</span>${esc(d.message)}`;
      li.addEventListener('click', () => jumpTo(d));
      return li;
    }));
    diagsEl.hidden = diags.length === 0;
    render();
  }

  function jumpTo(d) {
    const text = src.value;
    const starts = lineStarts(text);
    const a = offsetOf(starts, text, d.line, d.col);
    const b = Math.max(offsetOf(starts, text, d.endLine, d.endCol), a);
    src.focus();
    src.setSelectionRange(a, b);
    revealLine(d.line, true);
  }

  function modeCode() {
    return parseInt(modeSel.value, 10) || 0;
  }

  function check() {
    if (!engine) return;
    // Analyse in the selected mode (8: analyse only): search accepts what computation rejects.
    safeCall(src.value, modeCode() | 8).then((r) => {
      showDiags(r.diagnostics);
      syncStepButton();
      // Keep the Data tab in step with the text, unless a cell is being edited
      // or a Data-tab edit has its own redraw pending.
      refreshOutline();
      if (leftView === 'data' && !dataRedrawPending && !document.activeElement?.closest?.('#dataView')) renderData();
    }, (e) => setStatus(t('engine error: {message}', { message: e.message }), true));
  }

  // ---- results ----

  function setStatus(text, bad) {
    statusEl.textContent = text;
    statusEl.classList.toggle('bad', !!bad);
  }

  async function runProgram() {
    if (!engine) return;
    syncStepButton(); // an example or a mode pragma may have set the mode
    const t0 = performance.now();
    let r;
    try {
      // 16: the program graphs; 32: the search's trace, for the picture's film
      r = await safeCall(src.value, modeCode() | 16 | 32);
    } catch (e) {
      setStatus(t('engine error: {message}', { message: e.message }), true);
      return;
    }
    const ms = performance.now() - t0;
    showDiags(r.diagnostics);
    activeModel = 0;
    explained = null;
    showResult(r, ms);
  }

  /** The weak constraints' cost: "0 at level 2, 6 at level 1". */
  function costText(cost) {
    return cost.map((c) => t('{weight} at level {level}', { weight: c.weight, level: c.level })).join(', ');
  }

  function showResult(r, ms) {
    const summary = $('summary');
    const errors = r.diagnostics.filter((d) => d.severity === 'error').length;
    const modelsEl = $('models');
    lastResult = r;
    lastMs = ms;
    if (!r.ran) {
      summary.innerHTML = t('<strong>Not run</strong>: {n} error(s) in the program.', { n: errors });
      modelsEl.hidden = true;
      $('violations').hidden = true;
      $('tabs').replaceChildren();
      showTable(null);
      currentRels = [];
      setStatus(`${errors} error(s)`, true);
      refreshGraphs();
      refreshPicture();
      return;
    }
    const strata = r.strata.map((s) => s.join(', ')).join(' → ');
    const stopped = r.stopped ? `<span class="stopped">${esc(r.stopped)}</span>` : '';
    let rels;
    let answers;
    if (r.search) {
      const s = r.search;
      if (activeModel >= r.models.length) activeModel = 0;
      const best = r.models[activeModel]?.cost?.length ? ` · ${t('cost {cost}', { cost: costText(r.models[activeModel].cost) })}` : '';
      const n = `<strong>${r.models.length}</strong>`;
      summary.innerHTML = (s.costlier ? t('{n} cheapest model(s)', { n }) : t('{n} model(s)', { n }))
        + (s.complete ? '' : ` ${t('(search incomplete)')}`) + best
        + ` · ${t('{states} states · {leaves} leaves', { states: s.states, leaves: s.leaves })}`
        + ` · ${t('rejected: {r} by restrictions, {p} by persistence', { r: s.rejectedByRestrictions, p: s.rejectedByPersistence })}${s.costlier ? `, ${t('{n} costlier', { n: s.costlier })}` : ''} · ${ms.toFixed(1)} ms`
        + ` · ${t('strata:')} <span class="strata">${esc(strata)}</span>${stopped}`;
      modelsEl.replaceChildren();
      if (r.models.length) {
        const label = document.createElement('span');
        label.className = 'label';
        label.textContent = t('Model');
        modelsEl.append(label, ...r.models.map((_, i) => {
          const b = document.createElement('button');
          b.type = 'button';
          b.textContent = String(i + 1);
          if (r.models[i].cost?.length) b.title = t('cost {cost}', { cost: costText(r.models[i].cost) });
          b.className = i === activeModel ? 'active' : '';
          b.addEventListener('click', () => { activeModel = i; showResult(r, ms); });
          return b;
        }));
      }
      modelsEl.hidden = r.models.length === 0;
      const m = r.models[activeModel];
      rels = [...(m ? m.relations : []), ...r.relations];
      answers = m ? m.answers : [];
      setStatus(r.models.length ? t('{n} model(s)', { n: r.models.length }) : t('no models'), r.models.length === 0);
    } else {
      modelsEl.hidden = true;
      summary.innerHTML = t('{steps} steps · {facts} facts', { steps: `<strong>${r.steps}</strong>`, facts: `<strong>${r.facts}</strong>` })
        + `${r.cost?.length ? ` · ${t('cost {cost}', { cost: costText(r.cost) })}` : ''} · ${ms.toFixed(1)} ms`
        + ` · ${t('strata:')} <span class="strata">${esc(strata)}</span>${stopped}`;
      rels = [...r.relations.filter((x) => !x.ext), ...r.relations.filter((x) => x.ext)];
      answers = r.answers;
      setStatus(r.violations.length ? t('{n} violation(s)', { n: r.violations.length }) : r.stopped ? t('stopped early') : t('done'), r.violations.length > 0);
    }
    const v = $('violations');
    v.replaceChildren(...r.violations.map((msg) => {
      const li = document.createElement('li');
      li.textContent = t('restriction violated: {message}', { message: msg });
      return li;
    }));
    v.hidden = r.violations.length === 0;

    // Tabs in groups: the goal's answers, the derived relations, the input (ext) relations.
    const derived = rels.filter((x) => !x.ext);
    const input = rels.filter((x) => x.ext);
    const relItem = (rel) => ({
      key: rel.name,
      label: rel.name,
      count: shownRows(rel),
      added: dbg && dbg.r === r ? dbg.added.get(rel.name) ?? 0 : 0,
      cls: `${rel.ext ? 'ext' : ''}${dbg && dbg.r === r && dbg.added.has(rel.name) ? ' fresh' : ''}`,
      title: rel.ext ? t('input facts (ext)') : t('derived; click a row to see how it was derived'),
      table: rel,
    });
    const groups = [
      [t('Answers'), answers.map((a) => ({ key: a.goal, label: a.goal, count: a.rows.length, cls: 'answer', title: t('answers of the goal'), table: { name: 'answers', columns: a.columns, rows: a.rows } }))],
      [t('Derived'), derived.map(relItem)],
      [t('Input'), input.map(relItem)],
    ].filter(([, list]) => list.length);
    const items = groups.flatMap(([, list]) => list);
    if (!items.some((x) => x.key === activeTab)) {
      // With nothing derived yet, show the input rather than an empty table.
      const nothingDerived = !answers.length && derived.every((x) => x.rows.length === 0);
      activeTab = (nothingDerived ? input[0]?.name : null) ?? items[0]?.key ?? null;
    }
    const tabNodes = [];
    for (const [label, list] of groups) {
      if (groups.length > 1) {
        const g = document.createElement('span');
        g.className = 'group';
        g.textContent = label;
        tabNodes.push(g);
      }
      for (const it of list) {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = `${it.cls} ${it.key === activeTab ? 'active' : ''}`;
        b.innerHTML = `${esc(it.label)}<span class="count">${it.count}</span>${it.added ? `<span class="added">+${it.added}</span>` : ''}`;
        b.title = it.added ? `${it.title}; ${t('{n} new at this step', { n: it.added })}` : it.title;
        b.addEventListener('click', () => {
          // while stepping, a tab chosen by hand stays: the table stops following the step
          if (dbg && dbg.r === r && dbg.follow && it.key !== activeTab) {
            dbg.follow = false;
            $('dbgFollow').checked = false;
          }
          activeTab = it.key;
          writeStore(TAB_KEY, activeTab);
          showResult(r, ms);
        });
        tabNodes.push(b);
      }
    }
    $('tabs').replaceChildren(...tabNodes);
    currentRels = rels;
    showTable(items.find((x) => x.key === activeTab)?.table);
    refreshGraphs();
    refreshPicture();
  }

  const MAX_ROWS = 2000;

  let currentTable = null;

  /** The rows a table shows: while stepping, those derived up to the step. */
  function stepOf() {
    return dbg && dbg.r === lastResult ? dbg.k : null;
  }

  function shownRows(t) {
    const k = stepOf();
    return k === null || !t.steps ? t.rows.length : t.steps.filter((s) => s <= k).length;
  }

  function showTable(tb) {
    const wrap = $('table');
    currentTable = tb || null;
    $('tableBar').hidden = !tb;
    if (!tb) { wrap.replaceChildren(); return; }
    const k = tb.steps ? stepOf() : null;
    const total = shownRows(tb);
    $('tableTitle').textContent = `${tb.name ?? ''} · ${k === null ? t('{n} row(s)', { n: total }) : t('{n} row(s) after step {k}', { n: total, k })}`;
    if (total === 0) {
      wrap.innerHTML = `<div class="note">${k === null ? t('No facts.') : t('No facts yet after step {k}.', { k })}</div>`;
      return;
    }
    const steps = tb.steps;
    let html = '<table><thead><tr>';
    if (steps) html += `<th class="step" title="${esc(t('the step that derived the fact'))}">${t('step')}</th>`;
    html += tb.columns.map((c, j) => `<th${typeof tb.rows[0][j] === 'number' ? ' class="num"' : ''}>${esc(c)}</th>`).join('') + '</tr></thead><tbody>';
    let n = 0;
    for (let i = 0; i < tb.rows.length && n < MAX_ROWS; i++) {
      if (k !== null && steps[i] > k) continue;
      n++;
      const why = tb.from && tb.from[i];
      const cls = [why && 'why', k !== null && steps[i] === k && k > 0 && 'new'].filter(Boolean).join(' ');
      html += `<tr${cls ? ` class="${cls}"` : ''}${why ? ` data-row="${i}" title="${esc(t('Why? Show how this fact was derived'))}"` : ''}>`;
      if (steps) html += `<td class="step">${steps[i]}</td>`;
      for (const v of tb.rows[i]) {
        html += typeof v === 'number' ? `<td class="num">${v}</td>` : v === null ? '<td>NaN</td>' : `<td>${esc(v)}</td>`;
      }
      html += '</tr>';
    }
    html += '</tbody></table>';
    if (total > n) html += `<div class="note">Showing ${n} of ${total} rows.</div>`;
    wrap.innerHTML = html;
    if (tb.from) {
      wrap.querySelectorAll('tr.why').forEach((tr) => tr.addEventListener('click', () => explain(tb.name, Number(tr.dataset.row))));
    }
  }

  // ---- graphs ----

  let lastResult = null;
  let lastMs = 0;
  let currentRels = [];
  let explained = null; // a rendered derivation graph
  let activeGraph = readStore(GRAPH_KEY) || 'pdg';
  let view = 'model';

  function graphTitle(g) {
    if (g.kind.startsWith('vars:')) {
      const rule = lastResult?.rules.find((x) => x.label === g.kind.slice(5));
      return `${t('Variables of {rule}', { rule: g.kind.slice(5) })}${rule ? `: ${rule.text.slice(0, 40)}${rule.text.length > 40 ? '…' : ''}` : ''}`;
    }
    return g.kind === 'derivation' ? g.title : t(g.title);
  }

  function graphList() {
    const list = [...(lastResult?.graphs ?? [])];
    if (explained) list.push(explained);
    return list;
  }

  function refreshGraphs() {
    const sel = $('graphKind');
    const list = graphList();
    sel.replaceChildren(...list.map((g) => new Option(graphTitle(g), g.kind)));
    if (!list.some((g) => g.kind === activeGraph)) activeGraph = list[0]?.kind ?? null;
    if (activeGraph) sel.value = activeGraph;
    if (view === 'graph') showGraph();
  }

  function setView(v) {
    view = v;
    document.querySelectorAll('#views button').forEach((b) => b.classList.toggle('active', b.dataset.view === v));
    $('modelView').hidden = v !== 'model';
    $('graphView').hidden = v !== 'graph';
    $('pictureView').hidden = v !== 'picture';
    if (v === 'graph') showGraph();
    if (v === 'picture') drawPicture();
    else picPlaying = false;
  }

  // ---- step by step: the run replayed one step of the evaluation at a time ----
  //
  // Step 0 is the given facts; step j applies the rules to the facts of the
  // steps before it and adds what is new (the engine records, for every fact,
  // its step and the rule that first derived it). A stratum ends with a step
  // that derives nothing: its fixpoint.

  let dbg = null; // { r, k, steps: [{ facts, rules, stratum, fixpoint }], fresh, playing }
  const PLAY_MS = 900;
  let dbgTimer = 0;

  function debugSteps(r) {
    const stratumOf = new Map();
    r.strata.forEach((names, s) => names.forEach((n) => stratumOf.set(n, s)));
    const steps = Array.from({ length: r.steps + 1 }, () => ({ facts: [], rules: new Set(), stratum: null, fixpoint: false }));
    for (const rel of r.relations) {
      rel.steps?.forEach((st, i) => {
        const at = steps[st];
        if (!at) return;
        const f = rel.from?.[i];
        at.facts.push({ rel: rel.name, i, rule: f ? f[0] : null });
        if (f) at.rules.add(f[0]);
        if (st > 0 && !rel.ext) at.stratum = stratumOf.get(rel.name) ?? at.stratum;
      });
    }
    // the steps that derived nothing: each stratum's last, or all of a stratum that derived nothing
    let p = 1;
    for (let s = 0; s < r.strata.length && p < steps.length; s++) {
      while (p < steps.length && steps[p].stratum === s) p++;
      if (p < steps.length && steps[p].facts.length === 0) {
        steps[p].stratum = s;
        steps[p].fixpoint = true;
        p++;
      }
    }
    for (const st of steps) st.facts.sort((x, y) => (x.rule ?? -1) - (y.rule ?? -1) || x.rel.localeCompare(y.rel) || x.i - y.i);
    return steps;
  }

  async function startDebug() {
    if (!engine) return;
    if (modeCode() !== 0) {
      // Step by step replays step-wise evaluation: switch to Compute when the
      // program can be computed; a program only model search runs cannot.
      const check = await safeCall(src.value, 8).catch(() => null);
      if (!check || check.diagnostics.some((d) => d.severity === 'error')) {
        setStatus(t('Debug replays Compute, and this program runs only in Search: the Picture tab plays the search as a film'), true);
        return;
      }
      modeSel.value = '0';
      writeStore(MODE_KEY, modeSel.value);
    }
    stopDebug();
    await runProgram();
    const r = lastResult;
    if (!r || !r.ran || r.search) return;
    dbg = { r, k: 0, steps: debugSteps(r), fresh: new Set(), added: new Map(), playing: false, follow: true };
    $('dbgFollow').checked = true;
    $('dbgSlider').max = String(r.steps);
    $('debug').hidden = false;
    fitFacts();
    $('stepRun').classList.add('on');
    if (leftView !== 'program') setLeftView('program');
    showStep(0);
    const ff = factsLines(src.value);
    if (ff) revealLine(ff[0], false);
    setStatus(t('debugging: F10 steps, F8 continues, Esc ends'));
  }

  function stopDebug() {
    if (!dbg) return;
    clearInterval(dbgTimer);
    dbg = null;
    $('debug').hidden = true;
    $('stepRun').classList.remove('on');
    render();
    if (lastResult) showResult(lastResult, lastMs);
  }

  function ruleLabel(ri) {
    return dbg.r.rules[ri]?.label ?? `R${ri + 1}`;
  }

  function showStep(k) {
    if (!dbg) return;
    const max = dbg.steps.length - 1;
    dbg.k = Math.max(0, Math.min(max, k));
    const st = dbg.steps[dbg.k];
    dbg.fresh = new Set(dbg.k > 0 ? st.facts.map((f) => f.rel) : []);
    dbg.added = new Map();
    if (dbg.k > 0) for (const f of st.facts) dbg.added.set(f.rel, (dbg.added.get(f.rel) ?? 0) + 1);
    // follow the step: open the relation it adds to, unless the open one grows too
    // (the facts come in rule order, so the first is the first rule's)
    if (dbg.follow && st.facts.length && dbg.k > 0 && !dbg.added.has(activeTab)) activeTab = st.facts[0].rel;
    $('dbgSlider').value = String(dbg.k);
    const stratum = st.stratum !== null ? dbg.r.strata[st.stratum] : null;
    const where = stratum ? ` · ${t('stratum {n}: {preds}', { n: st.stratum + 1, preds: stratum.join(', ') })}` : '';
    let what;
    if (dbg.k === 0) what = t('{n} given fact(s), before any rule - ▶ Step (F10) applies the rules', { n: st.facts.length });
    else if (st.fixpoint) what = t('nothing new: the stratum is complete (its fixpoint)');
    else what = t('{n} new fact(s) by {rules}', { n: st.facts.length, rules: [...st.rules].sort((a, b) => a - b).map(ruleLabel).join(', ') });
    const end = dbg.k === max ? (dbg.r.stopped ? ` · ${dbg.r.stopped}` : ` · ${t('the end: this is the model')}`) : '';
    const head = t('Step {k} of {n}', { k: dbg.k, n: max });
    $('dbgInfo').innerHTML = `<strong>${esc(head)}</strong> · ${esc(what)}${esc(where)}${esc(end)}`;
    $('dbgInfo').title = `${head} · ${what}${where}${end}`;
    const SHOW = 200;
    const list = st.facts.slice(0, SHOW);
    const rels = new Map(dbg.r.relations.map((x) => [x.name, x]));
    $('dbgFacts').innerHTML = list.map((f) => {
      const row = rels.get(f.rel).rows[f.i];
      return `<li data-rel="${esc(f.rel)}" data-i="${f.i}"${f.rule !== null ? ` title="${esc(t('Why? Show how this fact was derived'))}"` : ''}>`
        + `<span class="by">${f.rule !== null ? esc(ruleLabel(f.rule)) : esc(t('given'))}</span>${esc(factText(f.rel, row))}</li>`;
    }).join('') + (st.facts.length > SHOW ? `<li class="more">${esc(t('and {n} more', { n: st.facts.length - SHOW }))}</li>` : '');
    $('dbgBack').disabled = $('dbgFirst').disabled = dbg.k === 0;
    $('dbgNext').disabled = $('dbgCont').disabled = dbg.k === max;
    $('dbgPlay').innerHTML = dbg.playing ? `&#9208; <span class="lbl">${t('Pause')}</span>` : `&#9205; <span class="lbl">${t('Play')}</span>`;
    render();
    const first = [...st.rules].map((ri) => dbg.r.rules[ri]?.line).filter(Boolean).sort((a, b) => a - b)[0];
    if (first) revealLine(first, false);
    // the table keeps its place, and moves only as far as it takes to show the step's new rows
    const wrap = $('table');
    const keep = wrap.scrollTop;
    showResult(dbg.r, lastMs);
    setStatus(t('debugging: F10 steps, F8 continues, Esc ends'));
    wrap.scrollTop = keep;
    const rows = wrap.querySelectorAll('tr.new');
    if (rows.length) {
      const head = wrap.querySelector('thead')?.offsetHeight ?? 0;
      const top = wrap.getBoundingClientRect().top;
      const y = rows[0].getBoundingClientRect().top - top;
      const end = rows[rows.length - 1].getBoundingClientRect().bottom - top;
      if (y < head || end > wrap.clientHeight) wrap.scrollTop += y - head;
    }
  }

  /** The rules a breakpoint is set on: those whose lines take in a marked line number. */
  function breakRules() {
    const set = new Set();
    dbg.r.rules.forEach((rule, ri) => {
      for (let l = rule.line; l <= (rule.endLine ?? rule.line); l++) if (breakpoints.has(l)) set.add(ri);
    });
    return set;
  }

  function nextBreak(from) {
    const rules = breakRules();
    for (let k = from + 1; k < dbg.steps.length; k++) {
      if ([...dbg.steps[k].rules].some((ri) => rules.has(ri))) return k;
    }
    return null;
  }

  function pauseDebug() {
    clearInterval(dbgTimer);
    if (dbg) dbg.playing = false;
  }

  function playDebug() {
    if (!dbg) return;
    if (dbg.playing) { pauseDebug(); showStep(dbg.k); return; }
    if (dbg.k === dbg.steps.length - 1) showStep(0);
    dbg.playing = true;
    const brk = breakRules();
    dbgTimer = setInterval(() => {
      if (!dbg) return;
      const k = dbg.k + 1;
      const stop = k >= dbg.steps.length - 1 || [...dbg.steps[k].rules].some((ri) => brk.has(ri));
      if (stop) pauseDebug();
      showStep(k);
    }, PLAY_MS);
    showStep(dbg.k);
  }

  function stepBy(d) {
    if (!dbg) return;
    pauseDebug();
    showStep(dbg.k + d);
  }

  function continueDebug() {
    if (!dbg) return;
    pauseDebug();
    showStep(nextBreak(dbg.k) ?? dbg.steps.length - 1);
  }

  // the step panel's height: its list of new facts, dragged by the panel's top edge and kept
  const FACTS_KEY = 'dlq.ide.factsHeight';
  let fitFacts = () => {};
  {
    const facts = $('dbgFacts');
    const grip = $('dbgResize');
    // as tall as asked, but no taller than the room the editor's least height and the notes' leave
    const set = (h) => {
      const view = $('programView');
      const editor = document.querySelector('.editor');
      const notes = $('diags');
      const rest = $('debug').offsetHeight - facts.offsetHeight;
      const most = view.clientHeight - (parseFloat(getComputedStyle(editor).minHeight) || 0) - rest - (notes.hidden ? 0 : 34);
      const v = Math.round(Math.max(24, Math.min(most, h)));
      document.documentElement.style.setProperty('--dbg-facts-h', `${v}px`);
      facts.classList.add('sized');
      return v;
    };
    // the height kept from before, fitted to this window when the panel opens
    fitFacts = () => { const kept = Number(readStore(FACTS_KEY)); if (kept > 0) set(kept); };
    window.addEventListener('resize', () => { if (dbg) fitFacts(); });
    let drag = null;
    grip.addEventListener('pointerdown', (e) => {
      if (e.button !== 0) return;
      drag = { y: e.clientY, h: facts.offsetHeight };
      grip.setPointerCapture(e.pointerId);
      grip.classList.add('dragging');
      e.preventDefault();
    });
    grip.addEventListener('pointermove', (e) => { if (drag) set(drag.h + drag.y - e.clientY); });
    const end = () => {
      if (!drag) return;
      drag = null;
      grip.classList.remove('dragging');
      writeStore(FACTS_KEY, String(facts.offsetHeight));
    };
    grip.addEventListener('lostpointercapture', end);  // released or cancelled
    grip.addEventListener('keydown', (e) => {
      if (e.key !== 'ArrowUp' && e.key !== 'ArrowDown') return;
      e.preventDefault();
      writeStore(FACTS_KEY, String(set(facts.offsetHeight + (e.key === 'ArrowUp' ? 20 : -20))));
    });
  }

  $('stepRun').addEventListener('click', startDebug);

  $('dbgFirst').addEventListener('click', () => { pauseDebug(); showStep(0); });
  $('dbgBack').addEventListener('click', () => stepBy(-1));
  $('dbgNext').addEventListener('click', () => stepBy(1));
  $('dbgPlay').addEventListener('click', playDebug);
  $('dbgCont').addEventListener('click', continueDebug);
  $('dbgStop').addEventListener('click', stopDebug);
  $('dbgSlider').addEventListener('input', (e) => { pauseDebug(); showStep(Number(e.target.value)); });
  $('dbgFollow').addEventListener('change', (e) => {
    if (!dbg) return;
    dbg.follow = e.target.checked;
    showStep(dbg.k);
  });
  $('dbgFacts').addEventListener('click', (e) => {
    const li = e.target.closest('li[data-rel]');
    if (li && li.title) explain(li.dataset.rel, Number(li.dataset.i));
  });
  // a rule's line number sets or clears a breakpoint on the rule
  gutter.addEventListener('click', (e) => {
    const l = Number(e.target.closest('[data-l]')?.dataset.l);
    if (l) toggleBreakpoint(l);
  });

  function toggleBreakpoint(l) {
    const rule = lastResult?.rules?.find((r) => r.line <= l && l <= (r.endLine ?? r.line));
    const at = rule ? rule.line : l;
    if (!rule && !breakpoints.has(at)) {
      setStatus(t('A breakpoint goes on a rule: click the line number of a rule'), true);
      return;
    }
    if (breakpoints.has(at)) breakpoints.delete(at); else breakpoints.add(at);
    render();
  }

  document.addEventListener('keydown', (e) => {
    if (e.key === 'F9' && e.target === src) {
      e.preventDefault();
      const line = src.value.slice(0, src.selectionStart).split('\n').length;
      toggleBreakpoint(line);
      return;
    }
    if (!dbg) return;
    if (e.key === 'F10') { e.preventDefault(); stepBy(e.shiftKey ? -1 : 1); }
    else if (e.key === 'F8') { e.preventDefault(); continueDebug(); }
    else if (e.key === 'Escape' && !e.target.closest('input, select')) stopDebug();
  });

  // ---- picture: the result drawn as the problem looks (web/picture.js) ----

  const FRAME_MS = 900;
  let picture = null; // the picture of lastResult, or { error }
  let pictureOf = null; // the result and the line it was built from
  let picT = 0; // the time over the picture's frames
  let picPlaying = false;
  let picAutoplay = false; // play the picture of the next run (an example was loaded)
  let picAutoFilm = false; // the film was chosen for a picture of one still frame, not by the user

  function refreshPicture() {
    const spec = window.DLQPicture ? DLQPicture.parse(src.value) : null;
    $('pictureTab').hidden = !spec;
    if (!spec) {
      picture = null;
      pictureOf = null;
      picPlaying = false;
      if (view === 'picture') setView('model');
      return;
    }
    const canFilm = DLQPicture.canFilm(spec, lastResult);
    $('picShow').hidden = !canFilm;
    const fresh = !pictureOf || pictureOf.result !== lastResult;
    // the film chosen for a still picture lasts as long as that result
    if (fresh && picAutoFilm) {
      $('picShow').value = 'models';
      picAutoFilm = false;
    }
    let film = canFilm && $('picShow').value === 'film';
    if (fresh || pictureOf.key !== JSON.stringify([spec, film])) {
      picture = DLQPicture.build(spec, lastResult, { film });
      // a search's models as one still frame: play the search that found it instead
      if (fresh && canFilm && !film && !picture.error && picture.frames <= 1) {
        film = true;
        picAutoFilm = true;
        $('picShow').value = 'film';
        picture = DLQPicture.build(spec, lastResult, { film });
      }
      pictureOf = { result: lastResult, key: JSON.stringify([spec, film]) };
      picT = 0;
      picPlaying = false;
      $('picSlider').max = String(picEnd());
    }
    if (picAutoplay && !picture.error) {
      picAutoplay = false;
      setView('picture');
      playPicture();
    } else if (view === 'picture') {
      drawPicture();
    }
  }

  function drawPicture() {
    const wrap = $('pictureWrap');
    const canvas = $('picCanvas');
    let note = wrap.querySelector('.note');
    const bad = !picture || picture.error;
    canvas.hidden = bad;
    ['picPlay', 'picPrev', 'picNext', 'picSlider', 'picVideo'].forEach((id) => { $(id).disabled = bad; });
    if (bad) {
      if (!note) {
        note = document.createElement('div');
        note.className = 'note';
        wrap.append(note);
      }
      note.textContent = picture ? picture.error : t('Run the program to see its picture.');
      $('picCount').textContent = '';
      return;
    }
    note?.remove();
    const box = wrap.getBoundingClientRect();
    if (box.width < 2 || box.height < 2) return;
    const dpr = window.devicePixelRatio || 1;
    const [w, h] = [Math.round(box.width), Math.round(box.height)];
    if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) {
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(h * dpr);
    }
    const ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    DLQPicture.render(ctx, w, h, picture, picT, DLQPicture.theme());
    const frame = Math.min(Math.floor(picT), picture.frames - 1);
    $('picSlider').value = String(picT);
    $('picCount').textContent = `${frame + 1} / ${picture.frames}`;
    $('picPlay').innerHTML = picPlaying ? `&#10074;&#10074; ${t('Pause')}` : `&#9654; ${t('Play')}`;
  }

  function playPicture() {
    if (!picture || picture.error) return;
    if (picT >= picEnd()) picT = 0;
    picPlaying = true;
    let last = performance.now();
    const tick = (now) => {
      if (!picPlaying) { drawPicture(); return; }
      picT = Math.min(picEnd(), picT + (now - last) / (picture.frameMs ?? FRAME_MS));
      last = now;
      if (picT >= picEnd()) picPlaying = false;
      drawPicture();
      if (picPlaying) requestAnimationFrame(tick);
    };
    requestAnimationFrame(tick);
  }

  /**
   * Where the time over the picture ends: its last frame, and for a picture
   * of one frame a frame's time later - so that Play always carries the
   * slider from the start to the end.
   */
  function picEnd() {
    return Math.max(1, (picture?.frames || 1) - 1);
  }

  function seekPicture(t) {
    if (!picture || picture.error) return;
    picPlaying = false;
    picT = Math.max(0, Math.min(picEnd(), t));
    drawPicture();
  }

  $('picPlay').addEventListener('click', () => {
    if (picPlaying) { picPlaying = false; drawPicture(); } else playPicture();
  });
  $('picPrev').addEventListener('click', () => seekPicture(Math.ceil(picT) - 1));
  $('picNext').addEventListener('click', () => seekPicture(Math.floor(picT) + 1));
  $('picSlider').addEventListener('input', (e) => seekPicture(Number(e.target.value)));
  $('picShow').addEventListener('change', () => {
    picAutoFilm = false;
    picAutoplay = true;
    refreshPicture();
  });
  new ResizeObserver(() => { if (view === 'picture') drawPicture(); }).observe($('pictureWrap'));
  document.addEventListener('keydown', (e) => {
    if (view !== 'picture' || e.key !== ' ' || e.target.closest('textarea, input, select, button')) return;
    e.preventDefault();
    $('picPlay').click();
  });
  $('picVideo').addEventListener('click', async () => {
    if (!picture || picture.error) return;
    const b = $('picVideo');
    b.disabled = true;
    picPlaying = false;
    try {
      const blob = await DLQPicture.record(picture, DLQPicture.theme(), picture.frameMs ?? FRAME_MS, (f) => { b.textContent = t('Recording {p}%', { p: Math.round(f * 100) }); });
      const name = examples[Number(select.value)]?.name ?? 'dlq-picture';
      download(`${name}.${blob.type.includes('mp4') ? 'mp4' : 'webm'}`, blob);
    } catch (e) {
      setStatus(e.message, true);
    } finally {
      b.disabled = false;
      b.textContent = t('Video');
    }
  });

  function showGraph() {
    const wrap = $('graphWrap');
    const note = $('graphNote');
    const g = graphList().find((x) => x.kind === activeGraph);
    if (!g) {
      wrap.innerHTML = `<div class="note">${lastResult ? t('No graphs: the program has errors.') : t('Run the program to see its graphs.')}</div>`;
      note.textContent = '';
      return;
    }
    note.textContent = g.kind === 'derivation' ? t('Click a fact to explain it in turn.') : t('Click a node to go to its definition.');
    wrap.innerHTML = g.svg;
    wrap.querySelectorAll('.g-node').forEach((el) => el.addEventListener('click', () => nodeClicked(g, el.dataset.id)));
    // while stepping: the predicates the step derived facts of, and the rules that derived them
    if (stepOf() !== null && g.kind !== 'derivation') {
      const lit = new Set([...dbg.fresh, ...[...dbg.steps[dbg.k].rules].map((ri) => `R${ri + 1}`)]);
      wrap.querySelectorAll('.g-node').forEach((el) => el.classList.toggle('lit', lit.has(el.dataset.id)));
    }
  }

  function nodeClicked(g, id) {
    if (g.kind === 'derivation') {
      const m = /^(.*)#(\d+)$/.exec(id || '');
      if (m && m[2] !== undefined && explained && id !== explained.target) explain(m[1], Number(m[2]));
      return;
    }
    const meta = g.nodes.find((x) => x.id === id);
    if (!meta || !meta.line) return;
    const key = `${g.kind}\t${id}`;
    // clicking the node again goes on to the next place its predicate is mentioned
    if (focus && focus.key === key && focus.targets.length > 1) focus.cur = (focus.cur + 1) % focus.targets.length;
    else focus = focusOf(key, id, meta);
    showFocus();
  }

  const IDENT = /^[\p{L}_][\p{L}\p{N}_]*/u;

  /**
   * Where a graph node leads: its definition, and for a predicate (or a
   * rule, by its head) every other place the predicate is mentioned.
   */
  function focusOf(key, id, meta) {
    const text = src.value;
    const starts = lineStarts(text);
    const a = offsetOf(starts, text, meta.line, meta.col);
    const b = meta.endLine ? Math.max(offsetOf(starts, text, meta.endLine, meta.endCol), a) : a;
    const name = IDENT.exec(text.slice(a))?.[0];
    const isPred = name && (name === id || /^R\d+$/.test(id));
    const ruleAt = (line) => lastResult?.rules?.find((r) => r.line <= line && line <= (r.endLine ?? r.line));
    const lineOf = (off) => {
      let lo = 0;
      let hi = starts.length - 1;
      while (lo < hi) {
        const mid = (lo + hi + 1) >> 1;
        if (starts[mid] <= off) lo = mid; else hi = mid - 1;
      }
      return lo + 1;
    };
    const home = { a, b: isPred ? a + name.length : b, from: meta.line, to: meta.endLine ?? meta.line };
    const targets = [home];
    if (isPred) {
      for (const m of text.matchAll(TOKEN)) {
        if (m[0] !== name || m.index === a) continue;
        const line = lineOf(m.index);
        const rule = ruleAt(line);
        targets.push({ a: m.index, b: m.index + name.length, from: rule ? rule.line : line, to: rule ? rule.endLine ?? rule.line : line });
      }
    }
    return { key, name: isPred ? name : null, targets, cur: 0 };
  }

  function showFocus() {
    const tb = focus.targets[focus.cur];
    focus.mark = [tb.a, tb.b];
    focus.mentions = focus.targets.filter((x) => x !== tb).map((x) => [x.a, x.b]);
    focus.flash = true;
    if (leftView !== 'program') setLeftView('program');
    src.focus({ preventScroll: true });
    src.setSelectionRange(tb.a, tb.a);
    render();
    revealLine(tb.from, true);
    const n = focus.targets.length;
    $('graphNote').textContent = focus.name && n > 1
      ? t('{name}: {k} of {n} places it is mentioned. Click the node again for the next.', { name: focus.name, k: focus.cur + 1, n })
      : t('Click a node to go to its definition.');
  }

  function factText(name, row) {
    return `${name}(${row.map((v) => (typeof v === 'string' ? `'${v}'` : v === null ? 'NaN' : v)).join(', ')})`;
  }

  const clean = (s) => String(s).replace(/[\t\r]/g, ' ').replace(/\n/g, '\\n');

  // The derivation tree of one fact, laid out by the engine (dlq_render).
  function explain(relName, row) {
    const byName = new Map(currentRels.map((x) => [x.name, x]));
    const target = `${relName}#${row}`;
    const lines = [];
    const seen = new Set();
    const queue = [[relName, row]];
    const LIMIT = 120;
    while (queue.length && seen.size < LIMIT) {
      const [name, i] = queue.shift();
      const key = `${name}#${i}`;
      if (seen.has(key)) continue;
      seen.add(key);
      const rel = byName.get(name);
      if (!rel || !rel.rows[i]) continue;
      const f = rel.from?.[i];
      const agg = f && f.length === 1;
      const cls = `${rel.ext ? 'ext' : 'idb'}${agg ? ' agg' : ''}${key === target ? ' target' : ''}`;
      const title = rel.ext ? t('a given fact') : !f ? t('derived at step {k}', { k: rel.steps[i] }) : agg
        ? t('derived at step {k} by {rule} (an aggregate over its group)', { k: rel.steps[i], rule: `R${f[0] + 1}` })
        : t('derived at step {k} by {rule}', { k: rel.steps[i], rule: `R${f[0] + 1}` });
      lines.push(['N', key, clean(factText(name, rel.rows[i]) + (agg ? `\n${t('(aggregate)')}` : '')), 'b', cls, clean(title)].join('\t'));
      if (!f) continue;
      for (let j = 1; j + 1 < f.length; j += 2) {
        queue.push([f[j], f[j + 1]]);
      }
    }
    for (const line of [...lines]) {
      const key = line.split('\t')[1];
      const m = /^(.*)#(\d+)$/.exec(key);
      const f = byName.get(m[1])?.from?.[Number(m[2])];
      if (!f) continue;
      for (let j = 1; j + 1 < f.length; j += 2) {
        const src = `${f[j]}#${f[j + 1]}`;
        if (seen.has(src)) lines.push(['E', src, key, `R${f[0] + 1}`, 'pos'].join('\t'));
      }
    }
    const rel = byName.get(relName);
    const text = [['G', 'derivation', clean(t('Why {fact}', { fact: factText(relName, rel.rows[row]) })), 'U'].join('\t'), ...lines].join('\n');
    const enc = new TextEncoder().encode(text);
    const [p, cap] = put(engine, enc);
    const n = engine.dlq_render(p, enc.length);
    engine.dlq_free(p, cap);
    const g = out(engine, n);
    if (g.error) {
      setStatus(g.error, true);
      return;
    }
    g.title = `${t('Why {fact}', { fact: factText(relName, rel.rows[row]) })}${seen.size >= LIMIT ? ` ${t('(first {n} facts)', { n: LIMIT })}` : ''}`;
    g.target = target;
    explained = g;
    activeGraph = 'derivation';
    refreshGraphs();
    setView('graph');
  }

  function download(name, content, type) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(content instanceof Blob ? content : new Blob([content], { type }));
    a.download = name;
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  }

  // ---- tables as CSV, TSV and ZIP ----

  function csvOf(columns, rows) {
    const cell = (v) => {
      const s = v === null || v === undefined ? '' : String(v);
      return /[",\n\r]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
    };
    return [columns, ...rows].map((r) => r.map(cell).join(',')).join('\n') + '\n';
  }

  function tsvOf(columns, rows) {
    const cell = (v) => (v === null || v === undefined ? '' : String(v)).replace(/[\t\r\n]+/g, ' ');
    return [columns, ...rows].map((r) => r.map(cell).join('\t')).join('\n') + '\n';
  }

  const CRC_TABLE = (() => {
    const t = new Uint32Array(256);
    for (let n = 0; n < 256; n++) {
      let c = n;
      for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      t[n] = c >>> 0;
    }
    return t;
  })();

  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
    return (c ^ 0xffffffff) >>> 0;
  }

  // A ZIP archive of stored (uncompressed) files: [{name, data: Uint8Array}].
  function zipOf(files) {
    const enc = new TextEncoder();
    const parts = [];
    const central = [];
    let offset = 0;
    for (const f of files) {
      const name = enc.encode(f.name);
      const crc = crc32(f.data);
      const size = f.data.length;
      const local = new DataView(new ArrayBuffer(30));
      local.setUint32(0, 0x04034b50, true);
      local.setUint16(4, 20, true);
      local.setUint16(6, 0x0800, true); // UTF-8 names
      local.setUint16(12, 0x21, true); // 1980-01-01
      local.setUint32(14, crc, true);
      local.setUint32(18, size, true);
      local.setUint32(22, size, true);
      local.setUint16(26, name.length, true);
      parts.push(new Uint8Array(local.buffer), name, f.data);
      const entry = new DataView(new ArrayBuffer(46));
      entry.setUint32(0, 0x02014b50, true);
      entry.setUint16(4, 20, true);
      entry.setUint16(6, 20, true);
      entry.setUint16(8, 0x0800, true);
      entry.setUint16(14, 0x21, true);
      entry.setUint32(16, crc, true);
      entry.setUint32(20, size, true);
      entry.setUint32(24, size, true);
      entry.setUint16(28, name.length, true);
      entry.setUint32(42, offset, true);
      central.push(new Uint8Array(entry.buffer), name);
      offset += 30 + name.length + size;
    }
    const centralSize = central.reduce((s, p) => s + p.length, 0);
    const end = new DataView(new ArrayBuffer(22));
    end.setUint32(0, 0x06054b50, true);
    end.setUint16(8, files.length, true);
    end.setUint16(10, files.length, true);
    end.setUint32(12, centralSize, true);
    end.setUint32(16, offset, true);
    return new Blob([...parts, ...central, new Uint8Array(end.buffer)], { type: 'application/zip' });
  }

  $('copyTable').addEventListener('click', async () => {
    if (!currentTable) return;
    try {
      await navigator.clipboard.writeText(tsvOf(currentTable.columns, currentTable.rows));
      setStatus(t('copied {n} row(s) of {name}', { n: currentTable.rows.length, name: currentTable.name }));
    } catch {
      setStatus(t('the browser did not allow copying; use CSV instead'), true);
    }
  });
  $('csvTable').addEventListener('click', () => {
    if (currentTable) download(`${currentTable.name || 'table'}.csv`, csvOf(currentTable.columns, currentTable.rows), 'text/csv');
  });

  function currentGraph() {
    return graphList().find((x) => x.kind === activeGraph);
  }

  document.querySelectorAll('#views button').forEach((b) => b.addEventListener('click', () => setView(b.dataset.view)));
  $('graphKind').addEventListener('change', (e) => {
    activeGraph = e.target.value;
    writeStore(GRAPH_KEY, activeGraph);
    showGraph();
  });
  $('dlDot').addEventListener('click', () => {
    const g = currentGraph();
    if (g) download(`${g.kind.replace(':', '-')}.dot`, g.dot, 'text/vnd.graphviz');
  });
  $('dlSvg').addEventListener('click', () => {
    const g = currentGraph();
    if (!g) return;
    // the page styles the graph; the file gets the default colours
    const enc = new TextEncoder().encode(g.svg);
    const [p, cap] = put(engine, enc);
    const n = engine.dlq_standalone_svg(p, enc.length);
    engine.dlq_free(p, cap);
    const svg = new TextDecoder().decode(new Uint8Array(engine.memory.buffer, engine.dlq_out_ptr(), n));
    download(`${g.kind.replace(':', '-')}.svg`, svg, 'image/svg+xml');
  });

  // ---- data files and export ----

  function showData() {
    const list = $('dataList');
    list.replaceChildren(...dataFiles.map((f, i) => {
      const chip = document.createElement('span');
      const ok = f.report && f.report.ok;
      chip.className = ok ? 'chip' : 'chip bad';
      const tables = ok ? f.report.tables.map((t) => `${t.name} (${t.rows})`).join(', ') : (f.report?.message ?? t('not loaded'));
      chip.title = tables;
      chip.textContent = f.label || f.name;
      const x = document.createElement('button');
      x.type = 'button';
      x.textContent = '×';
      x.title = t('remove {name}', { name: f.label || f.name });
      x.addEventListener('click', () => {
        dataFiles.splice(i, 1);
        engine.dlq_data_clear();
        for (const g of dataFiles) g.report = addData(engine, g.name, g.bytes);
        showData();
        refreshFileTables();
        if (leftView === 'data') renderData();
        runProgram();
      });
      chip.append(x);
      return chip;
    }));
  }

  $('dataBtn').addEventListener('click', () => $('dataFile').click());
  $('dataFile').addEventListener('change', async (e) => {
    for (const file of e.target.files) {
      const bytes = new Uint8Array(await file.arrayBuffer());
      const f = { name: file.name, bytes, report: null };
      if (engine) f.report = addData(engine, f.name, bytes);
      dataFiles.push(f);
    }
    e.target.value = '';
    showData();
    refreshFileTables();
    if (leftView === 'data') renderData();
    runProgram();
  });

  // ---- export menu ----

  /** A menu opens under its button, kept inside the window when the button is near its left edge. */
  function keepInWindow(menu) {
    menu.style.right = '';
    if (menu.hidden) return;
    const left = menu.getBoundingClientRect().left;
    if (left < 8) menu.style.right = `${left - 8}px`;
  }

  const exportMenu = $('exportMenu');
  const exportBtn = $('exportBtn');
  function closeExportMenu() {
    exportMenu.hidden = true;
    exportBtn.setAttribute('aria-expanded', 'false');
  }
  exportBtn.addEventListener('click', (e) => {
    e.stopPropagation();
    exportMenu.hidden = !exportMenu.hidden;
    exportBtn.setAttribute('aria-expanded', String(!exportMenu.hidden));
    keepInWindow(exportMenu);
    exportMenu.querySelector('[data-export="csv"]').disabled = !currentTable;
    exportMenu.querySelector('[data-export="zip"]').disabled = !currentRels.length;
  });
  document.addEventListener('click', closeExportMenu);

  // ---- help: the keys, the guide, the language ----

  {
    const lang = window.DLQi18n?.lang ?? 'en';
    const sel = $('langSel');
    sel.replaceChildren(...(window.DLQi18n?.languages ?? [['en', 'English']]).map(([code, name]) => new Option(name, code)));
    sel.value = lang;
    sel.addEventListener('change', () => window.DLQi18n?.choose(sel.value));
    // the guide and the home page in the same language
    const home = lang === 'en' ? '../' : `../${lang}/`;
    document.querySelector('.help-guide').href = `${home}guide/`;
    document.querySelector('.bar .brand').href = home;
  }

  const helpMenu = $('helpMenu');
  const helpBtn = $('helpBtn');
  function closeHelp() {
    helpMenu.hidden = true;
    helpBtn.setAttribute('aria-expanded', 'false');
  }
  helpBtn.addEventListener('click', (e) => {
    e.stopPropagation();
    closeExportMenu();
    helpMenu.hidden = !helpMenu.hidden;
    helpBtn.setAttribute('aria-expanded', String(!helpMenu.hidden));
    writeStore(SEEN_KEY, '1');
    keepInWindow(helpMenu);
  });
  helpMenu.addEventListener('click', (e) => e.stopPropagation());
  document.addEventListener('click', closeHelp);
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') closeHelp(); });
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') closeExportMenu(); });
  exportMenu.addEventListener('click', async (e) => {
    const kind = e.target.closest('button')?.dataset.export;
    if (!kind) return;
    closeExportMenu();
    if (kind === 'csv' && currentTable) {
      download(`${currentTable.name || 'table'}.csv`, csvOf(currentTable.columns, currentTable.rows), 'text/csv');
    } else if (kind === 'zip' && currentRels.length) {
      const enc = new TextEncoder();
      const files = currentRels.map((rel) => ({ name: `${rel.name}.csv`, data: enc.encode(csvOf(rel.columns, rel.rows)) }));
      download('dlq-model.zip', zipOf(files));
    } else if (kind === 'sql' && engine) {
      let r;
      try {
        r = await safeCall(src.value, modeCode() | 4);
      } catch (err) {
        setStatus(t('engine error: {message}', { message: err.message }), true);
        return;
      }
      if (!r.sql) {
        setStatus(t('nothing to export: the program did not run'), true);
        return;
      }
      download('dlq-model.sql', r.sql, 'application/sql');
    }
  });

  // ---- resizable panes ----

  const LEFT_KEY = 'dlq.ide.left';
  const split = $('split');
  const divider = $('divider');
  const savedLeft = readStore(LEFT_KEY);
  if (savedLeft) split.style.setProperty('--left', savedLeft);
  function setLeftWidth(px) {
    const rect = split.getBoundingClientRect();
    const x = Math.min(Math.max(px, 240), rect.width - 246);
    split.style.setProperty('--left', `${Math.round(x)}px`);
  }
  // the drag ends when the divider loses the pointer: on its release, but also when
  // the browser cancels it (a gesture, a context menu, the window losing focus),
  // which sends no pointerup - else the page kept the resize cursor
  divider.addEventListener('pointerdown', (e) => {
    if (e.button !== 0) return;
    divider.setPointerCapture(e.pointerId);
    divider.classList.add('dragging');
    document.body.classList.add('resizing');
  });
  divider.addEventListener('pointermove', (e) => {
    if (divider.hasPointerCapture(e.pointerId)) setLeftWidth(e.clientX - split.getBoundingClientRect().left);
  });
  divider.addEventListener('lostpointercapture', () => {
    divider.classList.remove('dragging');
    document.body.classList.remove('resizing');
    writeStore(LEFT_KEY, split.style.getPropertyValue('--left'));
  });
  divider.addEventListener('dblclick', () => {
    split.style.removeProperty('--left');
    writeStore(LEFT_KEY, '');
  });
  divider.addEventListener('keydown', (e) => {
    if (e.key !== 'ArrowLeft' && e.key !== 'ArrowRight') return;
    e.preventDefault();
    const left = $('programView').closest('.pane').getBoundingClientRect().width;
    setLeftWidth(left + (e.key === 'ArrowLeft' ? -32 : 32));
    writeStore(LEFT_KEY, split.style.getPropertyValue('--left'));
  });

  // ---- the Data tab: the facts of each ext predicate as an editable table ----

  let leftView = 'program';
  let dataRedrawPending = false;
  let outline = null; // predicates, facts with positions, sections (dlq_outline)
  let fileTables = []; // tables loaded from files (dlq_data_list)

  function callText(fn, text) {
    const enc = new TextEncoder().encode(text);
    const [p, cap] = put(engine, enc);
    const n = engine[fn](p, enc.length);
    engine.dlq_free(p, cap);
    return out(engine, n);
  }

  function refreshOutline() {
    if (engine) outline = callText('dlq_outline', src.value);
  }

  function refreshFileTables() {
    if (engine) fileTables = out(engine, engine.dlq_data_list());
  }

  function setLeftView(v) {
    leftView = v;
    document.querySelectorAll('#leftViews button').forEach((b) => b.classList.toggle('active', b.dataset.left === v));
    $('programView').hidden = v !== 'program';
    $('dataView').hidden = v !== 'data';
    if (v === 'data') {
      refreshOutline();
      refreshFileTables();
      renderData();
    }
  }
  document.querySelectorAll('#leftViews button').forEach((b) => b.addEventListener('click', () => setLeftView(b.dataset.left)));

  const isNumeric = (type) => type === 'int' || type === 'counter' || type === 'real';

  // The DLQ literal for a cell typed into a column of `type`, or null if invalid.
  function literalFor(type, text) {
    const t = text.trim();
    if (type === 'int' || type === 'counter') return /^-?\d+$/.test(t) ? String(BigInt(t)) : null;
    if (type === 'real') return t !== '' && Number.isFinite(Number(t)) ? t : null;
    return `'${text.replace(/'/g, "''")}'`;
  }

  // Rewrites the program so that predicate `pred` has exactly `rows` (lists of
  // literals) as facts: removes its facts wherever they are, then writes the
  // rows at the end of the facts section (creating one if needed).
  function writeFacts(pred, rows) {
    let text = src.value;
    let starts = lineStarts(text);
    const spans = outline.facts
      .filter((f) => f.pred === pred)
      .map((f) => [offsetOf(starts, text, f.start[0], f.start[1]), offsetOf(starts, text, f.end[0], f.end[1])])
      .sort((x, y) => y[0] - x[0]);
    for (let [a, b] of spans) {
      const lineStart = text.lastIndexOf('\n', a - 1) + 1;
      let lineEnd = text.indexOf('\n', b);
      if (lineEnd < 0) lineEnd = text.length;
      if (!text.slice(lineStart, a).trim() && !text.slice(b, lineEnd).trim()) {
        a = lineStart; // the fact was alone on its line: remove the line
        b = Math.min(lineEnd + 1, text.length);
      } else {
        while (text[b] === ' ' || text[b] === '\t') b++;
      }
      text = text.slice(0, a) + text.slice(b);
    }
    if (rows.length) {
      const block = rows.map((r) => `    ${pred}(${r.join(', ')});`).join('\n');
      const o = callText('dlq_outline', text);
      starts = lineStarts(text);
      const facts = o.sections.find((s) => s.name === 'facts');
      const later = o.sections.find((s) => s.name !== 'declare' && s.name !== 'facts');
      if (facts) {
        const at = offsetOf(starts, text, facts.end[0], facts.end[1]);
        text = `${text.slice(0, at)}\n${block}${text.slice(at)}`;
      } else if (later) {
        const at = offsetOf(starts, text, later.start[0], later.start[1]);
        text = `${text.slice(0, at)}facts\n${block}\n\n${text.slice(at)}`;
      } else {
        text = `${text.replace(/\s*$/, '')}\n\nfacts\n${block}\n`;
      }
    }
    src.value = text;
    showLoadedExample();
    render();
    writeStore(DRAFT_KEY, src.value);
    refreshOutline();
    // Redraw once focus has moved on (Tab to the next cell keeps working);
    // until then nothing else may redraw the tables.
    dataRedrawPending = true;
    setTimeout(() => {
      dataRedrawPending = false;
      if (leftView === 'data') renderData();
    }, 0);
    check();
    runProgram();
  }

  // Rows of a loaded table in the predicate's column order (as the engine maps them).
  function fileRowsFor(p, t) {
    const names = p.fields.map((f) => f.name.toLowerCase());
    const byName = (cols) => {
      const lower = cols.map((c) => String(c).trim().toLowerCase());
      const map = names.map((n) => lower.indexOf(n));
      return map.every((i) => i >= 0) ? map : null;
    };
    let rows = t.rows;
    let map = null;
    if (t.columns) {
      map = byName(t.columns) || (t.columns.length === names.length ? names.map((_, i) => i) : null);
    } else {
      const header = rows.length && rows[0].length === names.length ? byName(rows[0]) : null;
      if (header) rows = rows.slice(1);
      map = header || names.map((_, i) => i);
    }
    return map ? rows.map((r) => map.map((i) => r[i])) : [];
  }

  function parsePasted(text) {
    const lines = text.replace(/\r/g, '').split('\n').filter((l) => l.trim());
    if (!lines.length) return [];
    const first = lines[0];
    const sep = ['\t', ';', ','].find((c) => first.includes(c)) || ',';
    return lines.map((line) => {
      const cells = [];
      let cell = '';
      let quoted = false;
      for (let i = 0; i < line.length; i++) {
        const c = line[i];
        if (quoted) {
          if (c === '"' && line[i + 1] === '"') { cell += '"'; i++; } else if (c === '"') quoted = false; else cell += c;
        } else if (c === '"' && !cell) quoted = true;
        else if (c === sep) { cells.push(cell); cell = ''; } else cell += c;
      }
      cells.push(cell);
      return cells;
    });
  }

  function renderData() {
    const wrap = $('dataWrap');
    if (!outline) {
      wrap.innerHTML = '<div class="dempty">The engine is loading…</div>';
      return;
    }
    const focus = document.activeElement?.closest?.('#dataWrap input') ? document.activeElement.dataset : null;
    const preds = outline.preds.filter((p) => p.ext || outline.facts.some((f) => f.pred === p.name));
    const known = new Set(outline.preds.map((p) => p.name.toLowerCase()));
    const stray = fileTables.filter((t) => !known.has(t.name.toLowerCase()));
    if (!preds.length) {
      wrap.innerHTML = `<div class="dempty">${t('This program declares no <code>ext</code> predicates and has no facts. Declare one in the program, e.g. <code>arc(beg string, end_ string, len int) ext;</code>, and its table appears here.')}</div>`;
      return;
    }
    wrap.replaceChildren(...preds.map(dataCard));
    if (stray.length) {
      const note = document.createElement('div');
      note.className = 'dempty';
      note.textContent = t('Loaded but matching no predicate: {tables}.', { tables: stray.map((x) => `${x.name} (${x.source})`).join(', ') });
      wrap.append(note);
    }
    if (focus && focus.pred) {
      const el = wrap.querySelector(`input[data-pred="${CSS.escape(focus.pred)}"][data-row="${focus.row}"][data-col="${focus.col}"]`);
      el?.focus();
      el?.select(); // as Tab does: typing replaces the value
    }
  }

  function dataCard(p) {
    const facts = outline.facts.filter((f) => f.pred === p.name);
    // Each row: the literals as written; the cells show the values.
    const rows = facts.map((f) => f.cells.map((c) => c.text));
    const shown = facts.map((f) => f.cells.map((c) => (c.value === null ? c.text : String(c.value))));
    const files = fileTables.filter((t) => t.name.toLowerCase() === p.name.toLowerCase());
    const fileRows = files.flatMap((t) => fileRowsFor(p, t).map((r) => ({ row: r, source: t.source })));
    // Rows the files hold for this predicate (a header row does not count).
    const fileTotal = files.reduce((s, t) => s + t.total - (t.rows.length - fileRowsFor(p, t).length), 0);

    const card = document.createElement('div');
    card.className = 'dcard';
    const head = document.createElement('div');
    head.className = 'dhead';
    head.innerHTML = `<h3>${esc(p.name)}</h3>${p.ext ? `<span class="badge" title="${esc(t('its facts come from outside the rules'))}">ext</span>` : ''}`
      + `<span class="counts">${t('{n} in the program', { n: facts.length })}${fileTotal ? ` · ${t('{n} from files', { n: fileTotal })}` : ''}</span>`;
    const button = (label, title, onClick) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'ghost small';
      b.textContent = label;
      b.title = title;
      b.addEventListener('click', onClick);
      head.append(b);
      return b;
    };
    const paste = document.createElement('div');
    paste.className = 'dpaste';
    paste.hidden = true;
    button(t('+ Row'), t('Add a row to the program'), () => {
      writeFacts(p.name, [...rows, p.fields.map((f) => literalFor(f.type, isNumeric(f.type) ? '0' : ''))]);
      setTimeout(() => {
        const ins = $('dataWrap').querySelectorAll(`input[data-pred="${CSS.escape(p.name)}"][data-col="0"]`);
        ins[ins.length - 1]?.focus();
        ins[ins.length - 1]?.select();
      }, 0);
    });
    button(t('Paste…'), t('Paste rows from a spreadsheet or CSV'), () => {
      paste.hidden = !paste.hidden;
      if (!paste.hidden) paste.querySelector('textarea').focus();
    });
    const picker = document.createElement('input');
    picker.type = 'file';
    picker.accept = '.csv,.tsv,.txt';
    picker.hidden = true;
    picker.addEventListener('change', async () => {
      const file = picker.files[0];
      if (!file) return;
      const bytes = new Uint8Array(await file.arrayBuffer());
      const name = `${p.name}.csv`; // the file's rows are this predicate's
      dataFiles.push({ name, label: `${file.name} → ${p.name}`, bytes, report: engine ? addData(engine, name, bytes) : null });
      showData();
      refreshFileTables();
      renderData();
      runProgram();
    });
    button(t('Load file…'), t('Load a CSV file as rows of {name}', { name: p.name }), () => picker.click());
    button('CSV', t('Download this table as CSV'), () => {
      download(`${p.name}.csv`, csvOf(p.fields.map((f) => f.name), [...shown, ...fileRows.map((x) => x.row)]), 'text/csv');
    });
    head.append(picker);

    const table = document.createElement('table');
    table.className = 'dtable';
    table.innerHTML = `<thead><tr>${p.fields.map((f) => `<th>${esc(f.name)}<small>${esc(f.type)}</small></th>`).join('')}<th></th></tr></thead>`;
    const body = document.createElement('tbody');
    rows.forEach((row, i) => {
      const tr = document.createElement('tr');
      p.fields.forEach((f, c) => {
        const td = document.createElement('td');
        const input = document.createElement('input');
        input.value = shown[i][c];
        input.dataset.pred = p.name;
        input.dataset.row = String(i);
        input.dataset.col = String(c);
        input.setAttribute('aria-label', `${p.name} row ${i + 1} ${f.name}`);
        if (isNumeric(f.type)) input.classList.add('num');
        input.addEventListener('keydown', (e) => {
          if (e.key === 'Enter') input.blur();
          if (e.key === 'Escape') { input.value = shown[i][c]; input.classList.remove('bad'); input.blur(); }
        });
        input.addEventListener('change', () => {
          const lit = literalFor(f.type, input.value);
          if (lit === null) {
            input.classList.add('bad');
            setStatus(t("{field} is {type}: '{value}' is not one", { field: `${p.name}.${f.name}`, type: f.type, value: input.value }), true);
            return;
          }
          input.classList.remove('bad');
          const next = rows.map((r) => r.slice());
          next[i][c] = lit;
          writeFacts(p.name, next);
        });
        td.append(input);
        tr.append(td);
      });
      const act = document.createElement('td');
      act.className = 'act';
      const del = document.createElement('button');
      del.type = 'button';
      del.className = 'del';
      del.textContent = '×';
      del.title = t('Delete this row from the program');
      del.addEventListener('click', () => writeFacts(p.name, rows.filter((_, k) => k !== i)));
      act.append(del);
      tr.append(act);
      body.append(tr);
    });
    const FILE_ROWS = 300;
    for (const { row, source } of fileRows.slice(0, FILE_ROWS)) {
      const tr = document.createElement('tr');
      tr.className = 'file';
      tr.title = t('from {source}', { source });
      tr.innerHTML = row.map((v) => `<td>${esc(v ?? '')}</td>`).join('') + `<td class="src">${esc(source)}</td>`;
      body.append(tr);
    }
    table.append(body);
    card.append(head, table);
    if (fileRows.length > FILE_ROWS || fileTotal > fileRows.length) {
      const more = document.createElement('div');
      more.className = 'dfoot';
      more.textContent = t('Showing {n} of {total} rows from files.', { n: Math.min(FILE_ROWS, fileRows.length), total: fileTotal });
      card.append(more);
    }
    if (!rows.length && !fileRows.length) {
      const none = document.createElement('div');
      none.className = 'dfoot';
      none.textContent = t('No facts yet: add a row, paste rows, or load a file.');
      card.append(none);
    }

    paste.innerHTML = `<textarea placeholder="${esc(t('One row per line; columns separated by tabs (as copied from a spreadsheet), commas or semicolons. A header row with the column names is skipped.'))}"></textarea>`
      + `<div class="dfoot"><button type="button" class="ghost small" data-act="add">${t('Add rows')}</button><button type="button" class="ghost small" data-act="cancel">${t('Cancel')}</button><span class="msg"></span></div>`;
    paste.addEventListener('click', (e) => {
      const act = e.target.closest('button')?.dataset.act;
      if (act === 'cancel') paste.hidden = true;
      if (act !== 'add') return;
      const msg = paste.querySelector('.msg');
      let lines = parsePasted(paste.querySelector('textarea').value);
      if (lines.length && lines[0].map((x) => x.trim().toLowerCase()).join() === p.fields.map((f) => f.name.toLowerCase()).join()) lines = lines.slice(1);
      const added = [];
      for (const [n, cells] of lines.entries()) {
        if (cells.length !== p.fields.length) {
          msg.textContent = t('line {line}: {n} column(s), {name} has {m}', { line: n + 1, n: cells.length, name: p.name, m: p.fields.length });
          return;
        }
        const lits = cells.map((v, c) => literalFor(p.fields[c].type, v));
        const bad = lits.indexOf(null);
        if (bad >= 0) {
          msg.textContent = `line ${n + 1}: '${cells[bad]}' is not ${p.fields[bad].type} (${p.fields[bad].name})`;
          return;
        }
        added.push(lits);
      }
      if (added.length) writeFacts(p.name, [...rows, ...added]);
    });
    card.append(paste);
    return card;
  }

  // ---- autocompletion ----

  const TYPES = [
    ['counter', t('numbers each derived fact')],
    ['int', t('integer')],
    ['real', t('floating point number')],
    ['date', t('date (kept as a string)')],
    ['string', t('text')],
    ['string[n]', t('text of at most n characters')],
  ];
  const COMPARISONS = [
    ['lt', 'lt(A, B): A < B'],
    ['gt', 'gt(A, B): A > B'],
    ['le', 'le(A, B): A ≤ B'],
    ['ge', 'ge(A, B): A ≥ B'],
    ['eq', t('eq(A, B): A = B; binds A when it is unbound')],
    ['ne', 'ne(A, B): A ≠ B'],
  ];
  const FUNCTIONS = [
    ['abs', 'abs(X)'],
    ['min', t('min(A, B); in a head, min(X) is an aggregate')],
    ['max', t('max(A, B); in a head, max(X) is an aggregate')],
    ['mod', 'mod(A, B)'],
    ['int', t('int(X): to an integer')],
    ['real', t('real(X): to a real')],
    ['str', t('str(X): to a string')],
    ['len', t('len(S): length of a string')],
    ['concat', 'concat(A, B, …)'],
    ['count', t('count() or count(X): aggregate, in a head')],
    ['sum', t('sum(X): aggregate, in a head')],
    ['avg', t('avg(X): aggregate, in a head')],
  ];
  const SECTIONS = ['declare', 'facts', 'rules', 'restrictions', 'weak', 'goal'];
  const WORD_END = /[\p{L}_][\p{L}\p{N}_]*$/u;

  const popup = document.createElement('ul');
  popup.className = 'complete';
  popup.hidden = true;
  popup.setAttribute('role', 'listbox');
  src.parentElement.append(popup);
  let choices = [];
  let chosen = 0;
  let completing = null; // { start, pos }

  // Width of one character of the editor's font.
  const charWidth = (() => {
    const probe = document.createElement('span');
    probe.style.cssText = 'position:absolute;visibility:hidden;white-space:pre;font:var(--code-size)/var(--code-line) var(--mono)';
    probe.textContent = 'M'.repeat(100);
    src.parentElement.append(probe);
    const w = probe.getBoundingClientRect().width / 100;
    probe.remove();
    return w || 8.4;
  })();

  function completionContext() {
    const pos = src.selectionStart;
    if (pos !== src.selectionEnd) return null;
    const text = src.value;
    const tok = tokenize(text).find(([a, b]) => a < pos && pos <= b);
    if (tok && (tok[2] === 'c' || tok[2] === 's')) return null; // no help inside comments and strings
    const before = text.slice(0, pos);
    const prefix = WORD_END.exec(before)?.[0] ?? '';
    const head = before.slice(0, pos - prefix.length);
    const sections = [...head.matchAll(/(?:^|\n)[ \t]*(declare|facts|rules|restrictions|weak|goal)\b(?![ \t]*\()/gi)];
    const section = sections.length ? sections[sections.length - 1][1].toLowerCase() : '';
    return { pos, start: pos - prefix.length, prefix, head, section, text };
  }

  // Suggestions for the context; `typePosition` is true right after a field name.
  function suggestions(ctx) {
    const { prefix, head, section, text, pos } = ctx;
    const list = [];
    const add = (label, detail, insert, kind) => list.push({ label, detail, insert: insert ?? label, kind });
    const sinceItem = head.slice(head.lastIndexOf(';') + 1);
    if (section === 'declare') {
      if (/[(,]\s*[\p{L}_][\p{L}\p{N}_]*\s+$/u.test(sinceItem)) {
        TYPES.forEach(([t, d]) => add(t, d, t === 'string[n]' ? 'string[' : t, 'type'));
        return { list, typePosition: true };
      }
      if (/\)\s*$/.test(sinceItem)) {
        add('ext', t('its facts come from outside: a facts section or data files'), 'ext', 'keyword');
        return { list, typePosition: false };
      }
      if (/[(,]\s*$/.test(sinceItem) || /[(,]\s*$/.test(head)) return { list: [], typePosition: false }; // a field name is being typed
    }
    if (/^[\p{Lu}_]/u.test(prefix)) {
      // the variables of the clause around the caret
      const end = text.indexOf(';', pos);
      const clause = sinceItem + text.slice(pos, end < 0 ? text.length : end);
      const seen = new Set();
      for (const m of clause.matchAll(/(?<![\p{L}\p{N}_'])[\p{Lu}_][\p{L}\p{N}_]*/gu)) {
        if (m[0] !== '_' && m[0] !== prefix) seen.add(m[0]);
      }
      [...seen].sort().forEach((v) => add(v, 'variable', v, 'var'));
      return { list, typePosition: false };
    }
    const atLineStart = /(^|\n)[ \t]*$/.test(head);
    if (atLineStart) SECTIONS.forEach((s) => add(s, 'section', s, 'section'));
    for (const p of outline?.preds ?? []) {
      add(p.name, `${p.name}(${p.fields.map((f) => `${f.name} ${f.type}`).join(', ')})${p.ext ? ' ext' : ''}`, `${p.name}(`, 'predicate');
    }
    if (section === 'restrictions') add('incorr_db', t('incorr_db(message) :- body; reports a violation'), 'incorr_db(', 'restriction');
    if (section === 'weak') add('penalty', t('penalty(weight, level) :- body; a cost for each way the body holds'), 'penalty(', 'restriction');
    if (section !== 'declare') {
      COMPARISONS.forEach(([n, d]) => add(n, d, `${n}(`, 'comparison'));
      FUNCTIONS.forEach(([n, d]) => add(n, d, `${n}(`, 'function'));
    }
    return { list, typePosition: false };
  }

  function closeCompletion() {
    popup.hidden = true;
    completing = null;
  }

  function updateCompletion(force) {
    const ctx = completionContext();
    if (!ctx) return closeCompletion();
    const { list, typePosition } = suggestions(ctx);
    const p = ctx.prefix.toLowerCase();
    const seen = new Set();
    choices = list
      .filter((c) => c.label.toLowerCase().startsWith(p) && c.label !== ctx.prefix)
      .filter((c) => !seen.has(c.label) && seen.add(c.label))
      .sort((a, b) => (a.label.startsWith(ctx.prefix) ? 0 : 1) - (b.label.startsWith(ctx.prefix) ? 0 : 1) || a.label.localeCompare(b.label));
    if (!choices.length || !(force || ctx.prefix.length >= 1 || typePosition)) return closeCompletion();
    completing = { start: ctx.start, pos: ctx.pos };
    chosen = 0;
    renderCompletion(ctx);
  }

  function renderCompletion(ctx) {
    popup.replaceChildren(...choices.map((c, i) => {
      const li = document.createElement('li');
      li.setAttribute('role', 'option');
      li.className = i === chosen ? 'active' : '';
      li.innerHTML = `<span class="lbl">${esc(c.label)}</span><span class="kind">${esc(c.kind)}</span><span class="det">${esc(c.detail)}</span>`;
      li.addEventListener('mousedown', (e) => {
        e.preventDefault(); // keep the focus in the editor
        acceptCompletion(i);
      });
      return li;
    }));
    // Place the list under the caret (the editor's font is monospaced).
    const before = ctx.text.slice(0, ctx.start);
    const line = before.split('\n').length - 1;
    const col = before.length - before.lastIndexOf('\n') - 1;
    const style = getComputedStyle(src);
    const left = parseFloat(style.paddingLeft) + col * charWidth - src.scrollLeft;
    let top = parseFloat(style.paddingTop) + (line + 1) * LINE - src.scrollTop + 2;
    popup.hidden = false;
    const room = src.clientHeight - top;
    if (room < popup.offsetHeight && top - LINE - popup.offsetHeight > 0) top = top - LINE - popup.offsetHeight - 4;
    popup.style.left = `${Math.max(0, Math.min(left, src.clientWidth - popup.offsetWidth))}px`;
    popup.style.top = `${top}px`;
    popup.children[chosen]?.scrollIntoView({ block: 'nearest' });
  }

  function acceptCompletion(i) {
    const c = choices[i];
    if (!c || !completing) return;
    src.setRangeText(c.insert, completing.start, src.selectionStart, 'end');
    closeCompletion();
    src.dispatchEvent(new Event('input'));
    src.focus();
  }

  src.addEventListener('keydown', (e) => {
    if (e.key === ' ' && e.ctrlKey) {
      e.preventDefault();
      updateCompletion(true);
      return;
    }
    if (popup.hidden) return;
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault();
      chosen = (chosen + (e.key === 'ArrowDown' ? 1 : choices.length - 1)) % choices.length;
      [...popup.children].forEach((li, i) => li.classList.toggle('active', i === chosen));
      popup.children[chosen]?.scrollIntoView({ block: 'nearest' });
    } else if ((e.key === 'Enter' && !e.ctrlKey && !e.metaKey) || e.key === 'Tab') {
      e.preventDefault();
      e.stopImmediatePropagation(); // not a newline, not four spaces
      acceptCompletion(chosen);
    } else if (e.key === 'Escape') {
      e.preventDefault();
      closeCompletion();
    }
  });
  src.addEventListener('input', (e) => {
    // Only typing opens the list; deleting updates it while it is open.
    if (e.inputType === 'insertText' || e.inputType === 'insertCompositionText') updateCompletion(false);
    else if (e.inputType?.startsWith('delete') && !popup.hidden) updateCompletion(false);
    else closeCompletion();
  });
  src.addEventListener('blur', closeCompletion);
  src.addEventListener('scroll', closeCompletion);
  src.addEventListener('click', closeCompletion);

  // ---- wiring ----

  function applyPragma(text) {
    const m = /\/\/\s*mode:\s*(compute|search|stable)/i.exec(text.slice(0, 400));
    if (!m) return;
    modeSel.value = { compute: '0', search: '2', stable: '3' }[m[1].toLowerCase()];
    writeStore(MODE_KEY, modeSel.value);
  }

  src.addEventListener('scroll', syncScroll);
  src.addEventListener('input', () => {
    // an edit ends what pointed into the old text: the graph's highlight, the step-by-step replay
    focus = null;
    stopDebug();
    const lines = lineStarts(src.value).length;
    for (const l of [...breakpoints]) if (l > lines) breakpoints.delete(l);
    render();
    writeStore(DRAFT_KEY, src.value);
    clearTimeout(checkTimer);
    checkTimer = setTimeout(check, 250);
  });
  src.addEventListener('mousedown', clearFocus);
  src.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') clearFocus();
    if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) {
      e.preventDefault();
      stopDebug();
      runProgram();
    } else if (e.key === 'Tab' && !e.ctrlKey && !e.altKey) {
      e.preventDefault();
      src.setRangeText('    ', src.selectionStart, src.selectionEnd, 'end');
      src.dispatchEvent(new Event('input'));
    }
  });
  runBtn.addEventListener('click', () => { stopDebug(); runProgram(); });
  /**
   * Step replays step-wise evaluation, so it is enabled when the program can
   * be computed - in Search mode too, which it then switches to Compute.
   */
  function syncStepButton() {
    const b = $('stepRun');
    if (!engine) { b.disabled = true; return; }
    let r = null;
    try { r = call(src.value, 8); } catch { instantiate().then((x) => { engine = x; }); } // a trap spoils the instance
    const errors = !r || r.diagnostics.some((d) => d.severity === 'error');
    b.disabled = errors;
    b.title = !errors
      ? (modeCode() !== 0
        ? t("Debug: run the program step by step, as the evaluation goes (in Compute) - F10 the next step, F8 on to the next breakpoint (click a rule's line number to set one), Esc ends")
        : t("Debug: run the program step by step, as the evaluation goes - F10 the next step, F8 on to the next breakpoint (click a rule's line number to set one), Esc ends"))
      : modeCode() !== 0 && r && !diags.some((d) => d.severity === 'error')
        ? t('Debug replays Compute, and this program runs only in Search; the Picture tab plays the search as a film')
        : t('Debug needs a program Compute can run: correct the errors first');
  }
  modeSel.addEventListener('change', () => {
    writeStore(MODE_KEY, modeSel.value);
    stopDebug();
    syncStepButton();
    runProgram();
  });

  // The examples list shows which example is loaded. Once the text differs
  // from every example it shows "Edited program" -- a label, not a choice:
  // it cannot be selected and is hidden while an example is loaded unchanged.
  // Choosing an example (again) loads it.
  // the examples with their comments in the page's language (web/i18n/<lang>.js), else in English
  const english = window.DLQ_EXAMPLES || [];
  const examples = window.DLQi18n?.examples ?? english;
  const select = $('examples');
  const edited = new Option(t('Edited program'), '');
  edited.disabled = true;
  select.append(edited, ...examples.map((ex, i) => new Option(t('Example: {name}', { name: ex.name }), String(i))));
  function showLoadedExample() {
    // an example, in this language or in English, unchanged
    let i = examples.findIndex((ex) => ex.source === src.value);
    if (i < 0) i = english.findIndex((ex) => ex.source === src.value);
    edited.hidden = i >= 0;
    select.value = i >= 0 ? String(i) : '';
    // remembered, so that the next visit opens it in the language it is in then
    if (i >= 0) writeStore(EXAMPLE_KEY, examples[i].name);
    else if (readStore(EXAMPLE_KEY)) { try { localStorage.removeItem(EXAMPLE_KEY); } catch { /* storage unavailable */ } }
    select.title = i >= 0 ? t('Load an example program') : t('The program has been edited; choose an example to load it (your edits are replaced)');
  }
  select.addEventListener('change', () => {
    const ex = examples[Number(select.value)];
    if (!ex || select.value === '') {
      showLoadedExample();
      return;
    }
    src.value = ex.source;
    src.scrollTop = 0;
    modeSel.value = '0';
    applyPragma(ex.source);
    // an example with a picture opens on it, playing
    picAutoplay = Boolean(window.DLQPicture && DLQPicture.parse(ex.source));
    if (!picAutoplay && view === 'picture') setView('model');
    src.dispatchEvent(new Event('input'));
    runProgram();
  });
  src.addEventListener('input', showLoadedExample);

  // ---- links: the IDE opened in a given state ----
  //
  //   ide/#example=minpath&view=graph&graph=pdg&node=path
  //   ide/#example=minpath&debug=3        (step 3 of a debugging session)
  //   ide/#example=ancestors&why=ancestor:4   (the derivation of a fact)
  //   ide/#example=towers-of-hanoi&view=picture&frame=7
  //
  // The state is in the fragment, so that every such link is the one page
  // ide/ to a search engine, not a page of its own. A link of the older form,
  // with the state in the query (ide/?example=...), opens the same and shows
  // the address in the fragment's form.
  //
  // example: an example's name as the examples list shows it; mode: compute,
  // search or stable; view: model, graph or picture; tab: a relation; graph:
  // pdg, goa, gza or vars:R1; node: a graph node to go to; debug: a step;
  // why: relation:row; frame: a picture's frame, still; show: film, the
  // search that found the models; left: data.
  const link = new URLSearchParams(location.hash.includes('=') ? location.hash.slice(1) : location.search);
  if (location.search.includes('=') && !location.hash.includes('=')) {
    history.replaceState(null, '', `${location.pathname}#${location.search.slice(1)}`);
  }

  function linkedExample() {
    const name = link.get('example');
    return name ? examples.find((ex) => ex.name === name) : null;
  }

  async function applyLink() {
    const mode = { compute: '0', search: '2', stable: '3' }[link.get('mode') ?? ''];
    if (mode && mode !== modeSel.value) {
      modeSel.value = mode;
      await runProgram();
    }
    const tab = link.get('tab');
    if (tab) { activeTab = tab; if (lastResult) showResult(lastResult, lastMs); }
    if (link.get('left') === 'data') setLeftView('data');
    const step = link.get('debug');
    if (step !== null) {
      await startDebug();
      if (dbg) showStep(Number(step) || 0);
      if (tab && dbg) { dbg.follow = false; $('dbgFollow').checked = false; activeTab = tab; showResult(lastResult, lastMs); }
    }
    const why = /^(.+):(\d+)$/.exec(link.get('why') ?? '');
    if (why) explain(why[1], Number(why[2]));
    const v = link.get('view');
    if (v === 'model' || v === 'graph' || v === 'picture') setView(v);
    const kind = link.get('graph');
    if (kind && graphList().some((g) => g.kind === kind)) {
      activeGraph = kind;
      refreshGraphs();
      if (view !== 'graph') setView('graph');
    }
    const node = link.get('node');
    const g = graphList().find((x) => x.kind === activeGraph);
    if (node && g) {
      if (view !== 'graph') setView('graph');
      nodeClicked(g, node);
    }
    if (link.get('show') === 'film' && !$('picShow').hidden) {
      $('picShow').value = 'film';
      refreshPicture();
    }
    const frame = link.get('frame');
    if (frame !== null && picture && !picture.error) {
      if (view !== 'picture') setView('picture');
      seekPicture(Number(frame) || 0);
    }
  }

  async function init() {
    const saved = readStore(MODE_KEY);
    if (saved && [...modeSel.options].some((o) => o.value === saved)) modeSel.value = saved;
    const linked = linkedExample();
    // an unchanged example opens in this language; an edited program as it was left
    // (a program kept before that is an English example, unchanged, is that example too)
    const draft = readStore(DRAFT_KEY);
    const kept = examples.find((ex) => ex.name === readStore(EXAMPLE_KEY))
      ?? examples[english.findIndex((ex) => ex.source === draft)];
    src.value = linked ? linked.source : kept ? kept.source : readStore(DRAFT_KEY) ?? examples[0]?.source ?? '';
    if (linked) { modeSel.value = '0'; applyPragma(linked.source); writeStore(DRAFT_KEY, src.value); }
    showLoadedExample();
    render();
    runBtn.disabled = true;
    $('stepRun').disabled = true;
    try {
      const b64 = window.DLQ_WASM_BASE64;
      if (!b64) throw new Error('web/dlq-wasm.js is missing: run node tools/build-web.mjs');
      const bin = atob(b64);
      wasmBytes = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) wasmBytes[i] = bin.charCodeAt(i);
      engine = await instantiate();
      runBtn.disabled = false;
      syncStepButton();
      setStatus(t('ready — Ctrl+Enter runs'));
      const first = !readStore(SEEN_KEY);
      await runProgram();
      await applyLink();
      // a first visit gets one hint, once
      if (first && !link.toString()) setStatus(t('New here? Run, or Debug to go step by step; ? opens the keys and the guide'));
      writeStore(SEEN_KEY, '1');
      document.documentElement.dataset.ready = '1'; // for the guide's screenshots
    } catch (e) {
      setStatus(e.message, true);
    }
  }

  init();
})();
