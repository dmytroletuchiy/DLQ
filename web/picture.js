// Pictures of a program's results: drawn on a canvas, played as an
// animation, recorded as a video. A program asks for one with a comment
// line, as it does for its evaluation mode:
//
//   // picture: towers plan start stick
//       the Towers of Hanoi: plan(move, ring, from, to) played from the
//       rings' places in start(r1, r2, ..), the sticks in stick's order
//   // picture: colouring border colour
//       a map: regions joined by border(a, b), coloured by colour(region,
//       colour) - in the order the evaluation derived the colours, one
//       model after another
//   // picture: stacks plan start
//       the blocks world: plan(move, block, to) played from start, whose
//       columns are the blocks and whose row says what each stands on
//   // picture: seating at like dislike
//       guests at tables, at(person, table), friends and foes joined; one
//       seating (model) after another
//   // picture: spread edge dist
//       a breadth-first search: dist(node, d) revealed ring by ring around
//       the start over the graph edge(a, b)
//   // picture: trees edge arc tree_cost best_cost root
//       candidate spanning trees of edge(from, to, cost): each tree's
//       arc(tree, from, to, cost) and its cost, then the cheapest
//
// A picture is a list of frames; the player moves a time t over them: at a
// whole t it shows that frame, between two it animates the change.
(function () {
  'use strict';

  // ---- reading the result ----

  function relationsOf(result, model) {
    if (result.search) {
      const m = result.models[model];
      return [...(m ? m.relations : []), ...result.relations];
    }
    return result.relations;
  }

  function need(rels, name) {
    const r = rels.find((x) => x.name === name);
    if (!r) throw new Error(`the picture needs a relation '${name}'`);
    return r;
  }

  // ---- drawing helpers ----

  const NAMED = {
    red: '#e5484d', green: '#30a46c', blue: '#3e63dd', yellow: '#f5c400', orange: '#f76b15',
    purple: '#8e4ec6', pink: '#d6409f', brown: '#a47148', cyan: '#05a2c2', teal: '#12a594',
    black: '#333333', white: '#f4f4f4', grey: '#8b8d98', gray: '#8b8d98',
  };
  const RING_COLOURS = ['#e5484d', '#f76b15', '#f5c400', '#30a46c', '#3e63dd', '#8e4ec6', '#d6409f', '#05a2c2'];

  function colourOf(name) {
    const key = String(name).toLowerCase();
    if (NAMED[key]) return NAMED[key];
    let h = 0;
    for (const ch of key) h = (h * 31 + ch.charCodeAt(0)) % 360;
    return `hsl(${h} 65% 55%)`;
  }

  function theme() {
    const css = getComputedStyle(document.documentElement);
    const v = (name, fallback) => css.getPropertyValue(name).trim() || fallback;
    return { fg: v('--fg', '#1d1f23'), muted: v('--muted', '#6b7280'), line: v('--line', '#e4e4e0'), panel: v('--panel', '#ffffff'), accent: v('--accent', '#2f5fd0') };
  }

  const ease = (p) => (p < 0.5 ? 2 * p * p : 1 - (-2 * p + 2) ** 2 / 2);

  function roundRect(ctx, x, y, w, h, r) {
    ctx.beginPath();
    ctx.roundRect(x, y, w, h, Math.min(r, w / 2, h / 2));
  }

  // ---- the Towers of Hanoi ----

  function towers(result, args) {
    const [planName = 'plan', startName = 'start', stickName = 'stick'] = args;
    const rels = relationsOf(result, 0);
    const plan = need(rels, planName);
    const start = need(rels, startName);
    if (!start.rows.length) throw new Error(`'${startName}' has no rows`);
    const places = start.rows[0].map(String);
    const listed = rels.find((x) => x.name === stickName);
    const sticks = listed ? listed.rows.map((r) => String(r[0])) : [...new Set(places.concat(plan.rows.flatMap((r) => [String(r[2]), String(r[3])])))];
    const moves = plan.rows.slice().sort((a, b) => a[0] - b[0]).map((r) => ({ ring: Number(r[1]), from: String(r[2]), to: String(r[3]) }));
    const rings = places.length;
    const states = [places];
    for (const m of moves) {
      const next = states[states.length - 1].slice();
      next[m.ring - 1] = m.to;
      states.push(next);
    }

    const caption = (i) => (i === 0
      ? `${rings} rings on ${places[0]}: move them to ${states[states.length - 1][0]}, never a larger ring on a smaller one`
      : `Move ${i} of ${moves.length}: ring ${moves[i - 1].ring}, ${moves[i - 1].from} → ${moves[i - 1].to}`);

    function draw(ctx, w, h, i, p, th) {
      const base = h * 0.78;
      const top = h * 0.2;
      const colW = w / sticks.length;
      const ringH = Math.min(26, (base - top - 30) / (rings + 1));
      const maxW = colW * 0.8;
      const minW = Math.max(28, maxW * 0.28);
      const widthOf = (ring) => minW + ((maxW - minW) * (ring - 1)) / Math.max(1, rings - 1);
      const xOf = (stick) => colW * (sticks.indexOf(stick) + 0.5);
      // the base and the sticks
      ctx.fillStyle = th.muted;
      roundRect(ctx, w * 0.04, base, w * 0.92, 8, 4);
      ctx.fill();
      for (const s of sticks) {
        roundRect(ctx, xOf(s) - 4, top, 8, base - top, 4);
        ctx.fill();
        ctx.fillStyle = th.muted;
        ctx.font = `14px system-ui, sans-serif`;
        ctx.textAlign = 'center';
        ctx.fillText(s, xOf(s), base + 28);
      }
      const moving = p > 0 && moves[i] ? moves[i].ring : 0;
      const state = states[i];
      const heightOf = (st, ring) => {
        // rings below this one on the same stick: the larger ones
        let n = 0;
        for (let k = ring + 1; k <= rings; k++) if (st[k - 1] === st[ring - 1]) n++;
        return base - (n + 1) * ringH;
      };
      const drawRing = (ring, cx, y) => {
        const rw = widthOf(ring);
        ctx.fillStyle = RING_COLOURS[(ring - 1) % RING_COLOURS.length];
        roundRect(ctx, cx - rw / 2, y + 1, rw, ringH - 2, ringH / 2);
        ctx.fill();
        ctx.fillStyle = 'rgba(255,255,255,0.92)';
        ctx.font = `600 ${Math.round(ringH * 0.55)}px system-ui, sans-serif`;
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillText(String(ring), cx, y + ringH / 2 + 1);
        ctx.textBaseline = 'alphabetic';
      };
      for (let ring = rings; ring >= 1; ring--) {
        if (ring !== moving) drawRing(ring, xOf(state[ring - 1]), heightOf(state, ring));
      }
      if (moving) {
        // up, across, down
        const m = moves[i];
        const after = states[i + 1];
        const x0 = xOf(m.from);
        const x1 = xOf(m.to);
        const y0 = heightOf(state, m.ring);
        const y1 = heightOf(after, m.ring);
        const lift = top - ringH - 10;
        const q = ease(p);
        let x;
        let y;
        if (q < 0.3) { x = x0; y = y0 + (lift - y0) * (q / 0.3); }
        else if (q < 0.7) { x = x0 + (x1 - x0) * ((q - 0.3) / 0.4); y = lift; }
        else { x = x1; y = lift + (y1 - lift) * ((q - 0.7) / 0.3); }
        drawRing(m.ring, x, y);
      }
    }

    return { frames: states.length, caption, draw };
  }

  // ---- a map to colour ----

  // A force-directed layout, the same every time: neighbours pull, all push.
  function layoutGraph(nodes, edges) {
    const n = nodes.length;
    const idx = new Map(nodes.map((v, i) => [v, i]));
    const pos = nodes.map((_, i) => [Math.cos((2 * Math.PI * i) / n), Math.sin((2 * Math.PI * i) / n)]);
    const links = edges.map(([a, b]) => [idx.get(a), idx.get(b)]).filter(([a, b]) => a !== b);
    const k = 1 / Math.sqrt(Math.max(1, n));
    for (let it = 0, temp = 0.2; it < 400; it++, temp *= 0.985) {
      const d = pos.map(() => [0, 0]);
      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < n; b++) {
          const dx = pos[a][0] - pos[b][0];
          const dy = pos[a][1] - pos[b][1];
          const dist = Math.max(0.01, Math.hypot(dx, dy));
          const f = (k * k) / dist;
          d[a][0] += (dx / dist) * f; d[a][1] += (dy / dist) * f;
          d[b][0] -= (dx / dist) * f; d[b][1] -= (dy / dist) * f;
        }
      }
      for (const [a, b] of links) {
        const dx = pos[a][0] - pos[b][0];
        const dy = pos[a][1] - pos[b][1];
        const dist = Math.max(0.01, Math.hypot(dx, dy));
        const f = (dist * dist) / k;
        d[a][0] -= (dx / dist) * f; d[a][1] -= (dy / dist) * f;
        d[b][0] += (dx / dist) * f; d[b][1] += (dy / dist) * f;
      }
      for (let a = 0; a < n; a++) {
        const len = Math.max(0.01, Math.hypot(d[a][0], d[a][1]));
        pos[a][0] += (d[a][0] / len) * Math.min(len, temp);
        pos[a][1] += (d[a][1] / len) * Math.min(len, temp);
      }
    }
    const xs = pos.map((p) => p[0]);
    const ys = pos.map((p) => p[1]);
    const [x0, x1, y0, y1] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
    return new Map(nodes.map((v, i) => [v, [(pos[i][0] - x0) / (x1 - x0 || 1), (pos[i][1] - y0) / (y1 - y0 || 1)]]));
  }

  function colouring(result, args) {
    const [edgeName = 'border', colourName = 'colour'] = args;
    const first = relationsOf(result, 0);
    const edges = need(first, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [first];
    const nodes = [...new Set(edges.flat())];
    // each model's colours, in the order the evaluation derived them
    const runs = models.map((rels) => {
      const c = need(rels, colourName);
      return c.rows.map((row, i) => ({ node: String(row[0]), colour: String(row[1]), step: c.steps ? c.steps[i] : i })).sort((a, b) => a.step - b.step);
    });
    for (const run of runs) for (const x of run) if (!nodes.includes(x.node)) nodes.push(x.node);
    const at = layoutGraph(nodes, edges);
    // frames: for each model, the empty map, then one more region coloured per frame
    const frames = [];
    runs.forEach((run, m) => {
      for (let k = 0; k <= run.length; k++) frames.push({ m, k });
    });
    if (!frames.length) frames.push({ m: -1, k: 0 });
    const label = result.search ? (m) => `Model ${m + 1} of ${runs.length}` : () => 'The model';

    const caption = (i) => {
      const f = frames[i];
      if (f.m < 0) return 'No colouring was found';
      const run = runs[f.m];
      if (f.k === 0) return `${label(f.m)}: the map before it is coloured`;
      const x = run[f.k - 1];
      return `${label(f.m)}: ${x.node} takes ${x.colour}${f.k === run.length ? ' — every region coloured' : ''}`;
    };

    function draw(ctx, w, h, i, p, th) {
      const f = frames[i];
      const next = frames[i + 1];
      const growing = p > 0 && next && next.m === f.m && next.k === f.k + 1 ? runs[f.m][f.k] : null;
      const shown = new Map((f.m >= 0 ? runs[f.m].slice(0, f.k) : []).map((x) => [x.node, x.colour]));
      const pad = Math.min(w, h) * 0.14;
      const r = Math.max(22, Math.min(46, Math.min(w, h) / (nodes.length + 2)));
      const xy = (v) => {
        const [u, t] = at.get(v);
        return [pad + u * (w - 2 * pad), pad * 0.8 + t * (h - 2.2 * pad)];
      };
      ctx.strokeStyle = th.muted;
      ctx.lineWidth = 2.5;
      for (const [a, b] of edges) {
        const [ax, ay] = xy(a);
        const [bx, by] = xy(b);
        ctx.beginPath();
        ctx.moveTo(ax, ay);
        ctx.lineTo(bx, by);
        ctx.stroke();
      }
      for (const v of nodes) {
        const [x, y] = xy(v);
        ctx.beginPath();
        ctx.arc(x, y, r, 0, 2 * Math.PI);
        ctx.fillStyle = th.panel;
        ctx.fill();
        if (shown.has(v)) {
          ctx.fillStyle = colourOf(shown.get(v));
          ctx.fill();
        } else if (growing && growing.node === v) {
          ctx.beginPath();
          ctx.arc(x, y, r * ease(p), 0, 2 * Math.PI);
          ctx.fillStyle = colourOf(growing.colour);
          ctx.fill();
        }
        ctx.beginPath();
        ctx.arc(x, y, r, 0, 2 * Math.PI);
        ctx.lineWidth = growing && growing.node === v ? 4 : 2;
        ctx.strokeStyle = growing && growing.node === v ? th.fg : th.muted;
        ctx.stroke();
        ctx.font = `600 ${Math.max(12, Math.round(r * 0.36))}px system-ui, sans-serif`;
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.lineWidth = 4;
        ctx.strokeStyle = th.panel;
        ctx.strokeText(v, x, y);
        ctx.fillStyle = th.fg;
        ctx.fillText(v, x, y);
        ctx.textBaseline = 'alphabetic';
      }
    }

    return { frames: frames.length, caption, draw };
  }

  // ---- shared: nodes, links and labels ----

  function node(ctx, x, y, r, label, th, fill, bold) {
    ctx.beginPath();
    ctx.arc(x, y, r, 0, 2 * Math.PI);
    ctx.fillStyle = fill || th.panel;
    ctx.fill();
    ctx.lineWidth = bold ? 3.5 : 1.8;
    ctx.strokeStyle = bold ? th.fg : th.muted;
    ctx.stroke();
    haloText(ctx, label, x, y, Math.max(11, Math.round(r * 0.5)), th, '600');
  }

  function haloText(ctx, text, x, y, size, th, weight = '', colour = th.fg) {
    ctx.font = `${weight} ${size}px system-ui, sans-serif`;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.lineWidth = 4;
    ctx.lineJoin = 'round';
    ctx.strokeStyle = th.panel;
    ctx.strokeText(text, x, y);
    ctx.fillStyle = colour;
    ctx.fillText(text, x, y);
    ctx.textBaseline = 'alphabetic';
  }

  /** A line between two circles, trimmed to their outlines, with an arrowhead when directed. */
  function link(ctx, a, b, r, colour, width, arrow, dash) {
    const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
    const len = Math.hypot(dx, dy) || 1;
    const [ux, uy] = [dx / len, dy / len];
    const s = [a[0] + ux * r, a[1] + uy * r];
    const e = [b[0] - ux * (r + (arrow ? 2 : 0)), b[1] - uy * (r + (arrow ? 2 : 0))];
    ctx.strokeStyle = colour;
    ctx.fillStyle = colour;
    ctx.lineWidth = width;
    ctx.setLineDash(dash || []);
    ctx.beginPath();
    ctx.moveTo(s[0], s[1]);
    ctx.lineTo(e[0] - (arrow ? ux * 8 : 0), e[1] - (arrow ? uy * 8 : 0));
    ctx.stroke();
    ctx.setLineDash([]);
    if (arrow) {
      const h = 8 + width;
      ctx.beginPath();
      ctx.moveTo(e[0], e[1]);
      ctx.lineTo(e[0] - ux * h - uy * h * 0.5, e[1] - uy * h + ux * h * 0.5);
      ctx.lineTo(e[0] - ux * h + uy * h * 0.5, e[1] - uy * h - ux * h * 0.5);
      ctx.closePath();
      ctx.fill();
    }
    return [(s[0] + e[0]) / 2, (s[1] + e[1]) / 2];
  }

  /** Positions of a graph laid out in the box, from layoutGraph's unit square. */
  function placer(at, w, h, pad) {
    return (v) => {
      const [u, t] = at.get(v);
      return [pad + u * (w - 2 * pad), pad + t * (h - 2 * pad)];
    };
  }

  // ---- the blocks world ----

  // The blocks stand on table slots; a stack keeps the slot of its bottom block.
  function stacks(result, args) {
    const [planName = 'plan', startName = 'start'] = args;
    const rels = relationsOf(result, 0);
    const plan = need(rels, planName);
    const start = need(rels, startName);
    if (!start.rows.length) throw new Error(`'${startName}' has no rows`);
    const blocks = start.columns.map(String);
    const first = new Map(blocks.map((b, k) => [b, String(start.rows[0][k])]));
    const moves = plan.rows.slice().sort((a, b) => a[0] - b[0]).map((r) => ({ block: String(r[1]), to: String(r[2]) }));
    const states = [first];
    for (const m of moves) {
      const next = new Map(states[states.length - 1]);
      next.set(m.block, m.to);
      states.push(next);
    }
    const where = (st, b) => {
      // the slot of the stack and the height in it
      let h = 0;
      let x = b;
      while (st.get(x) !== 'table' && blocks.includes(st.get(x)) && h < blocks.length) { x = st.get(x); h++; }
      return [blocks.indexOf(x), h];
    };
    const on = (st, b) => (st.get(b) === 'table' ? 'the table' : st.get(b));
    const caption = (i) => (i === 0
      ? `Start: ${blocks.filter((b) => first.get(b) !== 'table').map((b) => `${b} on ${first.get(b)}`).join(', ') || 'every block on the table'}`
      : `Move ${i} of ${moves.length}: ${moves[i - 1].block} onto ${on(states[i], moves[i - 1].block)}`);

    function draw(ctx, w, h, i, p, th) {
      const n = blocks.length;
      const size = Math.min(70, (w * 0.8) / (n * 1.6), (h * 0.7) / (n + 1.5));
      const slotW = w / n;
      const floor = h * 0.82;
      const xy = (st, b) => {
        const [slot, ht] = where(st, b);
        return [slotW * (slot + 0.5), floor - (ht + 1) * size];
      };
      ctx.fillStyle = th.muted;
      roundRect(ctx, w * 0.06, floor, w * 0.88, 8, 4);
      ctx.fill();
      const drawBlock = (b, x, y) => {
        ctx.fillStyle = RING_COLOURS[(blocks.indexOf(b) * 2 + 4) % RING_COLOURS.length];
        roundRect(ctx, x - size / 2 + 1, y + 1, size - 2, size - 2, 8);
        ctx.fill();
        ctx.fillStyle = 'rgba(255,255,255,0.95)';
        ctx.font = `700 ${Math.round(size * 0.5)}px system-ui, sans-serif`;
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillText(b, x, y + size / 2 + 1);
        ctx.textBaseline = 'alphabetic';
      };
      const m = p > 0 ? moves[i] : null;
      for (const b of blocks) if (!m || b !== m.block) drawBlock(b, ...xy(states[i], b));
      if (m) {
        const [x0, y0] = xy(states[i], m.block);
        const [x1, y1] = xy(states[i + 1], m.block);
        const lift = floor - (n + 1) * size - 8;
        const q = ease(p);
        let x;
        let y;
        if (q < 0.3) { x = x0; y = y0 + (lift - y0) * (q / 0.3); }
        else if (q < 0.7) { x = x0 + (x1 - x0) * ((q - 0.3) / 0.4); y = lift; }
        else { x = x1; y = lift + (y1 - lift) * ((q - 0.7) / 0.3); }
        drawBlock(m.block, x, y);
      }
    }

    return { frames: states.length, caption, draw };
  }

  // ---- seating at tables ----

  function seating(result, args) {
    const [atName = 'at', likeName = 'like', dislikeName = 'dislike'] = args;
    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [relationsOf(result, 0)];
    const seatings = models.map((rels) => new Map(need(rels, atName).rows.map((r) => [String(r[0]), String(r[1])])));
    const first = relationsOf(result, 0);
    const pairs = (name) => (first.find((x) => x.name === name)?.rows ?? []).map((r) => [String(r[0]), String(r[1])]);
    const likes = pairs(likeName);
    const dislikes = pairs(dislikeName);
    const people = [...new Set(seatings.flatMap((s) => [...s.keys()]))].sort();
    const tables = [...new Set(seatings.flatMap((s) => [...s.values()]))].sort((a, b) => a.localeCompare(b, undefined, { numeric: true }));
    const seats = Math.max(1, ...seatings.flatMap((s) => tables.map((t) => [...s.values()].filter((x) => x === t).length)));
    const frames = Math.max(1, seatings.length);
    const caption = (i) => (!seatings.length
      ? 'No seating was found'
      : `${result.search ? `Seating ${i + 1} of ${seatings.length}` : 'The seating'}: ${tables.map((t) => `table ${t}: ${people.filter((x) => seatings[i].get(x) === t).join(', ')}`).join(' · ')}`);

    function draw(ctx, w, h, i, p, th) {
      if (!seatings.length) return;
      const cols = tables.length;
      const R = Math.min((w / cols) * 0.26, h * 0.24);
      const centre = (t) => [(w / cols) * (tables.indexOf(t) + 0.5), h * 0.5];
      const spot = (s, person) => {
        const t = s.get(person);
        if (t === undefined) return [w / 2, h * 0.95];
        const mates = people.filter((x) => s.get(x) === t);
        const k = mates.indexOf(person);
        const a = -Math.PI / 2 + (2 * Math.PI * k) / Math.max(seats, mates.length);
        const [cx, cy] = centre(t);
        return [cx + Math.cos(a) * R * 1.55, cy + Math.sin(a) * R * 1.55];
      };
      const now = seatings[i];
      const next = seatings[i + 1];
      const q = next ? ease(p) : 0;
      const pos = new Map(people.map((x) => {
        const a = spot(now, x);
        if (!q) return [x, a];
        const b = spot(next, x);
        return [x, [a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q]];
      }));
      for (const t of tables) {
        const [cx, cy] = centre(t);
        ctx.beginPath();
        ctx.arc(cx, cy, R, 0, 2 * Math.PI);
        ctx.fillStyle = th.line;
        ctx.fill();
        haloText(ctx, `table ${t}`, cx, cy, Math.max(12, Math.round(R * 0.22)), th, '600', th.muted);
      }
      const pr = Math.max(16, Math.min(30, R * 0.34));
      for (const [a, b] of likes) if (pos.has(a) && pos.has(b)) link(ctx, pos.get(a), pos.get(b), pr, '#30a46c', 2.5, false);
      for (const [a, b] of dislikes) if (pos.has(a) && pos.has(b)) link(ctx, pos.get(a), pos.get(b), pr, '#e5484d', 1.5, false, [5, 5]);
      for (const x of people) node(ctx, ...pos.get(x), pr, x, th, th.panel);
    }

    return { frames, caption, draw };
  }

  // ---- a breadth-first search, ring by ring ----

  function spread(result, args) {
    const [edgeName = 'edge', distName = 'dist'] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const dist = need(rels, distName);
    const d = new Map();
    const step = new Map();
    dist.rows.forEach((r, k) => {
      d.set(String(r[0]), Number(r[1]));
      step.set(String(r[0]), dist.steps ? dist.steps[k] : Number(r[1]));
    });
    const nodes = [...new Set(edges.flat().concat([...d.keys()]))];
    const rings = [...new Set(d.values())].sort((a, b) => a - b);
    const outside = nodes.filter((v) => !d.has(v)).sort();
    const centre = nodes.find((v) => d.get(v) === rings[0]);
    // ring k: the nodes at distance rings[k], spread round it; each child near its parent
    const angle = new Map();
    rings.forEach((r) => {
      const these = nodes.filter((v) => d.get(v) === r);
      const parentAngle = (v) => {
        const ps = edges.filter(([a, b]) => (a === v && d.get(b) === r - 1) || (b === v && d.get(a) === r - 1)).map(([a, b]) => angle.get(a === v ? b : a));
        return ps.length ? ps.reduce((s, x) => s + x, 0) / ps.length : 0;
      };
      these.sort((a, b) => parentAngle(a) - parentAngle(b) || a.localeCompare(b));
      these.forEach((v, k) => angle.set(v, r === rings[0] ? 0 : (2 * Math.PI * (k + 0.5)) / these.length + (r % 2) * 0.35));
    });
    const caption = (i) => {
      if (i === 0) return `Start: ${centre ?? '?'} at distance ${rings[0] ?? 0}`;
      const r = rings[i];
      if (r === undefined) return `Never reached: ${outside.join(', ') || 'nobody'}`;
      return `Step ${i}: distance ${r} — ${nodes.filter((v) => d.get(v) === r).join(', ')}`;
    };
    const frames = rings.length + (outside.length ? 1 : 0);

    function draw(ctx, w, h, i, p, th) {
      const shownUpTo = rings[Math.min(i, rings.length - 1)];
      const growing = p > 0 && rings[i + 1] !== undefined ? rings[i + 1] : null;
      // the rings fill the space left of the column of nodes never reached
      // elliptic rings, as wide and as tall as the space allows; nodes sized to the ring spacing
      const span = Math.max(1, rings[rings.length - 1] - rings[0]);
      const side = outside.length ? Math.min(110, w * 0.16) : 0;
      const [cx, cy] = [(w - side) / 2, h / 2];
      const r = Math.max(11, Math.min(26, (Math.min(cx, cy) / (span + 0.6)) * 0.42));
      const [ux, uy] = [(cx - r - 10) / span, (cy - r - 10) / span];
      const pos = new Map(nodes.filter((v) => d.has(v)).map((v) => {
        const k = d.get(v) - rings[0];
        return [v, [cx + Math.cos(angle.get(v)) * k * ux, cy + Math.sin(angle.get(v)) * k * uy]];
      }));
      outside.forEach((v, k) => pos.set(v, [w - side / 2, h * 0.3 + k * Math.min(3 * r, (h * 0.4) / Math.max(1, outside.length - 1))]));
      ctx.setLineDash([4, 6]);
      ctx.strokeStyle = th.line;
      ctx.lineWidth = 1.5;
      for (const ring of rings.slice(1)) {
        if (ring > shownUpTo && ring !== growing) continue;
        ctx.beginPath();
        ctx.ellipse(cx, cy, (ring - rings[0]) * ux, (ring - rings[0]) * uy, 0, 0, 2 * Math.PI);
        ctx.stroke();
      }
      ctx.setLineDash([]);
      const visible = (v) => (d.has(v) ? d.get(v) <= shownUpTo : i >= rings.length);
      for (const [a, b] of edges) {
        const both = visible(a) && visible(b);
        const fresh = growing !== null && ((d.get(a) === growing && visible(b)) || (d.get(b) === growing && visible(a)));
        if (!both && !fresh) {
          link(ctx, pos.get(a), pos.get(b), r, th.line, 1.2, false);
          continue;
        }
        link(ctx, pos.get(a), pos.get(b), r, fresh ? th.accent : th.muted, fresh ? 1 + 2.5 * ease(p) : 1.8, false);
      }
      for (const v of nodes) {
        const [x, y] = pos.get(v);
        if (visible(v)) {
          node(ctx, x, y, r, v, th, d.has(v) ? RING_COLOURS[(d.get(v) - rings[0]) % RING_COLOURS.length] : th.line);
          if (d.has(v)) haloText(ctx, String(d.get(v)), x + r * 0.8, y - r * 0.8, Math.round(r * 0.55), th, '700', th.accent);
        } else if (growing !== null && d.get(v) === growing) {
          ctx.globalAlpha = ease(p);
          node(ctx, x, y, r, v, th, RING_COLOURS[(d.get(v) - rings[0]) % RING_COLOURS.length], true);
          ctx.globalAlpha = 1;
        } else {
          node(ctx, x, y, r * 0.8, v, th, th.panel);
        }
      }
    }

    return { frames, caption, draw };
  }

  // ---- candidate trees and the cheapest ----

  function trees(result, args) {
    const [edgeName = 'edge', arcName = 'arc', costName = 'tree_cost', bestName = 'best_cost', rootName = 'root'] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => ({ a: String(r[0]), b: String(r[1]), c: r[2] }));
    const arcs = need(rels, arcName).rows;
    const costs = need(rels, costName).rows.map((r) => ({ tree: r[0], cost: r[1] })).sort((x, y) => x.tree - y.tree);
    const best = rels.find((x) => x.name === bestName)?.rows[0]?.[0];
    const root = rels.find((x) => x.name === rootName)?.rows[0]?.[0];
    const nodes = [...new Set(edges.flatMap((e) => [e.a, e.b]))];
    const at = layoutGraph(nodes, edges.map((e) => [e.a, e.b]));
    const arcsOf = (tree) => new Set(arcs.filter((r) => r[0] === tree).map((r) => `${r[1]}>${r[2]}`));
    const frames = costs.length + (best !== undefined ? 1 : 0);
    const bestTrees = costs.filter((x) => x.cost === best);
    const caption = (i) => (i < costs.length
      ? `Candidate ${i + 1} of ${costs.length}: costs ${costs[i].cost}${costs[i].cost === best ? ' — the least' : ''}`
      : `The minimum spanning tree${bestTrees.length > 1 ? 's' : ''}: cost ${best}`);

    function draw(ctx, w, h, i, p, th) {
      const xy = placer(at, w, h, Math.min(w, h) * 0.13);
      const r = Math.max(18, Math.min(30, Math.min(w, h) / (nodes.length * 2.2)));
      const showing = i < costs.length ? [costs[i].tree] : bestTrees.map((x) => x.tree);
      const chosen = new Set(showing.flatMap((t) => [...arcsOf(t)]));
      const final = i >= costs.length;
      for (const e of edges) {
        const on = chosen.has(`${e.a}>${e.b}`);
        const colour = on ? (final ? '#30a46c' : th.accent) : th.line;
        const mid = link(ctx, xy(e.a), xy(e.b), r, on ? colour : th.muted, on ? 4 : 1.3, true, on ? null : [5, 5]);
        haloText(ctx, String(e.c), mid[0], mid[1], 14, th, '700', on ? colour : th.muted);
      }
      for (const v of nodes) node(ctx, ...xy(v), r, v, th, v === root ? th.line : th.panel, v === root);
      if (p > 0) {
        // fade towards the next frame
        ctx.fillStyle = th.panel;
        ctx.globalAlpha = Math.sin(Math.PI * p) * 0.35;
        ctx.fillRect(0, 0, w, h);
        ctx.globalAlpha = 1;
      }
    }

    return { frames, caption, draw };
  }

  const KINDS = { towers, colouring, stacks, seating, spread, trees };

  // ---- the public face ----

  /** The picture a program asks for, or null: { kind, args }. */
  function parse(text) {
    const m = /^[ \t]*\/\/[ \t]*picture:[ \t]*(\S+)[ \t]*([^\n]*)$/m.exec(text);
    if (!m) return null;
    return { kind: m[1].toLowerCase(), args: m[2].trim().split(/\s+/).filter(Boolean) };
  }

  /** A picture of the result: { frames, caption(i), draw(ctx, w, h, i, p, theme) } or { error }. */
  function build(spec, result) {
    const make = KINDS[spec.kind];
    if (!make) return { error: `there is no picture '${spec.kind}' (there are: ${Object.keys(KINDS).join(', ')})` };
    if (!result || !result.ran) return { error: 'run the program to see its picture' };
    try {
      return make(result, spec.args);
    } catch (e) {
      return { error: e.message };
    }
  }

  /** Draws the picture at time t (frame floor(t), animating towards the next) with its caption. */
  function render(ctx, w, h, pic, t, th, opts = {}) {
    const i = Math.min(Math.floor(t), pic.frames - 1);
    // a frame holds still for the first part of its time, then animates
    const p = i < pic.frames - 1 ? Math.max(0, Math.min(1, (t - i - HOLD) / (1 - HOLD))) : 0;
    ctx.fillStyle = th.panel;
    ctx.fillRect(0, 0, w, h);
    // the caption: a line under the picture, sized to the picture but readable
    const font = Math.max(13, Math.min(opts.brand ? 30 : 17, Math.round(h * 0.04)));
    const capH = font * 2.6;
    let caption;
    ctx.save();
    try {
      pic.draw(ctx, w, h - capH, i, p, th);
      caption = pic.caption(p > 0.5 ? i + 1 : i);
    } catch (e) {
      caption = `The picture cannot be drawn: ${e.message}`;
    }
    ctx.restore();
    ctx.fillStyle = th.fg;
    ctx.font = `${font}px system-ui, sans-serif`;
    ctx.textAlign = 'center';
    ctx.fillText(caption, w / 2, h - capH * 0.42, w - 24);
    if (opts.brand) {
      ctx.fillStyle = th.muted;
      ctx.font = `${Math.round(font * 0.75)}px system-ui, sans-serif`;
      ctx.textAlign = 'right';
      ctx.fillText('DLQ · dlq-lang.org', w - 14, 24);
    }
  }

  const HOLD = 0.35;

  /** Records the whole animation as a video: resolves to a Blob. */
  function record(pic, th, frameMs, onProgress) {
    const types = ['video/webm;codecs=vp9', 'video/webm', 'video/mp4'];
    const type = types.find((x) => window.MediaRecorder && MediaRecorder.isTypeSupported(x));
    if (!type) return Promise.reject(new Error('this browser cannot record video'));
    const canvas = document.createElement('canvas');
    canvas.width = 1280;
    canvas.height = 720;
    canvas.style.cssText = 'position:fixed;left:-10000px;top:0';
    document.body.append(canvas);
    const ctx = canvas.getContext('2d');
    const stream = canvas.captureStream(30);
    const rec = new MediaRecorder(stream, { mimeType: type, videoBitsPerSecond: 4_000_000 });
    const chunks = [];
    rec.ondataavailable = (e) => { if (e.data.size) chunks.push(e.data); };
    const total = (pic.frames - 1 + 1.5) * frameMs; // a last frame held for a moment
    return new Promise((resolve) => {
      rec.onstop = () => {
        canvas.remove();
        resolve(new Blob(chunks, { type: type.split(';')[0] }));
      };
      render(ctx, 1280, 720, pic, 0, th, { brand: true });
      rec.start(250);
      const t0 = performance.now();
      const tick = () => {
        const ms = performance.now() - t0;
        render(ctx, 1280, 720, pic, Math.min(pic.frames - 1, ms / frameMs), th, { brand: true });
        onProgress?.(Math.min(1, ms / total));
        if (ms < total) requestAnimationFrame(tick);
        else rec.stop();
      };
      requestAnimationFrame(tick);
    });
  }

  window.DLQPicture = { parse, build, render, record, theme, kinds: Object.keys(KINDS) };
})();
