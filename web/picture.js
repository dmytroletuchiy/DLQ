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
//   // picture: matching can_do assign
//       two columns joined by can_do(a, b, cost?); a model's assign(a, b)
//       drawn bold; one model after another
//   // picture: pick cover ground
//       a graph cover(a, b); the nodes of a model's ground(node) filled
//   // picture: arcs edge in_tree root
//       a weighted directed graph edge(a, b, cost?); a model's in_tree(a, b, ..)
//       arcs drawn bold; root(node) ringed
//   // picture: tree parent ancestor generation
//       a tree of parent(a, b, label?); a closure relation (or -) as curved
//       arrows step by step; badge relations (node, value) under the nodes
//   // picture: layers requires depth passed open
//       items in columns by depth(item, n), arrows from requires(item, pre)'s
//       prerequisite; per person, passed(person, item) and open(person, item)
//   // picture: groups road component
//       a directed graph; component(node, leader) coloured group by group
//   // picture: sets cover output ground_cost optimum_output point
//       candidate sets output(num, node) on a graph, their costs, the best;
//       point(node, weight) labels the nodes
//   // picture: teams member cost best know married
//       candidate splits member(split, person, team), their costs, the best;
//       pair relations drawn between two people of one team
//   // picture: bars emp name salary over1000 lowest
//       bars of emp by the named columns; each marker relation marks the
//       bars it agrees with on the columns they share
//   // picture: search [relation ..]
//       the search itself: the facts it chooses, the tree of its choices,
//       its models and dead ends (a search mode; the relations to list)
//   // picture: spread edge dist
//       a breadth-first search: dist(node, d) revealed ring by ring around
//       the start over the graph edge(a, b)
//   // picture: paths arc path minpath a
//       shortest paths from a over arc(from, to, len): path(num, old, beg,
//       end, len) step by step, a shorter path replacing a longer one, then
//       the tree of the shortest (minpath)
//   // picture: trees edge arc tree_cost best_cost root
//       candidate spanning trees of edge(from, to, cost): each tree's
//       arc(tree, from, to, cost) and its cost, then the cheapest
//
// colouring, seating, matching, pick and arcs can also play the search that found
// the models: every choice, dead end and model in turn, beside the tree of
// the search (the result's trace).
//
// A picture is a list of frames; the player moves a time t over them: at a
// whole t it shows that frame, between two it animates the change.
(function () {
  'use strict';

  // a text in the page's language (English, the source, when there is no table)
  const t = (text, vars) => (window.DLQi18n ? window.DLQi18n.t(text, vars) : text.replace(/\{(\w+)\}/g, (all, k) => (vars && k in vars ? String(vars[k]) : all)));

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
    if (!r) throw new Error(t("the picture needs a relation '{name}'", { name }));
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
    if (!start.rows.length) throw new Error(t("'{relation}' has no rows", { relation: startName }));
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
      ? t('{rings} rings on {from}: move them to {to}, never a larger ring on a smaller one', { rings, from: places[0], to: states[states.length - 1][0] })
      : t('Move {i} of {n}: ring {ring}, {from} → {to}', { i, n: moves.length, ring: moves[i - 1].ring, from: moves[i - 1].from, to: moves[i - 1].to }));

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

  function colouring(result, args, opts = {}) {
    const [edgeName = 'border', colourName = 'colour'] = args;
    const first = relationsOf(result, 0);
    const edges = need(first, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const nodes = [...new Set(edges.flat())];
    const addNode = (v) => { if (!nodes.includes(v)) nodes.push(v); };
    const colours = (facts) => new Map(facts.filter((f) => f.pred === colourName).map((f) => [String(f.row[0]), String(f.row[1])]));
    let at = null;
    const drawMap = (ctx, w, h, now, next, p, th) => {
      at ??= layoutGraph(nodes, edges);
      const r = Math.max(16, Math.min(46, Math.min(w, h) / (nodes.length + 2)));
      const xy = placer(at, w, h, Math.max(r + 8, Math.min(w, h) * 0.12));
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
      const q = next ? ease(p) : 0;
      for (const v of nodes) {
        const [x, y] = xy(v);
        const a = now.get(v);
        const b = next ? next.get(v) : a;
        const changing = q > 0 && a !== b;
        const disc = (colour, k) => {
          ctx.beginPath();
          ctx.arc(x, y, r * k, 0, 2 * Math.PI);
          ctx.fillStyle = colourOf(colour);
          ctx.fill();
        };
        ctx.beginPath();
        ctx.arc(x, y, r, 0, 2 * Math.PI);
        ctx.fillStyle = th.panel;
        ctx.fill();
        if (a !== undefined) disc(a, changing && b === undefined ? 1 - q : 1);
        if (changing && b !== undefined) disc(b, q);
        ctx.beginPath();
        ctx.arc(x, y, r, 0, 2 * Math.PI);
        ctx.lineWidth = changing ? 4 : 2;
        ctx.strokeStyle = changing ? th.fg : th.muted;
        ctx.stroke();
        // a long name in a smaller face, to stay inside its circle
        haloText(ctx, v, x, y, Math.max(10, Math.round(Math.min(r * 0.36, (r * 1.8) / (v.length * 0.58)))), th, '600');
      }
    };

    if (opts.film) {
      for (const e of result.trace?.events ?? []) if (e.op === 'fire' && e.pred === colourName) addNode(String(e.row[0]));
      return film(result, {
        state: colours,
        draw: drawMap,
        describe: (f) => (f.pred === colourName ? t('{region} takes {colour}', { region: f.row[0], colour: f.row[1] }) : null),
      });
    }

    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [first];
    // each model's colours, in the order the evaluation derived them
    const runs = models.map((rels) => {
      const c = need(rels, colourName);
      return c.rows.map((row, i) => ({ node: String(row[0]), colour: String(row[1]), step: c.steps ? c.steps[i] : i })).sort((a, b) => a.step - b.step);
    });
    for (const run of runs) for (const x of run) addNode(x.node);
    // frames: for each model, the empty map, then one more region coloured per frame
    const frames = [];
    runs.forEach((run, m) => {
      for (let k = 0; k <= run.length; k++) frames.push({ m, k });
    });
    if (!frames.length) frames.push({ m: -1, k: 0 });
    const shownAt = (f) => new Map((f.m >= 0 ? runs[f.m].slice(0, f.k) : []).map((x) => [x.node, x.colour]));

    const caption = (i) => {
      const f = frames[i];
      if (f.m < 0) return t('No colouring was found');
      const run = runs[f.m];
      const vars = { i: f.m + 1, n: runs.length };
      if (f.k === 0) return result.search ? t('Model {i} of {n}: the map before it is coloured', vars) : t('The model: the map before it is coloured');
      const x = run[f.k - 1];
      vars.region = x.node;
      vars.colour = x.colour;
      if (f.k < run.length) return result.search ? t('Model {i} of {n}: {region} takes {colour}', vars) : t('The model: {region} takes {colour}', vars);
      const done = result.search
        ? t('Model {i} of {n}: {region} takes {colour} — every region coloured', vars)
        : t('The model: {region} takes {colour} — every region coloured', vars);
      return `${done}${costNote(modelCost(result, f.m)).replace(' — ', ', ')}`;
    };

    function draw(ctx, w, h, i, p, th) {
      const f = frames[i];
      const next = frames[i + 1];
      const grows = p > 0 && next && next.m === f.m && next.k === f.k + 1;
      drawMap(ctx, w, h, shownAt(f), grows ? shownAt(next) : null, p, th);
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
      const [u, s] = at.get(v);
      return [pad + u * (w - 2 * pad), pad + s * (h - 2 * pad)];
    };
  }

  // ---- the blocks world ----

  // The blocks stand on table slots; a stack keeps the slot of its bottom block.
  function stacks(result, args) {
    const [planName = 'plan', startName = 'start'] = args;
    const rels = relationsOf(result, 0);
    const plan = need(rels, planName);
    const start = need(rels, startName);
    if (!start.rows.length) throw new Error(t("'{relation}' has no rows", { relation: startName }));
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
    const caption = (i) => {
      if (i === 0) {
        const stacked = blocks.filter((b) => first.get(b) !== 'table').map((b) => t('{block} on {below}', { block: b, below: first.get(b) })).join(', ');
        return stacked ? t('Start: {blocks}', { blocks: stacked }) : t('Start: every block on the table');
      }
      const { block } = moves[i - 1];
      const below = states[i].get(block);
      return below === 'table'
        ? t('Move {i} of {n}: {block} onto the table', { i, n: moves.length, block })
        : t('Move {i} of {n}: {block} onto {below}', { i, n: moves.length, block, below });
    };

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

  function seating(result, args, opts = {}) {
    const [atName = 'at', likeName = 'like', dislikeName = 'dislike'] = args;
    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [relationsOf(result, 0)];
    const seatings = models.map((rels) => new Map(need(rels, atName).rows.map((r) => [String(r[0]), String(r[1])])));
    const first = relationsOf(result, 0);
    const pairs = (name) => (first.find((x) => x.name === name)?.rows ?? []).map((r) => [String(r[0]), String(r[1])]);
    const likes = pairs(likeName);
    const dislikes = pairs(dislikeName);
    const fired = opts.film ? (result.trace?.events ?? []).filter((e) => e.op === 'fire' && e.pred === atName).map((e) => [String(e.row[0]), String(e.row[1])]) : [];
    const people = [...new Set([...seatings.flatMap((s) => [...s.keys()]), ...likes.flat(), ...dislikes.flat(), ...fired.map((x) => x[0])])].sort();
    const tables = [...new Set([...seatings.flatMap((s) => [...s.values()]), ...fired.map((x) => x[1])])]
      .sort((a, b) => a.localeCompare(b, undefined, { numeric: true }));
    const seats = Math.max(1, ...seatings.flatMap((s) => tables.map((tb) => [...s.values()].filter((x) => x === tb).length)));

    function drawSeats(ctx, w, h, now, next, p, th) {
      if (!tables.length) return;
      const cols = tables.length;
      const R = Math.min((w / cols) * 0.26, h * 0.22);
      const centre = (tb) => [(w / cols) * (tables.indexOf(tb) + 0.5), h * 0.44];
      const pr = Math.max(14, Math.min(30, R * 0.34));
      const spot = (s, person) => {
        const tb = s.get(person);
        if (tb === undefined) {
          // waiting in a row below the tables
          const waiting = people.filter((x) => !s.has(x));
          const k = waiting.indexOf(person);
          const gap = Math.min(pr * 2.6, (w - 2 * pr) / Math.max(1, waiting.length));
          return [w / 2 + (k - (waiting.length - 1) / 2) * gap, h - pr - 4];
        }
        const mates = people.filter((x) => s.get(x) === tb);
        const k = mates.indexOf(person);
        const a = -Math.PI / 2 + (2 * Math.PI * k) / Math.max(seats, mates.length);
        const [cx, cy] = centre(tb);
        return [cx + Math.cos(a) * R * 1.55, cy + Math.sin(a) * R * 1.55];
      };
      const q = next ? ease(p) : 0;
      const pos = new Map(people.map((x) => {
        const a = spot(now, x);
        if (!q) return [x, a];
        const b = spot(next, x);
        return [x, [a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q]];
      }));
      for (const tb of tables) {
        const [cx, cy] = centre(tb);
        ctx.beginPath();
        ctx.arc(cx, cy, R, 0, 2 * Math.PI);
        ctx.fillStyle = th.line;
        ctx.fill();
        // a numbered table is 'table 2'; a named group keeps its name
        haloText(ctx, /^\d+$/.test(tb) ? t('table {table}', { table: tb }) : tb, cx, cy, Math.max(12, Math.round(R * 0.22)), th, '600', th.muted);
      }
      // friends and foes are joined once both sit down
      const seated = (x) => now.has(x) || (next !== null && next.has(x));
      const both = (a, b) => pos.has(a) && pos.has(b) && seated(a) && seated(b);
      for (const [a, b] of likes) if (both(a, b)) link(ctx, pos.get(a), pos.get(b), pr, '#30a46c', 2.5, false);
      for (const [a, b] of dislikes) if (both(a, b)) link(ctx, pos.get(a), pos.get(b), pr, '#e5484d', 1.5, false, [5, 5]);
      for (const x of people) node(ctx, ...pos.get(x), pr, x, th, seated(x) ? th.panel : th.line);
    }

    if (opts.film) {
      return film(result, {
        state: (facts) => new Map(facts.filter((f) => f.pred === atName).map((f) => [String(f.row[0]), String(f.row[1])])),
        draw: drawSeats,
        describe: (f) => (f.pred === atName ? t('{person} sits at table {table}', { person: f.row[0], table: f.row[1] }) : null),
      });
    }

    const frames = Math.max(1, seatings.length);
    const caption = (i) => {
      if (!seatings.length) return t('No seating was found');
      const byTable = tables.map((tb) => {
        const guests = people.filter((x) => seatings[i].get(x) === tb).join(', ');
        return /^\d+$/.test(tb) ? t('table {table}: {people}', { table: tb, people: guests }) : `${tb}: ${guests}`;
      }).join(' · ');
      const text = result.search ? t('Seating {i} of {n}: {tables}', { i: i + 1, n: seatings.length, tables: byTable }) : t('The seating: {tables}', { tables: byTable });
      return `${text}${costNote(modelCost(result, i))}`;
    };

    function draw(ctx, w, h, i, p, th) {
      if (!seatings.length) return;
      drawSeats(ctx, w, h, seatings[i], seatings[i + 1] ?? null, p, th);
    }

    return { frames, caption, draw };
  }

  // ---- pairs: who does what ----

  // Two columns joined by allowed(a, b, cost?): the pairs chosen(a, b) a
  // model makes are drawn bold.
  function matching(result, args, opts = {}) {
    const [allowedName = 'can_do', chosenName = 'assign'] = args;
    const first = relationsOf(result, 0);
    const allowed = need(first, allowedName).rows.map((r) => [String(r[0]), String(r[1]), r[2]]);
    const left = [...new Set(allowed.map((x) => x[0]))];
    const right = [...new Set(allowed.map((x) => x[1]))];
    const key = (a, b) => `${a} → ${b}`;
    const pairsOf = (rows) => new Set(rows.map((r) => key(r[0], r[1])));

    function drawPairs(ctx, w, h, now, next, p, th) {
      const rows = Math.max(left.length, right.length);
      const r = Math.max(14, Math.min(30, h / (rows * 2.8)));
      const yOf = (k, n) => h * 0.06 + ((k + 0.5) * (h * 0.88)) / n;
      const L = new Map(left.map((v, k) => [v, [w * 0.22, yOf(k, left.length)]]));
      const R = new Map(right.map((v, k) => [v, [w * 0.78, yOf(k, right.length)]]));
      const q = next ? ease(p) : 0;
      const shown = q > 0.5 ? next : now;
      for (const [a, b, cost] of allowed) {
        const was = now.has(key(a, b));
        const will = next ? next.has(key(a, b)) : was;
        const on = was ? (will ? 1 : 1 - q) : will ? q : 0;
        const mid = link(ctx, L.get(a), R.get(b), r, on > 0 ? '#30a46c' : th.muted, on > 0 ? 1.3 + 3.5 * on : 1.3, false, on > 0 ? null : [5, 5]);
        if (cost !== undefined) haloText(ctx, String(cost), mid[0], mid[1], 13, th, '700', on > 0.5 ? '#30a46c' : th.muted);
      }
      const busy = (v, side) => [...shown].some((k) => k.split(' → ')[side] === v);
      for (const v of left) node(ctx, ...L.get(v), r, v, th, busy(v, 0) ? th.line : th.panel);
      for (const v of right) node(ctx, ...R.get(v), r, v, th, busy(v, 1) ? th.line : th.panel);
    }

    if (opts.film) {
      return film(result, {
        state: (facts) => pairsOf(facts.filter((f) => f.pred === chosenName).map((f) => f.row)),
        draw: drawPairs,
        describe: (f) => (f.pred === chosenName ? t('{who} takes {what}', { who: f.row[0], what: f.row[1] }) : null),
      });
    }

    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [first];
    const chosen = models.map((rels) => pairsOf(need(rels, chosenName).rows));
    const caption = (i) => {
      if (!chosen.length) return t('No model was found');
      const vars = { i: i + 1, n: chosen.length, pairs: [...chosen[i]].join(', ') };
      let text;
      if (vars.pairs) text = result.search ? t('Model {i} of {n}: {pairs}', vars) : t('The model: {pairs}', vars);
      else text = result.search ? t('Model {i} of {n}: no pairs', vars) : t('The model: no pairs');
      return `${text}${costNote(modelCost(result, i))}`;
    };
    return {
      frames: Math.max(1, chosen.length),
      caption,
      draw: (ctx, w, h, i, p, th) => drawPairs(ctx, w, h, chosen[i] ?? new Set(), chosen[i + 1] ?? null, p, th),
    };
  }

  // ---- points picked on a graph ----

  // The nodes of a graph edge(a, b); a model's picked(node, ..) are filled.
  function pick(result, args, opts = {}) {
    const [edgeName = 'edge', pickedName = 'picked'] = args;
    const first = relationsOf(result, 0);
    const edges = need(first, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const nodes = [...new Set(edges.flat())];
    // a symmetric relation is drawn as one line per pair
    const lines = edges.filter(([a, b]) => a < b || !edges.some(([x, y]) => x === b && y === a));
    let at = null;
    const pickedOf = (rows) => new Set(rows.map((r) => String(r[0])));

    function drawPicked(ctx, w, h, now, next, p, th) {
      at ??= layoutGraph(nodes, lines);
      const r = Math.max(16, Math.min(36, Math.min(w, h) / (nodes.length + 3)));
      const xy = placer(at, w, h, Math.max(r + 8, Math.min(w, h) * 0.12));
      for (const [a, b] of lines) link(ctx, xy(a), xy(b), r, th.muted, 2, false);
      const q = next ? ease(p) : 0;
      for (const v of nodes) {
        const was = now.has(v);
        const will = next ? next.has(v) : was;
        const k = was ? (will ? 1 : 1 - q) : will ? q : 0;
        node(ctx, ...xy(v), r, '', th, th.panel, was !== will && q > 0);
        if (k > 0) {
          ctx.beginPath();
          ctx.arc(...xy(v), r * k, 0, 2 * Math.PI);
          ctx.fillStyle = '#3e63dd';
          ctx.fill();
        }
        haloText(ctx, v, ...xy(v), Math.max(11, Math.round(r * 0.5)), th, '600');
      }
    }

    if (opts.film) {
      return film(result, {
        state: (facts) => pickedOf(facts.filter((f) => f.pred === pickedName).map((f) => f.row)),
        draw: drawPicked,
        describe: (f) => (f.pred === pickedName ? t('{node} is picked', { node: f.row[0] }) : null),
      });
    }

    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [first];
    const picked = models.map((rels) => pickedOf(need(rels, pickedName).rows));
    return {
      frames: Math.max(1, picked.length),
      caption: (i) => {
        if (!picked.length) return t('No model was found');
        const vars = { i: i + 1, n: picked.length, nodes: [...picked[i]].join(', ') };
        let text;
        if (vars.nodes) text = result.search ? t('Model {i} of {n}: {nodes} picked', vars) : t('The model: {nodes} picked', vars);
        else text = result.search ? t('Model {i} of {n}: nothing picked', vars) : t('The model: nothing picked');
        return `${text}${costNote(modelCost(result, i))}`;
      },
      draw: (ctx, w, h, i, p, th) => drawPicked(ctx, w, h, picked[i] ?? new Set(), picked[i + 1] ?? null, p, th),
    };
  }

  // ---- shared: boxes, curved arrows, numbers ----

  /** A label in a rounded box centred at (x, y); returns its half width and height. */
  function box(ctx, x, y, label, th, size, fill, stroke, bold) {
    ctx.font = `600 ${size}px system-ui, sans-serif`;
    const hw = ctx.measureText(label).width / 2 + size * 0.6;
    const hh = size * 0.95;
    roundRect(ctx, x - hw, y - hh, hw * 2, hh * 2, hh);
    ctx.fillStyle = fill || th.panel;
    ctx.fill();
    ctx.lineWidth = bold ? 3 : 1.5;
    ctx.strokeStyle = stroke || th.muted;
    ctx.stroke();
    ctx.fillStyle = th.fg;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(label, x, y + 0.5);
    ctx.textBaseline = 'alphabetic';
    return [hw, hh];
  }

  /** The half size of a box() label, without drawing it. */
  function boxSize(ctx, label, size) {
    ctx.font = `600 ${size}px system-ui, sans-serif`;
    return [ctx.measureText(label).width / 2 + size * 0.6, size * 0.95];
  }

  /** A line between two boxes (half sizes ha, hb), trimmed to their edges. */
  function boxLink(ctx, a, b, ha, hb, colour, width, arrow, dash) {
    const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
    const len = Math.hypot(dx, dy) || 1;
    const [ux, uy] = [dx / len, dy / len];
    const trim = ([hw, hh]) => Math.min(Math.abs(ux) > 1e-6 ? hw / Math.abs(ux) : Infinity, Math.abs(uy) > 1e-6 ? hh / Math.abs(uy) : Infinity);
    const ta = trim(ha);
    const tb = trim(hb);
    return link(ctx, [a[0] + ux * ta, a[1] + uy * ta], [b[0] - ux * tb, b[1] - uy * tb], 0, colour, width, arrow, dash);
  }

  /** A curved arrow from a to b, bulging to the right of the way. */
  function curve(ctx, a, b, colour, width, bend = 0.3) {
    const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
    const c = [(a[0] + b[0]) / 2 - dy * bend, (a[1] + b[1]) / 2 + dx * bend];
    ctx.strokeStyle = colour;
    ctx.fillStyle = colour;
    ctx.lineWidth = width;
    ctx.beginPath();
    ctx.moveTo(a[0], a[1]);
    ctx.quadraticCurveTo(c[0], c[1], b[0], b[1]);
    ctx.stroke();
    const ang = Math.atan2(b[1] - c[1], b[0] - c[0]);
    const hd = 7 + width;
    ctx.beginPath();
    ctx.moveTo(b[0], b[1]);
    ctx.lineTo(b[0] - hd * Math.cos(ang - 0.4), b[1] - hd * Math.sin(ang - 0.4));
    ctx.lineTo(b[0] - hd * Math.cos(ang + 0.4), b[1] - hd * Math.sin(ang + 0.4));
    ctx.closePath();
    ctx.fill();
  }

  /** The weak constraints' cost of model i (or of the one model computed). */
  const modelCost = (result, i) => (result.search ? result.models?.[i]?.cost : result.cost) ?? [];
  /** " — cost 6" or " — cost 0 at level 2, 6 at level 1"; nothing without weak constraints. */
  const costNote = (cost) => (cost && cost.length
    ? ` — ${t('cost {cost}', { cost: cost.map((c) => (cost.length > 1 ? t('{weight} at level {level}', { weight: c.weight, level: c.level }) : String(c.weight))).join(', ') })}`
    : '');
  /** Compares two costs: the higher levels first (as the engine does). */
  function compareCost(a, b) {
    const weight = (c, l) => c.find((x) => x.level === l)?.weight ?? 0;
    const levels = [...new Set([...a, ...b].map((x) => x.level))].sort((x, y) => y - x);
    for (const l of levels) if (weight(a, l) !== weight(b, l)) return weight(a, l) - weight(b, l);
    return 0;
  }
  const num = (v) => (typeof v === 'number' && !Number.isInteger(v) ? String(Math.round(v * 100) / 100) : String(v));
  const listed = (items, most = 6) => (items.length > most ? `${items.slice(0, most).join(', ')}, … (${items.length})` : items.join(', '));
  const byName = (a, b) => String(a).localeCompare(String(b), undefined, { numeric: true });
  const GREEN = '#30a46c';
  const RED = '#e5484d';
  const BADGES = ['#f76b15', GREEN, '#8e4ec6', '#d6409f'];

  // ---- a tree, and what the rules derive over it ----

  // edge(parent, child, label?) drawn as a tree from its roots down. A
  // closure(a, b, ..) relation (an ancestor, a boss above) appears as curved
  // arrows, step by step; badge relations (node, value, ..) label the nodes
  // with their value as the evaluation derives it. '-' for no closure.
  function tree(result, args) {
    const [edgeName = 'edge', closureName = '-', ...badgeNames] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => ({ a: String(r[0]), b: String(r[1]), label: r.length > 2 ? num(r[2]) : null }));
    const nodes = [...new Set(edges.flatMap((e) => [e.a, e.b]))];
    const kids = new Map(nodes.map((v) => [v, []]));
    for (const e of edges) kids.get(e.a).push(e.b);
    const hasParent = new Set(edges.map((e) => e.b));
    const roots = nodes.filter((v) => !hasParent.has(v));
    if (!roots.length && nodes.length) roots.push(nodes[0]);
    // the tidy layout: leaves left to right, a parent over its children; a
    // node with two parents stands under the first
    const at = new Map();
    let slots = 0;
    let depth = 0;
    const place = (v, d) => {
      if (at.has(v)) return;
      at.set(v, { x: 0, d });
      depth = Math.max(depth, d);
      const mine = kids.get(v).filter((k) => !at.has(k));
      mine.forEach((k) => place(k, d + 1));
      const placed = mine.filter((k) => at.get(k).d === d + 1);
      at.get(v).x = placed.length ? (at.get(placed[0]).x + at.get(placed[placed.length - 1]).x) / 2 : slots++;
    };
    roots.forEach((v) => place(v, 0));
    for (const v of nodes) if (!at.has(v)) place(v, 0);

    const closure = closureName !== '-' ? need(rels, closureName) : null;
    const pairs = closure ? closure.rows.map((r, k) => ({ a: String(r[0]), b: String(r[1]), step: closure.steps[k] })) : [];
    const badges = badgeNames.map((name, k) => {
      const rel = need(rels, name);
      return { name, colour: BADGES[k % BADGES.length], rows: rel.rows.map((r, j) => ({ node: String(r[0]), text: num(r[1]), step: rel.steps[j] })) };
    });
    // frames: the tree, then each step that derived a pair or a badge
    const steps = [...new Set([...pairs.map((x) => x.step), ...badges.flatMap((b) => b.rows.map((x) => x.step))])].filter((s) => s > 0).sort((x, y) => x - y);
    const frames = 1 + steps.length;
    const shownAt = (i) => (i === 0 ? 0 : steps[i - 1]);

    const caption = (i) => {
      if (i === 0) {
        const first = badges.filter((b) => b.rows.some((x) => x.step === 0)).map((b) => b.name);
        if (!first.length) return t('The {relation} tree', { relation: edgeName });
        const badgeList = first.reduce((all, name) => t('{a} and {b}', { a: all, b: name }));
        return t('The {relation} tree, with {badges}', { relation: edgeName, badges: badgeList });
      }
      const s = steps[i - 1];
      const parts = [];
      const fresh = pairs.filter((x) => x.step === s).map((x) => `${x.a} → ${x.b}`);
      if (fresh.length) parts.push(`${closureName} ${listed(fresh)}`);
      for (const b of badges) {
        const got = b.rows.filter((x) => x.step === s).map((x) => `${x.node} ${x.text}`);
        if (got.length) parts.push(`${b.name}: ${listed(got)}`);
      }
      return t('Step {step}: {what}', { step: s, what: parts.join(' · ') });
    };

    function draw(ctx, w, h, i, p, th) {
      const upTo = shownAt(i);
      const next = p > 0 && i + 1 < frames ? shownAt(i + 1) : upTo;
      const longest = Math.max(...nodes.map((v) => v.length));
      const slotW = w / Math.max(1, slots);
      const size = Math.max(9, Math.min(22, h * 0.035, slotW / (longest * 0.62 + 1.6)));
      const rowH = (h - 2 * size * 1.5 - badges.length * size * 1.4) / Math.max(1, depth);
      const xy = (v) => [slotW * (at.get(v).x + 0.5), size * 1.6 + at.get(v).d * Math.min(rowH, h * 0.3)];
      const half = new Map(nodes.map((v) => [v, boxSize(ctx, v, size)]));
      const direct = new Set(edges.map((e) => `${e.a}>${e.b}`));
      // pairs of the closure: earlier ones thin, this step's bold, the next fading in
      const pairState = (x) => (x.step <= upTo ? (x.step === upTo && i > 0 ? 2 : 1) : x.step <= next ? 3 : 0);
      const lit = new Map(pairs.filter((x) => direct.has(`${x.a}>${x.b}`)).map((x) => [`${x.a}>${x.b}`, pairState(x)]));
      for (const e of edges) {
        const st = lit.get(`${e.a}>${e.b}`) ?? 0;
        const colour = st === 2 || (st === 3 && p > 0.5) ? th.accent : th.muted;
        const mid = boxLink(ctx, xy(e.a), xy(e.b), half.get(e.a), half.get(e.b), colour, st === 2 ? 3.5 : st ? 2.2 : 1.6, true);
        if (e.label !== null) haloText(ctx, e.label, mid[0] + size * 0.5, mid[1], Math.round(size * 0.9), th, '700', th.muted);
      }
      for (const x of pairs) {
        const st = pairState(x);
        if (!st || direct.has(`${x.a}>${x.b}`)) continue;
        const a = xy(x.a);
        const b = xy(x.b);
        const [ha, hb] = [half.get(x.a), half.get(x.b)];
        ctx.globalAlpha = st === 3 ? ease(p) : st === 1 ? 0.35 : 1;
        curve(ctx, [a[0] + ha[0] * 0.6, a[1] + ha[1]], [b[0] + hb[0] * 0.6, b[1] - hb[1]], th.accent, st === 2 ? 2.6 : 1.4, -0.25);
        ctx.globalAlpha = 1;
      }
      for (const v of nodes) box(ctx, ...xy(v), v, th, size, th.panel, null, roots.includes(v));
      // the badges: one line per relation under each node
      badges.forEach((b, k) => {
        for (const x of b.rows) {
          if (x.step > next) continue;
          const [cx, cy] = xy(x.node);
          ctx.globalAlpha = x.step > upTo ? ease(p) : 1;
          haloText(ctx, x.text, cx, cy + half.get(x.node)[1] + size * (0.75 + 1.25 * k), Math.round(size * 0.95), th, '700', b.colour);
          ctx.globalAlpha = 1;
        }
      });
      // the key: which colour is which relation
      ctx.font = `600 ${Math.round(size * 0.9)}px system-ui, sans-serif`;
      ctx.textAlign = 'left';
      let lx = 8;
      for (const b of badges) {
        ctx.fillStyle = b.colour;
        ctx.fillText(b.name, lx, h - 6);
        lx += ctx.measureText(b.name).width + 14;
      }
      if (closure) {
        ctx.fillStyle = th.accent;
        ctx.fillText(`⤳ ${closureName}`, lx, h - 6);
      }
    }

    return { frames, caption, draw };
  }

  // ---- layers: what depends on what, and who may take what ----

  // edge(item, prerequisite): each item stands in the column of its
  // layer(item, n); arrows run from a prerequisite to what needs it. One
  // frame per person: done(person, item) filled green, open(person, item)
  // ringed - ready to take - the rest waiting.
  function layers(result, args) {
    const [edgeName = 'requires', layerName = 'depth', doneName = 'passed', openName = 'open'] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => [String(r[1]), String(r[0])]); // prerequisite -> item
    const layer = new Map(need(rels, layerName).rows.map((r) => [String(r[0]), Number(r[1])]));
    const nodes = [...new Set([...layer.keys(), ...edges.flat()])];
    for (const v of nodes) if (!layer.has(v)) layer.set(v, 0);
    const cols = [...new Set(layer.values())].sort((a, b) => a - b);
    // within a column, each item near the items it needs
    const row = new Map();
    for (const c of cols) {
      const these = nodes.filter((v) => layer.get(v) === c);
      const pull = (v) => {
        const ps = edges.filter(([, b]) => b === v).map(([a]) => row.get(a)).filter((x) => x !== undefined);
        return ps.length ? ps.reduce((s, x) => s + x, 0) / ps.length : Infinity;
      };
      these.sort((a, b) => pull(a) - pull(b) || byName(a, b));
      these.forEach((v, k) => row.set(v, (k + 0.5) / these.length));
    }
    const pairsOf = (name) => (rels.find((x) => x.name === name)?.rows ?? []).map((r) => [String(r[0]), String(r[1])]);
    const done = pairsOf(doneName);
    const open = pairsOf(openName);
    const people = [...new Set([...done, ...open].map((x) => x[0]))].sort(byName);
    const of = (list, who) => new Set(list.filter((x) => x[0] === who).map((x) => x[1]));
    const frames = 1 + people.length;
    const caption = (i) => {
      if (i === 0) return t('Each {relation} a column: an arrow from what is needed to what needs it', { relation: layerName });
      const who = people[i - 1];
      const vars = { who, done: doneName, doneItems: listed([...of(done, who)]), open: openName, openItems: listed([...of(open, who)]) };
      if (!vars.doneItems && !vars.openItems) return t('{who}: {done} nothing · {open} nothing', vars);
      if (!vars.doneItems) return t('{who}: {done} nothing · {open} {openItems}', vars);
      if (!vars.openItems) return t('{who}: {done} {doneItems} · {open} nothing', vars);
      return `${who}: ${doneName} ${vars.doneItems} · ${openName} ${vars.openItems}`;
    };

    function draw(ctx, w, h, i, p, th) {
      const who = people[(p > 0.5 ? i + 1 : i) - 1];
      const d = who ? of(done, who) : new Set();
      const o = who ? of(open, who) : new Set();
      const size = Math.max(10, Math.min(22, h * 0.035, w / (cols.length * 7)));
      const top = size * 2.6;
      const xy = (v) => [(w / cols.length) * (cols.indexOf(layer.get(v)) + 0.5), top + row.get(v) * (h - top - size)];
      const half = new Map(nodes.map((v) => [v, boxSize(ctx, v, size)]));
      cols.forEach((c, k) => haloText(ctx, `${layerName} ${c}`, (w / cols.length) * (k + 0.5), size * 1.1, Math.round(size * 0.9), th, '600', th.muted));
      for (const [a, b] of edges) {
        const ready = d.has(a);
        boxLink(ctx, xy(a), xy(b), half.get(a), half.get(b), ready ? GREEN : th.muted, ready ? 2.2 : 1.4, true, ready ? null : [5, 4]);
      }
      for (const v of nodes) {
        const fill = d.has(v) ? '#30a46c33' : th.panel;
        const stroke = d.has(v) ? GREEN : o.has(v) ? th.accent : th.muted;
        box(ctx, ...xy(v), v, th, size, fill, stroke, o.has(v));
      }
      if (who) {
        ctx.font = `600 ${Math.round(size * 0.9)}px system-ui, sans-serif`;
        ctx.textAlign = 'left';
        ctx.fillStyle = GREEN;
        ctx.fillText(`■ ${doneName}`, 8, h - 6);
        ctx.fillStyle = th.accent;
        ctx.fillText(`□ ${openName}`, 16 + ctx.measureText(`■ ${doneName}`).width, h - 6);
      }
    }

    return { frames, caption, draw };
  }

  // ---- groups on a graph ----

  // edge(a, b) a directed graph; group(node, leader) puts each node in a
  // group, shown one group at a time and then all together.
  function groups(result, args) {
    const [edgeName = 'edge', groupName = 'group'] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const groupOf = new Map(need(rels, groupName).rows.map((r) => [String(r[0]), String(r[1])]));
    const nodes = [...new Set([...edges.flat(), ...groupOf.keys()])];
    const leaders = [...new Set(groupOf.values())];
    const members = (g) => nodes.filter((v) => groupOf.get(v) === g).sort(byName);
    leaders.sort((a, b) => members(b).length - members(a).length || byName(a, b));
    const colour = (g) => RING_COLOURS[(leaders.indexOf(g) * 3) % RING_COLOURS.length];
    const at = layoutGraph(nodes, edges);
    const frames = 1 + leaders.length;
    const caption = (i) => {
      if (i === 0) return t('The graph: {nodes} nodes, {arcs} {relation} arcs', { nodes: nodes.length, arcs: edges.length, relation: edgeName });
      const g = leaders[i - 1];
      const m = members(g);
      const text = m.length === 1
        ? t('Group {i} of {n}: {node} stands alone', { i, n: leaders.length, node: m[0] })
        : t('Group {i} of {n}: {nodes} reach each other', { i, n: leaders.length, nodes: listed(m) });
      return `${text}${i === leaders.length ? ` · ${t('{n} groups in all', { n: leaders.length })}` : ''}`;
    };

    function draw(ctx, w, h, i, p, th) {
      const r = Math.max(16, Math.min(34, Math.min(w, h) / (nodes.length + 3)));
      const xy = placer(at, w, h, Math.max(r + 8, Math.min(w, h) * 0.12));
      const shown = new Set(leaders.slice(0, i));
      const coming = p > 0 ? leaders[i] : null;
      const lit = (v) => shown.has(groupOf.get(v));
      for (const [a, b] of edges) {
        const inside = groupOf.get(a) === groupOf.get(b) && (lit(a) || groupOf.get(a) === coming);
        link(ctx, xy(a), xy(b), r, inside ? colour(groupOf.get(a)) : th.muted, inside ? 3 : 1.4, true, inside ? null : [5, 4]);
      }
      for (const v of nodes) {
        const g = groupOf.get(v);
        const k = lit(v) ? 1 : g === coming ? ease(p) : 0;
        node(ctx, ...xy(v), r, '', th, th.panel, g === leaders[i - 1]);
        if (k > 0) {
          ctx.beginPath();
          ctx.arc(...xy(v), r * k, 0, 2 * Math.PI);
          ctx.fillStyle = colour(g);
          ctx.fill();
        }
        haloText(ctx, v, ...xy(v), Math.max(10, Math.round(Math.min(r * 0.5, (r * 1.8) / (v.length * 0.58)))), th, '600');
      }
    }

    return { frames, caption, draw };
  }

  // ---- candidate sets on a graph, and the cheapest ----

  // edge(a, b) a graph; set(num, node) numbers candidate sets of its nodes;
  // cost(num, c) their costs; best(num, ..) the chosen one; weight(node, w)
  // labels the nodes.
  function sets(result, args) {
    const [edgeName = 'edge', setName = 'set', costName = '-', bestName = '-', weightName = '-'] = args;
    const rels = relationsOf(result, 0);
    const edges = need(rels, edgeName).rows.map((r) => [String(r[0]), String(r[1])]);
    const lines = edges.filter(([a, b]) => a < b || !edges.some(([x, y]) => x === b && y === a));
    const byNum = new Map();
    for (const r of need(rels, setName).rows) {
      if (!byNum.has(r[0])) byNum.set(r[0], new Set());
      byNum.get(r[0]).add(String(r[1]));
    }
    const nums = [...byNum.keys()].sort((a, b) => a - b);
    const cost = new Map((costName !== '-' ? need(rels, costName).rows : []).map((r) => [r[0], r[1]]));
    const best = [...new Set((bestName !== '-' ? need(rels, bestName).rows : []).map((r) => r[0]))];
    const weight = new Map((weightName !== '-' ? need(rels, weightName).rows : []).map((r) => [String(r[0]), num(r[1])]));
    const nodes = [...new Set([...edges.flat(), ...[...byNum.values()].flatMap((s) => [...s])])];
    const at = layoutGraph(nodes, lines);
    const frames = [...nums.map((n) => ({ n })), ...best.map((n) => ({ n, best: true }))];
    const describe = (n) => `${[...byNum.get(n)].sort(byName).join(', ')}${cost.has(n) ? ` — ${t('cost {cost}', { cost: num(cost.get(n)) })}` : ''}`;
    const caption = (i) => {
      if (!frames.length) return t('No sets were found');
      const f = frames[i];
      return f.best ? t('The cheapest: {set}', { set: describe(f.n) }) : t('Set {i} of {n}: {set}', { i: i + 1, n: nums.length, set: describe(f.n) });
    };

    function draw(ctx, w, h, i, p, th) {
      const f = frames[i];
      if (!f) return;
      const r = Math.max(16, Math.min(36, Math.min(w, h) / (nodes.length + 3)));
      const xy = placer(at, w, h, Math.max(r + 8, Math.min(w, h) * 0.12));
      for (const [a, b] of lines) link(ctx, xy(a), xy(b), r, th.muted, 2, false);
      const now = byNum.get(f.n);
      const next = p > 0 && frames[i + 1] ? byNum.get(frames[i + 1].n) : null;
      const q = next ? ease(p) : 0;
      const fill = f.best ? GREEN : '#3e63dd';
      for (const v of nodes) {
        const was = now.has(v);
        const will = next ? next.has(v) : was;
        const k = was ? (will ? 1 : 1 - q) : will ? q : 0;
        node(ctx, ...xy(v), r, '', th, th.panel, false);
        if (k > 0) {
          ctx.beginPath();
          ctx.arc(...xy(v), r * k, 0, 2 * Math.PI);
          ctx.fillStyle = fill;
          ctx.fill();
        }
        haloText(ctx, v, ...xy(v), Math.max(11, Math.round(r * 0.5)), th, '600');
        if (weight.has(v)) haloText(ctx, weight.get(v), xy(v)[0] + r * 0.95, xy(v)[1] - r * 0.95, Math.round(r * 0.55), th, '700', th.accent);
      }
      if (f.best) {
        ctx.strokeStyle = GREEN;
        ctx.lineWidth = 5;
        roundRect(ctx, 6, 6, w - 12, h - 12, 12);
        ctx.stroke();
      }
    }

    return { frames: Math.max(1, frames.length), caption, draw };
  }

  // ---- splits into teams, and the best ----

  // member(split, person, team) numbers candidate splits; cost(split, level,
  // total) or cost(split, total) their costs; best(split) the chosen ones;
  // pair relations (a, b) - drawn between two people of one team, each in
  // its own colour - say who belongs together and who does not.
  function teams(result, args) {
    const [memberName = 'member', costName = 'cost', bestName = 'best', ...pairNames] = args;
    const rels = relationsOf(result, 0);
    const member = need(rels, memberName).rows;
    const costs = new Map();
    for (const r of need(rels, costName).rows) {
      if (!costs.has(r[0])) costs.set(r[0], []);
      costs.get(r[0]).push(r.slice(1));
    }
    const splits = [...costs.keys()].sort((a, b) => a - b);
    const teamOf = new Map(splits.map((s) => [s, new Map()]));
    for (const [s, x, team] of member) teamOf.get(s)?.set(String(x), String(team));
    const best = (rels.find((x) => x.name === bestName)?.rows ?? []).map((r) => r[0]).filter((s) => teamOf.has(s));
    const people = [...new Set(member.map((r) => String(r[1])))].sort(byName);
    const teamsAll = [...new Set(member.map((r) => String(r[2])))].sort(byName);
    const STYLES = [{ colour: GREEN, width: 2.5 }, { colour: RED, width: 2, dash: [6, 5] }, { colour: '#f76b15', width: 2, dash: [2, 5] }];
    const pairs = pairNames.map((name, k) => ({ name, ...STYLES[k % STYLES.length], rows: (rels.find((x) => x.name === name)?.rows ?? []).map((r) => [String(r[0]), String(r[1])]) }));
    const frames = [...splits.map((s) => ({ s })), ...best.map((s) => ({ s, best: true }))];
    const costText = (s) => costs.get(s).sort((a, b) => (b.length > 1 ? b[0] - a[0] : 0)).map((c) => (c.length > 1 ? t('{weight} at level {level}', { weight: num(c[1]), level: c[0] }) : num(c[0]))).join(', ');
    const split = (s) => teamsAll.map((team) => `${team}: ${people.filter((x) => teamOf.get(s).get(x) === team).join(', ') || '—'}`).join(' · ');
    const caption = (i) => {
      if (!frames.length) return t('No splits were found');
      const f = frames[i];
      return f.best
        ? t('The best: {split} — cost {cost}', { split: split(f.s), cost: costText(f.s) })
        : t('Split {i} of {n}: {split} — cost {cost}', { i: i + 1, n: splits.length, split: split(f.s), cost: costText(f.s) });
    };

    function draw(ctx, w, h, i, p, th) {
      const f = frames[i];
      if (!f) return;
      const cols = teamsAll.length;
      const R = Math.min((w / cols) * 0.24, h * 0.26);
      const centre = (team) => [(w / cols) * (teamsAll.indexOf(team) + 0.5), h * 0.47];
      const pr = Math.max(14, Math.min(40, R * 0.3));
      const spot = (m, x) => {
        const team = m.get(x);
        const mates = people.filter((y) => m.get(y) === team);
        const a = -Math.PI / 2 + (2 * Math.PI * mates.indexOf(x)) / Math.max(3, mates.length);
        const [cx, cy] = centre(team);
        return [cx + Math.cos(a) * R * 1.45, cy + Math.sin(a) * R * 1.45];
      };
      const now = teamOf.get(f.s);
      const next = p > 0 && frames[i + 1] ? teamOf.get(frames[i + 1].s) : null;
      const q = next ? ease(p) : 0;
      const pos = new Map(people.map((x) => {
        const a = spot(now, x);
        if (!q) return [x, a];
        const b = spot(next, x);
        return [x, [a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q]];
      }));
      for (const team of teamsAll) {
        const [cx, cy] = centre(team);
        ctx.beginPath();
        ctx.arc(cx, cy, R, 0, 2 * Math.PI);
        ctx.fillStyle = f.best ? '#30a46c33' : th.line;
        ctx.fill();
        haloText(ctx, team, cx, cy, Math.max(12, Math.round(R * 0.25)), th, '600', th.muted);
      }
      const shown = q > 0.5 ? next : now;
      // each relation's line a little apart, so that a pair in two of them shows both
      pairs.forEach((pr2, k) => {
        const off = (k - (pairs.length - 1) / 2) * 6;
        for (const [a, b] of pr2.rows) {
          if (!pos.has(a) || !pos.has(b) || shown.get(a) !== shown.get(b)) continue;
          const [pa, pb] = [pos.get(a), pos.get(b)];
          const len = Math.hypot(pb[0] - pa[0], pb[1] - pa[1]) || 1;
          const [nx, ny] = [(-(pb[1] - pa[1]) / len) * off, ((pb[0] - pa[0]) / len) * off];
          link(ctx, [pa[0] + nx, pa[1] + ny], [pb[0] + nx, pb[1] + ny], pr, pr2.colour, pr2.width, false, pr2.dash);
        }
      });
      for (const x of people) node(ctx, ...pos.get(x), pr, x, th, th.panel);
      ctx.font = `600 ${Math.max(12, Math.round(h * 0.024))}px system-ui, sans-serif`;
      ctx.textAlign = 'left';
      let lx = 8;
      for (const pr2 of pairs) {
        ctx.fillStyle = pr2.colour;
        ctx.fillText(`— ${pr2.name}`, lx, h - 6);
        lx += ctx.measureText(`— ${pr2.name}`).width + 14;
      }
      if (f.best) {
        ctx.strokeStyle = GREEN;
        ctx.lineWidth = 5;
        roundRect(ctx, 6, 6, w - 12, h - 12, 12);
        ctx.stroke();
      }
    }

    return { frames: Math.max(1, frames.length), caption, draw };
  }

  // ---- bars, and what the rules say about them ----

  // rel(.., label, .., value, ..) drawn as bars; each marker relation, in the
  // order the evaluation derived it, marks the bars it agrees with on the
  // columns the two share (by name).
  function bars(result, args) {
    const [relName, labelCol, valueCol, ...markNames] = args;
    const rels = relationsOf(result, 0);
    const rel = need(rels, relName);
    const li = rel.columns.indexOf(labelCol);
    const vi = rel.columns.indexOf(valueCol);
    if (li < 0 || vi < 0) throw new Error(t("'{relation}' has no column '{column}'", { relation: relName, column: li < 0 ? labelCol : valueCol }));
    const rows = rel.rows;
    const marks = markNames.map((name, k) => {
      const m = need(rels, name);
      const shared = m.columns.map((c, j) => [j, rel.columns.indexOf(c)]).filter(([, j]) => j >= 0);
      const hits = new Set(rows.map((r, k2) => k2).filter((k2) => m.rows.some((mr) => shared.length && shared.every(([a, b]) => mr[a] === rows[k2][b]))));
      return { name, hits, step: Math.min(...m.steps), colour: BADGES[k % BADGES.length] };
    }).sort((a, b) => a.step - b.step);
    const frames = 1 + marks.length;
    const caption = (i) => {
      if (i === 0) return t('{relation}: {value} of each {label}', { relation: relName, value: valueCol, label: labelCol });
      const m = marks[i - 1];
      const hits = listed([...m.hits].map((k) => String(rows[k][li])));
      return hits ? `${m.name}: ${hits}` : t('{relation}: none', { relation: m.name });
    };

    function draw(ctx, w, h, i, p, th) {
      const shownMarks = marks.slice(0, p > 0.5 ? i + 1 : i);
      const max = Math.max(...rows.map((r) => Number(r[vi])), 1);
      const size = Math.max(11, Math.min(16, h / (rows.length * 2.6)));
      const left = Math.max(...rows.map((r) => String(r[li]).length)) * size * 0.62 + 16;
      // room on the right for the value and the names of the marks
      ctx.font = `600 ${Math.round(size * 0.8)}px system-ui, sans-serif`;
      const tags = marks.reduce((sum, m) => sum + ctx.measureText(m.name).width + 8, 0) + size * 4 + 12;
      const barH = Math.min(size * 2, (h - 20) / rows.length * 0.7);
      const gap = (h - 20) / rows.length;
      rows.forEach((r, k) => {
        const y = 10 + gap * (k + 0.5);
        const len = ((w - left - tags) * Number(r[vi])) / max;
        const mine = shownMarks.filter((m) => m.hits.has(k));
        const newest = marks[i - 1];
        const fresh = newest && newest.hits.has(k);
        roundRect(ctx, left, y - barH / 2, Math.max(2, len), barH, 4);
        ctx.fillStyle = mine.length ? mine[mine.length - 1].colour + (fresh ? '' : '99') : th.line;
        ctx.fill();
        ctx.font = `600 ${size}px system-ui, sans-serif`;
        ctx.textAlign = 'right';
        ctx.textBaseline = 'middle';
        ctx.fillStyle = th.fg;
        ctx.fillText(String(r[li]), left - 8, y);
        ctx.textAlign = 'left';
        ctx.fillText(num(r[vi]), left + len + 6, y);
        let tx = left + len + 12 + ctx.measureText(num(r[vi])).width;
        ctx.font = `600 ${Math.round(size * 0.8)}px system-ui, sans-serif`;
        for (const m of mine) {
          ctx.fillStyle = m.colour;
          ctx.fillText(m.name, tx, y);
          tx += ctx.measureText(m.name).width + 8;
        }
        ctx.textBaseline = 'alphabetic';
      });
    }

    return { frames, caption, draw };
  }

  // ---- arcs chosen on a weighted graph ----

  // edge(a, b, cost?) a directed graph; chosen(a, b, ..) the arcs a model
  // takes, drawn bold; root(node) ringed. One model after another, or the
  // search that found them.
  function arcs(result, args, opts = {}) {
    const [edgeName = 'edge', chosenName = 'chosen', rootName = '-'] = args;
    const first = relationsOf(result, 0);
    const edges = need(first, edgeName).rows.map((r) => ({ a: String(r[0]), b: String(r[1]), c: r.length > 2 ? num(r[2]) : null }));
    const nodes = [...new Set(edges.flatMap((e) => [e.a, e.b]))];
    const root = rootName !== '-' ? first.find((x) => x.name === rootName)?.rows[0]?.[0] : undefined;
    const at = layoutGraph(nodes, edges.map((e) => [e.a, e.b]));
    const chosenOf = (rows) => new Set(rows.map((r) => `${r[0]}>${r[1]}`));

    function drawArcs(ctx, w, h, now, next, p, th) {
      const r = Math.max(18, Math.min(30, Math.min(w, h) / (nodes.length * 2.2)));
      const xy = placer(at, w, h, Math.max(r + 10, Math.min(w, h) * 0.12));
      const q = next ? ease(p) : 0;
      for (const e of edges) {
        const key = `${e.a}>${e.b}`;
        const was = now.has(key);
        const will = next ? next.has(key) : was;
        const on = was ? (will ? 1 : 1 - q) : will ? q : 0;
        const colour = on > 0.5 ? GREEN : th.muted;
        const mid = link(ctx, xy(e.a), xy(e.b), r, colour, 1.3 + 3 * on, true, on > 0 ? null : [5, 5]);
        if (e.c !== null) haloText(ctx, e.c, mid[0], mid[1], Math.max(13, Math.round(r * 0.55)), th, '700', colour);
      }
      for (const v of nodes) node(ctx, ...xy(v), r, v, th, String(v) === String(root) ? th.line : th.panel, String(v) === String(root));
    }

    if (opts.film) {
      return film(result, {
        state: (facts) => chosenOf(facts.filter((f) => f.pred === chosenName).map((f) => f.row)),
        draw: drawArcs,
        describe: (f) => (f.pred === chosenName ? t('take the arc {from} → {to}', { from: f.row[0], to: f.row[1] }) : null),
      });
    }

    const models = result.search ? result.models.map((_, i) => relationsOf(result, i)) : [first];
    const chosen = models.map((rels) => chosenOf(need(rels, chosenName).rows));
    const caption = (i) => {
      if (!chosen.length) return t('No model was found');
      const vars = { i: i + 1, n: chosen.length, pairs: [...chosen[i]].map((k) => k.replace('>', ' → ')).join(', ') };
      return `${result.search ? t('Model {i} of {n}: {pairs}', vars) : t('The model: {pairs}', vars)}${costNote(modelCost(result, i))}`;
    };
    return {
      frames: Math.max(1, chosen.length),
      caption,
      draw: (ctx, w, h, i, p, th) => drawArcs(ctx, w, h, chosen[i] ?? new Set(), chosen[i + 1] ?? null, p, th),
    };
  }

  // ---- the search as a film ----

  // The search's trace (result.trace) as a tree: each choice a node, each
  // order's end a leaf - a model, or a dead end. A state the search reached
  // before by another order is left out, as the search leaves it. The frames
  // follow the search: one choice or one end per frame, the problem drawn as
  // it stands on the left (above, when narrow), the tree growing beside it.
  // kind: { state(facts) -> what draw takes, draw(ctx, w, h, now, next, p, th),
  //         describe(fact) -> a caption, or null for a fact of another relation }
  function film(result, kind) {
    const trace = result.trace;
    if (!trace || !trace.events.length) throw new Error(t('the search left no trace: run the program in a search mode'));
    const nodes = [{ parent: -1, depth: 0, fact: null, kids: [], end: null }];
    const path = [0];
    const frames = [{ node: 0, event: null }];
    for (const e of trace.events) {
      if (e.op === 'fire') {
        const parent = path[e.depth - 1] ?? 0;
        const id = nodes.length;
        nodes.push({ parent, depth: e.depth, fact: { pred: e.pred, row: e.row }, kids: [], end: null });
        nodes[parent].kids.push(id);
        path[e.depth] = id;
        path.length = e.depth + 1;
        frames.push({ node: id, event: e });
      } else if (e.op === 'seen') {
        const id = path[e.depth];
        if (!id) continue;
        const kids = nodes[nodes[id].parent].kids;
        kids.splice(kids.indexOf(id), 1);
        nodes[id].gone = true;
        if (frames[frames.length - 1].node === id) frames.pop();
      } else {
        const id = path[e.depth] ?? 0;
        nodes[id].end = e;
        frames.push({ node: id, event: e });
      }
    }
    frames.forEach((f, i) => { if (nodes[f.node].born === undefined) nodes[f.node].born = i; });
    // a choice whose every next state was explored before, by another order
    nodes.forEach((n, id) => { n.joins = id > 0 && !n.gone && !n.end && !n.kids.length; });
    // the tidy layout: leaves left to right in the search's order, a parent over its children
    let slots = 0;
    let depth = 1;
    const place = (id) => {
      const n = nodes[id];
      depth = Math.max(depth, n.depth);
      if (!n.kids.length) {
        n.x = slots++;
        return;
      }
      n.kids.forEach(place);
      n.x = (nodes[n.kids[0]].x + nodes[n.kids[n.kids.length - 1]].x) / 2;
    };
    place(0);
    // the tally at each frame
    let models = 0;
    let dead = 0;
    let joins = 0;
    const tally = frames.map((f) => {
      const op = f.event?.op;
      if (op === 'model' && f.event.new) models++;
      if (op === 'restriction' || op === 'persistence') dead++;
      if (op === 'fire' && nodes[f.node].joins) joins++;
      return { models, dead, joins };
    });
    const states = new Map();
    const stateAt = (i) => {
      if (!states.has(i)) {
        const facts = [];
        for (let id = frames[i].node; id > 0; id = nodes[id].parent) facts.unshift(nodes[id].fact);
        states.set(i, kind.state(facts));
      }
      return states.get(i);
    };
    const factText = (f) => kind.describe(f) ?? `${f.pred}(${f.row.join(', ')})`;
    // with weak constraints: each new model's cost against the cheapest so far
    const verdict = new Map();
    let cheapest = null;
    frames.forEach((f, i) => {
      const e = f.event;
      if (e?.op !== 'model' || !e.new || !e.cost?.length) return;
      const c = cheapest ? compareCost(e.cost, cheapest) : -1;
      const said = c < 0 ? t('the cheapest so far') : c === 0 ? t('as cheap as the cheapest') : t('costlier than the cheapest: dropped');
      verdict.set(i, `${costNote(e.cost)} · ${said}`);
      if (c < 0) cheapest = e.cost;
    });
    const ruleLabel = (k) => result.rules?.[k]?.label ?? t('rule {n}', { n: k + 1 });
    const done = ({ models: m, dead: d }) => {
      const vars = { models: m, dead: d };
      if (m === 1) return d === 1 ? t('search done: {models} model, {dead} dead end', vars) : t('search done: {models} model, {dead} dead ends', vars);
      return d === 1 ? t('search done: {models} models, {dead} dead end', vars) : t('search done: {models} models, {dead} dead ends', vars);
    };

    const caption = (i) => {
      const e = frames[i].event;
      const last = i === frames.length - 1;
      let text;
      if (!e) text = t('The search starts: nothing is chosen yet');
      else if (e.op === 'fire') {
        const n = nodes[frames[i].node];
        text = n.joins ? t('Try: {fact} — every way on was explored before', { fact: factText(n.fact) }) : t('Try: {fact}', { fact: factText(n.fact) });
      } else if (e.op === 'model') {
        text = e.new ? `${t('Model {k} found', { k: e.index + 1 })}${verdict.get(i) ?? ''}` : t('Model {k} again, by another order', { k: e.index + 1 });
      } else if (e.op === 'restriction') text = t('Dead end: {reason} — back up', { reason: e.message });
      else text = t('Dead end: {rule} relied on a ~[..] that no longer holds — back up', { rule: ruleLabel(e.rule) });
      if (last) text += ` · ${trace.truncated ? t('the film stops here; the search went on') : done(tally[i])}`;
      return text;
    };

    const GOOD = '#30a46c';
    const BAD = '#e5484d';
    // a model is light green when found again, or dropped as costlier than the cheapest
    const dropped = (e) => !!(cheapest && e.cost?.length && compareCost(e.cost, cheapest) > 0);
    const endColour = (n, th) => (!n.end ? th.muted : n.end.op === 'model' ? (n.end.new && !dropped(n.end) ? GOOD : '#8fd1ad') : BAD);

    function drawTree(ctx, w, h, i, p, th) {
      const pad = 14;
      const top = 30;
      const sx = (w - 2 * pad) / Math.max(1, slots - 1 || 1);
      const sy = (h - top - pad) / Math.max(1, depth);
      const xy = (n) => [slots > 1 ? pad + n.x * sx : w / 2, top + n.depth * sy];
      const r = Math.max(2.4, Math.min(7, sx * 0.42, sy * 0.2));
      const shown = (n) => !n.gone && n.born !== undefined && (n.born <= i || (p > 0 && n.born === i + 1));
      const alpha = (n) => (n.born === i + 1 ? ease(p) : 1);
      // the current path
      const onPath = new Set();
      for (let id = frames[i].node; id >= 0; id = nodes[id].parent) onPath.add(id);
      ctx.lineCap = 'round';
      nodes.forEach((n, id) => {
        if (n.parent < 0 || !shown(n)) return;
        const [x, y] = xy(n);
        const [px, py] = xy(nodes[n.parent]);
        ctx.globalAlpha = alpha(n) * (onPath.has(id) ? 1 : 0.55);
        ctx.strokeStyle = onPath.has(id) ? th.accent : th.muted;
        ctx.lineWidth = onPath.has(id) ? Math.max(2.5, r * 0.7) : Math.max(1, r * 0.35);
        ctx.beginPath();
        ctx.moveTo(px, py);
        ctx.lineTo(x, y);
        ctx.stroke();
      });
      nodes.forEach((n, id) => {
        if (!shown(n)) return;
        const [x, y] = xy(n);
        ctx.globalAlpha = alpha(n);
        ctx.beginPath();
        ctx.arc(x, y, n.end ? r * 1.25 : r * 0.8, 0, 2 * Math.PI);
        ctx.fillStyle = n.end && n.born <= i ? endColour(n, th) : onPath.has(id) ? th.accent : th.muted;
        ctx.fill();
      });
      ctx.globalAlpha = 1;
      const cur = nodes[frames[i].node];
      const [cx, cy] = xy(cur);
      ctx.beginPath();
      ctx.arc(cx, cy, r * 1.25 + 4, 0, 2 * Math.PI);
      ctx.strokeStyle = th.fg;
      ctx.lineWidth = 2;
      ctx.stroke();
      // the tally
      ctx.font = '600 13px system-ui, sans-serif';
      ctx.textAlign = 'left';
      ctx.textBaseline = 'middle';
      const so = tally[i];
      const parts = [[t('models {n}', { n: so.models }), GOOD], [t('dead ends {n}', { n: so.dead }), BAD]];
      if (so.joins) parts.push([t('explored before {n}', { n: so.joins }), th.muted]);
      let x = pad;
      for (const [text, colour] of parts) {
        ctx.beginPath();
        ctx.arc(x + 5, 14, 5, 0, 2 * Math.PI);
        ctx.fillStyle = colour;
        ctx.fill();
        ctx.fillStyle = th.fg;
        ctx.fillText(text, x + 14, 14);
        x += 22 + ctx.measureText(text).width;
      }
      ctx.textBaseline = 'alphabetic';
    }

    function draw(ctx, w, h, i, p, th) {
      const wide = w >= h * 1.15;
      const [sw, sh] = wide ? [Math.round(w * 0.58), h] : [w, Math.round(h * 0.6)];
      const next = p > 0 && i + 1 < frames.length ? stateAt(i + 1) : null;
      ctx.save();
      kind.draw(ctx, sw, sh, stateAt(i), next, p, th);
      ctx.restore();
      // an order's end: the problem framed green (a model) or red (a dead end)
      const e = frames[i].event;
      if (e && e.op !== 'fire') {
        ctx.strokeStyle = e.op === 'model' ? GOOD : BAD;
        ctx.lineWidth = 5;
        ctx.globalAlpha = 1 - p;
        roundRect(ctx, 6, 6, sw - 12, sh - 12, 12);
        ctx.stroke();
        ctx.globalAlpha = 1;
      }
      ctx.save();
      ctx.translate(wide ? sw : 0, wide ? 0 : sh);
      ctx.strokeStyle = th.line;
      ctx.lineWidth = 1;
      ctx.beginPath();
      if (wide) { ctx.moveTo(0.5, 12); ctx.lineTo(0.5, h - 12); } else { ctx.moveTo(12, 0.5); ctx.lineTo(w - 12, 0.5); }
      ctx.stroke();
      drawTree(ctx, wide ? w - sw : w, wide ? h : h - sh, i, p, th);
      ctx.restore();
    }

    // a long search plays faster: about a minute and a half at most
    return { frames: frames.length, frameMs: Math.max(110, Math.min(420, 90000 / frames.length)), caption, draw };
  }

  // The search alone: the facts chosen so far, listed, beside the tree.
  function search(result, args) {
    const only = new Set(args);
    return film(result, {
      state: (facts) => facts.filter((f) => !only.size || only.has(f.pred)),
      draw(ctx, w, h, now, next, p, th) {
        const keyOf = (f) => `${f.pred}(${f.row.join(', ')})`;
        const was = new Set(now.map(keyOf));
        const rows = [...now];
        if (next) for (const f of next) if (!was.has(keyOf(f))) rows.push(f);
        const will = next ? new Set(next.map(keyOf)) : was;
        const size = Math.max(12, Math.min(22, (h - 40) / Math.max(8, rows.length) / 1.5));
        ctx.font = `${size}px ${getComputedStyle(document.documentElement).getPropertyValue('--mono') || 'monospace'}`;
        ctx.textAlign = 'left';
        ctx.textBaseline = 'middle';
        rows.forEach((f, k) => {
          const key = keyOf(f);
          ctx.globalAlpha = !was.has(key) ? ease(p) : !will.has(key) ? 1 - ease(p) : 1;
          ctx.fillStyle = colourOf(f.pred);
          ctx.fillText(key, 24, 28 + k * size * 1.5, w - 36);
        });
        ctx.globalAlpha = 1;
        ctx.textBaseline = 'alphabetic';
      },
      describe: () => null,
    });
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
      if (i === 0) return t('Start: {node} at distance {d}', { node: centre ?? '?', d: rings[0] ?? 0 });
      const r = rings[i];
      if (r === undefined) return outside.length ? t('Never reached: {nodes}', { nodes: outside.join(', ') }) : t('Never reached: nobody');
      return t('Step {step}: distance {d} — {nodes}', { step: i, d: r, nodes: nodes.filter((v) => d.get(v) === r).join(', ') });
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

  // ---- shortest paths, step by step ----

  // arc(from, to, len) a weighted directed graph; path(num, old, beg, end,
  // len) numbers each path and points at the path it extends; minpath the
  // shortest ones. Drawn from one start: each step the paths found from it,
  // a shorter one replacing a longer, then the tree of the shortest.
  function paths(result, args) {
    const [arcName = 'arc', pathName = 'path', minName = 'minpath', startArg] = args;
    const rels = relationsOf(result, 0);
    const arcs = need(rels, arcName).rows.map((r) => ({ a: String(r[0]), b: String(r[1]), len: r[r.length - 1] }));
    const pathRel = need(rels, pathName);
    const nodes = [...new Set(arcs.flatMap((e) => [e.a, e.b]))];
    const start = startArg ?? nodes[0];
    if (!nodes.includes(start)) throw new Error(t("'{node}' is not a node of {relation}", { node: start, relation: arcName }));
    const byNum = new Map();
    const found = [];
    pathRel.rows.forEach((r, k) => {
      const p = { num: r[0], old: r[1], beg: String(r[2]), end: String(r[3]), len: r[r.length - 1], step: pathRel.steps ? pathRel.steps[k] : k };
      byNum.set(p.num, p);
      if (p.beg === start) found.push(p);
    });
    const via = (p) => byNum.get(p.old)?.end; // the node a path came from
    const steps = [...new Set(found.map((p) => p.step))].sort((x, y) => x - y);
    const min = rels.find((x) => x.name === minName);
    const shortest = min ? min.rows.filter((r) => String(r[2]) === start).map((r) => byNum.get(r[0])).filter(Boolean) : [];
    const frames = steps.length + (shortest.length ? 1 : 0);
    const at = layoutGraph(nodes, arcs.map((e) => [e.a, e.b]));

    // what is known at frame i: each node's best path so far, the paths of this step
    const known = (i) => {
      const final = i >= steps.length;
      const upTo = steps[Math.min(i, steps.length - 1)];
      const seen = found.filter((p) => p.step <= upTo);
      const best = new Map();
      for (const p of final ? shortest : seen) if (!best.has(p.end) || p.len < best.get(p.end).len) best.set(p.end, p);
      return { seen, best, fresh: final ? [] : found.filter((p) => p.step === upTo), final };
    };

    const caption = (i) => {
      const k = known(i);
      if (k.final) return t('The shortest paths from {start}: {paths}', { start, paths: [...k.best.values()].filter((p) => p.end !== start).map((p) => `${p.end} ${p.len}`).join(', ') });
      if (i === 0) return t('Start at {start}: distance 0', { start });
      const words = k.fresh.map((p) => {
        const before = found.filter((q) => q.end === p.end && q.step < p.step).sort((x, y) => x.len - y.len)[0];
        const vars = { node: p.end, len: p.len, via: via(p) };
        return before ? t('{node} at {len} via {via} (was {was})', { ...vars, was: before.len }) : t('{node} at {len} via {via}', vars);
      });
      return t('Step {step}: {what}', { step: i, what: words.join(' · ') });
    };

    function draw(ctx, w, h, i, p, th) {
      const r = Math.max(18, Math.min(30, Math.min(w, h) / (nodes.length * 2.2)));
      const xy = placer(at, w, h, Math.max(r * 1.7 + 6, Math.min(w, h) * 0.12));
      const now = known(i);
      const next = p > 0 && i + 1 < frames ? known(i + 1) : null;
      const q = next ? ease(p) : 0;
      const routes = (k) => new Set([...k.best.values()].filter((x) => x.end !== start).map((x) => `${via(x)}>${x.end}`));
      const tried = new Set(now.seen.map((x) => `${via(x)}>${x.end}`));
      const inTree = routes(now);
      const willTree = next ? routes(next) : inTree;
      const green = '#30a46c';
      const tree = now.final ? green : th.accent;
      for (const e of arcs) {
        const key = `${e.a}>${e.b}`;
        const on = inTree.has(key) ? (willTree.has(key) ? 1 : 1 - q) : willTree.has(key) ? q : 0;
        const colour = on > 0.5 ? (next?.final ? green : tree) : tried.has(key) ? th.muted : th.line;
        const mid = link(ctx, xy(e.a), xy(e.b), r, colour, 1.3 + 3.2 * on, true, on > 0 || tried.has(key) ? null : [5, 5]);
        haloText(ctx, String(e.len), mid[0], mid[1], 14, th, '700', on > 0.5 ? colour : th.muted);
      }
      for (const v of nodes) {
        const [x, y] = xy(v);
        const d = now.best.get(v);
        const dn = next?.best.get(v);
        node(ctx, x, y, r, v, th, d || (dn && q > 0.5) ? th.line : th.panel, v === start);
        const shown = q > 0.5 && dn ? dn : d;
        if (shown) haloText(ctx, String(shown.len), x + r * 0.95, y - r * 0.95, Math.round(r * 0.62), th, '700', now.final || next?.final ? green : th.accent);
      }
    }

    return { frames: Math.max(1, frames), caption, draw };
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
    const caption = (i) => {
      if (i < costs.length) {
        const vars = { i: i + 1, n: costs.length, cost: costs[i].cost };
        return costs[i].cost === best ? t('Candidate {i} of {n}: costs {cost} — the least', vars) : t('Candidate {i} of {n}: costs {cost}', vars);
      }
      return bestTrees.length > 1 ? t('The minimum spanning trees: cost {cost}', { cost: best }) : t('The minimum spanning tree: cost {cost}', { cost: best });
    };

    function draw(ctx, w, h, i, p, th) {
      const xy = placer(at, w, h, Math.min(w, h) * 0.13);
      const r = Math.max(18, Math.min(30, Math.min(w, h) / (nodes.length * 2.2)));
      const showing = i < costs.length ? [costs[i].tree] : bestTrees.map((x) => x.tree);
      const chosen = new Set(showing.flatMap((x) => [...arcsOf(x)]));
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

  const KINDS = { towers, colouring, stacks, seating, matching, pick, arcs, spread, paths, trees, tree, layers, groups, sets, teams, bars, search };
  // the kinds that can also play the search that found the models
  const FILMS = new Set(['colouring', 'seating', 'matching', 'pick', 'arcs']);

  // ---- the public face ----

  /** The picture a program asks for, or null: { kind, args }. */
  function parse(text) {
    const m = /^[ \t]*\/\/[ \t]*picture:[ \t]*(\S+)[ \t]*([^\n]*)$/m.exec(text);
    if (!m) return null;
    return { kind: m[1].toLowerCase(), args: m[2].trim().split(/\s+/).filter(Boolean) };
  }

  /** Can this picture also play the search (the result has a trace)? */
  function canFilm(spec, result) {
    return !!(spec && FILMS.has(spec.kind) && result?.trace?.events?.length);
  }

  /**
   * A picture of the result: { frames, frameMs?, caption(i), draw(ctx, w, h, i, p, theme) }
   * or { error }. opts.film: play the search instead of the models.
   */
  function build(spec, result, opts = {}) {
    const make = KINDS[spec.kind];
    if (!make) return { error: t("there is no picture '{kind}' (there are: {kinds})", { kind: spec.kind, kinds: Object.keys(KINDS).join(', ') }) };
    if (!result || !result.ran) return { error: t('run the program to see its picture') };
    try {
      return make(result, spec.args, opts);
    } catch (e) {
      return { error: e.message };
    }
  }

  /** Draws the picture at time t (frame floor(t), animating towards the next) with its caption. */
  function render(ctx, w, h, pic, time, th, opts = {}) {
    const i = Math.min(Math.floor(time), pic.frames - 1);
    // a frame holds still for the first part of its time, then animates
    const p = i < pic.frames - 1 ? Math.max(0, Math.min(1, (time - i - HOLD) / (1 - HOLD))) : 0;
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
      caption = t('The picture cannot be drawn: {reason}', { reason: e.message });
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
    if (!type) return Promise.reject(new Error(t('this browser cannot record video')));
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

  window.DLQPicture = { parse, build, canFilm, render, record, theme, kinds: Object.keys(KINDS) };
})();
