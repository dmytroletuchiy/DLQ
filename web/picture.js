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

  const KINDS = { towers, colouring };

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
