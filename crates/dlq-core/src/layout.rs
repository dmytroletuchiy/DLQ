//! A layered ("Sugiyama") graph layout and its SVG rendering, written for
//! the program graphs: no dependencies, so it runs in the browser too.
//!
//! 1. break cycles by reversing the back edges of a depth-first search;
//! 2. layer by height (every sink on the bottom layer);
//! 3. split long edges with dummy nodes;
//! 4. order each layer by barycentres, sweeping down and up, keeping the
//!    ordering with the fewest crossings;
//! 5. place nodes horizontally: pull each towards the mean of its neighbours,
//!    then separate overlaps (the mean of a left- and a right-packed pass);
//! 6. route edges through their dummies as smooth curves, clipped at the
//!    node outlines; self-loops are drawn beside their node.

use std::collections::HashMap;
use std::fmt::Write;

use crate::diag::LineIndex;
use crate::graph::{Direction, Graph, Shape};

const CHAR_W: f64 = 7.0;
const LINE_H: f64 = 15.0;
const PAD_X: f64 = 12.0;
const PAD_Y: f64 = 8.0;
const GAP_X: f64 = 26.0;
const GAP_Y: f64 = 58.0;
const MARGIN: f64 = 18.0;
const DUMMY_W: f64 = 10.0;
const LOOP: f64 = 34.0;

pub struct Placed {
    pub x: f64,
    pub y: f64,
    pub w: f64,
    pub h: f64,
}

pub struct Routed {
    pub points: Vec<(f64, f64)>,
    pub label_at: (f64, f64),
    pub self_loop: bool,
}

pub struct Layout {
    pub width: f64,
    pub height: f64,
    pub nodes: Vec<Placed>,
    pub edges: Vec<Routed>,
}

fn node_size(label: &str, shape: Shape) -> (f64, f64) {
    let lines: Vec<&str> = label.split('\n').collect();
    let cols = lines.iter().map(|l| l.chars().count()).max().unwrap_or(1).max(2) as f64;
    let (w, h) = (cols * CHAR_W + 2.0 * PAD_X, lines.len() as f64 * LINE_H + 2.0 * PAD_Y);
    match shape {
        Shape::Ellipse => (w * 1.2, h * 1.2),
        _ => (w, h),
    }
}

/// Lays out each connected component on its own and packs them left to right.
pub fn layout(g: &Graph) -> Layout {
    let n = g.nodes.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn root(p: &mut [usize], v: usize) -> usize {
        let mut r = v;
        while p[r] != r {
            r = p[r];
        }
        let mut v = v;
        while p[v] != r {
            let next = p[v];
            p[v] = r;
            v = next;
        }
        r
    }
    for e in &g.edges {
        let (a, b) = (root(&mut parent, e.from), root(&mut parent, e.to));
        if a != b {
            parent[a.max(b)] = a.min(b);
        }
    }
    let mut comps: Vec<Vec<usize>> = Vec::new();
    let mut comp_of = vec![usize::MAX; n];
    for v in 0..n {
        let r = root(&mut parent, v);
        if comp_of[r] == usize::MAX {
            comp_of[r] = comps.len();
            comps.push(Vec::new());
        }
        comp_of[v] = comp_of[r];
        comps[comp_of[r]].push(v);
    }
    if comps.len() <= 1 {
        return layout_one(g);
    }
    let mut nodes: Vec<Option<Placed>> = (0..n).map(|_| None).collect();
    let mut edges: Vec<Option<Routed>> = (0..g.edges.len()).map(|_| None).collect();
    let (mut x0, mut height) = (0.0f64, 0.0f64);
    for members in &comps {
        let mut sub = Graph::new(&g.kind, &g.title, g.direction);
        let mut local = HashMap::new();
        for &v in members {
            let nd = &g.nodes[v];
            local.insert(v, sub.node(&nd.id, &nd.label, nd.shape, &nd.class, &nd.title, nd.span, nd.group));
        }
        let mut originals = Vec::new();
        for (k, e) in g.edges.iter().enumerate().filter(|(_, e)| local.contains_key(&e.from)) {
            sub.edges.push(crate::graph::Edge { from: local[&e.from], to: local[&e.to], label: e.label.clone(), class: e.class.clone() });
            originals.push(k);
        }
        let lay = layout_one(&sub);
        let dx = x0 - if x0 == 0.0 { 0.0 } else { MARGIN };
        for (&v, p) in members.iter().zip(lay.nodes) {
            nodes[v] = Some(Placed { x: p.x + dx, ..p });
        }
        for (k, r) in originals.into_iter().zip(lay.edges) {
            let shift = |pts: Vec<(f64, f64)>| pts.into_iter().map(|(x, y)| (x + dx, y)).collect();
            edges[k] = Some(Routed { points: shift(r.points), label_at: (r.label_at.0 + dx, r.label_at.1), self_loop: r.self_loop });
        }
        x0 = dx + lay.width + GAP_X;
        height = height.max(lay.height);
    }
    Layout {
        width: x0 - GAP_X,
        height,
        nodes: nodes.into_iter().map(|p| p.expect("every node is in a component")).collect(),
        edges: edges.into_iter().map(|r| r.expect("every edge is in a component")).collect(),
    }
}

fn layout_one(g: &Graph) -> Layout {
    let n = g.nodes.len();
    let sizes: Vec<(f64, f64)> = g.nodes.iter().map(|v| node_size(&v.label, v.shape)).collect();
    let es: Vec<(usize, usize, usize)> = g.edges.iter().enumerate().filter(|(_, e)| e.from != e.to).map(|(k, e)| (e.from, e.to, k)).collect();

    // 1. cycle breaking
    let mut out_edges = vec![Vec::new(); n];
    for (k, &(a, _, _)) in es.iter().enumerate() {
        out_edges[a].push(k);
    }
    let mut state = vec![0u8; n];
    let mut reversed = vec![false; es.len()];
    for root in 0..n {
        if state[root] != 0 {
            continue;
        }
        let mut stack = vec![(root, 0usize)];
        state[root] = 1;
        while let Some(&mut (v, ref mut next)) = stack.last_mut() {
            if *next < out_edges[v].len() {
                let k = out_edges[v][*next];
                *next += 1;
                let w = es[k].1;
                match state[w] {
                    0 => {
                        state[w] = 1;
                        stack.push((w, 0));
                    }
                    1 => reversed[k] = true,
                    _ => {}
                }
            } else {
                state[v] = 2;
                stack.pop();
            }
        }
    }
    let dag: Vec<(usize, usize)> = es.iter().zip(&reversed).map(|(&(a, b, _), &r)| if r { (b, a) } else { (a, b) }).collect();

    // 2. layering by height
    let mut succ = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    for &(a, b) in &dag {
        succ[a].push(b);
        indeg[b] += 1;
    }
    let mut topo = Vec::with_capacity(n);
    let mut queue: Vec<usize> = (0..n).filter(|&v| indeg[v] == 0).collect();
    while let Some(v) = queue.pop() {
        topo.push(v);
        for &w in &succ[v] {
            indeg[w] -= 1;
            if indeg[w] == 0 {
                queue.push(w);
            }
        }
    }
    let mut height = vec![0usize; n];
    for &v in topo.iter().rev() {
        height[v] = succ[v].iter().map(|&w| height[w] + 1).max().unwrap_or(0);
    }
    let top = height.iter().copied().max().unwrap_or(0);
    let mut layer_of: Vec<usize> = height.iter().map(|h| top - h).collect();

    // 3. dummy nodes: vertex chains per edge
    let mut widths: Vec<f64> = sizes.iter().map(|s| s.0).collect();
    let mut heights: Vec<f64> = sizes.iter().map(|s| s.1).collect();
    let mut chains: Vec<Vec<usize>> = Vec::with_capacity(dag.len());
    let mut lg: Vec<(usize, usize)> = Vec::new();
    for &(a, b) in &dag {
        let mut chain = vec![a];
        let mut prev = a;
        for l in layer_of[a] + 1..layer_of[b] {
            let d = widths.len();
            widths.push(DUMMY_W);
            heights.push(0.0);
            layer_of.push(l);
            lg.push((prev, d));
            chain.push(d);
            prev = d;
        }
        lg.push((prev, b));
        chain.push(b);
        chains.push(chain);
    }
    let total = widths.len();
    let nlayers = top + 1;
    let mut layers: Vec<Vec<usize>> = vec![Vec::new(); nlayers];
    for v in 0..total {
        layers[layer_of[v]].push(v);
    }
    let mut preds = vec![Vec::new(); total];
    let mut succs = vec![Vec::new(); total];
    for &(a, b) in &lg {
        succs[a].push(b);
        preds[b].push(a);
    }

    // 4. ordering
    let mut pos = vec![0usize; total];
    let set_pos = |layers: &Vec<Vec<usize>>, pos: &mut Vec<usize>| {
        for l in layers {
            for (i, &v) in l.iter().enumerate() {
                pos[v] = i;
            }
        }
    };
    set_pos(&layers, &mut pos);
    let crossings = |layers: &Vec<Vec<usize>>, pos: &Vec<usize>| -> usize {
        let mut count = 0;
        for l in 0..layers.len().saturating_sub(1) {
            let pairs: Vec<(usize, usize)> = layers[l].iter().flat_map(|&a| succs[a].iter().map(move |&b| (a, b))).map(|(a, b)| (pos[a], pos[b])).collect();
            for i in 0..pairs.len() {
                for j in i + 1..pairs.len() {
                    let (a1, b1) = pairs[i];
                    let (a2, b2) = pairs[j];
                    if (a1 < a2 && b1 > b2) || (a1 > a2 && b1 < b2) {
                        count += 1;
                    }
                }
            }
        }
        count
    };
    let mut best = layers.clone();
    let mut best_cross = crossings(&layers, &pos);
    for it in 0..24 {
        if best_cross == 0 {
            break;
        }
        let down = it % 2 == 0;
        let order: Vec<usize> = if down { (1..nlayers).collect() } else { (0..nlayers.saturating_sub(1)).rev().collect() };
        for l in order {
            let nb = if down { &preds } else { &succs };
            let mut keyed: Vec<(f64, usize, usize)> = layers[l]
                .iter()
                .map(|&v| {
                    let k = if nb[v].is_empty() { pos[v] as f64 } else { nb[v].iter().map(|&u| pos[u] as f64).sum::<f64>() / nb[v].len() as f64 };
                    (k, pos[v], v)
                })
                .collect();
            keyed.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
            layers[l] = keyed.into_iter().map(|(_, _, v)| v).collect();
            for (i, &v) in layers[l].iter().enumerate() {
                pos[v] = i;
            }
        }
        let c = crossings(&layers, &pos);
        if c < best_cross {
            best_cross = c;
            best = layers.clone();
        }
    }
    let layers = best;
    set_pos(&layers, &mut pos);

    // 5. horizontal placement
    let mut x = vec![0.0f64; total];
    for l in &layers {
        let mut cur = 0.0;
        for &v in l {
            x[v] = cur + widths[v] / 2.0;
            cur += widths[v] + GAP_X;
        }
    }
    // A self-loop is drawn to the right of its node: keep room for it.
    let loop_room: Vec<f64> = (0..total).map(|v| if v < n && g.edges.iter().any(|e| e.from == v && e.to == v) { LOOP + 8.0 } else { 0.0 }).collect();
    let sep = |a: usize, b: usize| (widths[a] + widths[b]) / 2.0 + loop_room[a] + GAP_X;
    for it in 0..30 {
        let order: Vec<usize> = if it % 2 == 0 { (0..nlayers).collect() } else { (0..nlayers).rev().collect() };
        for l in order {
            let row = &layers[l];
            if row.is_empty() {
                continue;
            }
            let desired: Vec<f64> = row
                .iter()
                .map(|&v| {
                    let nb: Vec<usize> = preds[v].iter().chain(&succs[v]).copied().collect();
                    if nb.is_empty() { x[v] } else { nb.iter().map(|&u| x[u]).sum::<f64>() / nb.len() as f64 }
                })
                .collect();
            let k = row.len();
            let mut left = desired.clone();
            for i in 1..k {
                left[i] = left[i].max(left[i - 1] + sep(row[i - 1], row[i]));
            }
            let mut right = desired;
            for i in (0..k - 1).rev() {
                right[i] = right[i].min(right[i + 1] - sep(row[i], row[i + 1]));
            }
            for i in 0..k {
                x[row[i]] = (left[i] + right[i]) / 2.0;
            }
        }
    }
    let has_loop: Vec<bool> = (0..n).map(|v| g.edges.iter().any(|e| e.from == v && e.to == v)).collect();
    let min_x = (0..total).map(|v| x[v] - widths[v] / 2.0).fold(f64::INFINITY, f64::min);
    let min_x = if min_x.is_finite() { min_x } else { 0.0 };
    for v in x.iter_mut() {
        *v += MARGIN - min_x;
    }

    // vertical placement
    let layer_h: Vec<f64> = layers.iter().map(|l| l.iter().map(|&v| heights[v]).fold(0.0, f64::max)).collect();
    let mut y_of_layer = vec![0.0f64; nlayers];
    let mut cur = MARGIN;
    for l in 0..nlayers {
        y_of_layer[l] = cur + layer_h[l] / 2.0;
        cur += layer_h[l] + GAP_Y;
    }
    let height_total = cur - GAP_Y + MARGIN;
    let mut y: Vec<f64> = (0..total).map(|v| y_of_layer[layer_of[v]]).collect();
    if g.direction == Direction::Up {
        for v in y.iter_mut() {
            *v = height_total - *v;
        }
    }
    let width_total = (0..total).map(|v| x[v] + widths[v] / 2.0 + if v < n && has_loop[v] { LOOP + 30.0 } else { 0.0 }).fold(0.0, f64::max) + MARGIN;

    let nodes: Vec<Placed> = (0..n).map(|v| Placed { x: x[v], y: y[v], w: widths[v], h: heights[v] }).collect();

    // 6. edges
    let mut edges: Vec<Routed> = Vec::with_capacity(g.edges.len());
    let mut chain_of = vec![None; g.edges.len()];
    for (i, &(_, _, k)) in es.iter().enumerate() {
        chain_of[k] = Some(i);
    }
    for (k, e) in g.edges.iter().enumerate() {
        let Some(i) = chain_of[k] else {
            let p = &nodes[e.from];
            let (rx, top, bottom) = (p.x + p.w / 2.0, p.y - p.h / 4.0, p.y + p.h / 4.0);
            edges.push(Routed { points: vec![(rx - 2.0, top), (rx + LOOP, top - 14.0), (rx + LOOP, bottom + 14.0), (rx - 2.0, bottom)], label_at: (rx + LOOP + 4.0, p.y), self_loop: true });
            continue;
        };
        let mut pts: Vec<(f64, f64)> = chains[i].iter().map(|&v| (x[v], y[v])).collect();
        if reversed[i] {
            pts.reverse();
        }
        let (a, b) = (e.from, e.to);
        // Edges sharing their two end nodes (either direction) would coincide: bow them apart.
        if pts.len() == 2 {
            let twins: Vec<usize> = (0..g.edges.len())
                .filter(|&j| {
                    let f = &g.edges[j];
                    f.from != f.to && ((f.from == a && f.to == b) || (f.from == b && f.to == a))
                })
                .collect();
            if twins.len() > 1 {
                let j = twins.iter().position(|&t| t == k).unwrap_or(0) as f64;
                // a common orientation (lower index first) so opposite edges bow to opposite sides
                let ((x1, y1), (x2, y2)) = if a < b { (pts[0], pts[1]) } else { (pts[1], pts[0]) };
                let len = ((x2 - x1).powi(2) + (y2 - y1).powi(2)).sqrt().max(1.0);
                let (nx, ny) = ((y2 - y1) / len, -(x2 - x1) / len);
                let off = (j - (twins.len() as f64 - 1.0) / 2.0) * 18.0;
                let mid = ((pts[0].0 + pts[1].0) / 2.0 + nx * off, (pts[0].1 + pts[1].1) / 2.0 + ny * off);
                pts.insert(1, mid);
            }
        }
        let m = pts.len();
        pts[0] = clip(&nodes[a], g.nodes[a].shape, pts[1]);
        pts[m - 1] = clip(&nodes[b], g.nodes[b].shape, pts[m - 2]);
        let label_at = midpoint(&pts);
        edges.push(Routed { points: pts, label_at, self_loop: false });
    }
    Layout { width: width_total, height: height_total, nodes, edges }
}

/// Where the segment from the node's centre towards `toward` leaves its outline.
fn clip(p: &Placed, shape: Shape, toward: (f64, f64)) -> (f64, f64) {
    let (dx, dy) = (toward.0 - p.x, toward.1 - p.y);
    if dx == 0.0 && dy == 0.0 {
        return (p.x, p.y);
    }
    let (rx, ry) = (p.w / 2.0, p.h / 2.0);
    let t = match shape {
        Shape::Ellipse => 1.0 / ((dx / rx).powi(2) + (dy / ry).powi(2)).sqrt(),
        _ => {
            let tx = if dx == 0.0 { f64::INFINITY } else { rx / dx.abs() };
            let ty = if dy == 0.0 { f64::INFINITY } else { ry / dy.abs() };
            tx.min(ty)
        }
    };
    (p.x + dx * t, p.y + dy * t)
}

fn midpoint(pts: &[(f64, f64)]) -> (f64, f64) {
    let seg = |i: usize| ((pts[i + 1].0 - pts[i].0).powi(2) + (pts[i + 1].1 - pts[i].1).powi(2)).sqrt();
    let total: f64 = (0..pts.len() - 1).map(seg).sum();
    let mut left = total / 2.0;
    for i in 0..pts.len() - 1 {
        let s = seg(i);
        if s >= left && s > 0.0 {
            let t = left / s;
            return (pts[i].0 + (pts[i + 1].0 - pts[i].0) * t, pts[i].1 + (pts[i + 1].1 - pts[i].1) * t);
        }
        left -= s;
    }
    pts[0]
}

/// The direction of the edge where its label stands: the segment holding the midpoint.
fn direction_at_middle(pts: &[(f64, f64)]) -> (f64, f64) {
    let seg = |i: usize| ((pts[i + 1].0 - pts[i].0).powi(2) + (pts[i + 1].1 - pts[i].1).powi(2)).sqrt();
    let mut left = (0..pts.len() - 1).map(seg).sum::<f64>() / 2.0;
    for i in 0..pts.len() - 1 {
        let s = seg(i);
        if s >= left && s > 0.0 {
            return (pts[i + 1].0 - pts[i].0, pts[i + 1].1 - pts[i].1);
        }
        left -= s;
    }
    (0.0, 1.0)
}

/// Where an edge's label goes, so that the edge does not run through it: beside a
/// steep edge (to its right) and above a flat one, further off the more the edge
/// slants. The label's x, its vertical centre and its text anchor.
fn label_spot(r: &Routed, label: &str) -> (f64, f64, &'static str) {
    const GAP: f64 = 5.0;
    const HALF_HEIGHT: f64 = 6.0; // half the height of an 11px label
    let (lx, ly) = r.label_at;
    if r.self_loop {
        return (lx, ly, "start");
    }
    let (dx, dy) = direction_at_middle(&r.points);
    let half_width = label.chars().count() as f64 * 3.2;
    if dy.abs() >= dx.abs() {
        // steep: right of the edge, clear of it over the label's height
        let drift = if dy == 0.0 { 0.0 } else { (dx / dy).abs() * HALF_HEIGHT };
        (lx + GAP + drift, ly, "start")
    } else {
        // flat: above the edge, clear of it over the label's width
        let drift = if dx == 0.0 { 0.0 } else { (dy / dx).abs() * half_width };
        (lx, ly - GAP - HALF_HEIGHT - drift, "middle")
    }
}

/// A smooth path through the points (Catmull-Rom as cubic Béziers).
fn path_d(pts: &[(f64, f64)], self_loop: bool) -> String {
    let mut d = format!("M{:.1},{:.1}", pts[0].0, pts[0].1);
    if self_loop {
        let _ = write!(d, " C{:.1},{:.1} {:.1},{:.1} {:.1},{:.1}", pts[1].0, pts[1].1, pts[2].0, pts[2].1, pts[3].0, pts[3].1);
        return d;
    }
    if pts.len() == 2 {
        let _ = write!(d, " L{:.1},{:.1}", pts[1].0, pts[1].1);
        return d;
    }
    for i in 0..pts.len() - 1 {
        let p0 = pts[i.saturating_sub(1)];
        let p1 = pts[i];
        let p2 = pts[i + 1];
        let p3 = pts[(i + 2).min(pts.len() - 1)];
        let c1 = (p1.0 + (p2.0 - p0.0) / 6.0, p1.1 + (p2.1 - p0.1) / 6.0);
        let c2 = (p2.0 - (p3.0 - p1.0) / 6.0, p2.1 - (p3.1 - p1.1) / 6.0);
        let _ = write!(d, " C{:.1},{:.1} {:.1},{:.1} {:.1},{:.1}", c1.0, c1.1, c2.0, c2.1, p2.0, p2.1);
    }
    d
}

fn esc(s: &str) -> String {
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

const EDGE_CLASSES: [&str; 8] = ["pos", "partial", "full", "cyclic", "agg", "fterm", "f", "other"];

/// The colours used when the SVG stands alone (the IDE styles it with its own theme).
const STANDALONE_STYLE: &str = "
.g-node .shape{fill:#fff;stroke:#555;stroke-width:1.2}
.g-node.ext .shape{fill:#eee}
.g-node.rule .shape{fill:#f3f0ff}
.g-node.attr .shape{fill:#fffaf0}
.g-node.fterm .shape{stroke-width:3}
.g-node.fresh .shape{stroke-dasharray:4 3}
.g-node text{font:12px Helvetica,Arial,sans-serif;fill:#222}
.g-grp0 .shape{fill:#eef4ff}.g-grp1 .shape{fill:#effaf1}.g-grp2 .shape{fill:#fff6e8}
.g-grp3 .shape{fill:#f8efff}.g-grp4 .shape{fill:#ecfbfb}.g-grp5 .shape{fill:#fdeef0}
.g-edge path{fill:none;stroke:#666;stroke-width:1.2}
.g-edge text{font:11px Helvetica,Arial,sans-serif;fill:#555;paint-order:stroke;stroke:#fff;stroke-width:4px;stroke-linejoin:round}
.g-edge.partial path{stroke:#0f766e;stroke-dasharray:5 3}.g-edge.partial text{fill:#0f766e}
.g-edge.full path{stroke:#c2410c}.g-edge.full text{fill:#c2410c}
.g-edge.cyclic path{stroke:#c62828;stroke-width:2.2}.g-edge.cyclic text{fill:#c62828}
.g-edge.agg path{stroke:#7b3fb5}.g-edge.agg text{fill:#7b3fb5}
.g-edge.fterm path{stroke-width:3;stroke:#222}
.g-edge.f path{stroke-dasharray:5 3}
.g-arrow{fill:#666}.g-arrow.partial{fill:#0f766e}.g-arrow.full{fill:#c2410c}.g-arrow.cyclic{fill:#c62828}.g-arrow.agg{fill:#7b3fb5}.g-arrow.fterm{fill:#222}
";

/// Makes an SVG from [`svg`] (themed by the page) self-contained: default
/// colours and a white background, for writing to a file.
pub fn standalone(svg: &str) -> String {
    let Some(end) = svg.find('>') else { return svg.to_string() };
    let size = |attr: &str| svg[..end].split(&format!("{attr}=\"")).nth(1).and_then(|r| r.split('"').next()).unwrap_or("0").to_string();
    format!("{}><style>{STANDALONE_STYLE}</style><rect width=\"{}\" height=\"{}\" fill=\"#fff\"/>{}", &svg[..end], size("width"), size("height"), &svg[end + 1..])
}

/// SVG of a laid-out graph. Nodes carry `data-id` (and `data-line`/`data-col`
/// when `lines` is given) so a page can link them to the source.
pub fn svg(g: &Graph, lay: &Layout, lines: Option<&LineIndex>, standalone: bool) -> String {
    // labels beside an edge may reach past the nodes: the drawing holds them too
    let label_right = g
        .edges
        .iter()
        .zip(&lay.edges)
        .filter(|(e, _)| !e.label.is_empty())
        .map(|(e, r)| {
            let (x, _, anchor) = label_spot(r, &e.label);
            let width = e.label.chars().count() as f64 * 6.4;
            if anchor == "middle" { x + width / 2.0 } else { x + width }
        })
        .fold(0.0_f64, f64::max);
    let (w, h) = ((lay.width.max(label_right + 6.0)).ceil().max(40.0), lay.height.ceil().max(40.0));
    let mut s = String::with_capacity(4096);
    let _ = write!(
        s,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" class=\"dlq-graph\" viewBox=\"0 0 {w} {h}\" width=\"{w}\" height=\"{h}\" role=\"img\" aria-label=\"{}\">",
        esc(&g.title)
    );
    if standalone {
        let _ = write!(s, "<style>{STANDALONE_STYLE}</style><rect width=\"{w}\" height=\"{h}\" fill=\"#fff\"/>");
    }
    s.push_str("<defs>");
    for c in EDGE_CLASSES {
        let _ = write!(
            s,
            "<marker id=\"dlq-arrow-{c}\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto\"><path class=\"g-arrow {c}\" d=\"M0,0 L10,5 L0,10 z\"/></marker>"
        );
    }
    s.push_str("</defs>");
    for (e, r) in g.edges.iter().zip(&lay.edges) {
        let class = if EDGE_CLASSES.contains(&e.class.as_str()) { e.class.as_str() } else { "other" };
        let _ = write!(s, "<g class=\"g-edge {class}\"><path d=\"{}\" marker-end=\"url(#dlq-arrow-{class})\"/>", path_d(&r.points, r.self_loop));
        if !e.label.is_empty() {
            let (x, y, anchor) = label_spot(r, &e.label);
            let _ = write!(s, "<text x=\"{x:.1}\" y=\"{y:.1}\" text-anchor=\"{anchor}\" dy=\"0.35em\">{}</text>", esc(&e.label));
        }
        s.push_str("</g>");
    }
    for (v, p) in g.nodes.iter().zip(&lay.nodes) {
        let group = v.group.map(|k| format!(" g-grp{}", k % 6)).unwrap_or_default();
        let at = match (v.span, lines) {
            (Some(sp), Some(li)) => {
                let (l, c) = li.line_col(sp.start);
                format!(" data-line=\"{l}\" data-col=\"{c}\"")
            }
            _ => String::new(),
        };
        let _ = write!(s, "<g class=\"g-node {}{group}\" data-id=\"{}\"{at}><title>{}</title>", esc(&v.class), esc(&v.id), esc(&v.title));
        let (x0, y0) = (p.x - p.w / 2.0, p.y - p.h / 2.0);
        match v.shape {
            Shape::Ellipse => {
                let _ = write!(s, "<ellipse class=\"shape\" cx=\"{:.1}\" cy=\"{:.1}\" rx=\"{:.1}\" ry=\"{:.1}\"/>", p.x, p.y, p.w / 2.0, p.h / 2.0);
            }
            Shape::Box => {
                let _ = write!(s, "<rect class=\"shape\" x=\"{x0:.1}\" y=\"{y0:.1}\" width=\"{:.1}\" height=\"{:.1}\"/>", p.w, p.h);
            }
            Shape::Round => {
                let _ = write!(s, "<rect class=\"shape\" x=\"{x0:.1}\" y=\"{y0:.1}\" width=\"{:.1}\" height=\"{:.1}\" rx=\"9\"/>", p.w, p.h);
            }
        }
        let lines_: Vec<&str> = v.label.split('\n').collect();
        let first = p.y - (lines_.len() as f64 - 1.0) * LINE_H / 2.0;
        for (i, line) in lines_.iter().enumerate() {
            let class = if i == 0 { "" } else { " class=\"sub\"" };
            let _ = write!(s, "<text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" dominant-baseline=\"central\"{class}>{}</text>", p.x, first + i as f64 * LINE_H, esc(line));
        }
        s.push_str("</g>");
    }
    s.push_str("</svg>");
    s
}
