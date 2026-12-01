use dlq_core::compile::{CompileOptions, compile};
use dlq_core::graph::{self, Graph};
use dlq_core::{Options, RunMode, layout, lexer, parser, run};

fn graphs(src: &str, search: bool) -> Vec<Graph> {
    let mut diags = Vec::new();
    let toks = lexer::lex(src, &mut diags);
    let prog = parser::parse(&toks, &mut diags);
    let c = compile(&prog, CompileOptions { search }, &mut diags).expect("compiles");
    graph::program_graphs(&prog, &c, None, src)
}

fn find<'a>(gs: &'a [Graph], kind: &str) -> &'a Graph {
    gs.iter().find(|g| g.kind == kind).unwrap()
}

fn edge<'a>(g: &'a Graph, from: &str, to: &str) -> Vec<&'a graph::Edge> {
    g.edges.iter().filter(|e| g.nodes[e.from].id == from && g.nodes[e.to].id == to).collect()
}

const MINPATH: &str = include_str!("../../../examples/01-minpath.dlq");
const MONITORING: &str = include_str!("../../../examples/03-monitoring.dlq");
const NETWORK: &str = include_str!("../../../examples/04-network-search.dlq");

#[test]
fn predicate_graph_names_attributives_as_in_the_dissertation() {
    let gs = graphs(MINPATH, false);
    let pdg = find(&gs, "pdg");
    // Fig. 3.1: path -> npa (not, partial) -> path; minpath -> na (not, full) -> path
    let e = edge(pdg, "path", "npa_2_0");
    assert_eq!((e[0].label.as_str(), e[0].class.as_str()), ("not", "partial"));
    assert_eq!(edge(pdg, "npa_2_1", "path").len(), 1);
    let e = edge(pdg, "minpath", "na_3_0");
    assert_eq!((e[0].label.as_str(), e[0].class.as_str()), ("not", "full"));
    assert_eq!(edge(pdg, "path", "path").len(), 1, "path is recursive");
    assert_eq!(pdg.groups.len(), 2, "two strata");
    // nested attributives get Dewey numbers
    let mon = find(&graphs(MONITORING, false), "pdg").clone();
    for id in ["na_6_0", "na_6_0_0", "na_6_0_0_0", "npa_2_3"] {
        assert!(mon.find(id).is_some(), "{id}");
    }
    assert!(mon.edges.iter().any(|e| e.class == "agg" && e.label == "aggregate"));
}

#[test]
fn a_full_attributive_in_a_cycle_is_marked_cyclic() {
    let pdg = find(&graphs(NETWORK, true), "pdg").clone();
    let e = edge(&pdg, "ground", "na_1_0");
    assert_eq!(e[0].class, "cyclic");
}

#[test]
fn relation_rule_graph_shows_each_rules_plan() {
    let goa = find(&graphs(MINPATH, false), "goa").clone();
    let label = |id: &str| goa.nodes[goa.find(id).unwrap()].label.clone();
    assert_eq!(label("R1"), "R1\nonce");
    assert_eq!(label("R2"), "R2\nΔ × 1");
    assert_eq!(label("R3"), "R3\nonce");
    assert_eq!(edge(&goa, "path", "R2").iter().map(|e| e.label.as_str()).collect::<Vec<_>>(), ["", "not yet"]);
    assert_eq!(edge(&goa, "R2", "path").len(), 1);
    let mon = find(&graphs(MONITORING, false), "goa").clone();
    assert!(mon.nodes.iter().any(|n| n.label.ends_with("aggregate")));
}

#[test]
fn argument_graph_marks_the_function_term_cycle() {
    let gza = find(&graphs(MINPATH, false), "gza").clone();
    let e = edge(&gza, "path.5", "path.5");
    assert_eq!((e[0].label.as_str(), e[0].class.as_str()), ("f", "fterm"));
    assert!(gza.nodes[gza.find("path.5").unwrap()].class.contains("fterm"));
    assert_eq!(edge(&gza, "path.5", "arc.3")[0].class, "f", "a function term outside a cycle");
    assert_eq!(edge(&gza, "minpath.1", "path.1")[0].class, "pos");
}

#[test]
fn variable_graph_has_the_fresh_counter_as_an_isolated_vertex() {
    let gs = graphs(MINPATH, false);
    let r2 = find(&gs, "vars:R2");
    let cnt = r2.find("h0:CNT").unwrap();
    assert!(r2.nodes[cnt].class.contains("fresh"));
    assert!(!r2.edges.iter().any(|e| e.from == cnt || e.to == cnt));
    let lax = r2.find("h4:LAX").unwrap();
    assert!(r2.nodes[lax].class.contains("fterm"), "LAX + LXB is a function term");
    assert!(r2.edges.iter().any(|e| e.from == lax), "the head occurrence depends on the body");
}

#[test]
fn layouts_are_finite_and_nodes_do_not_overlap() {
    for (src, search) in [(MINPATH, false), (MONITORING, false), (NETWORK, true)] {
        for g in graphs(src, search) {
            let lay = layout::layout(&g);
            assert!(lay.width.is_finite() && lay.height.is_finite() && lay.width > 0.0, "{}", g.kind);
            for (i, a) in lay.nodes.iter().enumerate() {
                assert!(a.x.is_finite() && a.y.is_finite(), "{}: node {i}", g.kind);
                for b in &lay.nodes[i + 1..] {
                    let apart = (a.x - b.x).abs() >= (a.w + b.w) / 2.0 - 0.5 || (a.y - b.y).abs() >= (a.h + b.h) / 2.0 - 0.5;
                    assert!(apart, "{}: nodes overlap", g.kind);
                }
            }
            for r in &lay.edges {
                assert!(r.points.len() >= 2 && r.points.iter().all(|p| p.0.is_finite() && p.1.is_finite()), "{}: edge", g.kind);
            }
        }
    }
}

#[test]
fn dot_and_svg_are_well_formed() {
    for g in graphs(MONITORING, false) {
        let d = graph::dot(&g);
        assert!(d.starts_with("digraph ") && d.trim_end().ends_with('}'));
        assert_eq!(d.matches('{').count(), d.matches('}').count(), "{}", g.kind);
        let r = graph::render(&g, None);
        assert!(r.svg.starts_with("<svg") && r.svg.ends_with("</svg>"));
        assert_eq!(r.svg.matches("<g class=\"g-node").count(), g.nodes.len());
        assert!(!r.svg.contains("NaN"));
        let standalone = layout::standalone(&r.svg);
        assert!(standalone.contains("<style>") && standalone.contains("fill=\"#fff\""));
    }
}

#[test]
fn every_derived_fact_records_how_it_was_derived() {
    let o = run(MINPATH, &Options::default());
    let path = o.relation("path").unwrap();
    // path #6 (a -> b, 10) came from R2 over path #1 and arc #1 (zero-based ids 0 and 0)
    assert_eq!(path.from[5], Some((1, vec![("path".to_string(), 0), ("arc".to_string(), 0)])));
    assert_eq!(path.from[0], Some((0, vec![("node".to_string(), 0)])));
    assert!(o.relation("arc").unwrap().from.iter().all(Option::is_none), "given facts");
    let g = graph::derivation_graph(&o.relations, 400);
    assert_eq!(g.edges.len(), 2 * 16 + 5 + 15, "two sources per R2 path, one per R1 path and per minpath");

    let agg = run(MONITORING, &Options::default());
    assert!(agg.relation("ground_cost").unwrap().from.iter().all(|f| matches!(f, Some((_, src)) if src.is_empty())), "aggregates");
}

#[test]
fn search_models_record_derivations_too() {
    let o = run(NETWORK, &Options { mode: RunMode::Search, ..Options::default() });
    for m in &o.models {
        let ground = m.relations.iter().find(|r| r.name == "ground").unwrap();
        assert!(ground.from.iter().all(|f| matches!(f, Some((0, src)) if src.len() == 1 && src[0].0 == "point")));
    }
}

#[test]
fn graphs_come_with_a_run_when_asked() {
    let o = run(MINPATH, &Options { graphs: true, ..Options::default() });
    let kinds: Vec<&str> = o.graphs.iter().map(|g| g.kind.as_str()).collect();
    assert_eq!(kinds, ["pdg", "goa", "gza", "vars:R1", "vars:R2", "vars:R3"]);
    let pdg = &o.graphs[0];
    assert!(pdg.svg.contains("path") && pdg.svg.contains(">21<"), "fact counts");
    assert_eq!(pdg.nodes.iter().find(|(id, _)| id == "minpath").unwrap().1.map(|(start, end)| (start, end.0)), Some(((11, 5), 11)), "definition: where it starts, and the line it ends on");
    assert_eq!(o.rules.len(), 3);
    assert!(run(MINPATH, &Options::default()).graphs.is_empty());
}

#[test]
fn text_format_round_trips_and_reports_errors() {
    let g = graph::parse_text("G\tderivation\tWhy\tU\nN\ta\tnode('a')\tb\text\tgiven\nN\tb\tpath(1)\\nline 2\tb\tidb\t\nE\ta\tb\tR1\tpos\n").unwrap();
    assert_eq!(g.nodes.len(), 2);
    assert_eq!(g.nodes[1].label, "path(1)\nline 2");
    assert_eq!(g.direction, graph::Direction::Up);
    assert!(graph::dot(&g).contains("\"a\" -> \"b\" [label=\"R1\"];"));
    assert!(graph::parse_text("E\tx\ty\t\t\n").is_err());
}
