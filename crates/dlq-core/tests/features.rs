use std::collections::BTreeSet;

use dlq_core::diag::Severity;
use dlq_core::value::Value;
use dlq_core::{ExtTable, Options, Outcome, RunMode, TraceEvent, data, run, sqlite};

fn exec(src: &str) -> Outcome {
    run(src, &Options::default())
}

fn with(src: &str, opts: Options) -> Outcome {
    run(src, &opts)
}

fn messages(o: &Outcome, sev: Severity) -> Vec<String> {
    o.diagnostics.iter().filter(|d| d.severity == sev).map(|d| d.message.clone()).collect()
}

fn assert_clean(o: &Outcome) {
    assert!(!o.has_errors(), "{:?}", messages(o, Severity::Error));
}

fn col(o: &Outcome, rel: &str, c: usize) -> BTreeSet<String> {
    o.relation(rel).unwrap().rows.iter().map(|r| r[c].to_string()).collect()
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

// ---- positive partial attributive: a combination is revisited when {..} becomes true ----

#[test]
fn positive_partial_attributive_fires_when_it_becomes_true() {
    // q is a lower stratum, so the rule has no delta atom of its own: before
    // the fix it fired only at the stratum's first step and p stayed {1}.
    let o = exec(
        "declare base(x int) ext; q(x int) ext; p(x int);
         facts base(1); q(1); q(2); q(3); q(4); q(6);
         rules p(X) :- base(X);
               p(X) :- q(X), { p(Y), eq(Y + 1, X) };",
    );
    assert_clean(&o);
    assert_eq!(col(&o, "p", 0), set(&["1", "2", "3", "4"]));
}

#[test]
fn newly_true_attributive_does_not_refire_old_combinations() {
    // Every q value is unlocked once; with a counter each firing is a new fact,
    // so a double firing would show up as a duplicate.
    let o = exec(
        "declare q(x int) ext; seen(n counter, x int);
         facts q(1); q(2); q(3);
         rules seen(N, 1) :- q(1);
               seen(N, X) :- q(X), { seen(_, Y), eq(Y + 1, X) };",
    );
    assert_clean(&o);
    let xs: Vec<String> = o.relation("seen").unwrap().rows.iter().map(|r| r[1].to_string()).collect();
    assert_eq!(xs, ["1", "2", "3"]);
}

// ---- aggregates ----

#[test]
fn aggregates_group_by_the_other_head_columns() {
    let o = exec(
        "declare sale(region string, amount int) ext;
                 total(region string, s int); n(region string, c int); lo(region string, m int);
                 hi(m int); mean(region string, a real);
         facts sale('n', 5); sale('n', 7); sale('s', 2); sale('s', 2); sale('s', 9);
         rules total(R, sum(A)) :- sale(R, A);
               n(R, count()) :- sale(R, _);
               lo(R, min(A)) :- sale(R, A);
               hi(max(A)) :- sale(_, A);
               mean(R, avg(A)) :- sale(R, A);",
    );
    assert_clean(&o);
    let rows = |rel: &str| -> BTreeSet<String> { o.relation(rel).unwrap().rows.iter().map(|r| r.iter().map(Value::to_string).collect::<Vec<_>>().join(" ")).collect() };
    // sale is a set: sale('s', 2) is one fact
    assert_eq!(rows("total"), set(&["n 12", "s 11"]));
    assert_eq!(rows("n"), set(&["n 2", "s 2"]));
    assert_eq!(rows("lo"), set(&["n 5", "s 2"]));
    assert_eq!(rows("hi"), set(&["9"]));
    assert_eq!(rows("mean"), set(&["n 6.0", "s 5.5"]));
}

#[test]
fn aggregate_inside_a_recursive_cycle_is_rejected() {
    let o = exec("declare q(x int) ext; p(x int); facts q(1); rules p(X) :- q(X); p(sum(X)) :- p(X);");
    assert!(messages(&o, Severity::Error).iter().any(|m| m.contains("cannot be stratified")));
}

#[test]
fn aggregate_in_a_body_is_rejected() {
    let o = exec("declare q(x int) ext; p(x int); rules p(X) :- q(X), eq(X, sum(X));");
    assert!(messages(&o, Severity::Error).iter().any(|m| m.contains("only as an argument of a rule head")), "{:?}", messages(&o, Severity::Error));
}

// ---- goal ----

#[test]
fn goal_answers_and_computes_only_what_it_needs() {
    let o = exec(
        "declare e(a string, b string) ext; r(a string, b string); other(a string);
         facts e('a','b'); e('b','c'); e('c','d');
         rules r(X, Y) :- e(X, Y); r(X, Z) :- r(X, Y), e(Y, Z); other(X) :- e(X, _);
         goal ?- r('a', Y);",
    );
    assert_clean(&o);
    let a = &o.answers[0];
    assert_eq!(a.goal, "?- r('a', Y)");
    assert_eq!(a.columns, ["Y"]);
    let ys: BTreeSet<String> = a.rows.iter().map(|r| r[0].to_string()).collect();
    assert_eq!(ys, set(&["b", "c", "d"]));
    assert!(o.relation("other").unwrap().rows.is_empty(), "other is not needed by the goal");
    assert_eq!(o.strata, vec![vec!["r".to_string()]]);
}

// ---- safety notes (conditions 7 and 8) ----

#[test]
fn minpath_gets_the_two_termination_notes() {
    let o = exec(include_str!("../../../examples/01-minpath.dlq"));
    assert_clean(&o);
    let notes = messages(&o, Severity::Note);
    assert!(notes.iter().any(|m| m.contains("argument 'len' of 'path'")), "{notes:?}");
    assert!(notes.iter().any(|m| m.contains("'path' is counter-recursive")), "{notes:?}");
}

#[test]
fn function_term_through_eq_is_traced() {
    let o = exec("declare z(x int) ext; n(x int); rules n(X) :- z(X); n(Y) :- n(X), eq(Y, X + 1), lt(Y, 10);");
    assert!(messages(&o, Severity::Note).iter().any(|m| m.contains("argument 'x' of 'n'")));
    // A plain copy is not a function term.
    let o = exec("declare e(a int, b int) ext; r(a int, b int); rules r(X, Y) :- e(X, Y); r(X, Z) :- r(X, Y), e(Y, Z);");
    assert!(messages(&o, Severity::Note).is_empty(), "{:?}", messages(&o, Severity::Note));
}

// ---- external data ----

const GRAPH: &str = "declare
    node(point string[2]) ext;
    arc(beg string[2], end_ string[2], len int) ext;
    path(num counter, old_ int, beg string[2], end_ string[2], len int);
    minpath(num int, old_ int, beg string[2], end_ string[2], len int);
rules
    path(CNT, 0, P, P, 0) :- node(P);
    path(CNT, OLD, A, B, LAX + LXB) :- path(OLD, _, A, X, LAX), arc(X, B, LXB),
        ~{ path(_, _, A, X, L1), lt(L1, LAX) }, ~{ path(_, _, A, B, L2), lt(L2, LAX + LXB) };
    minpath(N, OLD, A, B, LEN) :- path(N, OLD, A, B, LEN), ~[ path(_, _, A, B, L1), lt(L1, LEN) ];";

fn minpaths(o: &Outcome) -> BTreeSet<String> {
    o.relation("minpath").unwrap().rows.iter().map(|r| format!("{}{}{}", r[2], r[3], r[4])).collect()
}

#[test]
fn csv_tables_load_with_or_without_a_header() {
    let node = ExtTable::from_csv("node", "node.csv", "point\na\nb\nc\nd\ne\n").unwrap();
    let arc = ExtTable::from_csv("arc", "arc.csv", "a;b;10\r\na;c;4\r\nc;b;4\r\nb;d;2\r\nc;d;9\r\n\"d\";\"e\";\"3\"\r\n").unwrap();
    let o = with(GRAPH, Options { data: vec![node, arc], ..Options::default() });
    assert_clean(&o);
    assert_eq!(o.relation("arc").unwrap().rows.len(), 6);
    assert!(minpaths(&o).contains("ae13"));
}

#[test]
fn csv_rows_that_do_not_convert_are_reported_and_skipped() {
    let arc = ExtTable::from_csv("arc", "arc.csv", "beg,end_,len\na,b,ten\na,c,4\n").unwrap();
    let o = with(GRAPH, Options { data: vec![arc], ..Options::default() });
    assert_eq!(o.relation("arc").unwrap().rows.len(), 1);
    assert!(messages(&o, Severity::Warning).iter().any(|m| m.contains("arc.csv: row 2") && m.contains("'ten' is not an int")), "{:?}", messages(&o, Severity::Warning));
}

#[test]
fn csv_parser_handles_quotes() {
    let rows = data::parse_csv("a,\"b,c\",\"say \"\"hi\"\"\"\n\"multi\nline\",x,\n").unwrap();
    assert_eq!(rows, vec![vec!["a", "b,c", "say \"hi\""], vec!["multi\nline", "x", ""]]);
}

#[test]
fn sqlite_reader_reads_tables_overflow_and_rowid_alias() {
    let bytes = include_bytes!("data/graph.db");
    let tables = sqlite::read_tables(bytes, "graph.db").unwrap();
    let big = tables.iter().find(|t| t.name == "big").unwrap();
    assert_eq!(big.columns.as_deref().unwrap(), ["id", "label", "weight"]);
    assert_eq!(big.rows.len(), 3000, "the row with a NULL is skipped");
    assert!(big.notes.iter().any(|n| n.contains("1 row(s) with NULL")));
    let r7 = big.rows.iter().find(|r| r[0] == Value::Int(7)).unwrap();
    assert_eq!(r7[1].to_string().len(), 10000, "overflow chain");
    assert_eq!(r7[2], Value::Real(1.75));

    let o = with(GRAPH, Options { data: tables, ..Options::default() });
    assert!(messages(&o, Severity::Warning).iter().any(|m| m.contains("'big' matches no declared predicate")));
    assert_eq!(minpaths(&o), minpaths(&exec(include_str!("../../../examples/01-minpath.dlq"))));
}

#[test]
fn sqlite_reader_rejects_other_files() {
    assert!(sqlite::read_tables(b"not a database at all, just some bytes that are long enough to have a header ...........", "x").is_err());
}

#[test]
fn sql_export_creates_and_fills_the_derived_tables() {
    let o = exec(include_str!("../../../examples/01-minpath.dlq"));
    let sql = data::to_sql(&o.relations);
    assert!(sql.contains("CREATE TABLE minpath (num INTEGER, old_ INTEGER, beg VARCHAR(2), end_ VARCHAR(2), len INTEGER, dlq_level INTEGER);"), "{sql}");
    assert!(sql.contains("INSERT INTO path VALUES (1, 0, 'a', 'a', 0, 1);"));
    assert!(!sql.contains("CREATE TABLE arc"), "ext tables are not exported");
    let csv = data::to_csv(o.relation("minpath").unwrap());
    assert!(csv.starts_with("num,old_,beg,end_,len\n"));
}

// ---- parser recovery: one error per mistake ----

fn errors_with_lines(src: &str) -> Vec<(usize, String)> {
    let o = run(src, &Options { analyze_only: true, ..Options::default() });
    let lines = dlq_core::diag::LineIndex::new(src);
    o.diagnostics.iter().filter(|d| d.severity == Severity::Error).map(|d| (lines.line_col(d.span.start).0, d.message.clone())).collect()
}

#[test]
fn an_unfinished_declaration_does_not_swallow_the_next_section() {
    let src = "declare\n  node(p string) ext;\n  trip(id \nfacts\n  node('a'); node('b');\nrules\n";
    let errs = errors_with_lines(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, 3, "reported on the unfinished line: {errs:?}");
    assert!(errs[0].1.contains("field 'id' has no type") && errs[0].1.contains("'facts' section"), "{errs:?}");
    // the facts after it are parsed as facts
    let mut diags = Vec::new();
    let prog = dlq_core::parser::parse(&dlq_core::lexer::lex(src, &mut diags), &mut diags);
    assert_eq!(prog.facts.len(), 2);
}

#[test]
fn a_missing_semicolon_does_not_swallow_the_next_declaration() {
    let src = "declare\n  a(x int) ext\n  b(y int) ext;\nfacts\n  a(1); b(2);\n";
    let errs = errors_with_lines(src);
    assert_eq!(errs.len(), 1, "b must stay declared: {errs:?}");
    assert_eq!(errs[0].0, 2, "{errs:?}");
    assert!(errs[0].1.contains("expected ';' at the end of this line"), "{errs:?}");
}

#[test]
fn a_continuation_line_is_not_taken_for_a_new_rule() {
    // the mistake is on line 4; line 5 continues the same rule after a comma
    let src = "declare q(x int) ext; r(x int) ext; s(x int) ext; p(x int); t(x int);\nfacts q(1);\nrules\n  p(X) :- q(X) r(X),\n     s(X);\n  t(Y) :- q(Y);\n";
    let errs = errors_with_lines(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, 4);
}

#[test]
fn an_unfinished_rule_before_a_section_is_one_error() {
    let src = "declare q(x int) ext; p(x int);\nrules\n  p(X) :- q(\nrestrictions\n  :- p(1);\n";
    let errs = errors_with_lines(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].1.contains("'restrictions' section"), "{errs:?}");
}

// ---- outline (the IDE's Data tab) ----

#[test]
fn outline_lists_predicates_facts_with_positions_and_sections() {
    let src = "declare\n  node(p string) ext;\n  arc(a string, b string, len int) ext;\nfacts\n  node('a'); node('b');\n  arc('a', 'b', -10);\nrules\n  arc('b', 'c', 1 + 2);\n";
    let o = dlq_core::outline::outline(src);
    // two predicates with their columns
    assert!(o.contains(r#"{"name":"arc","ext":true,"line":3,"col":3,"fields":[{"name":"a","type":"string"},{"name":"b","type":"string"},{"name":"len","type":"int"}]}"#), "{o}");
    // facts with values and exact spans (the `;` included), also bodiless rules
    assert!(o.contains(r#"{"pred":"node","cells":[{"text":"'a'","value":"a"}],"start":[5,3],"end":[5,13]}"#), "{o}");
    assert!(o.contains(r#"{"text":"-10","value":-10}"#), "{o}");
    assert!(o.contains(r#"{"text":"1 + 2","value":null}"#), "an expression keeps its text");
    assert!(o.contains(r#""start":[8,3],"end":[8,24]}"#), "the fact in the rules section: {o}");
    // sections, with where their last item ends
    assert!(o.contains(r#"{"name":"facts","start":[4,1],"end":[6,22]}"#), "{o}");
}

// ---- model search ----

fn search(src: &str, mode: RunMode) -> Outcome {
    with(src, Options { mode, ..Options::default() })
}

fn model_sets(o: &Outcome, rel: &str) -> BTreeSet<BTreeSet<String>> {
    o.models.iter().map(|m| m.relations.iter().find(|r| r.name == rel).unwrap().rows.iter().map(|r| r[0].to_string()).collect()).collect()
}

#[test]
fn search_finds_the_maximal_sets_of_the_non_stratified_network_rule() {
    let src = include_str!("../../../examples/04-network-search.dlq");
    assert!(exec(src).has_errors(), "computation cannot stratify it");
    let o = search(src, RunMode::Search);
    assert_clean(&o);
    let want: BTreeSet<BTreeSet<String>> =
        [set(&["p1", "p3", "p5"]), set(&["p1", "p4"]), set(&["p2", "p4"]), set(&["p2", "p5"])].into_iter().collect();
    assert_eq!(model_sets(&o, "ground"), want);
    let costs: BTreeSet<String> = o.models.iter().map(|m| m.relations.iter().find(|r| r.name == "cost").unwrap().rows[0][0].to_string()).collect();
    assert_eq!(costs, set(&["12", "6", "5"]));
    assert!(o.search.as_ref().unwrap().complete);
}

#[test]
fn search_agrees_with_the_dissertations_partial_attributive_version() {
    // The ~{..} formulation (computed, Appendix G) and the direct one (searched)
    // find the same sets of points.
    let computed = exec(include_str!("../../../examples/03-monitoring.dlq"));
    assert_clean(&computed);
    let mut sets: std::collections::BTreeMap<String, BTreeSet<String>> = Default::default();
    for r in &computed.relation("output").unwrap().rows {
        sets.entry(r[0].to_string()).or_default().insert(r[1].to_string());
    }
    let computed_sets: BTreeSet<BTreeSet<String>> = sets.into_values().collect();
    let searched = search(include_str!("../../../examples/04-network-search.dlq"), RunMode::Search);
    assert_eq!(computed_sets, model_sets(&searched, "ground"));
    let best = &computed.answers[0];
    let pts: BTreeSet<String> = best.rows.iter().map(|r| r[1].to_string()).collect();
    assert_eq!(pts, set(&["p2", "p4"]));
}

#[test]
fn stable_search_keeps_only_orders_whose_not_yet_still_holds() {
    let src = "declare q(x int) ext; p(x int);
               facts q(3); q(1); q(2);
               rules p(X) :- q(X), ~{ p(Y), lt(Y, X) };";
    // computation (Jacobi): p is empty at step 1, so all three enter
    assert_eq!(col(&exec(src), "p", 0), set(&["1", "2", "3"]));
    // every fact-at-a-time order
    let all = search(src, RunMode::Search);
    assert_clean(&all);
    let want: BTreeSet<BTreeSet<String>> = [set(&["1"]), set(&["2", "1"]), set(&["3", "1"]), set(&["3", "2", "1"])].into_iter().collect();
    assert_eq!(model_sets(&all, "p"), want);
    // stable: "no smaller p yet" must still hold at the end
    let stable = search(src, RunMode::SearchStable);
    assert_eq!(model_sets(&stable, "p"), [set(&["1"])].into_iter().collect());
    assert!(stable.search.as_ref().unwrap().rejected_by_persistence > 0);
}

#[test]
fn search_rejects_models_that_violate_restrictions() {
    let src = "declare point(x string) ext; cover(a string, b string) ext; ground(x string);
               facts point('a'); point('b'); point('c'); cover('a','b'); cover('b','a'); cover('b','c'); cover('c','b');
               rules ground(X) :- point(X), ~[ ground(Y), cover(X, Y) ];
               restrictions incorr_db('b may not be chosen') :- ground('b');";
    let o = search(src, RunMode::Search);
    assert_clean(&o);
    assert_eq!(model_sets(&o, "ground"), [set(&["a", "c"])].into_iter().collect());
    assert_eq!(o.search.as_ref().unwrap().rejected_by_restrictions, 1);
}

#[test]
fn search_with_no_choice_is_the_computation() {
    let o = search(include_str!("../../../examples/02-ancestors.dlq"), RunMode::Search);
    assert_clean(&o);
    assert_eq!(o.models.len(), 1);
    let founders: BTreeSet<String> = o.models[0].relations.iter().find(|r| r.name == "founder").unwrap().rows.iter().map(|r| r[0].to_string()).collect();
    assert_eq!(founders, set(&["ann"]));
}

#[test]
fn search_compares_models_up_to_counter_renumbering() {
    // Two independent counter facts: two orders, one model up to renumbering.
    let src = "declare q(x int) ext; t(n counter, x int);
               facts q(1); q(2);
               rules t(N, X) :- q(X), ~{ t(_, X) };";
    let o = search(src, RunMode::Search);
    assert_clean(&o);
    assert_eq!(o.models.len(), 1);
}

#[test]
fn the_search_limit_is_reported() {
    let src = "declare q(x int) ext; p(x int);
               facts q(1); q(2); q(3); q(4); q(5); q(6);
               rules p(X) :- q(X), ~{ p(Y), lt(Y, X) };";
    let o = with(src, Options { mode: RunMode::Search, max_states: 5, ..Options::default() });
    assert!(!o.search.as_ref().unwrap().complete);
    assert!(o.stopped.as_deref().is_some_and(|m| m.contains("states")));
}

#[test]
fn search_stops_a_derivation_order_that_does_not_end() {
    // Under model search the counter numbers new sets of the monitoring network
    // for ever along one derivation order: the search stops it at the depth
    // limit with a message, where it used to overflow the stack.
    let src = include_str!("../../../examples/03-monitoring.dlq");
    let o = with(src, Options { mode: RunMode::Search, max_depth: 200, ..Options::default() });
    assert!(!o.search.as_ref().unwrap().complete);
    assert!(o.stopped.as_deref().is_some_and(|m| m.contains("does not converge")), "{:?}", o.stopped);
}

#[test]
fn search_trace_tells_the_choices_and_how_each_order_ends() {
    // The map colouring: every choice is a colour(region, colour) fact; each
    // order ends in a model or in the restriction's dead end, or reaches a
    // state another order explored. The trace replays to the models found.
    let src = include_str!("../../../examples/10-map-colouring.dlq");
    let o = with(src, Options { mode: RunMode::Search, trace: true, ..Options::default() });
    let t = o.trace.as_ref().expect("a trace when asked");
    assert!(!t.truncated);
    let (mut models, mut dead, mut path) = (0, 0, Vec::<Vec<Value>>::new());
    for e in &t.events {
        match e {
            TraceEvent::Fire { depth, pred, row } => {
                assert_eq!(pred, "colour");
                path.truncate(depth - 1);
                path.push(row.clone());
            }
            TraceEvent::Model { depth, index, new, .. } => {
                assert_eq!(*depth, path.len());
                if *new {
                    assert_eq!(*index, models, "new models come in order");
                    models += 1;
                    let colours = o.models[*index].relations.iter().find(|r| r.name == "colour").unwrap();
                    let text = |rows: &[Vec<Value>]| rows.iter().map(|r| format!("{r:?}")).collect::<BTreeSet<_>>();
                    assert_eq!(text(&colours.rows), text(&path), "the choices on the way are the model's colours");
                }
            }
            TraceEvent::Restriction { message, .. } => {
                assert!(message.ends_with("is left without a colour"));
                dead += 1;
            }
            TraceEvent::Seen { .. } => {}
            TraceEvent::Persistence { .. } => panic!("no cyclic ~[..] breaks here"),
        }
    }
    let st = o.search.as_ref().unwrap();
    assert_eq!((models, dead), (o.models.len(), st.rejected_by_restrictions));
    assert_eq!(models, 6);
    assert!(with(src, Options { mode: RunMode::Search, ..Options::default() }).trace.is_none(), "only when asked");
}

#[test]
fn weak_constraints_keep_the_cheapest_models() {
    // The DLV manual's examples 2-16 and 2-15: the best splits cost 0 at
    // level 2 and 6 at level 1; the minimum spanning tree costs 12.
    let search = Options { mode: RunMode::Search, ..Options::default() };
    let teams = with(include_str!("../../../examples/19-dlv-weak-team-building.dlq"), search.clone());
    assert_eq!(teams.models.len(), 2);
    assert!(teams.models.iter().all(|m| m.cost == vec![(2, 0), (1, 6)]));
    assert_eq!(teams.cost, vec![(2, 0), (1, 6)]);
    assert_eq!(teams.search.as_ref().unwrap().costlier, 30, "32 splits, 2 of them the cheapest");

    let tree = with(include_str!("../../../examples/20-dlv-weak-spanning-tree.dlq"), search.clone());
    assert_eq!(tree.models.len(), 1);
    assert_eq!(tree.cost, vec![(1, 12)]);
    let arcs = &tree.models[0].relations.iter().find(|r| r.name == "in_tree").unwrap().rows;
    let mut got: Vec<String> = arcs.iter().map(|r| format!("{}{}", r[0], r[1])).collect();
    got.sort();
    assert_eq!(got, ["ac", "be", "cb", "cd"]);

    let net = with(include_str!("../../../examples/21-cheapest-network.dlq"), search);
    assert_eq!(net.cost, vec![(1, 5)]);
}

#[test]
fn weak_constraints_count_each_way_the_body_holds_once() {
    // Distinct bindings of the body's named variables count; `_` does not
    // multiply them. A level that does not depend on the body shows at 0.
    let src = "declare p(x int) ext; q(x int) ext;
facts p(1); p(2); p(3); q(7); q(8);
weak
    penalty(X) :- p(X), q(_);
    penalty(1, 2) :- p(X), gt(X, 1);
    penalty(5, 3) :- p(X), gt(X, 9);";
    let o = exec(src);
    assert!(!o.has_errors(), "{:?}", o.diagnostics);
    assert_eq!(o.cost, vec![(3, 0), (2, 2), (1, 6)]);
    assert!(exec("declare p(x int) ext; facts p(1);").cost.is_empty(), "no weak constraints, no cost");
}

#[test]
fn weak_constraints_report_their_mistakes() {
    let errs = |src: &str| exec(src).diagnostics.iter().filter(|d| d.severity == Severity::Error).map(|d| d.message.clone()).collect::<Vec<_>>();
    assert!(errs("declare p(x int) ext; weak penalty(1, 2, 3) :- p(_);")[0].contains("a weak constraint is"));
    assert!(errs("declare p(x int) ext; weak penalty(Y) :- p(X);")[0].contains("variable Y in the penalty"));
    let o = exec("declare p(x string) ext; facts p('a'); weak penalty(X) :- p(X);");
    assert!(o.stopped.as_deref().is_some_and(|m| m.contains("must be an integer")), "{:?}", o.stopped);
}

#[test]
fn costs_compare_the_highest_level_first() {
    use std::cmp::Ordering::*;
    use dlq_core::compare_cost;
    assert_eq!(compare_cost(&[(2, 0), (1, 9)], &[(2, 1), (1, 0)]), Less);
    assert_eq!(compare_cost(&[(1, 3)], &[(2, 0), (1, 3)]), Equal, "a missing level weighs 0");
    assert_eq!(compare_cost(&[(1, 4)], &[(1, 3)]), Greater);
}

// ---- model search against the Lean reference (tools/difftest.mjs) ----

#[test]
fn search_checks_the_negation_of_a_rule_without_variables() {
    // `s('b') :- f('a'), ~[ s('b') ]` has no stable model: s('b') would undercut
    // its own reason. The end-of-branch check skipped instances with an empty
    // environment, meant for aggregates, and so accepted {s('b')}.
    let o = search(
        "declare f(x string) ext; s(x string);
         facts f('a');
         rules s('b') :- f('a'), ~[ s('b') ];",
        RunMode::SearchStable,
    );
    assert_clean(&o);
    assert!(o.models.is_empty(), "found {:?}", model_sets(&o, "s"));
}

#[test]
fn search_tries_every_instance_that_derives_the_same_fact() {
    // p('a') follows from e('a','a') relying on ~[p('a')] - rejected at the end -
    // and from e('a','b') relying on ~[p('b')] - a stable model. The search
    // offered only the first instance for each derived fact and lost the model.
    let o = search(
        "declare e(x string, y string) ext; p(x string);
         facts e('a', 'a'); e('a', 'b');
         rules p(Y) :- e(Y, Z), ~[ p(Z) ];",
        RunMode::SearchStable,
    );
    assert_clean(&o);
    assert_eq!(model_sets(&o, "p"), [set(&["a"])].into_iter().collect());
}
