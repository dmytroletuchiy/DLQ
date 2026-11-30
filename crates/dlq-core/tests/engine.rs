use std::collections::BTreeSet;

use dlq_core::value::Value;
use dlq_core::{Options, Outcome, run};

fn exec(src: &str) -> Outcome {
    run(src, &Options::default())
}

fn errors(o: &Outcome) -> Vec<String> {
    o.diagnostics.iter().map(|d| d.message.clone()).collect()
}

fn s(v: &Value) -> String {
    v.to_string()
}

fn int(v: &Value) -> i64 {
    match v {
        Value::Int(i) => *i,
        other => panic!("expected an int, got {other:?}"),
    }
}

#[test]
fn minpath_from_the_dissertation_finds_the_shortest_paths() {
    let o = exec(include_str!("../../../examples/01-minpath.dlq"));
    assert!(!o.has_errors(), "{:?}", errors(&o));
    assert!(o.ran && o.stopped.is_none());
    assert!(o.violations.is_empty(), "{:?}", o.violations);

    let got: BTreeSet<(String, String, i64)> =
        o.relation("minpath").unwrap().rows.iter().map(|r| (s(&r[2]), s(&r[3]), int(&r[4]))).collect();
    let want: BTreeSet<(String, String, i64)> = [
        ("a", "a", 0), ("b", "b", 0), ("c", "c", 0), ("d", "d", 0), ("e", "e", 0),
        ("a", "b", 8), ("a", "c", 4), ("a", "d", 10), ("a", "e", 13),
        ("b", "d", 2), ("b", "e", 5),
        ("c", "b", 4), ("c", "d", 6), ("c", "e", 9),
        ("d", "e", 3),
    ]
    .into_iter()
    .map(|(a, b, l)| (a.to_string(), b.to_string(), l))
    .collect();
    assert_eq!(got, want);
}

#[test]
fn counter_numbers_each_derived_path_once() {
    let o = exec(include_str!("../../../examples/01-minpath.dlq"));
    let path = o.relation("path").unwrap();
    let nums: Vec<i64> = path.rows.iter().map(|r| int(&r[0])).collect();
    assert_eq!(nums, (1..=nums.len() as i64).collect::<Vec<_>>());
    // every parent number refers to an earlier path (0: none)
    for r in &path.rows {
        assert!(int(&r[1]) < int(&r[0]));
    }
}

#[test]
fn ancestors_example_uses_full_negation_over_a_lower_stratum() {
    let o = exec(include_str!("../../../examples/02-ancestors.dlq"));
    assert!(!o.has_errors(), "{:?}", errors(&o));
    let names = |rel: &str| -> BTreeSet<String> { o.relation(rel).unwrap().rows.iter().map(|r| s(&r[0])).collect() };
    assert_eq!(names("founder"), BTreeSet::from(["ann".to_string()]));
    assert_eq!(names("childless"), ["dan", "eve"].iter().map(|x| x.to_string()).collect());
    assert_eq!(o.relation("ancestor").unwrap().rows.len(), 4 + 3 + 1);
    let depth: Vec<(String, i64)> = o.relation("generation").unwrap().rows.iter().map(|r| (s(&r[0]), int(&r[1]))).collect();
    assert!(depth.contains(&("eve".to_string(), 3)));
    assert!(o.violations.is_empty());
}

#[test]
fn restriction_reports_its_message() {
    let o = exec(
        "declare e(a string, b string) ext; r(a string, b string);
         facts e('x','y'); e('y','x');
         rules r(A,B) :- e(A,B); r(A,C) :- r(A,B), e(B,C);
         restrictions incorr_db(concat('loop at ', X)) :- r(X, X);",
    );
    assert!(!o.has_errors(), "{:?}", errors(&o));
    let v: BTreeSet<&str> = o.violations.iter().map(String::as_str).collect();
    assert_eq!(v, BTreeSet::from(["loop at x", "loop at y"]));
}

#[test]
fn full_attributive_in_a_cycle_is_not_stratifiable() {
    let o = exec("declare q(x int) ext; p(x int); facts q(1); rules p(X) :- q(X), ~[p(X)];");
    assert!(o.has_errors());
    assert!(errors(&o).iter().any(|m| m.contains("cannot be stratified")), "{:?}", errors(&o));
    assert!(!o.ran);
}

#[test]
fn partial_attributive_in_a_cycle_is_allowed() {
    // Each q value enters p only if p has nothing smaller yet: a step-wise choice.
    let o = exec(
        "declare q(x int) ext; p(x int);
         facts q(3); q(1); q(2);
         rules p(X) :- q(X), ~{ p(Y), lt(Y, X) };",
    );
    assert!(!o.has_errors(), "{:?}", errors(&o));
    // all three enter at step 1 because p is still empty then (Jacobi order)
    assert_eq!(o.relation("p").unwrap().rows.len(), 3);
}

#[test]
fn unbound_head_variable_is_reported() {
    let o = exec("declare q(x int) ext; p(x int, y int); rules p(X, Y) :- q(X);");
    assert!(errors(&o).iter().any(|m| m.contains("variable Y in the head is not bound")), "{:?}", errors(&o));
}

#[test]
fn parser_recovers_and_reports_several_errors() {
    let o = exec("declare p(x int);\nrules\np(X) :- ;\np(X) :- q(X) q(X);\n");
    let lines: Vec<usize> = o.diagnostics.iter().filter(|d| d.severity == dlq_core::diag::Severity::Error).map(|d| d.span.start).collect();
    assert!(lines.len() >= 2, "{:?}", errors(&o));
}

#[test]
fn eq_binds_a_computed_value() {
    let o = exec("declare q(x int) ext; p(x int, y real); facts q(4); rules p(X, Y) :- q(X), eq(Y, X / 8);");
    assert!(!o.has_errors(), "{:?}", errors(&o));
    let row = &o.relation("p").unwrap().rows[0];
    assert!(matches!(row[1], Value::Real(f) if f == 0.5));
}

#[test]
fn non_terminating_counter_recursion_hits_the_step_limit() {
    let o = run(
        "declare s(n counter, v int); rules s(N, 0) :- eq(1, 1); s(N, V + 1) :- s(_, V);",
        &Options { max_steps: 50, ..Options::default() },
    );
    assert!(!o.has_errors(), "{:?}", errors(&o));
    assert!(o.stopped.is_some());
}
