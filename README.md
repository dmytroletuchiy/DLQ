# DLQ — Quantified Datalog

A deductive-database language and Datalog engine — logic programming with
recursive rules, negation, counters, aggregates and model search for answer
sets — defined in the 2004 dissertation *Methods and means for deductive
databases organization* (KhNURE). Its 2004 system, written
in Delphi, translated DLQ programs into SQL and ran them on InterBase, Oracle or
MS SQL Server. This repository is a new implementation, written from scratch in
Rust in 2026: a standalone engine, no longer tied to a database, with a browser
IDE (WebAssembly). Website and IDE: https://dlq-lang.org

DLQ extends stratified Datalog with **quantifier expressions (attributives)**:

| Syntax | Reads as | Evaluated against |
|---|---|---|
| `[ body ]` | there exists | the complete model of lower strata |
| `~[ body ]`, `~p(..)` | there does not exist | the complete model of lower strata |
| `{ body }` | already exists | the partial model: facts of earlier steps |
| `~{ body }` | does not exist yet | the partial model: facts of earlier steps |

the system type **`counter`**, which numbers each derived fact, **aggregates**
in rule heads (`count`, `sum`, `min`, `max`, `avg`, grouped by the other head
columns), **restrictions** (`incorr_db(msg) :- body;`), **weak constraints**
(`penalty(weight, level) :- body;`, see below) and a **goal**
(`goal ?- p(X, 'a');`).

```
declare
    node(point string[2]) ext;
    arc(beg string[2], end_ string[2], len int) ext;
    path(num counter, old_ int, beg string[2], end_ string[2], len int);
rules
    path(CNT, 0, P, P, 0) :- node(P);
    path(CNT, OLD, A, B, LAX + LXB) :- path(OLD, _, A, X, LAX), arc(X, B, LXB),
        ~{ path(_, _, A, X, L1), lt(L1, LAX) },
        ~{ path(_, _, A, B, L2), lt(L2, LAX + LXB) };
```

See `examples/`: minimal paths (Appendix B), ancestors, the monitoring network
of Appendix G computed with partial attributives, and the same network stated
directly and solved by search; collaboration distances (a breadth-first search
by "not reached yet"), course prerequisites ("every prerequisite passed"), a
bill of materials, an organisation chart with aggregates, strongly connected
components, and, by model search, map colouring and task assignment. Planning:
the Towers of Hanoi and the blocks world, by step-wise evaluation alone. And
examples of the DLV User Manual stated in DLQ: map colouring with brave and
cautious answers, the Cartoons Co. aggregates, a minimum spanning tree and team
building (weak constraints as aggregates over alternatives the counter keeps
apart), and seating. With weak constraints: the same team building and
spanning tree as DLV states them, and the cheapest monitoring network.

## New since 2004

The dissertation defined the language and its step-wise evaluation; they stay
as they were. Everything added since then is listed here, the newest first.

**2026**

- **DLQ in Lean.** The semantics of the dissertation written down in Lean 4
  ([lean/](lean/)), so that a computer checks its definitions and proofs, the
  dissertation's propositions and theorems one by one; and of model search,
  proved to find exactly the stable models, the cheapest ones under weak
  constraints.
- **Weak constraints**, as in DLV: a `weak` section of
  `penalty(weight, level) :- body;` items. Each distinct way a body holds adds
  its weight to the model's cost at its level, and model search keeps only the
  cheapest models, comparing the higher levels first. The dissertation's way
  remains: alternatives kept apart inside one model by the counter and
  compared by aggregates.

- **A standalone engine.** Written from scratch in Rust: it evaluates programs
  itself instead of translating them into SQL for a database server, and it
  runs in the browser (WebAssembly).
- **Model search**, a second evaluation mode (`--search`, `--stable`). It tries
  every order of deriving facts, so it also runs programs that negate
  themselves inside a recursive cycle, which the 2004 system had to reject. For
  programs without counters its models are the answer sets (stable models).
- **The search as a film** (`--json --trace`). The engine records the order a
  search goes in: each choice, each state explored before, each dead end and
  each model; the IDE plays it beside the tree of the search.
- **The IDE.** The program graphs of the dissertation's chapter 3 drawn for any
  program, a node leading to its line and to every mention of its predicate;
  the derivation of each fact; a run replayed step by step, as in a debugger -
  the rules that fire, the facts each step adds, breakpoints on rules; pictures
  of the results, played as animations and recorded as video.
- **Data files.** Facts read from CSV files and SQLite databases; results
  written as an SQL script or as CSV.
- **Examples.** Planning by step-wise evaluation (the Towers of Hanoi, the
  blocks world) and examples of the DLV User Manual.

## Authors

- **Prof. N. N. Buslik** (Mykola Mykolaiovych Buslik), Doctor of Technical
  Sciences, Department of Artificial Intelligence, Kharkiv National University
  of Radioelectronics — scientific supervisor of the DLQ dissertation and
  co-author of its publications. In memoriam.
- **Dmytro Letuchiy** — author of the dissertation and of this implementation.

## Layout

```
crates/dlq-core   lexer, parser, analysis, plans, evaluation, data adapters, graphs + layout
crates/dlq-cli    `dlq` command-line runner
crates/dlq-wasm   C-ABI entry points compiled to WebAssembly for the IDE
web/              the browser IDE (static; opens from disk)
examples/         sample programs (also loaded into the IDE)
i18n/             the site and the IDE in other languages (see Languages)
lean/             the dissertation's semantics in Lean 4, with exercises
tools/            build-web.mjs, build-site.mjs, i18n.mjs, guide-shots.mjs, wasm-smoke.mjs, difftest.mjs, make-icons.py, make-sqlite-fixture.py
.github/          the CI workflows (the engine and the site; the Lean proofs)
```

## Build and run

```
cargo test --workspace
cargo run -p dlq-cli -- examples/01-minpath.dlq
cargo run -p dlq-cli -- examples/04-network-search.dlq --search
cargo run -p dlq-cli -- prog.dlq --data facts/ --export-sql model.sql
node tools/build-web.mjs        # then open web/index.html
node tools/wasm-smoke.mjs
node tools/build-site.mjs       # the website, into target/site
```

GitHub Actions (`.github/workflows/ci.yml`) runs the tests and the
WebAssembly smoke test on every push and pull request. Each push to `main`
then builds the website — `web/site/` as the home page, the guide and the page
on the history of DLQ (how the 2004 system ran programs as SQL), in every
language, the IDE under `/ide/` —
and deploys it to GitHub Pages at https://dlq-lang.org.

Needs Rust (stable) with the `wasm32-unknown-unknown` target, and Node for the
web build. On Windows on ARM without the MSVC build tools, use the `gnullvm`
toolchain (`rustup override set stable-aarch64-pc-windows-gnullvm`); the
`.cargo/config.toml` links it with the bundled `rust-lld`.

## Languages

The website, the guide to the IDE and the IDE itself are in twelve languages:
English, Ukrainian, Chinese, Spanish, Portuguese, French, German, Japanese,
Korean, Italian, Polish and Turkish. English is the source; each other language
is `i18n/<lang>.json`, a table from the English texts to their translations.
The build writes `/uk/`, `/de/` … with a language menu and `hreflang` links,
and the IDE picks its language from `?lang=`, the reader's choice or the
browser. The examples load with their comments in that language (their code
is the same); a comment line that continues the one above it is indented by
two spaces after the //. The engine's own messages (errors, notes) stay in English.

```
node tools/i18n.mjs extract          # i18n/source.json: every English text
node tools/i18n.mjs check --list     # what each language lacks after an English change
node tools/i18n.mjs merge <lang>     # i18n/<lang>.list.json (translations in source order) into i18n/<lang>.json, checked
node tools/guide-shots.mjs           # the guide's screenshots, from the IDE in headless Chrome
```

A text is translated when it is the content of an element marked `data-t` (the
site's pages, the IDE's page) or the first argument of `t('…')` (`web/ide.js`,
`web/picture.js`); an English text that changes shows in English until its
translation is added, and `check` lists it.

## Evaluation modes

DLQ has two: **step-wise evaluation** (the default) and **model search**.

### Step-wise evaluation

- Each strongly connected component of the predicate graph is a stratum. A
  full attributive and an aggregate are strict dependencies and may not close
  a cycle; a partial attributive may (that is its purpose).
- Within a stratum, step *j* evaluates the rules against the facts of steps
  `< j` and stores what it derives with stamp *j* when the step ends (Jacobi
  order). This partial model is what `{..}` / `~{..}` read.
- **Minimality principle**: after a stratum's first step a rule fires only for
  combinations that are new — an atom reads a fact of the previous step, or a
  positive `{..}` over the stratum has just become true — so no combination is
  derived twice. Predicates with a `counter` column keep every derivation.
- With a goal, only the strata the goal and the restrictions depend on run.

### Model search (`--search`, `--stable`; the IDE's mode selector)

Strata whose result does not depend on the order of derivation are evaluated
step-wise. In a *choice* stratum — one that reads itself through `~{..}`, or
through `~[..]` inside a recursive cycle, which search mode accepts — the
search fires one rule instance at a time and branches on which. A branch ends
when nothing more applies; it becomes a model if

- every cyclic `~[..]` an instance relied on still holds in the final model
  ("does not exist", not "not yet"), and with `--stable` every `~{..}` too;
- the restrictions hold.

For programs without counters these are the answer sets (stable models) of the
program read with `~` as negation as failure. States and models are compared
up to counter renumbering. Limits: `--max-states`, `--max-models`,
`--max-depth`. With `--json --trace` the outcome also tells the order the
search went in: each choice (the fact it fired), each state it skipped as
explored before, and how each order ended (a model, or a restriction or a
`~[..]` that rejects it); the IDE plays it as a film.

### Weak constraints (the `weak` section)

```
weak
    penalty(1, 2) :- member(X, P), member(Y, P), ne(X, Y), married(X, Y);
    penalty(C) :- in_tree(X, Y, C);          // level 1 when omitted
```

Each distinct way a body holds — a distinct binding of its named variables —
adds the weight to the model's cost at the level (both integers; they may be
variables of the body). Costs compare level by level, the highest first.
Model search explores every derivation order and keeps only the models of the
least cost (`--max-models` counts those); a computed model has its cost
reported. Examples 19-21 use them; examples 16 and 17 reach the same answers
the dissertation's way, by aggregates over alternatives the counter keeps
apart.

## Tested against the Lean reference

`lean/DLQ/Ref` holds an evaluator written in Lean and proved to compute the
semantics of [lean/](lean/): whatever it returns *is* the stratified model,
or exactly the set of stable models. `tools/difftest.mjs` generates random
programs — Datalog with `~[..]` negation, stratified and not — runs each
through the engine (`dlq --json`, `--stable`) and through the reference
(`lean/.lake/build/bin/dlqref`), and compares the models fact by fact:

```
cargo build --release -p dlq-cli
(cd lean && lake build dlqref)
node tools/difftest.mjs --count 1000 --seed 1
```

CI runs it on every change with new programs each time. It found two bugs in
model search, both fixed: a rule without variables had its negation left
unchecked at the end of a branch, and of two instances deriving the same fact
only the first was tried, so a model reached only through the second was lost.

## Safety notes

The analysis reports the dissertation's safety conditions 7 and 8 as notes: a
function term in a recursive argument (a cycle through an `f` arc of the
argument dependency graph, Statement 3) and counter-recursive predicates
(Theorem 2). Both are sufficient conditions only — the minimal-path program
violates both and terminates, because its attributives prune the recursion.

## Graphs

The program graphs of the dissertation (chapter 3), built from the compiled
program, plus the derivations of a model:

| Kind | Shows |
|---|---|
| `pdg` | predicate dependencies (Fig. 3.1, the dlqW client): attributives as nodes named `a`/`pa`/`na`/`npa` + rule + Dewey position, `not` on negations, strata as colour groups; a full attributive inside a cycle in red |
| `goa` | relations and rules (Fig. 3.2), each rule with its plan: `once`, `Δ × k` semi-naive passes, `aggregate` |
| `gza` | argument dependencies (Fig. 3.6): arcs through function terms marked `f`, bold on a cycle (safety condition 7) |
| `vars:Rn` | variable dependencies of rule n (Fig. 3.5); a fresh counter is an isolated vertex |
| `derivation` | which facts derived which (every derived fact records its rule and source facts) |

`dlq prog.dlq --graphs DIR` writes each as `.dot` and `.svg`. The SVG uses our
own layered layout (`layout.rs`: cycle breaking, layering, dummy nodes,
barycentre ordering, smooth routing; no dependencies), so the IDE draws the
graphs offline; the DOT files render with Graphviz (`dot -Tsvg`) when its
layout is wanted. In the IDE's Graph view, clicking a node goes to its
definition, clicking a row of a derived relation opens its derivation tree
("why"), and SVG or DOT can be downloaded.

## Pictures

A program can ask the IDE to draw its result as the problem looks, with a
comment line such as `// picture: towers plan start stick`: the Towers of
Hanoi, the blocks world, a coloured map, guests at tables, workers and tasks,
points picked on a graph, a breadth-first search ring by ring, shortest paths
step by step, candidate spanning trees, a tree with what the rules derive over
it (ancestors, a chain of command, a bill of materials), prerequisites in
layers, the components of a graph, candidate sets and the cheapest, splits
into teams, bars marked by what the rules say about them. Every example has
one. The picture plays as an animation and
records as a video. For a model search the colouring, seating, matching and
pick pictures can also play the search that found the models: every choice,
dead end and model in turn, beside the tree of the search. The kinds and their
arguments are listed at the top of `web/picture.js`.

## External data

`ext` predicates take facts from a `facts` section or from data files:

- **CSV** (`,` `;` or tab), one file per predicate, named after it; an optional
  header row whose cells are the field names maps columns by name.
- **SQLite** database files, read directly (a built-in read-only reader of the
  file format: no database library, works in the browser); tables are matched
  to predicates by name, columns by name or position.

Results export as an **SQL script** (`CREATE TABLE` + `INSERT`, with a
`dlq_level` column holding the deriving step) or as **CSV**.

## Not covered

- Uninterpreted function symbols (terms as data); DLQ's function terms are
  scalar functions and aggregates.
- Writing into a live database server, and the system commands of the
  dissertation's DLQ super-language (`create database ... on ...`).
- `date` arithmetic and declared string lengths are not enforced.

## License

MIT: see [LICENSE.md](LICENSE.md).
