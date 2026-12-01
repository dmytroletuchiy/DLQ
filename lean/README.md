# DLQ in Lean 4

A machine-checked account of the semantics of DLQ, starting from the 2004
dissertation (section 2: logic-predicate models; section 3.3: the minimality
principle) and then extending, one module per addition, to what is new since
2004.

## Setup

1. Install elan (the Lean version manager): <https://lean-lang.org/install/>.
2. Install the *Lean 4* extension in VS Code and open this `lean/` folder.
3. In a terminal here: `lake exe cache get` (prebuilt Mathlib, about 5 GB),
   then `lake build`.

Open a `.lean` file and put the cursor inside a proof: the Infoview shows the
goal at that point.

## Roadmap

| Stage | Dissertation | Module | State |
|---|---|---|---|
| 1 | §2.1 terms, atoms, substitutions, composition; §2.2 safety conditions 1–2 | `DLQ/Syntax.lean` | done |
| 2 | §2.2 Herbrand interpretations, truth of facts and rules, models | `DLQ/Semantics.lean` | done |
| 3 | §2.2 `T_S`, monotone on the lattice of subsets of HB; `M(S) = lfp(T_S)`, the least model; `S ⊢ G ⟺ S ⊨ G` | `DLQ/Fixpoint.lean` | done |
| 4 | §2.2 stratified Datalog¬: `M¬(S)` stratum by stratum is a model; each negation decided once; `M¬(S) = Mₙ` | `DLQ/Stratified.lean` | done |
| 5 | §2.3.1 full attributives `[..]` `~[..]`; the reduction `T-α`; Proposition 2.1, Corollary 2.1; safety condition 3 | `DLQ/FullAttributives.lean` | done |
| 6 | §2.3.2 partial attributives `{..}` `~{..}`; `T*_S`; Proposition 2.2 (the chain converges on a finite base), Corollary 2.2 | `DLQ/PartialAttributives.lean` | done |
| 7 | §2.4.1–2.4.2 types, built-ins, function terms; Theorem 2.1; safety conditions 4–7 | `DLQ/Typed.lean`, `DLQ/FunctionTerms.lean` | done |
| 8 | §2.4.3 the counter; §3.3.2 the minimality principle; Theorem 2.2; Statement 5; safety condition 8 | `DLQ/Counter.lean` | done |
| 9 | New since 2004: model search finds exactly the stable models; restrictions; weak constraints keep the cheapest | `DLQ/New/ModelSearch.lean`, `DLQ/New/WeakConstraints.lean` | done |
| 10 | A reference evaluator, proved to compute the stratified model and exactly the stable models; `dlqref`, the engine tested against it | `DLQ/Ref/Exec.lean`, `DLQ/Ref/Main.lean`, `tools/difftest.mjs` | done |

## The reference evaluator

`lake build dlqref` builds a program that reads a program as JSON and prints
its model (`strat`) or all its stable models (`stable`); by
`Ref.stratExec_spec` and `Ref.stableExec_spec` its answer is the one the
definitions give. `node tools/difftest.mjs` runs random programs through it
and through the engine and compares them.

## Exercises

`DLQ/Exercises/StageN.lean` hold statements with `sorry` for the reader to
prove. They are not part of the default build.

## Notes on the source

The operators `T*_S` (§2.3.2; `T•_S` in the dissertation) and `T^c_S`
(§2.4.3) are drawn as text frames beside a brace, in the Symbol font; a plain
text export loses them, LibreOffice keeps them. As written:

```
T*_S(i) = Δℑ_i                    if i = 1        T^c_S(i) = Δℑ_i θ_i                 if i = 1
          T*_S(i−1) ∪ Δℑ_i         if i > 1                   T^c_S(i−1) ∪ Δℑ_i θ_i     if i > 1

Δℑ_i = infer*(FACTS(S) ∪ RULES(S))       if i = 1
       ℑ_i − infer*(ℑ_{i−1} ∪ RULES(S))  if i > 1
```

`θ_i` gives the counter variables of the facts derived at step `i` unique
integers. `Δℑ_i` is "the facts derived at step `i`": the formalization takes
it as `infer*(ℑ_{i−1} ∪ RULES(S)) − ℑ_{i−1}`, the author's intended reading.
