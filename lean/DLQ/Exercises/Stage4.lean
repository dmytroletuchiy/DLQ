import DLQ.Stratified

/-!
# Stage 4 exercises

Replace each `sorry` with a proof. `DLQ/Stratified.lean` has the definitions.
-/

namespace DLQ

/-- `p :- not p`. -/
def selfNeg : Program where
  facts := []
  rules := [{ head := ⟨"p", []⟩, body := [.neg ⟨"p", []⟩] }]

/-- 1. `p :- not p` cannot be stratified: `p` would need a level below its own.
Hint: `intro σ`, then `have := σ.neg_lt _ (List.mem_singleton_self _) _
(List.mem_singleton_self _)` and `omega` (or `exact lt_irrefl _ this`). -/
theorem selfNeg_not_stratified : Stratification selfNeg → False := by
  sorry

/-- 2. A program without negation can be stratified: every predicate at level 0.
Hint: `refine ⟨fun _ => 0, ?_, ?_⟩`. The first goal is `0 ≤ 0`; in the second,
a negative literal in the body contradicts `hS`: `obtain ⟨b, hb⟩ := hS r hr _ ha`
and `cases hb`. -/
def positiveStratification (S : Program) (hS : S.positive) : Stratification S := by
  sorry

/-- 3. `M¬(S)` holds every fact of `S`, whatever the levels.
Hint: the facts are what stratum 0 is built on: `Program.below_sub_Mneg 0`. -/
theorem facts_in_Mneg (S : Program) (lv : Pred → ℕ) : S.factSet ⊆ S.Mneg lv := by
  sorry

/-- 4. `{q(a)}` is a model of `q(a) :- not p(a)`.
Hint: it is `M¬` of the stratification `notPqStrat` (`notPq_Mneg`), and
stratified models are models (`Program.Stratification.model`). -/
theorem notPq_model : IsModel notPq {g₁ "q" "a"} := by
  sorry

/-- 5. …and `p(a)` is not in it: a negation the strata decided stays decided.
Hint: rewrite with `notPq_Mneg`, then `simp [g₁]`. -/
theorem notPq_no_p : g₁ "p" "a" ∉ notPq.Mneg notPqLevel := by
  sorry

end DLQ
