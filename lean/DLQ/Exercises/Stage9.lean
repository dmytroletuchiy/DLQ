import DLQ.New.WeakConstraints

/-!
# Stage 9 exercises: what is new since 2004

Replace each `sorry` with a proof. `DLQ/New/ModelSearch.lean` and
`DLQ/New/WeakConstraints.lean` have the definitions and the examples.
-/

namespace DLQ

/-- 1. `{q}` is a model the search finds for `p :- not q. q :- not p.`
Hint: `choosePQ_models`. -/
theorem q_found : choosePQ.SearchModel {g₀ "q"} := by
  sorry

/-- 2. `∅` is not stable for it: the reduct by `∅` keeps both rules, so its least
model holds `p`.
Hint: `intro h`; `have : g₀ "p" ∈ choosePQ.LM ∅ := Program.head_mem_LM (i := …) …`
(as in `choosePQ_stable_p`, with `∅` for `{p}`); then `rw [h] at this`. -/
theorem empty_not_stable : ¬ choosePQ.Stable ∅ := by
  sorry

/-- 3. Without restrictions every set is accepted.
Hint: `fun b hb => by simp at hb`. -/
theorem accepts_nil (M : Interp) : Program.Accepts [] M := by
  sorry

/-- 4. At one level, the smaller weight is cheaper.
Hint: `rw [Cost.lt_iff]; refine ⟨1, fun l' hl' => ?_, ?_⟩`; then `simp [Cost.at]`
with `Finsupp.single_apply`, and `omega` where levels need comparing. -/
theorem cheaper_at_one_level : toColex (Cost.at 1 3) < toColex (Cost.at 1 5) := by
  sorry

/-- 5. When all models found cost the same, the search keeps them all.
Hint: `rw [mem_keepCheapest]`; every cost is `k`, so `c m ≤ c m'` is `k ≤ k`. -/
theorem keep_all_equal {α : Type*} (c : α → Cost) (xs : List α) (k : Cost)
    (h : ∀ m ∈ xs, c m = k) : ∀ m ∈ xs, m ∈ keepCheapest c xs := by
  sorry

end DLQ
