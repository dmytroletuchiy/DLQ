import DLQ.PartialAttributives

/-!
# Stage 6 exercises

Replace each `sorry` with a proof. `DLQ/PartialAttributives.lean` has the
definitions and the example `abc`.
-/

namespace DLQ
open ProgramA

/-- 1. The steps never lose what they start from.
Hint: `steps_mono (Nat.zero_le i)`: `ℑ₀ = B` is `steps rs B 0` by definition. -/
theorem start_sub_steps (rs : List RuleA) (B : Interp) (i : ℕ) : B ⊆ steps rs B i := by
  sorry

/-- 2. Without rules nothing is derived: the limit is the start.
Hint: `limit_eq_of_stable` with `n = 0`; for its hypothesis, `steps_succ` and
`inferP [] W = ∅` (`ext g; simp [inferP]`). -/
theorem limit_nil (B : Interp) : limit [] B = B := by
  sorry

/-- 3. The example program is safe. Hint: `unfold ProgramA.safe RuleA.safe; decide`. -/
theorem abc_safe : abc.safe := by
  sorry

/-- 4. In the example, `b` is in `M_II`: at the step it was derived, `c` did
not exist yet. Hint: `rw [abc_MII]`, then `simp`. -/
theorem b_in_MII : g₀ "b" ∈ abc.MII := by
  sorry

/-- 5. Read with a full attributive (`~[c]`, stage 5), `{a, c}` is a model of
the same rules: `b` is not needed. Partial and full attributives mean different
things.
Hint: `constructor`. For the fact, `rintro _ ⟨f, hf, ν, rfl⟩` and `simp_all [abc]`.
For the rules, `intro r hr ν hb`, split `hr` into the two rules
(`simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hr`,
`rcases hr with rfl | rfl`); in the first, the attributive `~[c]` is false since
`c` is in the set, so `hb` gives a contradiction. -/
theorem ac_model_full : IsModelA abc {g₀ "a", g₀ "c"} := by
  sorry

end DLQ
