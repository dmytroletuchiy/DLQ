import DLQ.Syntax

/-!
# Stage 1 exercises

Replace each `sorry` with a proof. Put the cursor inside a proof to see its
goal in the Lean Infoview (VS Code: Ctrl+Shift+Enter opens it).

Useful tactics: `rfl`, `decide`, `simp [names]`, `cases t`, `induction l`,
`rw [lemma]`, `intro h`, `exact`.
-/

namespace DLQ

/-- 1. The empty substitution changes nothing.
Hint: `cases t`, then each case is `rfl`. -/
theorem Term.subst_nil (t : Term) : t.subst [] = t := by
  sorry

/-- 2. A ground term stays as it is under any substitution.
Hint: `cases t`; in the variable case `isGround` is `false`, so the hypothesis
`h : false = true` closes it (`simp at h` or `contradiction`). -/
theorem Term.subst_ground (θ : Subst) (t : Term) (h : t.isGround = true) :
    t.subst θ = t := by
  sorry

/-- 3. Composition is associative (§2.1), at least on what it does to terms.
Hint: `Term.subst_comp` from DLQ/Syntax.lean, used three or four times
(`simp only [Term.subst_comp]`). -/
theorem Subst.comp_assoc (θ σ ρ : Subst) (t : Term) :
    t.subst ((θ.comp σ).comp ρ) = t.subst (θ.comp (σ.comp ρ)) := by
  sorry

/-- 4. …but not commutative (§2.1). Find two substitutions whose compositions
in the two orders differ on some term.
Hint: `refine ⟨[("X", .const "a")], [("X", .const "b")], .var "X", ?_⟩`, then `decide`. -/
theorem Subst.comp_not_comm :
    ∃ θ σ : Subst, ∃ t : Term, t.subst (θ.comp σ) ≠ t.subst (σ.comp θ) := by
  sorry

/-- 5. Safety condition 1 asks for a head variable in a *positive* literal.
`q(X) :- r(Y), not p(X)` mentions `X` in its body, yet it is unsafe: `X` occurs
only under negation. Prove it.
Hint: `decide`. Then change `.neg` to `.pos` and watch the proof fail. -/
example : ¬ (Rule.mk ⟨"q", [.var "X"]⟩
    [.pos ⟨"r", [.var "Y"]⟩, .neg ⟨"p", [.var "X"]⟩]).safe := by
  sorry

end DLQ
