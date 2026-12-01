import DLQ.Fixpoint

/-!
# Stages 2 and 3 exercises

Replace each `sorry` with a proof. `DLQ/Semantics.lean` and `DLQ/Fixpoint.lean`
have the definitions and worked proofs to imitate.

New tactics: `constructor` (prove `A ∧ B`), `rintro` (introduce and take
apart), `obtain ⟨x, hx⟩ := h` (take an `∃` apart), `refine ⟨_, ?_⟩` (give part
of the answer, leave the rest as goals), `exact`.
-/

namespace DLQ

/-- 1. `ℑ₂ = {p(a), q(a), q(b)}` is a model of the example of §2.2 too.
Hint: copy the proof of `I₁_model` and adjust it; `simp` does the rest. -/
theorem I₂_model : IsModel pq I₂ := by
  sorry

/-- 2. The whole Herbrand base is a model of every program.
Hint: `Set.univ` contains everything: `Set.mem_univ`. Try
`exact ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩`, then
work out why each part has the type it needs. -/
theorem univ_model (S : Program) : IsModel S Set.univ := by
  sorry

/-- 3. `M(S)` lies inside every fixed point of `T_S`, not only the models.
Hint: `Program.M_least` and `Program.isModel_iff`; a fixed point `W` has
`S.T W ⊆ W` by `h.le` (or `h ▸ subset_rfl`). -/
theorem M_le_fixed {S : Program} (hS : S.positive) {W : Interp} (h : S.T W = W) :
    Program.M hS ⊆ W := by
  sorry

/-- 4. For a program without negation, the intersection of two models is a
model. (This is why a least model exists at all.)
Hint: `constructor`; a fact of `S` is in `I` and in `J`. For a rule whose body
holds in `I ∩ J`, it holds in `I` and in `J`: every literal is positive
(`hS`), so `obtain ⟨a, rfl⟩ := hS r hr L hL` and `(hb L hL).1`. -/
theorem inter_model {S : Program} (hS : S.positive) {I J : Interp}
    (hI : IsModel S I) (hJ : IsModel S J) : IsModel S (I ∩ J) := by
  sorry

/-- The rule `q(a) :- not p(a)` alone. -/
def notP : Program where
  facts := []
  rules := [{ head := ⟨"q", [.const "a"]⟩, body := [.neg ⟨"p", [.const "a"]⟩] }]

/-- 5. With negation `T_S` is not monotone: `T_S(∅)` contains `q(a)`, but
`T_S({p(a)})`, built from a larger set, does not. That is why the dissertation
needs strata for Datalog¬.
Hint: `intro hmono`; get `q(a) ∈ notP.T ∅` (the rule with any `ν`), push it
through `hmono (Set.empty_subset {g₁ "p" "a"})`, then take the membership apart
with `rcases` and `simp` to reach a contradiction. -/
theorem notP_not_mono : ¬ Monotone notP.T := by
  sorry

end DLQ
