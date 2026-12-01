import DLQ.FullAttributives

/-!
# Stage 5 exercises

Replace each `sorry` with a proof. `DLQ/FullAttributives.lean` has the
definitions; `decide` computes and compares whole reductions.
-/

namespace DLQ

/-- The independent sets of §2.3.1: `indep(X) :- node(X), ~[indep(Y), arc(X, Y)]`. -/
def indepRule : RuleA where
  head := ⟨"indep", [v "X"]⟩
  body := [.atom ⟨"node", [v "X"]⟩, .attr true [.atom ⟨"indep", [v "Y"]⟩, .atom ⟨"arc", [v "X", v "Y"]⟩]]

/-- 1. Its attributive has one external variable, `X`, and `Y` is internal.
Hint: `decide`. -/
theorem indep_ext : extVars (plainVars indepRule.body)
    [.atom ⟨"indep", [v "Y"]⟩, .atom ⟨"arc", [v "X", v "Y"]⟩] = ["X"] := by
  sorry

/-- 2. `T-α` makes of it `p1(X) :- indep(Y), arc(X, Y).` and
`indep(X) :- node(X), not p1(X).` Write the two rules on the right (the
example `output_reduce` shows how they are spelt), then `decide`. -/
theorem indep_reduce :
    (ProgramA.reduce "p" ⟨[], [indepRule]⟩).rules = sorry := by
  sorry

/-- 3. Safety condition 3 fails for `q(X) :- r(X), ~[s(Y)]`: the attributive has
no external variable. Hint: `decide`. -/
theorem no_external_unsafe :
    ¬ ∀ d ∈ ProgramA.auxDefs "p"
      ⟨[], [⟨⟨"q", [v "X"]⟩, [.atom ⟨"r", [v "X"]⟩, .attr true [.atom ⟨"s", [v "Y"]⟩]]⟩]⟩, d.safe := by
  sorry

/-- 4. The empty attributive `[]` always holds (take `ν' = ν`).
Hint: `show ∃ ν', _ ∧ _` (unfold `Item.sat` first: `simp only [Item.sat]`
then `exact ⟨ν, fun _ _ => rfl, trivial⟩`). -/
theorem empty_attr (I : Interp) (C : List Var) (ν : Valuation) :
    Item.sat I C ν (.attr false []) := by
  sorry

/-- 5. …so `~[]` never does. -/
theorem empty_neg_attr (I : Interp) (C : List Var) (ν : Valuation) :
    ¬ Item.sat I C ν (.attr true []) := by
  sorry

end DLQ
