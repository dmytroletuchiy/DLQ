import DLQ.Typed
import DLQ.FunctionTerms

/-!
# Stage 7 exercises

Replace each `sorry` with a proof. `DLQ/Typed.lean` and `DLQ/FunctionTerms.lean`
have the definitions.
-/

namespace DLQ

/-- 1. A date may stand where a string is expected, not the other way round.
Hint: `decide`. -/
theorem date_string : Ty.le .date .string ∧ ¬ Ty.le .string .date := by
  sorry

/-- 2. Consistency does not chain across kinds: a date is no real.
Hint: `decide`. -/
theorem date_not_real : ¬ Ty.le .date .real := by
  sorry

/-- 3. `q(f(X)) :- p(Y).` breaks safety condition 6: the variable of the
function term is bound by no atom of the body.
Hint: `intro h`; `obtain ⟨a, ha, j, hj⟩ := h _ (List.mem_singleton_self _) "X"
(by simp [HTerm.vars, Term.vars])`; then `ha` says `a` is `p(Y)` (`simp at ha;
subst ha`) and `hj` that its argument `j` is `X`: `simp at hj` or split on `j`. -/
theorem unsafe6 :
    ¬ FRule.safe ⟨"q", [.app "f" [.var "X"]], [⟨"p", [.var "Y"]⟩], []⟩ := by
  sorry

/-- A price with its tax: `total(X, add(P, T)) :- price(X, P), tax(X, T).` -/
def totalProg : FProgram where
  facts := [⟨"price", ["a", "10"]⟩, ⟨"tax", ["a", "2"]⟩]
  rules := [⟨"total", [.var "X", .app "add" [.var "P", .var "T"]],
    [⟨"price", [.var "X", .var "P"]⟩, ⟨"tax", [.var "X", .var "T"]⟩], []⟩]

/-- 4. It keeps safety conditions 1 and 6.
Hint: `intro r hr t ht x hx`, then `simp [totalProg] at hr; subst hr`, split `ht`
into the two head terms, and for each variable give the body atom and the
position: `exact ⟨⟨"price", [.var "X", .var "P"]⟩, by simp, 0, rfl⟩`. -/
theorem total_safe : totalProg.safe := by
  sorry

/-- 5. …and condition 7: no position of `total` depends on itself, since every
dependency goes from `price` or `tax` into `total`.
Hint: first prove `∀ v w, totalProg.Edge v w → w.1 = "total" ∧ v.1 ≠ "total"`.
Then from `TransGen Edge u u` take the last step with
`Relation.TransGen.tail'_iff` and look at the path before it with
`Relation.ReflTransGen.cases_tail`: either way an edge would leave `total`. -/
theorem total_safe7 : totalProg.safe7 := by
  sorry

/-- Bonus: so, by Theorem 2.1, it derives finitely many facts, whatever `add`
computes. -/
theorem total_finite (fn : String → List Const → Const) (bi : Pred → List Const → Prop) :
    {g | FDerives fn bi totalProg g}.Finite :=
  FProgram.finite_model total_safe total_safe7

end DLQ
