import DLQ.Counter

/-!
# Stage 8 exercises

Replace each `sorry` with a proof. `DLQ/Counter.lean` has the definitions and
the example `rp`: `p("a"). p("b"). p("c"). r(N, X) :- p(X).`
-/

namespace DLQ
open CProgram

/-- 1. `r(…, "b")` is in the model of the example.
Hint: `rp_counts "b" (by simp)`. -/
theorem r_b : rp.CHolds (.counted 0 ⟨"r", ["b"]⟩ [.plain ⟨"p", ["b"]⟩]) := by
  sorry

/-- 2. `r(…, "a")` and `r(…, "b")` are two facts, numbered apart.
Hint: `simp`: the atoms differ, and `simp` knows `"a" ≠ "b"`. -/
theorem r_a_ne_r_b :
    (CFact.counted 0 ⟨"r", ["a"]⟩ [.plain ⟨"p", ["a"]⟩] : CFact) ≠
      .counted 0 ⟨"r", ["b"]⟩ [.plain ⟨"p", ["b"]⟩] := by
  sorry

/-- 3. Naive evaluation numbers nothing before it starts: at step 0 every fact
carries step 0.
Hint: `CProgram.naive_step_le 0`, and `Nat.le_zero`. -/
theorem naive_zero (c : NFact) (hc : c ∈ rp.naive 0) : c.step = 0 := by
  sorry

/-- `c(N) :- c(M).` with a counter — and no facts. -/
def selfC : CProgram where
  facts := []
  rules := [⟨⟨"c", [.var "N"]⟩, [⟨"c", [.var "M"]⟩]⟩]
  counted p := p == "c"

/-- 4. `c` is counting-recursive: it breaks safety condition 8.
Hint: `intro h8; exact h8 "c" ⟨rfl, Relation.TransGen.single ⟨_, List.mem_singleton_self _,
rfl, _, List.mem_singleton_self _, rfl⟩⟩`. -/
theorem selfC_not_safe8 : ¬ selfC.safe8 := by
  sorry

/-- 5. …and yet its model is finite (empty: nothing starts the recursion).
Condition 8 is sufficient, not necessary, as §2.4.3 says.
Hint: show `∀ c, ¬ selfC.CHolds c` by `intro c h; induction h with …`: there
are no facts; the only rule is counted, so the `plain` case contradicts `hc`
(`simp [selfC] at hr`, then `simp [selfC] at hc`); in the `counted` case the body list
is not empty (`hmap`), and the induction hypothesis on its fact gives `False`.
Then the set is `∅`: `Set.finite_empty`. -/
theorem selfC_finite : {c | selfC.CHolds c}.Finite := by
  sorry

end DLQ
