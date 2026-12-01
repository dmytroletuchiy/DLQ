import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order
import DLQ.Fixpoint

/-
# Stage 4. Stratified Datalog¬ (dissertation §2.2)

With negation `T_S` is no longer monotone (exercise 5 of stage 3), so the
dissertation computes the model stratum by stratum:

  `M₁ = lfp(T_{S₁} ∪ EDB)`, `M₂ = lfp(T_{S₂} ∪ M₁)`, …, `M¬(S) = Mₙ = lfp(T_{Sₙ} ∪ Mₙ₋₁)`,

where the rules defining `p` go to a higher stratum than those defining `q`
when they use `q` under negation.

The construction here takes any assignment of levels to predicates, and each
theorem names the condition it needs:

* the *positive* condition — a predicate used positively is at the same level
  or lower — makes `M¬(S)` a model (`Program.Mneg_model`). The dissertation
  leaves it to its source [16]; without it a lower stratum closes before a
  higher one adds what it needs, and the result is no model
  (`rqp_not_model`);
* the *negative* condition — a negated predicate is at a lower level — makes
  each negation decided once: whether `a` is in the strata below a rule is
  whether it is in `M¬(S)` (`Program.negation_settled`), so nothing derived
  through `not a` is ever undercut.

Also: `Program.Mneg_eq_Mstrat`, `M¬(S) = Mₙ` once `n` reaches the top
stratum; `Program.Mneg_positive`, a program without negation is one stratum
and `M¬(S)` is the `M(S)` of stage 3; and the stratified model of
`q(a) :- not p(a)`, on which `T_S` is not monotone, is `{q(a)}`.
-/

namespace DLQ

/-- A stratification: a level for each predicate, no lower than the levels of
the predicates a rule uses positively, and higher than those it negates. -/
structure Stratification (S : Program) where
  level : Pred → ℕ
  pos_le : ∀ r ∈ S.rules, ∀ a, Literal.pos a ∈ r.body → level a.pred ≤ level r.head.pred
  neg_lt : ∀ r ∈ S.rules, ∀ a, Literal.neg a ∈ r.body → level a.pred < level r.head.pred

namespace Program

variable (S : Program) (lv : Pred → ℕ)

/-! ## One stratum

The rules of stratum `i` read their positive literals in the set being built,
`W`, and their negative ones in what the lower strata have built, `B`: that is
`T_{Sᵢ} ∪ B`, and it is monotone in `W`. -/

def Literal.satIn (W B : Interp) (ν : Valuation) : Literal → Prop
  | .pos a => a.ground ν ∈ W
  | .neg a => a.ground ν ∉ B

def inferAt (i : ℕ) (B W : Interp) : Interp :=
  {g | ∃ r ∈ S.rules, lv r.head.pred = i ∧
    ∃ ν, (∀ L ∈ r.body, Literal.satIn W B ν L) ∧ r.head.ground ν = g}

def stepAt (i : ℕ) (B : Interp) : Interp →o Interp where
  toFun W := B ∪ S.inferAt lv i B W
  monotone' := by
    intro W W' hW g hg
    rcases hg with hg | ⟨r, hr, hl, ν, hb, rfl⟩
    · exact Or.inl hg
    · refine Or.inr ⟨r, hr, hl, ν, fun L hL => ?_, rfl⟩
      have := hb L hL
      cases L with
      | pos a => exact hW this
      | neg a => exact this

/-- `Mᵢ`, stratum by stratum: `M₀` over the facts, `Mᵢ₊₁` over `Mᵢ`. -/
def Mstrat : ℕ → Interp
  | 0 => OrderHom.lfp (S.stepAt lv 0 S.factSet)
  | i + 1 => OrderHom.lfp (S.stepAt lv (i + 1) (Mstrat i))

/-- What stratum `k` builds on. -/
def below : ℕ → Interp
  | 0 => S.factSet
  | i + 1 => S.Mstrat lv i

theorem Mstrat_eq (k : ℕ) : S.Mstrat lv k = OrderHom.lfp (S.stepAt lv k (S.below lv k)) := by
  cases k <;> rfl

/-- `M¬(S)`: everything the strata build. -/
def Mneg : Interp := ⋃ i, S.Mstrat lv i

/-! ## The strata grow, and each adds atoms of its own level only -/

variable {S lv}

theorem below_sub_Mstrat (k : ℕ) : S.below lv k ⊆ S.Mstrat lv k := by
  rw [Mstrat_eq, ← OrderHom.map_lfp]
  exact Set.subset_union_left

theorem Mstrat_sub_succ (i : ℕ) : S.Mstrat lv i ⊆ S.Mstrat lv (i + 1) :=
  below_sub_Mstrat (i + 1)

theorem Mstrat_mono {i j : ℕ} (h : i ≤ j) : S.Mstrat lv i ⊆ S.Mstrat lv j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (Mstrat_sub_succ _)

theorem Mstrat_sub_Mneg (i : ℕ) : S.Mstrat lv i ⊆ S.Mneg lv :=
  Set.subset_iUnion (S.Mstrat lv) i

theorem below_sub_Mneg (k : ℕ) : S.below lv k ⊆ S.Mneg lv :=
  (below_sub_Mstrat k).trans (Mstrat_sub_Mneg k)

/-- Stratum `i + 1` adds only atoms whose predicate has level `i + 1`. -/
theorem Mstrat_succ_sub (i : ℕ) :
    S.Mstrat lv (i + 1) ⊆ S.Mstrat lv i ∪ {g | lv g.pred = i + 1} := by
  apply OrderHom.lfp_le
  rintro g (hg | ⟨r, _, hl, ν, _, rfl⟩)
  · exact Or.inl hg
  · exact Or.inr hl

/-- So an atom of level `≤ k` is in `Mₖ` as soon as it is in any later `Mⱼ`. -/
theorem mem_Mstrat_of_level {g : GAtom} {k : ℕ} (hg : lv g.pred ≤ k) :
    ∀ j, k ≤ j → g ∈ S.Mstrat lv j → g ∈ S.Mstrat lv k := by
  intro j hkj
  induction hkj with
  | refl => exact id
  | step hkj ih =>
    intro h
    rcases Mstrat_succ_sub _ h with h | h
    · exact ih h
    · have hl : lv g.pred = _ := h
      have hkm : k ≤ _ := hkj
      omega

theorem mem_Mstrat_of_Mneg {g : GAtom} {k : ℕ} (hg : lv g.pred ≤ k) (h : g ∈ S.Mneg lv) :
    g ∈ S.Mstrat lv k := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
  rcases le_total j k with hjk | hkj
  · exact Mstrat_mono hjk hj
  · exact mem_Mstrat_of_level hg j hkj hj

/-! ## `M¬(S)` is a model, given the positive condition -/

theorem Mneg_model
    (hpos : ∀ r ∈ S.rules, ∀ a, Literal.pos a ∈ r.body → lv a.pred ≤ lv r.head.pred) :
    IsModel S (S.Mneg lv) := by
  refine ⟨below_sub_Mneg 0, fun r hr ν hb => ?_⟩
  apply Mstrat_sub_Mneg (lv r.head.pred)
  rw [Mstrat_eq, ← OrderHom.map_lfp, ← Mstrat_eq]
  refine Or.inr ⟨r, hr, rfl, ν, fun L hL => ?_, rfl⟩
  cases L with
  | pos a => exact mem_Mstrat_of_Mneg (hpos r hr a hL) (hb _ hL)
  | neg a => exact fun h => hb _ hL (below_sub_Mneg _ h)

/-- A negation is decided once, given the negative condition: for `not a` in a
rule, `a` is in what the strata below the rule built iff it is in `M¬(S)`. -/
theorem negation_settled
    (hneg : ∀ r ∈ S.rules, ∀ a, Literal.neg a ∈ r.body → lv a.pred < lv r.head.pred)
    {r : Rule} (hr : r ∈ S.rules) {a : Atom} (ha : Literal.neg a ∈ r.body) (ν : Valuation) :
    a.ground ν ∈ S.below lv (lv r.head.pred) ↔ a.ground ν ∈ S.Mneg lv := by
  refine ⟨fun h => below_sub_Mneg _ h, fun h => ?_⟩
  have hlt := hneg r hr a ha
  obtain ⟨k, hk⟩ : ∃ k, lv r.head.pred = k + 1 := ⟨lv r.head.pred - 1, by omega⟩
  rw [hk] at hlt ⊢
  exact mem_Mstrat_of_Mneg (g := a.ground ν) (by show lv a.pred ≤ k; omega) h

theorem Stratification.model (σ : Stratification S) : IsModel S (S.Mneg σ.level) :=
  Mneg_model σ.pos_le

/-! ## Every atom of `M¬(S)` is supported

It is a fact, or the head of a rule whose body holds in `M¬(S)`: nothing is in
the model without a reason, given the negative condition. -/

theorem mem_Mstrat_cases (k : ℕ) {g : GAtom} (h : g ∈ S.Mstrat lv k) :
    g ∈ S.below lv k ∨ ∃ r ∈ S.rules, lv r.head.pred = k ∧
      ∃ ν, (∀ L ∈ r.body, Literal.satIn (S.Mstrat lv k) (S.below lv k) ν L) ∧ r.head.ground ν = g := by
  rw [Mstrat_eq] at h ⊢
  rw [← OrderHom.map_lfp] at h
  exact h

theorem Mneg_supported
    (hneg : ∀ r ∈ S.rules, ∀ a, Literal.neg a ∈ r.body → lv a.pred < lv r.head.pred)
    {g : GAtom} (hg : g ∈ S.Mneg lv) :
    g ∈ S.factSet ∨ ∃ r ∈ S.rules, ∃ ν, (∀ L ∈ r.body, L.sat (S.Mneg lv) ν) ∧ r.head.ground ν = g := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
  have rule_case : ∀ k, (∃ r ∈ S.rules, lv r.head.pred = k ∧
      ∃ ν, (∀ L ∈ r.body, Literal.satIn (S.Mstrat lv k) (S.below lv k) ν L) ∧ r.head.ground ν = g) →
      ∃ r ∈ S.rules, ∃ ν, (∀ L ∈ r.body, L.sat (S.Mneg lv) ν) ∧ r.head.ground ν = g := by
    rintro k ⟨r, hr, hl, ν, hb, rfl⟩
    refine ⟨r, hr, ν, fun L hL => ?_, rfl⟩
    have := hb L hL
    cases L with
    | pos a => exact Mstrat_sub_Mneg k this
    | neg a =>
      intro hm
      apply this
      rw [← hl]
      exact (negation_settled hneg hr hL ν).mpr hm
  induction j with
  | zero =>
    rcases mem_Mstrat_cases 0 hj with h | h
    · exact Or.inl h
    · exact Or.inr (rule_case 0 h)
  | succ i ih =>
    rcases mem_Mstrat_cases (i + 1) hj with h | h
    · exact ih h
    · exact Or.inr (rule_case (i + 1) h)

/-! ## `M¬(S) = Mₙ` (§2.2) -/

/-- Above the top stratum nothing more is built. -/
theorem Mstrat_succ_top {n : ℕ} (hn : ∀ r ∈ S.rules, lv r.head.pred ≤ n) {i : ℕ}
    (hi : n ≤ i) : S.Mstrat lv (i + 1) = S.Mstrat lv i := by
  apply Set.Subset.antisymm _ (below_sub_Mstrat (i + 1))
  apply OrderHom.lfp_le
  rintro g (hg | ⟨r, hr, hl, _⟩)
  · exact hg
  · have := hn r hr
    omega

theorem Mneg_eq_Mstrat {n : ℕ} (hn : ∀ r ∈ S.rules, lv r.head.pred ≤ n) :
    S.Mneg lv = S.Mstrat lv n := by
  apply Set.Subset.antisymm _ (Mstrat_sub_Mneg n)
  refine Set.iUnion_subset fun j => ?_
  rcases le_total j n with hjn | hnj
  · exact Mstrat_mono hjn
  · induction hnj with
    | refl => exact subset_rfl
    | step h ih => rw [Mstrat_succ_top hn h]; exact ih

/-! ## Without negation: one stratum, and the `M(S)` of stage 3 -/

theorem Mneg_positive (hS : S.positive) : S.Mneg (fun _ => 0) = Program.M hS := by
  rw [Mneg_eq_Mstrat (n := 0) (fun _ _ => le_rfl)]
  show OrderHom.lfp _ = OrderHom.lfp _
  congr 1
  ext W g
  show g ∈ S.factSet ∪ _ ↔ g ∈ S.factSet ∪ _
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨r, hr, _, ν, hb, rfl⟩
    refine ⟨r, hr, ν, fun L hL => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := hS r hr L hL
    exact hb _ hL
  · rintro ⟨r, hr, ν, hb, rfl⟩
    refine ⟨r, hr, rfl, ν, fun L hL => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := hS r hr L hL
    exact hb _ hL

end Program

/-! ## `q(a) :- not p(a)`

`T_S` is not monotone on it (stage 3, exercise 5), yet it is stratified, `p` at
level 0 and `q` at 1, and its model is `{q(a)}`. -/

def notPq : Program where
  facts := []
  rules := [{ head := ⟨"q", [.const "a"]⟩, body := [.neg ⟨"p", [.const "a"]⟩] }]

def notPqLevel (p : Pred) : ℕ := if p = "q" then 1 else 0

def notPqStrat : Stratification notPq where
  level := notPqLevel
  pos_le r hr a ha := by
    simp only [notPq, List.mem_singleton] at hr
    subst hr
    simp at ha
  neg_lt r hr a ha := by
    simp only [notPq, List.mem_singleton] at hr
    subst hr
    simp only [List.mem_singleton, Literal.neg.injEq] at ha
    subst ha
    decide

theorem notPq_Mneg : notPq.Mneg notPqLevel = {g₁ "q" "a"} := by
  rw [Program.Mneg_eq_Mstrat (n := 1) (by
    intro r hr; simp only [notPq, List.mem_singleton] at hr; subst hr; decide)]
  -- M₀ is empty: no facts, no rules of level 0
  have h0 : notPq.Mstrat notPqLevel 0 = ∅ := by
    apply Set.eq_empty_of_subset_empty
    apply OrderHom.lfp_le
    rintro g (⟨f, hf, _⟩ | ⟨r, hr, hl, _⟩)
    · simp [notPq] at hf
    · simp only [notPq, List.mem_singleton] at hr
      subst hr
      simp [notPqLevel] at hl
  apply Set.Subset.antisymm
  · -- M₁ ⊆ {q(a)}
    apply OrderHom.lfp_le
    rintro g (hg | ⟨r, hr, _, ν, _, rfl⟩)
    · rw [h0] at hg
      exact absurd hg (Set.notMem_empty g)
    · simp only [notPq, List.mem_singleton] at hr
      subst hr
      rfl
  · -- q(a) ∈ M₁, since p(a) ∉ M₀
    rintro g rfl
    show g₁ "q" "a" ∈ OrderHom.lfp _
    rw [← OrderHom.map_lfp]
    refine Or.inr ⟨_, List.mem_singleton_self _, rfl, fun _ => "a", fun L hL => ?_, rfl⟩
    simp only [List.mem_singleton] at hL
    subst hL
    show _ ∉ notPq.Mstrat notPqLevel 0
    rw [h0]
    exact Set.notMem_empty _

/-! ## Why the positive condition is needed

```
r.
q :- r.      level 1
p :- q.      level 0
```
There is no negation, so the negative condition holds; but `p` uses `q`
positively from a higher level. Stratum 0 closes before `q` is derived in
stratum 1, and the result, `{r, q}`, misses `p`: it is no model. -/

def rqp : Program where
  facts := [⟨"r", []⟩]
  rules := [{ head := ⟨"q", []⟩, body := [.pos ⟨"r", []⟩] },
            { head := ⟨"p", []⟩, body := [.pos ⟨"q", []⟩] }]

def rqpLevel (p : Pred) : ℕ := if p = "q" then 1 else 0

def g₀ (p : String) : GAtom := ⟨p, []⟩

theorem rqp_not_model : ¬ IsModel rqp (rqp.Mneg rqpLevel) := by
  have htop : ∀ r ∈ rqp.rules, rqpLevel r.head.pred ≤ 1 := by
    intro r hr
    simp only [rqp, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  rw [Program.Mneg_eq_Mstrat htop]
  -- M₀ = {r}: the rule of level 0, p :- q, finds no q
  have h0 : rqp.Mstrat rqpLevel 0 ⊆ {g₀ "r"} := by
    apply OrderHom.lfp_le
    rintro g (⟨f, hf, ν, rfl⟩ | ⟨r, hr, hl, ν, hb, rfl⟩)
    · simp only [rqp, List.mem_singleton] at hf
      subst hf
      rfl
    · simp only [rqp, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [rqpLevel] at hl
      · have := hb _ (List.mem_singleton_self _)
        simp [Program.Literal.satIn, Atom.ground, g₀] at this
  -- M₁ ⊆ {r, q}
  have h1 : rqp.Mstrat rqpLevel 1 ⊆ {g₀ "r", g₀ "q"} := by
    apply OrderHom.lfp_le
    rintro g (hg | ⟨r, hr, hl, ν, hb, rfl⟩)
    · exact Or.inl (h0 hg)
    · simp only [rqp, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inr rfl
      · simp [rqpLevel] at hl
  -- q ∈ M₁: r is a fact, q :- r
  have hq : g₀ "q" ∈ rqp.Mstrat rqpLevel 1 := by
    show g₀ "q" ∈ OrderHom.lfp _
    rw [← OrderHom.map_lfp]
    refine Or.inr ⟨_, List.mem_cons_self .., rfl, fun _ => "", fun L hL => ?_, rfl⟩
    simp only [List.mem_singleton] at hL
    subst hL
    apply Program.Mstrat_sub_succ 0
    apply Program.below_sub_Mstrat 0
    exact ⟨⟨"r", []⟩, by simp [rqp], fun _ => "", rfl⟩
  intro hM
  have hp := hM.2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (fun _ => "")
    (fun L hL => by
      simp only [List.mem_singleton] at hL
      subst hL
      exact hq)
  rcases h1 hp with h | h <;> simp [g₀, Atom.ground] at h

end DLQ
