import Mathlib.Data.Finsupp.Lex
import Mathlib.Algebra.BigOperators.Finprod
import DLQ.New.ModelSearch

/-
# New since 2004 (2). Weak constraints

A `weak` section of items `penalty(weight, level) :- body;` gives each model a
cost: each distinct way a body holds — a distinct binding of its named
variables — adds its weight at its level. Costs compare level by level, the
highest first, a missing level counting as 0. Model search keeps the cheapest
models: when a cheaper model appears, the costlier ones kept so far are
dropped.

Here a cost is a finitely supported map from levels to weights, `ℤ →₀ ℤ`
(missing levels are 0), ordered colexicographically: compared at the highest
level where two costs differ (`Cost.lt_iff`). That order is linear, so "the
cheapest models" always makes sense. Proved:

* `mem_keepCheapest`: the search's keep-the-cheapest procedure, run over the
  models in the order they are found, keeps exactly those of least cost;
* `mem_keepCheapest_models`: run over the models the search finds, it keeps
  exactly the stable models, accepted by the restrictions, of least cost — the
  optimal answer sets of the program with weak constraints;
* the example of DLV's team building: "0 at level 2, 6 at level 1" is cheaper
  than "1 at level 2".
-/

namespace DLQ

/-! ## Costs -/

/-- A cost: a weight at each level, 0 at the levels not given. -/
abbrev Cost := Colex (ℤ →₀ ℤ)

/-- The cost of weight `w` at level `l`. -/
noncomputable def Cost.at (l w : ℤ) : ℤ →₀ ℤ := Finsupp.single l w

/-- Costs compare at the highest level where they differ. -/
theorem Cost.lt_iff {a b : Cost} :
    a < b ↔ ∃ l, (∀ l', l < l' → ofColex a l' = ofColex b l') ∧ ofColex a l < ofColex b l :=
  Finsupp.Colex.lt_iff

/-- The team building of DLV's manual: the best teams cost 0 at level 2 and 6
at level 1, less than any team that breaks the level-2 constraint once. -/
example : toColex (Cost.at 2 0 + Cost.at 1 6) < toColex (Cost.at 2 1) := by
  rw [Cost.lt_iff]
  refine ⟨2, fun l' hl' => ?_, ?_⟩
  · simp only [ofColex_toColex, Cost.at, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · simp [Cost.at]

/-! ## The cost of a model -/

/-- `penalty(weight, level) :- body;`, with the named variables of its body. -/
structure Weak where
  body : List Literal
  weight : Term
  level : Term
  keys : List Var

/-- An integer constant; 0 if the constant is not one. -/
def Term.int (ν : Valuation) (t : Term) : ℤ := ((t.eval ν).toInt?).getD 0

/-- The distinct ways the body of `w` holds in `M`: the binding of its named
variables, with the weight and level they give. -/
def Weak.hits (w : Weak) (M : Interp) : Set (List Const × ℤ × ℤ) :=
  {x | ∃ ν, (∀ L ∈ w.body, L.sat M ν) ∧ x = (w.keys.map ν, w.level.int ν, w.weight.int ν)}

/-- The cost of `M`: each hit adds its weight at its level. -/
noncomputable def cost (ws : List Weak) (M : Interp) : Cost :=
  toColex (ws.map fun w => ∑ᶠ x ∈ w.hits M, Cost.at x.2.1 x.2.2).sum

/-! ## Keeping the cheapest models -/

variable {α : Type*} (c : α → Cost)

/-- One model found: drop what is costlier, keep what is as cheap. -/
def keepStep (kept : List α) (m : α) : List α :=
  match kept with
  | [] => [m]
  | k :: _ => if c m < c k then [m] else if c m = c k then kept ++ [m] else kept

/-- The models kept after all are found, in the order found. -/
def keepCheapest (xs : List α) : List α := xs.foldl (keepStep c) []

/-- What is kept after a prefix: its cheapest members. -/
def Cheapest (pre kept : List α) : Prop :=
  (∀ m, m ∈ kept ↔ m ∈ pre ∧ ∀ m' ∈ pre, c m ≤ c m') ∧ (pre ≠ [] → kept ≠ [])

variable {c}

theorem keepStep_ne_nil (kept : List α) (x : α) : keepStep c kept x ≠ [] := by
  match kept with
  | [] => simp [keepStep]
  | k :: rest =>
    simp only [keepStep]
    split_ifs <;> simp

theorem cheapest_step {pre kept : List α} (h : Cheapest c pre kept) (x : α) :
    Cheapest c (pre ++ [x]) (keepStep c kept x) := by
  obtain ⟨hmem, hne⟩ := h
  have key : ∀ m, (m ∈ pre ++ [x] ∧ ∀ m' ∈ pre ++ [x], c m ≤ c m') ↔
      ((m ∈ pre ∨ m = x) ∧ (∀ m' ∈ pre, c m ≤ c m') ∧ c m ≤ c x) := by
    intro m
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    simp only [List.mem_append, List.mem_singleton]
  refine ⟨fun m => Iff.trans ?_ (key m).symm, fun _ => keepStep_ne_nil kept x⟩
  match kept, hmem, hne with
  | [], _, hne =>
    have hpre : pre = [] := by
      by_contra h'
      exact hne h' rfl
    subst hpre
    simp only [keepStep, List.mem_singleton, List.not_mem_nil, false_or]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ h => by simp at h, le_rfl⟩
    · rintro ⟨rfl, -, -⟩
      rfl
  | k :: rest, hmem, _ =>
    have hk := (hmem k).mp (List.mem_cons_self ..)
    have kmin : ∀ m ∈ k :: rest, c m = c k := fun m hm =>
      le_antisymm (((hmem m).mp hm).2 k hk.1) (hk.2 m ((hmem m).mp hm).1)
    simp only [keepStep]
    split_ifs with hlt heq
    · -- cheaper than all kept: it alone is kept
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inr rfl, fun m' hm' => (hlt.trans_le (hk.2 m' hm')).le, le_rfl⟩
      · rintro ⟨hm | rfl, hall, hx⟩
        · have hmk : c m = c k := le_antisymm (hall k hk.1) (hk.2 m hm)
          exact absurd (hmk ▸ hx) (not_le.mpr hlt)
        · rfl
    · -- as cheap: it joins them
      rw [List.mem_append, List.mem_singleton]
      constructor
      · rintro (hm | rfl)
        · exact ⟨Or.inl ((hmem m).mp hm).1, ((hmem m).mp hm).2, by rw [kmin m hm, heq]⟩
        · exact ⟨Or.inr rfl, fun m' hm' => by rw [heq]; exact hk.2 m' hm', le_rfl⟩
      · rintro ⟨hm | rfl, hall, _⟩
        · exact Or.inl ((hmem m).mpr ⟨hm, hall⟩)
        · exact Or.inr rfl
    · -- costlier: it is dropped
      have hgt : c k < c x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      constructor
      · intro hm
        exact ⟨Or.inl ((hmem m).mp hm).1, ((hmem m).mp hm).2, by rw [kmin m hm]; exact hgt.le⟩
      · rintro ⟨hm | rfl, hall, hx⟩
        · exact (hmem m).mpr ⟨hm, hall⟩
        · exact absurd (hall k hk.1) (not_le.mpr hgt)

theorem cheapest_foldl : ∀ (xs pre kept : List α), Cheapest c pre kept →
    Cheapest c (pre ++ xs) (xs.foldl (keepStep c) kept)
  | [], pre, kept, h => by simpa using h
  | x :: xs, pre, kept, h => by
    have := cheapest_foldl xs (pre ++ [x]) _ (cheapest_step h x)
    simpa using this

/-- The procedure keeps exactly the models of least cost among those found. -/
theorem mem_keepCheapest (xs : List α) (m : α) :
    m ∈ keepCheapest c xs ↔ m ∈ xs ∧ ∀ m' ∈ xs, c m ≤ c m' := by
  have := cheapest_foldl (c := c) xs [] [] ⟨fun m => by simp, fun h => absurd rfl h⟩
  simpa [keepCheapest] using this.1 m

/-! ## The answer of a search with weak constraints -/

/-- Run over the models the search finds, the procedure keeps exactly the
stable models accepted by the restrictions that are of least cost. -/
theorem mem_keepCheapest_models {S : Program} (hfacts : S.factSet.Finite)
    (restrictions : List (List Literal)) (ws : List Weak) (xs : List Interp)
    (hxs : ∀ M, M ∈ xs ↔ S.SearchModel M ∧ Program.Accepts restrictions M) (M : Interp) :
    M ∈ keepCheapest (cost ws) xs ↔
      (S.Stable M ∧ M.Finite ∧ Program.Accepts restrictions M) ∧
        ∀ M', S.Stable M' ∧ M'.Finite ∧ Program.Accepts restrictions M' → cost ws M ≤ cost ws M' := by
  have hiff : ∀ M, M ∈ xs ↔ S.Stable M ∧ M.Finite ∧ Program.Accepts restrictions M := fun M =>
    (hxs M).trans (Program.searchModel_iff_stable_restricted hfacts restrictions)
  rw [mem_keepCheapest, hiff]
  exact and_congr_right fun _ => forall_congr' fun M' => by rw [hiff]

end DLQ
