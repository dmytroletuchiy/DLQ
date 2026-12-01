import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Card
import DLQ.FullAttributives

/-
# Stage 6. Partial attributives and the operator T* (dissertation §2.3.2)

A partial attributive `{..}` (`~{..}`) is read against the partial model of
the step being made: "already exists" ("does not exist yet"). The model is
built by the operator `T*_S`:

  `T*_S(i) = Δℑ₁` (`i = 1`), `T*_S(i−1) ∪ Δℑᵢ` (`i > 1`),
  `Δℑ₁ = infer*(FACTS(S) ∪ RULES(S))`, `Δℑᵢ = infer*(ℑᵢ₋₁ ∪ RULES(S)) − ℑᵢ₋₁`,

and `M_II(S) = lub {T*_S(i) | i ∈ ℕ}` for one stratum (Proposition 2.2),
`M_II(S) = ⋃ⱼ lub {T*_{Sⱼ}(i)}` stratum by stratum (Corollary 2.2).

Here `ℑ₀ = FACTS(S)` and `ℑᵢ₊₁ = ℑᵢ ∪ Δℑᵢ₊₁`, so `ℑᵢ = T*_S(i)` for `i ≥ 1`.
Every attributive of this stage is partial; a program with both kinds first
has its full attributives reduced (stage 5, and §2.4.3 of the dissertation).

Proved, as in the proof of Proposition 2.2:
* the sequence converges: for a safe program every `ℑᵢ` lies in the finite
  set `Pred(S) × Const(S)^maxarity`, so from some `n` on `ℑᵢ = ℑₙ`, and
  `M_II(S) = ℑₙ` (`ProgramA.MII_converges`);
* complete: nothing more follows from `M_II(S)` — it is a model of `S`, with the
  attributives read in it (`ProgramA.MII_model`);
* consistent: partial attributives only hold inference back, so `M_II(S)` lies
  in the least model of `S` without its attributives (`ProgramA.MII_sub_M`);
* Corollary 2.2: stratum by stratum, each stratum converges, and the result is
  finite and lies in that least model (`ProgramA.MIIs_converges`, …).

The example `b :- a, ~{c}. c :- a.` with the fact `a` shows the difference
from a full attributive: at the step `b` is derived, `c` does not exist yet,
and `M_II = {a, b, c}`; read with `~[c]`, `{a, c}` is a model.
-/

namespace DLQ

/-! ## Steps -/

namespace ProgramA

/-- `infer*`: the heads of the rules whose bodies hold in `W`, the attributives
read in `W`. -/
def inferP (rs : List RuleA) (W : Interp) : Interp :=
  {g | ∃ r ∈ rs, ∃ ν, Item.satL W (plainVars r.body) ν r.body ∧ r.head.ground ν = g}

/-- `ℑᵢ`, from a starting set `B`: `ℑ₀ = B`, `ℑᵢ₊₁ = ℑᵢ ∪ Δℑᵢ₊₁`. -/
def steps (rs : List RuleA) (B : Interp) : ℕ → Interp
  | 0 => B
  | i + 1 => steps rs B i ∪ (inferP rs (steps rs B i) \ steps rs B i)

/-- `lub {ℑᵢ}`. -/
def limit (rs : List RuleA) (B : Interp) : Interp := ⋃ i, steps rs B i

def factSet (S : ProgramA) : Interp := {g | ∃ f ∈ S.facts, ∃ ν, f.ground ν = g}

/-- `T*_S(i)`. -/
abbrev Tstar (S : ProgramA) (i : ℕ) : Interp := steps S.rules S.factSet i

/-- `M_II(S) = lub {T*_S(i) | i ∈ ℕ}`, one stratum. -/
def MII (S : ProgramA) : Interp := limit S.rules S.factSet

variable {rs : List RuleA} {B : Interp}

theorem steps_succ (i : ℕ) : steps rs B (i + 1) = steps rs B i ∪ inferP rs (steps rs B i) := by
  show steps rs B i ∪ (inferP rs (steps rs B i) \ steps rs B i) = _
  exact Set.union_sdiff_self

/-- What step `i + 1` adds was derived from `ℑᵢ`. -/
theorem delta_derived {i : ℕ} {g : GAtom} (h : g ∈ steps rs B (i + 1) \ steps rs B i) :
    g ∈ inferP rs (steps rs B i) := by
  rw [steps_succ] at h
  rcases h with ⟨h | h, hn⟩
  · exact absurd h hn
  · exact h

theorem steps_mono {i j : ℕ} (h : i ≤ j) : steps rs B i ⊆ steps rs B j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (by rw [steps_succ]; exact Set.subset_union_left)

theorem steps_sub_limit (i : ℕ) : steps rs B i ⊆ limit rs B := Set.subset_iUnion _ i

/-! ## Convergence

An increasing chain of sets inside a finite set stops growing. Once one step
adds nothing, no later step does, and the limit is that step's set. -/

theorem exists_stable {α : Type*} (f : ℕ → Set α) (hf : Monotone f) {U : Set α} (hU : U.Finite)
    (hsub : ∀ n, f n ⊆ U) : ∃ n, f (n + 1) = f n := by
  by_contra hne'
  have hne := not_exists.mp hne'
  have hlt : ∀ n, n ≤ (f n).ncard := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hss : f n ⊂ f (n + 1) :=
        Set.ssubset_iff_subset_ne.mpr ⟨hf (Nat.le_succ n), fun h => hne n h.symm⟩
      have := Set.ncard_lt_ncard hss (hU.subset (hsub _))
      omega
  have h1 := hlt (U.ncard + 1)
  have h2 := Set.ncard_le_ncard (hsub (U.ncard + 1)) hU
  omega

theorem steps_stable {n : ℕ} (h : steps rs B (n + 1) = steps rs B n) :
    ∀ m, n ≤ m → steps rs B m = steps rs B n := by
  intro m hm
  induction hm with
  | refl => rfl
  | step _ ih => rw [steps_succ, ih, ← steps_succ, h]

theorem limit_eq_of_stable {n : ℕ} (h : steps rs B (n + 1) = steps rs B n) :
    limit rs B = steps rs B n := by
  apply Set.Subset.antisymm _ (steps_sub_limit n)
  refine Set.iUnion_subset fun m => ?_
  rcases le_total m n with hmn | hnm
  · exact steps_mono hmn
  · exact (steps_stable h m hnm).le

/-- Within a finite set that holds `B` and is closed under one step, the steps
converge: from some `n` on nothing is added, and the limit is `ℑₙ`. -/
theorem converges {U : Set GAtom} (hU : U.Finite) (hB : B ⊆ U)
    (hclosed : ∀ W ⊆ U, inferP rs W ⊆ U) :
    ∃ n, steps rs B (n + 1) = steps rs B n ∧ limit rs B = steps rs B n := by
  have hsub : ∀ n, steps rs B n ⊆ U := by
    intro n
    induction n with
    | zero => exact hB
    | succ n ih => rw [steps_succ]; exact Set.union_subset ih (hclosed _ ih)
  obtain ⟨n, hn⟩ := exists_stable (steps rs B) (fun _ _ h => steps_mono h) hU hsub
  exact ⟨n, hn, limit_eq_of_stable hn⟩

/-- Once the steps stop growing, nothing more follows from the limit. -/
theorem limit_closed {n : ℕ} (h : steps rs B (n + 1) = steps rs B n) :
    inferP rs (limit rs B) ⊆ limit rs B := by
  rw [limit_eq_of_stable h]
  intro g hg
  rw [← h, steps_succ]
  exact Or.inr hg

/-! ## Safe programs live in a finite set: `Pred(S) × Const(S)^maxarity`, here `hb S` -/

def _root_.DLQ.Atom.consts (a : Atom) : List Const :=
  a.args.filterMap fun
    | .const c => some c
    | .var _ => none

/-- Safety for a rule with attributives: every head variable is bound by an atom
of the body, outside the attributives. -/
def _root_.DLQ.RuleA.safe (r : RuleA) : Prop := ∀ x ∈ r.head.vars, x ∈ plainVars r.body

def safe (S : ProgramA) : Prop := (∀ r ∈ S.rules, r.safe) ∧ ∀ f ∈ S.facts, f.isGround = true

def preds (S : ProgramA) : List Pred := S.facts.map (·.pred) ++ S.rules.map (·.head.pred)

def consts (S : ProgramA) : List Const :=
  S.facts.flatMap Atom.consts ++ S.rules.flatMap (·.head.consts)

def maxArity (S : ProgramA) : ℕ :=
  (S.facts.map (·.args.length) ++ S.rules.map (·.head.args.length)).foldr max 0

/-- `Pred(S) × Const(S)^maxarity`. -/
def hb (S : ProgramA) : Set GAtom :=
  {g | g.pred ∈ S.preds ∧ g.args.length ≤ S.maxArity ∧ ∀ c ∈ g.args, c ∈ S.consts}

theorem hb_finite (S : ProgramA) : S.hb.Finite := by
  let K := {c : Const // c ∈ S.consts}
  have hK : Finite K := List.finite_toSet S.consts |>.to_subtype
  have hL : {l : List Const | l.length ≤ S.maxArity ∧ ∀ c ∈ l, c ∈ S.consts}.Finite := by
    refine ((List.finite_length_le K S.maxArity).image (List.map Subtype.val)).subset ?_
    rintro l ⟨hl, hc⟩
    refine ⟨l.pmap Subtype.mk hc, show (l.pmap Subtype.mk hc).length ≤ _ by simpa using hl, ?_⟩
    simp [List.map_pmap]
  refine (((List.finite_toSet S.preds).prod hL).image fun p => (⟨p.1, p.2⟩ : GAtom)).subset ?_
  rintro ⟨p, args⟩ ⟨hp, hl, hc⟩
  exact ⟨(p, args), ⟨hp, hl, hc⟩, rfl⟩

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem Atom.mem_ground_args {a : Atom} {x : Var} (ν : Valuation) (hx : x ∈ a.vars) :
    ν x ∈ (a.ground ν).args := by
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
  cases t with
  | const c => simp [Term.vars] at hxt
  | var y =>
    simp only [Term.vars, List.mem_singleton] at hxt
    subst hxt
    exact List.mem_map.mpr ⟨_, ht, rfl⟩

/-- A variable bound outside the attributives takes its value from an atom of
`W`. -/
theorem satL_plainVars {W : Interp} {C : List Var} {ν : Valuation} :
    ∀ {body : List Item}, Item.satL W C ν body → ∀ {x}, x ∈ plainVars body →
      ∃ a : Atom, a.ground ν ∈ W ∧ x ∈ a.vars
  | [], _, _, hx => by simp [plainVars] at hx
  | .atom a :: is, ⟨ha, hs⟩, x, hx => by
    simp only [plainVars, List.mem_append, List.mem_filter] at hx
    rcases hx with ⟨hx, _⟩ | hx
    · exact ⟨a, ha, hx⟩
    · exact satL_plainVars hs hx
  | .attr _ _ :: is, ⟨_, hs⟩, x, hx => satL_plainVars hs hx

theorem ground_consts {a : Atom} (h : a.isGround = true) (ν : Valuation) :
    ∀ c ∈ (a.ground ν).args, c ∈ a.consts := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  have := List.all_eq_true.mp h t ht
  cases t with
  | var x => simp [Term.isGround] at this
  | const c => exact List.mem_filterMap.mpr ⟨_, ht, rfl⟩

theorem factSet_sub_hb {S : ProgramA} (hS : S.safe) : S.factSet ⊆ S.hb := by
  rintro _ ⟨f, hf, ν, rfl⟩
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem hf), ?_, fun c hc => ?_⟩
  · simp only [Atom.ground, List.length_map]
    exact le_foldr_max (List.mem_append_left _ (List.mem_map_of_mem hf))
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ground_consts (hS.2 f hf) ν c hc⟩)

theorem inferP_sub_hb {S : ProgramA} (hS : S.safe) {rs : List RuleA}
    (hrs : ∀ r ∈ rs, r ∈ S.rules) {W : Interp} (hW : W ⊆ S.hb) :
    inferP rs W ⊆ S.hb := by
  rintro _ ⟨r, hr, ν, hb, rfl⟩
  have hrS := hrs r hr
  refine ⟨List.mem_append_right _ (List.mem_map_of_mem hrS), ?_, fun c hc => ?_⟩
  · simp only [Atom.ground, List.length_map]
    exact le_foldr_max (List.mem_append_right _ (List.mem_map_of_mem hrS))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    cases t with
    | const c =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hrS, List.mem_filterMap.mpr ⟨_, ht, rfl⟩⟩)
    | var x =>
      have hx : x ∈ r.head.vars := List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self _⟩
      obtain ⟨a, ha, hxa⟩ := satL_plainVars hb (hS.1 r hrS x hx)
      exact (hW ha).2.2 _ (Atom.mem_ground_args ν hxa)

/-! ## Proposition 2.2 -/

/-- The sequence `T*_S(i)` converges: from some `n` on nothing is added, and
`M_II(S) = T*_S(n)`. -/
theorem MII_converges {S : ProgramA} (hS : S.safe) :
    ∃ n, S.Tstar (n + 1) = S.Tstar n ∧ S.MII = S.Tstar n :=
  converges S.hb_finite (factSet_sub_hb hS)
    fun _ hW => inferP_sub_hb hS (fun _ h => h) hW

/-- Complete: `M_II(S)` holds the facts, and everything a rule derives from it —
it is a model of `S`, its attributives read in it. -/
theorem MII_model {S : ProgramA} (hS : S.safe) : IsModelA S S.MII := by
  obtain ⟨n, hn, _⟩ := MII_converges hS
  refine ⟨steps_sub_limit 0, fun r hr ν hb => limit_closed hn ⟨r, hr, ν, hb, rfl⟩⟩

/-- The atoms of a body outside its attributives, as positive literals. -/
def _root_.DLQ.topAtoms : List Item → List Literal
  | [] => []
  | .atom a :: is => .pos a :: topAtoms is
  | .attr _ _ :: is => topAtoms is

/-- `S` without its attributives: a program of pure Datalog. -/
def strip (S : ProgramA) : Program := ⟨S.facts, S.rules.map fun r => ⟨r.head, topAtoms r.body⟩⟩

theorem topAtoms_pos : ∀ (body : List Item), ∀ L ∈ topAtoms body, ∃ a, L = .pos a
  | [], _, h => by simp [topAtoms] at h
  | .atom a :: is, L, h => by
    simp only [topAtoms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, rfl⟩
    · exact topAtoms_pos is L h
  | .attr _ _ :: is, L, h => topAtoms_pos is L h

theorem strip_positive (S : ProgramA) : S.strip.positive := by
  intro r hr L hL
  obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
  exact topAtoms_pos _ L hL

theorem satL_topAtoms {W : Interp} {C : List Var} {ν : Valuation} :
    ∀ {body : List Item}, Item.satL W C ν body → ∀ L ∈ topAtoms body, L.sat W ν
  | [], _, _, h => by simp [topAtoms] at h
  | .atom a :: is, ⟨ha, hs⟩, L, h => by
    simp only [topAtoms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ha
    · exact satL_topAtoms hs L h
  | .attr _ _ :: is, ⟨_, hs⟩, L, h => satL_topAtoms hs L h

/-- Consistent: what the rules derive with their attributives, they derive
without them; partial attributives only hold inference back. -/
theorem steps_sub_M {S : ProgramA} {rs : List RuleA} (hrs : ∀ r ∈ rs, r ∈ S.rules) {B : Interp}
    (hB : B ⊆ Program.M (strip_positive S)) (i : ℕ) :
    steps rs B i ⊆ Program.M (strip_positive S) := by
  induction i with
  | zero => exact hB
  | succ i ih =>
    rw [steps_succ]
    refine Set.union_subset ih ?_
    rintro _ ⟨r, hr, ν, hb, rfl⟩
    exact (Program.M_model (strip_positive S)).2 ⟨r.head, topAtoms r.body⟩
      (List.mem_map_of_mem (hrs r hr)) ν fun L hL => by
        obtain ⟨a, rfl⟩ := topAtoms_pos _ L hL
        exact ih (satL_topAtoms hb _ hL)

theorem MII_sub_M (S : ProgramA) : S.MII ⊆ Program.M (strip_positive S) :=
  Set.iUnion_subset fun i => steps_sub_M (fun _ h => h) (Program.M_model (strip_positive S)).1 i

/-! ## Corollary 2.2: stratum by stratum -/

/-- The rules of stratum `j`. -/
def stratRules (S : ProgramA) (lv : Pred → ℕ) (j : ℕ) : List RuleA :=
  S.rules.filter fun r => lv r.head.pred = j

/-- `lub {T*_{Sⱼ}(i)}`, stratum `j` built on the strata below. -/
def MIIstrat (S : ProgramA) (lv : Pred → ℕ) : ℕ → Interp
  | 0 => limit (S.stratRules lv 0) S.factSet
  | j + 1 => limit (S.stratRules lv (j + 1)) (MIIstrat S lv j)

/-- `M_II(S) = ⋃ⱼ lub {T*_{Sⱼ}(i)}`. -/
def MIIs (S : ProgramA) (lv : Pred → ℕ) : Interp := ⋃ j, S.MIIstrat lv j

theorem stratRules_sub (S : ProgramA) (lv : Pred → ℕ) (j : ℕ) :
    ∀ r ∈ S.stratRules lv j, r ∈ S.rules := fun _ h => (List.mem_filter.mp h).1

/-- What stratum `j` builds on. -/
def baseOf (S : ProgramA) (lv : Pred → ℕ) : ℕ → Interp
  | 0 => S.factSet
  | j + 1 => S.MIIstrat lv j

theorem MIIstrat_eq (S : ProgramA) (lv : Pred → ℕ) (j : ℕ) :
    S.MIIstrat lv j = limit (S.stratRules lv j) (S.baseOf lv j) := by
  cases j <;> rfl

/-- Corollary 2.2: for a safe program every stratum converges in finitely many
steps, its result is closed under its own rules, and all of it lies in the
finite set `Pred(S) × Const(S)^maxarity`. -/
theorem MIIs_converges {S : ProgramA} (hS : S.safe) (lv : Pred → ℕ) :
    ∀ j, S.MIIstrat lv j ⊆ S.hb ∧
      ∃ n, S.MIIstrat lv j = steps (S.stratRules lv j) (S.baseOf lv j) n ∧
        inferP (S.stratRules lv j) (S.MIIstrat lv j) ⊆ S.MIIstrat lv j := by
  have hbase : ∀ j, S.baseOf lv j ⊆ S.hb →
      S.MIIstrat lv j ⊆ S.hb ∧ ∃ n, S.MIIstrat lv j = steps (S.stratRules lv j) (S.baseOf lv j) n ∧
        inferP (S.stratRules lv j) (S.MIIstrat lv j) ⊆ S.MIIstrat lv j := by
    intro j hB
    have hcl : ∀ W ⊆ S.hb, inferP (S.stratRules lv j) W ⊆ S.hb :=
      fun _ hW => inferP_sub_hb hS (stratRules_sub S lv j) hW
    obtain ⟨n, hn, hlim⟩ := converges S.hb_finite hB hcl
    rw [MIIstrat_eq]
    refine ⟨?_, n, hlim, limit_closed hn⟩
    rw [hlim]
    have : ∀ m, steps (S.stratRules lv j) (S.baseOf lv j) m ⊆ S.hb := by
      intro m
      induction m with
      | zero => exact hB
      | succ m ih => rw [steps_succ]; exact Set.union_subset ih (hcl _ ih)
    exact this n
  intro j
  induction j with
  | zero => exact hbase 0 (factSet_sub_hb hS)
  | succ j ih => exact hbase (j + 1) ih.1

theorem MIIs_finite {S : ProgramA} (hS : S.safe) (lv : Pred → ℕ) : (S.MIIs lv).Finite :=
  S.hb_finite.subset (Set.iUnion_subset fun j => (MIIs_converges hS lv j).1)

theorem MIIs_sub_M (S : ProgramA) (lv : Pred → ℕ) : S.MIIs lv ⊆ Program.M (strip_positive S) := by
  refine Set.iUnion_subset fun j => ?_
  induction j with
  | zero => exact Set.iUnion_subset fun i =>
      steps_sub_M (stratRules_sub S lv 0) (Program.M_model (strip_positive S)).1 i
  | succ j ih => exact Set.iUnion_subset fun i => steps_sub_M (stratRules_sub S lv (j + 1)) ih i

end ProgramA

/-! ## "Does not exist yet": `b :- a, ~{c}. c :- a.` with the fact `a`

At step 1 both rules fire on `{a}`: `c` does not exist yet, so `b` is derived
along with `c`, and `M_II = {a, b, c}`. Read with a full attributive, `~[c]`,
`b` needs `c` to be false in the model, and `{a, c}` is a model without `b`
(stage 6 exercise 5). -/

def abc : ProgramA where
  facts := [⟨"a", []⟩]
  rules := [⟨⟨"b", []⟩, [.atom ⟨"a", []⟩, .attr true [.atom ⟨"c", []⟩]]⟩,
            ⟨⟨"c", []⟩, [.atom ⟨"a", []⟩]⟩]

theorem abc_inferP (W : Interp) (g : GAtom) :
    g ∈ ProgramA.inferP abc.rules W ↔
      (g = g₀ "b" ∧ g₀ "a" ∈ W ∧ g₀ "c" ∉ W) ∨ (g = g₀ "c" ∧ g₀ "a" ∈ W) := by
  constructor
  · rintro ⟨r, hr, ν, hb, rfl⟩
    simp only [abc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [Item.satL, Item.sat, ite_true, and_true] at hb
      refine Or.inl ⟨rfl, hb.1, fun hc => hb.2 ⟨ν, fun _ _ => rfl, hc⟩⟩
    · simp only [Item.satL, and_true] at hb
      exact Or.inr ⟨rfl, hb⟩
  · rintro (⟨rfl, ha, hc⟩ | ⟨rfl, ha⟩)
    · refine ⟨_, List.mem_cons_self .., fun _ => "", ?_, rfl⟩
      simp only [Item.satL, Item.sat, ite_true, and_true]
      exact ⟨ha, fun ⟨_, _, h⟩ => hc h⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ => "", ?_, rfl⟩
      simp only [Item.satL, and_true]
      exact ha

theorem abc_MII : abc.MII = {g₀ "a", g₀ "b", g₀ "c"} := by
  have h0 : abc.Tstar 0 = {g₀ "a"} := by
    ext g
    simp only [ProgramA.Tstar, ProgramA.steps, ProgramA.factSet, abc, List.mem_singleton,
      exists_eq_left, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨fun _ => "", h.symm⟩⟩
  have h1 : abc.Tstar 1 = {g₀ "a", g₀ "b", g₀ "c"} := by
    ext g
    rw [ProgramA.Tstar, ProgramA.steps_succ, ← ProgramA.Tstar, h0, Set.mem_union, abc_inferP]
    simp [g₀]
  have h2 : abc.Tstar 2 = abc.Tstar 1 := by
    ext g
    rw [ProgramA.Tstar, ProgramA.steps_succ, ← ProgramA.Tstar, Set.mem_union, abc_inferP, h1]
    simp [g₀]
    tauto
  rw [ProgramA.MII, ProgramA.limit_eq_of_stable h2, ← ProgramA.Tstar, h1]

end DLQ
