import DLQ.New.ModelSearch
import DLQ.PartialAttributives

/-
# A verified reference evaluator

Executable versions of the semantics, proved to compute it, for testing the
engine against: the same programs run through both, and their models compared.

* `Ref.stratExec`: the stratified model `M¬(S)` of stage 4, stratum by stratum;
  `Ref.stratExec_spec`: whatever it returns *is* `Mstrat` of that stratum.
* `Ref.stableExec`: the stable models of stage 9, by guess and check over the
  atoms the rules can derive; `Ref.stableExec_spec`: what it returns is exactly
  the set of stable models.

Rule instances are enumerated over the constants of the program — of its facts
and of its heads. For a safe rule (every variable bound by a positive atom of
its body) that misses nothing: every variable takes its value from a fact.
The iteration has a fuel limit; running out yields `none`, which the tests
treat as a failure, never as an answer.
-/

namespace DLQ

namespace Ref

/-! ## Instances over a list of constants -/

/-- All assignments of constants of `K` to the variables `xs`. -/
def assignments (K : List Const) : List Var → List (List (Var × Const))
  | [] => [[]]
  | x :: xs => (assignments K xs).flatMap fun a => K.map fun c => (x, c) :: a

def valOf (a : List (Var × Const)) (x : Var) : Const := (List.lookup x a).getD ""

theorem valOf_cons (x y : Var) (c : Const) (a : List (Var × Const)) :
    valOf ((x, c) :: a) y = if y = x then c else valOf a y := by
  by_cases h : y = x
  · subst h; simp [valOf, List.lookup]
  · have hb : (y == x) = false := by simp [h]
    simp [valOf, List.lookup, hb, h]

theorem assignments_vals {K : List Const} :
    ∀ {xs : List Var} {a}, a ∈ assignments K xs → ∀ x ∈ xs, valOf a x ∈ K
  | [], _, _, x, hx => by simp at hx
  | x0 :: xs, a, ha, x, hx => by
    obtain ⟨a', ha', hc⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hcK, rfl⟩ := List.mem_map.mp hc
    rw [valOf_cons]
    split
    · exact hcK
    · exact assignments_vals ha' x ((List.mem_cons.mp hx).resolve_left ‹_›)

theorem assignments_complete {K : List Const} (ν : Valuation) :
    ∀ xs : List Var, (∀ x ∈ xs, ν x ∈ K) → ∃ a ∈ assignments K xs, ∀ x ∈ xs, valOf a x = ν x
  | [], _ => ⟨[], by simp [assignments], by simp⟩
  | x0 :: xs, h => by
    obtain ⟨a, ha, hav⟩ := assignments_complete ν xs fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨(x0, ν x0) :: a, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨_, h x0 (List.mem_cons_self ..), rfl⟩⟩,
      fun x hx => ?_⟩
    rw [valOf_cons]
    split
    · subst ‹x = x0›; rfl
    · exact hav x ((List.mem_cons.mp hx).resolve_left ‹_›)

/-! ## One step, executable -/

/-- The variables of a rule. -/
def ruleVars (r : Rule) : List Var := (r.head.vars ++ r.body.flatMap (·.atom.vars)).eraseDups

/-- Safe: every variable is bound by a positive atom of the body. -/
def safe (r : Rule) : Prop := ∀ x ∈ ruleVars r, x ∈ r.positiveVars

instance (r : Rule) : Decidable (safe r) := by unfold safe; infer_instance

def litOk (W N : List GAtom) (ν : Valuation) : Literal → Bool
  | .pos a => decide (a.ground ν ∈ W)
  | .neg a => decide (a.ground ν ∉ N)

/-- The heads of the instances over `K` whose positive atoms are in `W` and
whose negated atoms are not in `N`. -/
def heads (K : List Const) (rs : List Rule) (N W : List GAtom) : List GAtom :=
  rs.flatMap fun r => (assignments K (ruleVars r)).filterMap fun a =>
    if r.body.all (litOk W N (valOf a)) then some (r.head.ground (valOf a)) else none

def toSet (W : List GAtom) : Interp := {g | g ∈ W}

/-- The same, on sets: `base ∪` the heads of all instances. -/
def G (rs : List Rule) (base N : Interp) : Interp →o Interp where
  toFun W := base ∪ {g | ∃ r ∈ rs, ∃ ν, (∀ L ∈ r.body, Program.Literal.satIn W N ν L) ∧ r.head.ground ν = g}
  monotone' := by
    intro W W' hW g hg
    rcases hg with hg | ⟨r, hr, ν, hb, rfl⟩
    · exact Or.inl hg
    · refine Or.inr ⟨r, hr, ν, fun L hL => ?_, rfl⟩
      have := hb L hL
      cases L with
      | pos a => exact hW this
      | neg a => exact this

/-- All arguments are constants of `K`. -/
def ArgsIn (K : List Const) (W : List GAtom) : Prop := ∀ g ∈ W, ∀ c ∈ g.args, c ∈ K

theorem litOk_iff {W N : List GAtom} {ν : Valuation} (L : Literal) :
    litOk W N ν L = true ↔ Program.Literal.satIn (toSet W) (toSet N) ν L := by
  cases L <;> simp [litOk, Program.Literal.satIn, toSet]

/-- Sound: an executable head is a head on sets. -/
theorem heads_sound {K : List Const} {rs : List Rule} {N W : List GAtom} {g : GAtom}
    (h : g ∈ heads K rs N W) :
    ∃ r ∈ rs, ∃ ν, (∀ L ∈ r.body, Program.Literal.satIn (toSet W) (toSet N) ν L) ∧ r.head.ground ν = g := by
  obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp h
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hg
  split at ha
  · rename_i hall
    refine ⟨r, hr, valOf a, fun L hL => (litOk_iff L).mp (List.all_eq_true.mp hall L hL), ?_⟩
    simpa using ha
  · simp at ha

theorem atom_vars_sub {r : Rule} {a : Atom} {L : Literal} (hL : L ∈ r.body) (ha : L.atom = a) :
    ∀ x ∈ a.vars, x ∈ ruleVars r :=
  fun _ hx => List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨L, hL, ha ▸ hx⟩))

theorem positiveVars_atom {r : Rule} {x : Var} (h : x ∈ r.positiveVars) :
    ∃ a, Literal.pos a ∈ r.body ∧ x ∈ a.vars := by
  obtain ⟨L, hL, hx⟩ := List.mem_flatMap.mp h
  cases L with
  | pos a => exact ⟨a, hL, hx⟩
  | neg a => simp at hx

/-- Complete: for safe rules and a `W` over `K`, every head on sets is an
executable head. -/
theorem heads_complete {K : List Const} {rs : List Rule} (hsafe : ∀ r ∈ rs, safe r)
    {N W : List GAtom} (hW : ArgsIn K W) {g : GAtom}
    (h : ∃ r ∈ rs, ∃ ν, (∀ L ∈ r.body, Program.Literal.satIn (toSet W) (toSet N) ν L) ∧ r.head.ground ν = g) :
    g ∈ heads K rs N W := by
  obtain ⟨r, hr, ν, hb, rfl⟩ := h
  -- every variable takes its value from a fact of `W`
  have hK : ∀ x ∈ ruleVars r, ν x ∈ K := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := positiveVars_atom (hsafe r hr x hx)
    exact hW _ (hb _ ha) _ (ProgramA.Atom.mem_ground_args ν hxa)
  obtain ⟨asg, hasg, hval⟩ := assignments_complete ν (ruleVars r) hK
  have same : ∀ (a : Atom), (∀ x ∈ a.vars, x ∈ ruleVars r) → a.ground (valOf asg) = a.ground ν :=
    fun a hsub => Atom.ground_congr a fun x hx => hval x (hsub x hx)
  refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨asg, hasg, ?_⟩⟩
  have hall : r.body.all (litOk W N (valOf asg)) = true := by
    refine List.all_eq_true.mpr fun L hL => (litOk_iff L).mpr ?_
    have hsub := atom_vars_sub hL rfl
    cases L with
    | pos a => show a.ground (valOf asg) ∈ toSet W; rw [same a hsub]; exact hb _ hL
    | neg a => show a.ground (valOf asg) ∉ toSet N; rw [same a hsub]; exact hb _ hL
  simp only [hall, ite_true, Option.some.injEq]
  exact same _ fun x hx => List.mem_eraseDups.mpr (List.mem_append_left _ hx)

theorem heads_argsIn {K : List Const} {rs : List Rule} (hK : ∀ r ∈ rs, ∀ c ∈ r.head.consts, c ∈ K)
    (N W : List GAtom) : ArgsIn K (heads K rs N W) := by
  intro g hg c hc
  obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨a, ha, hga⟩ := List.mem_filterMap.mp hg
  split at hga
  · simp only [Option.some.injEq] at hga
    subst hga
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    cases t with
    | const c => exact hK r hr c (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)
    | var x =>
      have hx : x ∈ ruleVars r := List.mem_eraseDups.mpr
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self _⟩))
      exact assignments_vals ha x hx
  · simp at hga

/-! ## The least fixed point, executable -/

def gExec (K : List Const) (rs : List Rule) (base N W : List GAtom) : List GAtom :=
  base ++ heads K rs N W

/-- Iterate from `base` until a step adds nothing; `none` if fuel runs out. -/
def lfpExec (K : List Const) (rs : List Rule) (base N : List GAtom) : ℕ → List GAtom → Option (List GAtom)
  | 0, _ => none
  | n + 1, W =>
    let W' := gExec K rs base N W
    if W'.all (· ∈ W) then some W else lfpExec K rs base N n W'

/-- What the iteration returns is the least fixed point. -/
theorem lfpExec_spec {K : List Const} {rs : List Rule} (hsafe : ∀ r ∈ rs, safe r)
    (hK : ∀ r ∈ rs, ∀ c ∈ r.head.consts, c ∈ K) {base N : List GAtom} (hbase : ArgsIn K base) :
    ∀ (n : ℕ) (W : List GAtom), toSet W ⊆ OrderHom.lfp (G rs (toSet base) (toSet N)) → ArgsIn K W →
      ∀ S, lfpExec K rs base N n W = some S →
        toSet S = OrderHom.lfp (G rs (toSet base) (toSet N)) ∧ ArgsIn K S
  | 0, _, _, _, _, h => by simp [lfpExec] at h
  | n + 1, W, hWl, hWK, S, h => by
    simp only [lfpExec] at h
    split at h
    · rename_i hall
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, hWK⟩
      apply Set.Subset.antisymm hWl
      apply OrderHom.lfp_le
      rintro g (hg | hg)
      · show g ∈ W
        exact of_decide_eq_true (List.all_eq_true.mp hall g (List.mem_append_left _ hg))
      · show g ∈ W
        exact of_decide_eq_true
          (List.all_eq_true.mp hall g (List.mem_append_right _ (heads_complete hsafe hWK hg)))
    · refine lfpExec_spec hsafe hK hbase n _ ?_ ?_ S h
      · rw [← OrderHom.map_lfp]
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact Or.inl hg
        · obtain ⟨r, hr, ν, hb, rfl⟩ := heads_sound hg
          refine Or.inr ⟨r, hr, ν, fun L hL => ?_, rfl⟩
          have := hb L hL
          cases L with
          | pos a => exact hWl this
          | neg a => exact this
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hbase g hg
        · exact heads_argsIn hK N W g hg

theorem base_sub_lfp (rs : List Rule) (base N : Interp) : base ⊆ OrderHom.lfp (G rs base N) := by
  rw [← OrderHom.map_lfp]
  exact Set.subset_union_left

/-! ## Programs -/

/-- The constants of a program: of its facts and of its heads. -/
def consts (S : Program) : List Const :=
  (S.facts.flatMap Atom.consts ++ S.rules.flatMap (·.head.consts)).eraseDups

/-- The facts, as ground atoms. -/
def factsG (S : Program) : List GAtom := S.facts.map (Atom.ground fun _ => "")

/-- What the reference needs: safe rules and ground facts. -/
def Checked (S : Program) : Prop := (∀ r ∈ S.rules, safe r) ∧ ∀ f ∈ S.facts, f.isGround = true

instance (S : Program) : Decidable (Checked S) := by unfold Checked; infer_instance

theorem headConsts (S : Program) : ∀ r ∈ S.rules, ∀ c ∈ r.head.consts, c ∈ consts S :=
  fun r hr _ hc => List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hc⟩))

theorem factsG_argsIn {S : Program} (hS : Checked S) : ArgsIn (consts S) (factsG S) := by
  intro g hg c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact List.mem_eraseDups.mpr
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ProgramA.ground_consts (hS.2 f hf) _ c hc⟩))

theorem factSet_eq {S : Program} (hS : Checked S) : S.factSet = toSet (factsG S) := by
  ext g
  constructor
  · rintro ⟨f, hf, ν, rfl⟩
    have : f.ground ν = f.ground fun _ => "" := Atom.ground_congr f fun x hx => by
      exfalso
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      have := List.all_eq_true.mp (hS.2 f hf) t ht
      cases t with
      | var y => simp [Term.isGround] at this
      | const c => simp [Term.vars] at hxt
    rw [this]
    exact List.mem_map_of_mem hf
  · intro hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact ⟨f, hf, _, rfl⟩

/-! ## The stratified model -/

def fuel : ℕ := 100000

def stratRules (S : Program) (lv : Pred → ℕ) (i : ℕ) : List Rule :=
  S.rules.filter fun r => lv r.head.pred = i

/-- `Mᵢ`, executable. -/
def stratExec (S : Program) (lv : Pred → ℕ) : ℕ → Option (List GAtom)
  | 0 => lfpExec (consts S) (stratRules S lv 0) (factsG S) (factsG S) fuel (factsG S)
  | i + 1 => (stratExec S lv i).bind fun B =>
      lfpExec (consts S) (stratRules S lv (i + 1)) B B fuel B

theorem stepAt_eq_G (S : Program) (lv : Pred → ℕ) (i : ℕ) (B : Interp) :
    S.stepAt lv i B = G (stratRules S lv i) B B := by
  ext W g
  show g ∈ B ∪ S.inferAt lv i B W ↔ g ∈ B ∪ _
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨r, hr, hl, ν, hb, rfl⟩
    exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hl⟩, ν, hb, rfl⟩
  · rintro ⟨r, hr, ν, hb, rfl⟩
    obtain ⟨hr, hl⟩ := List.mem_filter.mp hr
    exact ⟨r, hr, of_decide_eq_true hl, ν, hb, rfl⟩

/-- **Whatever the stratified reference returns is `Mᵢ`.** -/
theorem stratExec_spec {S : Program} (hS : Checked S) (lv : Pred → ℕ) :
    ∀ i S', stratExec S lv i = some S' → toSet S' = S.Mstrat lv i ∧ ArgsIn (consts S) S'
  | 0, S', h => by
    have hsafe : ∀ r ∈ stratRules S lv 0, safe r := fun r hr => hS.1 r (List.mem_filter.mp hr).1
    have hK : ∀ r ∈ stratRules S lv 0, ∀ c ∈ r.head.consts, c ∈ consts S :=
      fun r hr => headConsts S r (List.mem_filter.mp hr).1
    obtain ⟨hspec, hK'⟩ := lfpExec_spec hsafe hK (factsG_argsIn hS) fuel _ (base_sub_lfp _ _ _)
      (factsG_argsIn hS) S' h
    refine ⟨?_, hK'⟩
    rw [hspec, Program.Mstrat_eq, stepAt_eq_G, Program.below, factSet_eq hS]
  | i + 1, S', h => by
    simp only [stratExec, Option.bind_eq_some_iff] at h
    obtain ⟨B, hB, h⟩ := h
    obtain ⟨hBset, hBK⟩ := stratExec_spec hS lv i B hB
    have hsafe : ∀ r ∈ stratRules S lv (i + 1), safe r := fun r hr => hS.1 r (List.mem_filter.mp hr).1
    have hK : ∀ r ∈ stratRules S lv (i + 1), ∀ c ∈ r.head.consts, c ∈ consts S :=
      fun r hr => headConsts S r (List.mem_filter.mp hr).1
    obtain ⟨hspec, hK'⟩ := lfpExec_spec hsafe hK hBK fuel _ (base_sub_lfp _ _ _) hBK S' h
    refine ⟨?_, hK'⟩
    rw [hspec, Program.Mstrat_eq, stepAt_eq_G, Program.below, hBset]


/-! ## The stable models -/

/-- The atoms the rules can derive: every head of an instance over the
program's constants. (The facts are in every stable model; they are not guessed.) -/
def candidates (S : Program) : List GAtom :=
  (S.rules.flatMap fun r => (assignments (consts S) (ruleVars r)).map fun a => r.head.ground (valOf a)).eraseDups

def sameSet (A B : List GAtom) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

theorem sameSet_iff {A B : List GAtom} : sameSet A B = true ↔ toSet A = toSet B := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact Set.Subset.antisymm h1 h2
  · intro h
    exact ⟨fun g hg => (h ▸ hg : g ∈ toSet B), fun g hg => (h.symm ▸ hg : g ∈ toSet A)⟩

/-- Check every candidate; `none` if any check runs out of fuel. -/
def checkAll (f : List GAtom → Option Bool) : List (List GAtom) → Option (List (List GAtom))
  | [] => some []
  | C :: Cs => match f C, checkAll f Cs with
    | some b, some rest => some (if b then C :: rest else rest)
    | _, _ => none

theorem checkAll_spec (f : List GAtom → Option Bool) :
    ∀ (Cs Ls : List (List GAtom)), checkAll f Cs = some Ls →
      (∀ C ∈ Ls, C ∈ Cs ∧ f C = some true) ∧ ∀ C ∈ Cs, ∃ b, f C = some b ∧ (b = true → C ∈ Ls)
  | [], Ls, h => by simp [checkAll] at h; subst h; simp
  | C :: Cs, Ls, h => by
    simp only [checkAll] at h
    split at h
    · rename_i b rest hb hrest
      obtain ⟨ih1, ih2⟩ := checkAll_spec f Cs rest hrest
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun D hD => ?_, fun D hD => ?_⟩
      · split at hD
        · rcases List.mem_cons.mp hD with rfl | hD
          · exact ⟨List.mem_cons_self .., by rw [hb]; congr⟩
          · exact ⟨List.mem_cons_of_mem _ (ih1 D hD).1, (ih1 D hD).2⟩
        · exact ⟨List.mem_cons_of_mem _ (ih1 D hD).1, (ih1 D hD).2⟩
      · rcases List.mem_cons.mp hD with rfl | hD
        · exact ⟨b, hb, fun hbt => by simp [hbt]⟩
        · obtain ⟨b', hb', hin⟩ := ih2 D hD
          exact ⟨b', hb', fun hbt => by split <;> simp [hin hbt]⟩
    · simp at h

/-- Is `C` stable? Compute the least model of the reduct by `C`. -/
def stableCheck (S : Program) (C : List GAtom) : Option Bool :=
  (lfpExec (consts S) S.rules (factsG S) C fuel (factsG S)).map fun L => sameSet L C

/-- The stable models, by guess and check: the facts and a sublist of the
candidates. -/
def stableExec (S : Program) : Option (List (List GAtom)) :=
  checkAll (stableCheck S) ((candidates S).sublists.map (factsG S ++ ·))

theorem reductStep_eq_G (S : Program) (M : Interp) : S.reductStep M = G S.rules S.factSet M := by
  ext W g
  show g ∈ S.factSet ∪ _ ↔ g ∈ S.factSet ∪ _
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, hr, hp, hn, rfl⟩
    refine ⟨i.rule, hr, i.ν, fun L hL => ?_, rfl⟩
    cases L with
    | pos a => exact hp a hL
    | neg a => exact hn a hL
  · rintro ⟨r, hr, ν, hb, rfl⟩
    exact ⟨⟨r, ν⟩, hr, fun a ha => hb _ ha, fun a ha => hb _ ha, rfl⟩

theorem stableCheck_spec {S : Program} (hS : Checked S) {C : List GAtom} {b : Bool}
    (h : stableCheck S C = some b) : b = true ↔ S.Stable (toSet C) := by
  simp only [stableCheck, Option.map_eq_some_iff] at h
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨hspec, -⟩ := lfpExec_spec hS.1 (headConsts S) (factsG_argsIn hS) fuel _
    (base_sub_lfp _ _ _) (factsG_argsIn hS) L hL
  rw [sameSet_iff, hspec, Program.Stable, Program.LM, reductStep_eq_G, factSet_eq hS]

theorem candidates_argsIn {S : Program} : ArgsIn (consts S) (candidates S) := by
  intro g hg c hc
  obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hg)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  cases t with
  | const c => exact headConsts S r hr c (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)
  | var x =>
    have hx : x ∈ ruleVars r := List.mem_eraseDups.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self _⟩))
    exact assignments_vals ha x hx

/-- A stable model holds only the facts and candidates. -/
theorem stable_sub_candidates {S : Program} (hS : Checked S) {M : Interp} (hM : S.Stable M) :
    M ⊆ toSet (factsG S ++ candidates S) := by
  have hargs : ArgsIn (consts S) (factsG S ++ candidates S) := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact factsG_argsIn hS g hg
    · exact candidates_argsIn g hg
  rw [← hM, Program.LM, reductStep_eq_G]
  apply OrderHom.lfp_le
  rintro g (hg | ⟨r, hr, ν, hb, rfl⟩)
  · rw [factSet_eq hS] at hg
    exact List.mem_append_left _ hg
  · have hK : ∀ x ∈ ruleVars r, ν x ∈ consts S := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := positiveVars_atom (hS.1 r hr x hx)
      exact hargs _ (hb _ ha) _ (ProgramA.Atom.mem_ground_args ν hxa)
    obtain ⟨asg, hasg, hval⟩ := assignments_complete ν (ruleVars r) hK
    have : r.head.ground (valOf asg) = r.head.ground ν :=
      Atom.ground_congr _ fun x hx => hval x (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
    exact List.mem_append_right _ (List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨asg, hasg, this⟩⟩))

theorem facts_sub_stable {S : Program} (hS : Checked S) {M : Interp} (hM : S.Stable M) :
    toSet (factsG S) ⊆ M := by
  rw [← hM, ← factSet_eq hS, Program.LM]
  rw [← OrderHom.map_lfp]
  exact Set.subset_union_left

/-- **What the stable reference returns is exactly the set of stable models.** -/
theorem stableExec_spec {S : Program} (hS : Checked S) {Ls : List (List GAtom)}
    (h : stableExec S = some Ls) :
    (∀ C ∈ Ls, S.Stable (toSet C)) ∧ ∀ M, S.Stable M → ∃ C ∈ Ls, toSet C = M := by
  obtain ⟨h1, h2⟩ := checkAll_spec _ _ _ h
  refine ⟨fun C hC => (stableCheck_spec hS (h1 C hC).2).mp rfl, fun M hM => ?_⟩
  classical
  let C := (candidates S).filter fun g => decide (g ∈ M)
  have hCM : toSet (factsG S ++ C) = M := by
    ext g
    simp only [toSet, C, List.mem_append, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact facts_sub_stable hS hM h
      · exact h.2
    · intro h
      rcases List.mem_append.mp (stable_sub_candidates hS hM h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
  obtain ⟨b, hb, hin⟩ := h2 (factsG S ++ C)
    (List.mem_map.mpr ⟨C, List.mem_sublists.mpr List.filter_sublist, rfl⟩)
  have : b = true := (stableCheck_spec hS hb).mpr (hCM ▸ hM)
  exact ⟨_, hin this, hCM⟩

end Ref

end DLQ
