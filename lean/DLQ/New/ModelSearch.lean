import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Card
import DLQ.Stratified

/-
# New since 2004 (1). Model search and restrictions

Model search fires one rule instance at a time and branches on which. An
instance *applies* to the facts derived so far when its positive literals are
there, its negated atoms are not there *yet*, and its head is new. A branch
ends when nothing applies; it is a model if every negation an instance relied
on still holds at the end ("does not exist", not "not yet") and the
restrictions — rules without a head, `incorr_db(msg) :- body;` — do not fire.

The README of the engine says: for programs without counters these are the
answer sets (stable models) of the program read with negation as failure.
Proved here (`Program.searchModel_iff_stable`): a set of facts is a model the
search reaches iff it is a finite stable model in the sense of Gelfond and
Lifschitz — the least model of the program reduced by it. With restrictions,
the same holds for the stable models the restrictions accept
(`Program.searchModel_iff_stable_restricted`).

Examples: `p :- not q. q :- not p.` has the two models `{p}` and `{q}`;
`p :- not p.` has none.
-/

namespace DLQ

namespace Program

variable (S : Program)

/-! ## Rule instances and the search -/

/-- A rule and a ground substitution for it. -/
structure Inst where
  rule : Rule
  ν : Valuation

def Inst.head (i : Inst) : GAtom := i.rule.head.ground i.ν

/-- The positive literals of an instance hold in `W`. -/
def Inst.posIn (i : Inst) (W : Interp) : Prop := ∀ a, Literal.pos a ∈ i.rule.body → a.ground i.ν ∈ W

/-- The negated atoms of an instance are not in `W`. -/
def Inst.negOut (i : Inst) (W : Interp) : Prop := ∀ a, Literal.neg a ∈ i.rule.body → a.ground i.ν ∉ W

/-- An instance applies to `W`: its positive literals are there, its negated
atoms are not (yet), and its head is new. -/
def applies (W : Interp) (i : Inst) : Prop :=
  i.rule ∈ S.rules ∧ i.posIn W ∧ i.negOut W ∧ i.head ∉ W

/-- A branch of the search: the facts it has derived, and the instances it
fired, the latest first. -/
inductive Run : Interp → List Inst → Prop
  | start : Run S.factSet []
  | fire {W : Interp} {used : List Inst} {i : Inst} : Run W used → S.applies W i →
      Run (insert i.head W) (i :: used)

/-- A model the search reaches: a branch where nothing more applies, and every
negation an instance relied on still holds. -/
def SearchModel (M : Interp) : Prop :=
  ∃ used, S.Run M used ∧ (∀ i, ¬ S.applies M i) ∧ ∀ i ∈ used, i.negOut M

/-! ## Stable models (Gelfond–Lifschitz)

The reduct of `S` by `M` keeps the instances whose negated atoms are not in `M`
and drops their negative literals; `M` is stable when it is the least model of
that positive program. -/

def reductStep (M : Interp) : Interp →o Interp where
  toFun W := S.factSet ∪ {g | ∃ i : Inst, i.rule ∈ S.rules ∧ i.posIn W ∧ i.negOut M ∧ i.head = g}
  monotone' := by
    intro W W' hW g hg
    rcases hg with hg | ⟨i, hr, hp, hn, rfl⟩
    · exact Or.inl hg
    · exact Or.inr ⟨i, hr, fun a ha => hW (hp a ha), hn, rfl⟩

/-- The least model of the reduct of `S` by `M`. -/
def LM (M : Interp) : Interp := OrderHom.lfp (S.reductStep M)

def Stable (M : Interp) : Prop := S.LM M = M

variable {S}

theorem facts_sub_LM (M : Interp) : S.factSet ⊆ S.LM M := by
  rw [LM, ← OrderHom.map_lfp]
  exact Set.subset_union_left

theorem head_mem_LM {M : Interp} {i : Inst} (hr : i.rule ∈ S.rules) (hp : i.posIn (S.LM M))
    (hn : i.negOut M) : i.head ∈ S.LM M := by
  rw [LM, ← OrderHom.map_lfp]
  exact Or.inr ⟨i, hr, hp, hn, rfl⟩

theorem Run.facts_sub {W : Interp} {used : List Inst} (h : S.Run W used) : S.factSet ⊆ W := by
  induction h with
  | start => exact subset_rfl
  | fire _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- What a branch derived, the least model of the reduct by its end derives
too, if the negations it relied on hold at its end. -/
theorem Run.sub_LM {M W : Interp} {used : List Inst} (h : S.Run W used)
    (hneg : ∀ i ∈ used, i.negOut M) : W ⊆ S.LM M := by
  induction h with
  | start => exact facts_sub_LM M
  | @fire W used i _ happ ih =>
    have ihW := ih fun j hj => hneg j (List.mem_cons_of_mem _ hj)
    refine Set.insert_subset_iff.mpr ⟨?_, ihW⟩
    exact head_mem_LM happ.1 (fun a ha => ihW (happ.2.1 a ha)) (hneg i (List.mem_cons_self ..))

/-! ## The models of the search are the stable models -/

/-- A model the search reaches is stable. -/
theorem searchModel_stable {M : Interp} (h : S.SearchModel M) : S.Stable M := by
  obtain ⟨used, hrun, hleaf, hneg⟩ := h
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le
    rintro g (hg | ⟨i, hr, hp, hn, rfl⟩)
    · exact hrun.facts_sub hg
    · by_contra hh
      exact hleaf i ⟨hr, hp, hn, hh⟩
  · exact hrun.sub_LM hneg

/-- A finite stable model is a model the search reaches: fire, in any order,
the instances of the reduct whose heads are not there yet. -/
theorem stable_searchModel {M : Interp} (hfin : M.Finite) (hst : S.Stable M) :
    S.SearchModel M := by
  have hfix : S.reductStep M M = M := by
    have h := OrderHom.map_lfp (S.reductStep M)
    unfold Stable LM at hst
    rw [hst] at h
    exact h
  -- grow a branch inside `M` until it is `M`
  have grow : ∀ n, ∀ W used, S.Run W used → W ⊆ M → (∀ i ∈ used, i.negOut M) →
      (M \ W).ncard = n → S.SearchModel M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W used hrun hWM hneg hn
      by_cases hnew : ∃ i : Inst, i.rule ∈ S.rules ∧ i.posIn W ∧ i.negOut M ∧ i.head ∉ W
      · obtain ⟨i, hr, hp, hn', hh⟩ := hnew
        have hhM : i.head ∈ M := by
          rw [← hfix]
          exact Or.inr ⟨i, hr, fun a ha => hWM (hp a ha), hn', rfl⟩
        have happ : S.applies W i := ⟨hr, hp, fun a ha hw => hn' a ha (hWM hw), hh⟩
        have hlt : (M \ insert i.head W).ncard < (M \ W).ncard := by
          apply Set.ncard_lt_ncard _ (hfin.subset Set.sdiff_subset)
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert _ _),
            fun heq => ?_⟩
          have : i.head ∈ M \ W := ⟨hhM, hh⟩
          rw [← heq] at this
          exact this.2 (Set.mem_insert _ _)
        exact ih _ (hn ▸ hlt) _ _ (hrun.fire happ) (Set.insert_subset_iff.mpr ⟨hhM, hWM⟩)
          (fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hn'
            · exact hneg j hj) rfl
      · push Not at hnew
        -- nothing new: `W` is closed under the reduct, so it holds `LM M = M`
        have hMW : M ⊆ W := by
          rw [← hst]
          apply OrderHom.lfp_le
          rintro g (hg | ⟨i, hr, hp, hn', rfl⟩)
          · exact hrun.facts_sub hg
          · exact hnew i hr hp hn'
        have hW : W = M := Set.Subset.antisymm hWM hMW
        subst hW
        refine ⟨used, hrun, fun i ⟨hr, hp, hn', hh⟩ => hh ?_, hneg⟩
        rw [← hfix]
        exact Or.inr ⟨i, hr, hp, hn', rfl⟩
  have hfM : S.factSet ⊆ M := by
    rw [← hst]
    exact facts_sub_LM M
  exact grow _ _ [] Run.start hfM (fun _ h => by simp at h) rfl

/-- A branch adds one fact at a time to the program's facts. -/
theorem Run.finite (hfacts : S.factSet.Finite) {W : Interp} {used : List Inst} (h : S.Run W used) :
    W.Finite := by
  induction h with
  | start => exact hfacts
  | fire _ _ ih => exact ih.insert _

/-- **Model search finds exactly the stable models** — the finite ones, since a
branch is finite; the program's facts are finitely many (ground facts are). -/
theorem searchModel_iff_stable (hfacts : S.factSet.Finite) {M : Interp} :
    S.SearchModel M ↔ S.Stable M ∧ M.Finite := by
  constructor
  · intro h
    refine ⟨searchModel_stable h, ?_⟩
    obtain ⟨used, hrun, -, -⟩ := h
    exact hrun.finite hfacts
  · rintro ⟨hst, hfin⟩
    exact stable_searchModel hfin hst

/-! ## Restrictions

A restriction is a rule without a head: a body that must not hold. -/

/-- No restriction's body holds in `M`. -/
def Accepts (restrictions : List (List Literal)) (M : Interp) : Prop :=
  ∀ b ∈ restrictions, ∀ ν, ¬ ∀ L ∈ b, L.sat M ν

theorem searchModel_iff_stable_restricted (hfacts : S.factSet.Finite)
    (restrictions : List (List Literal)) {M : Interp} :
    (S.SearchModel M ∧ Accepts restrictions M) ↔ (S.Stable M ∧ M.Finite ∧ Accepts restrictions M) := by
  rw [searchModel_iff_stable hfacts, and_assoc]

end Program


/-! ## Examples -/

/-- `p :- not q. q :- not p.` -/
def choosePQ : Program where
  facts := []
  rules := [⟨⟨"p", []⟩, [.neg ⟨"q", []⟩]⟩, ⟨⟨"q", []⟩, [.neg ⟨"p", []⟩]⟩]

theorem choosePQ_stable_p : choosePQ.Stable {g₀ "p"} := by
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le
    rintro g (⟨f, hf, _⟩ | ⟨i, hr, -, hn, rfl⟩)
    · simp [choosePQ] at hf
    · simp only [choosePQ, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases i with ⟨r, ν⟩
      simp only at hr
      rcases hr with rfl | rfl
      · rfl
      · exact absurd rfl (hn _ (List.mem_singleton_self _))
  · rintro g rfl
    exact Program.head_mem_LM (i := ⟨⟨⟨"p", []⟩, [.neg ⟨"q", []⟩]⟩, fun _ => ""⟩)
      (List.mem_cons_self ..) (fun a ha => by simp at ha)
      (fun a ha => by simp only [List.mem_singleton, Literal.neg.injEq] at ha; subst ha; simp [g₀, Atom.ground])

theorem choosePQ_stable_q : choosePQ.Stable {g₀ "q"} := by
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le
    rintro g (⟨f, hf, _⟩ | ⟨i, hr, -, hn, rfl⟩)
    · simp [choosePQ] at hf
    · simp only [choosePQ, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases i with ⟨r, ν⟩
      simp only at hr
      rcases hr with rfl | rfl
      · exact absurd rfl (hn _ (List.mem_singleton_self _))
      · rfl
  · rintro g rfl
    exact Program.head_mem_LM (i := ⟨⟨⟨"q", []⟩, [.neg ⟨"p", []⟩]⟩, fun _ => ""⟩)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (fun a ha => by simp at ha)
      (fun a ha => by simp only [List.mem_singleton, Literal.neg.injEq] at ha; subst ha; simp [g₀, Atom.ground])

theorem choosePQ_facts : choosePQ.factSet.Finite := by
  convert Set.finite_empty
  ext g
  simp [Program.factSet, choosePQ]

/-- Both are models the search reaches: `{p}` and `{q}`. -/
theorem choosePQ_models : choosePQ.SearchModel {g₀ "p"} ∧ choosePQ.SearchModel {g₀ "q"} :=
  ⟨(Program.searchModel_iff_stable choosePQ_facts).mpr ⟨choosePQ_stable_p, Set.finite_singleton _⟩,
   (Program.searchModel_iff_stable choosePQ_facts).mpr ⟨choosePQ_stable_q, Set.finite_singleton _⟩⟩

/-- `p :- not p.` -/
def liar : Program where
  facts := []
  rules := [⟨⟨"p", []⟩, [.neg ⟨"p", []⟩]⟩]

/-- `p :- not p.` has no stable model, so the search finds no model: every
branch either derives `p` against its own negation or stops short. -/
theorem liar_no_model (M : Interp) : ¬ liar.SearchModel M := by
  intro h
  have hst := Program.searchModel_stable h
  have rule_inst : ∀ i : Program.Inst, i.rule ∈ liar.rules → i.rule = ⟨⟨"p", []⟩, [.neg ⟨"p", []⟩]⟩ := by
    intro i hi; simpa [liar] using hi
  by_cases hp : g₀ "p" ∈ M
  · -- the reduct drops the rule: its least model is empty
    have hLM : liar.LM M ⊆ ∅ := by
      apply OrderHom.lfp_le
      rintro g (⟨f, hf, _⟩ | ⟨i, hr, -, hn, rfl⟩)
      · simp [liar] at hf
      · have := rule_inst i hr
        exact absurd hp (hn ⟨"p", []⟩ (by rw [this]; exact List.mem_singleton_self _))
    rw [hst] at hLM
    exact hLM hp
  · -- the reduct keeps it: its least model holds `p`
    apply hp
    rw [← hst]
    exact Program.head_mem_LM (i := ⟨⟨⟨"p", []⟩, [.neg ⟨"p", []⟩]⟩, fun _ => ""⟩)
      (List.mem_singleton_self _) (fun a ha => by simp at ha)
      (fun a ha => by simp only [List.mem_singleton, Literal.neg.injEq] at ha; subst ha; exact hp)

end DLQ
