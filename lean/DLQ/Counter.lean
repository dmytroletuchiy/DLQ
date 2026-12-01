import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import DLQ.FunctionTerms

/-
# Stage 8. The counter, the minimality principle and Theorem 2.2
# (dissertation §2.4.3, §3.3.2)

A predicate may have an argument of the system type `counter`: the machine,
not the rules, gives it a value, a new number for every fact it derives. Two
derivations of the same atom are then two facts:

  `p("a"). p("b"). p("c").  r(N, X) :- p(X).`  gives  `r(1, "a"), r(2, "b"), r(3, "c")`.

So a fact of a counted predicate is identified by the derivation it came from —
the rule and the facts of its body — and numbered; a fact of a predicate
without counter is its atom, derived once however often it is derived.

The *minimality principle* (§3.3.2): the evaluation never derives a fact twice
in its sequence of steps, `R_h ∩ R_b = ∅` — at step `j` only the differential
`Δ(P₁ × P₂)(j) = P₁(j−1) × ΔP₂ ∪ ΔP₁ × P₂(j−2)` is computed, so each
derivation is made, and numbered, once. Its model is `CHolds`.

Proved:
* Theorem 2.2 (`CProgram.finite_model`): a safe Datalog^c program without
  counting-recursive predicates — recursive predicates with a counter — has a
  finite model under the minimality principle;
* Statement 5 of the autoreferat (`CProgram.naive_diverges`): an evaluation
  that violates the principle, deriving every derivation again at every step,
  does not converge once a counted rule fires — each step numbers the old
  derivations anew;
* the dissertation's example: `r(N, X) :- p(X)` numbers `r(…, "a")`,
  `r(…, "b")`, `r(…, "c")`, has a finite model, and naive evaluation of it never
  stops.

The numbers themselves are any injective numbering of the counted facts of the
(finite) model; the machine gives them in the order it derives the facts.
-/

namespace DLQ

/-! ## Datalog^c -/

/-- A rule; whether its head is counted is a property of the head predicate. -/
structure CRule where
  head : Atom
  body : List Atom
  deriving Repr

structure CProgram where
  facts : List GAtom
  rules : List CRule
  /-- The predicates whose schema has an argument of type counter. -/
  counted : Pred → Bool

/-- A fact as the machine keeps it: an atom, or a counted fact — the rule (its
index), the atom, and the facts of the body it was derived from. -/
inductive CFact where
  | plain (g : GAtom)
  | counted (rule : ℕ) (g : GAtom) (body : List CFact)

def CFact.atom : CFact → GAtom
  | .plain g => g
  | .counted _ g _ => g

namespace CProgram

variable (S : CProgram)

/-- The model under the minimality principle: each derivation made once. -/
inductive CHolds : CFact → Prop
  | fact {g : GAtom} : g ∈ S.facts → CHolds (.plain g)
  | plain {i : ℕ} {r : CRule} (hr : S.rules[i]? = some r) (hc : S.counted r.head.pred = false)
      (ν : Valuation) (cs : List CFact) :
      (∀ c ∈ cs, CHolds c) → cs.map CFact.atom = r.body.map (Atom.ground ν) →
      CHolds (.plain (r.head.ground ν))
  | counted {i : ℕ} {r : CRule} (hr : S.rules[i]? = some r) (hc : S.counted r.head.pred = true)
      (ν : Valuation) (cs : List CFact) :
      (∀ c ∈ cs, CHolds c) → cs.map CFact.atom = r.body.map (Atom.ground ν) →
      CHolds (.counted i (r.head.ground ν) cs)

/-! ## Counting-recursive predicates; safety condition 8 -/

/-- `p` depends on `q` directly: a rule for `p` has `q` in its body. -/
def Edge (q p : Pred) : Prop := ∃ r ∈ S.rules, r.head.pred = p ∧ ∃ a ∈ r.body, a.pred = q

def recursive (p : Pred) : Prop := Relation.TransGen S.Edge p p

/-- Recursive, with a counter in its schema. -/
def countingRecursive (p : Pred) : Prop := S.counted p = true ∧ S.recursive p

/-- Safety condition 8: no counting-recursive predicates. -/
def safe8 : Prop := ∀ p, ¬ S.countingRecursive p

/-- Safety condition 1: every head variable occurs in the body. -/
def safe : Prop := ∀ r ∈ S.rules, ∀ x ∈ r.head.vars, ∃ a ∈ r.body, x ∈ a.vars

/-! ## The atoms of the model lie in `Pred(S) × Const(S)^maxarity` -/

def heads : List Pred := S.rules.map (·.head.pred)

def preds : List Pred := S.facts.map (·.pred) ++ S.heads

def consts : List Const := S.facts.flatMap (·.args) ++ S.rules.flatMap (·.head.consts)

def maxArity : ℕ := (S.facts.map (·.args.length) ++ S.rules.map (·.head.args.length)).foldr max 0

def maxBody : ℕ := (S.rules.map (·.body.length)).foldr max 0

def atomSet : Set GAtom :=
  {g | g.pred ∈ S.preds ∧ g.args.length ≤ S.maxArity ∧ ∀ c ∈ g.args, c ∈ S.consts}

theorem atomSet_finite : S.atomSet.Finite :=
  FProgram.atoms_finite S.preds S.maxArity _ (List.finite_toSet S.consts)

variable {S}

theorem mem_rules {i : ℕ} {r : CRule} (hr : S.rules[i]? = some r) : r ∈ S.rules :=
  List.mem_of_getElem? hr

theorem body_atom {r : CRule} {ν : Valuation} {cs : List CFact}
    (h : cs.map CFact.atom = r.body.map (Atom.ground ν)) {c : CFact} (hc : c ∈ cs) :
    ∃ a ∈ r.body, a.ground ν = c.atom := by
  have : c.atom ∈ r.body.map (Atom.ground ν) := h ▸ List.mem_map_of_mem hc
  exact List.mem_map.mp this

theorem head_atom_mem (hS : S.safe) {i : ℕ} {r : CRule} (hr : S.rules[i]? = some r)
    {ν : Valuation} {cs : List CFact} (hcs : ∀ c ∈ cs, c.atom ∈ S.atomSet)
    (h : cs.map CFact.atom = r.body.map (Atom.ground ν)) : r.head.ground ν ∈ S.atomSet := by
  have hrS := mem_rules hr
  refine ⟨List.mem_append_right _ (List.mem_map_of_mem hrS), ?_, fun c hc => ?_⟩
  · simp only [Atom.ground, List.length_map]
    exact ProgramA.le_foldr_max (List.mem_append_right _ (List.mem_map_of_mem hrS))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    cases t with
    | const c =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hrS, List.mem_filterMap.mpr ⟨_, ht, rfl⟩⟩)
    | var x =>
      obtain ⟨a, ha, hxa⟩ := hS r hrS x (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self _⟩)
      have : a.ground ν ∈ cs.map CFact.atom := h ▸ List.mem_map_of_mem ha
      obtain ⟨c', hc', heq⟩ := List.mem_map.mp this
      have hmem : ν x ∈ c'.atom.args := heq ▸ ProgramA.Atom.mem_ground_args ν hxa
      exact (hcs c' hc').2.2 _ hmem

theorem atom_mem (hS : S.safe) {c : CFact} (h : S.CHolds c) : c.atom ∈ S.atomSet := by
  induction h with
  | fact hg =>
    refine ⟨List.mem_append_left _ (List.mem_map_of_mem hg), ?_, fun c hc => ?_⟩
    · exact ProgramA.le_foldr_max (List.mem_append_left _ (List.mem_map_of_mem hg))
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hg, hc⟩)
  | plain hr _ ν cs _ hmap ih => exact head_atom_mem hS hr ih hmap
  | counted hr _ ν cs _ hmap ih => exact head_atom_mem hS hr ih hmap

/-! ## The rank of a counted predicate -/

variable (S)

/-- The counted head predicates that flow into `p`. -/
def reach (p : Pred) : Set Pred :=
  {q | q ∈ S.heads ∧ S.counted q = true ∧ Relation.ReflTransGen S.Edge q p}

noncomputable def rank (p : Pred) : ℕ := (S.reach p).ncard

theorem reach_finite (p : Pred) : (S.reach p).Finite :=
  (List.finite_toSet S.heads).subset fun _ h => h.1

variable {S}

theorem rank_lt (h8 : S.safe8) {q p : Pred} (he : S.Edge q p) (hp : p ∈ S.heads)
    (hpc : S.counted p = true) : S.rank q < S.rank p := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun w ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.tail he⟩, fun heq => ?_⟩) (S.reach_finite p)
  have hself : p ∈ S.reach p := ⟨hp, hpc, Relation.ReflTransGen.refl⟩
  rw [← heq] at hself
  exact h8 p ⟨hpc, Relation.TransGen.tail' hself.2.2 he⟩

theorem rank_pos {p : Pred} (hp : p ∈ S.heads) (hpc : S.counted p = true) : 0 < S.rank p :=
  (Set.ncard_pos (S.reach_finite p)).mpr ⟨p, hp, hpc, Relation.ReflTransGen.refl⟩

theorem rank_le_card (p : Pred) : S.rank p ≤ {q | q ∈ S.heads}.ncard :=
  Set.ncard_le_ncard (fun _ h => h.1) (List.finite_toSet S.heads)

/-! ## Theorem 2.2 -/

/-- Generic: lists of bounded length over a finite set are finitely many. -/
theorem lists_finite' {α : Type*} (A : Set α) (hA : A.Finite) (m : ℕ) :
    {l : List α | l.length ≤ m ∧ ∀ c ∈ l, c ∈ A}.Finite := by
  have : Finite A := hA.to_subtype
  refine ((List.finite_length_le A m).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hc⟩
  refine ⟨l.pmap Subtype.mk hc, show (l.pmap Subtype.mk hc).length ≤ m by simpa using hl, ?_⟩
  simp [List.map_pmap]

variable (S)

/-- The facts built with counted facts of rank at most `d`. -/
def T : ℕ → Set CFact
  | 0 => CFact.plain '' S.atomSet
  | d + 1 => T d ∪ {c | ∃ i < S.rules.length, ∃ g ∈ S.atomSet, ∃ cs : List CFact,
      cs.length ≤ S.maxBody ∧ (∀ c' ∈ cs, c' ∈ T d) ∧ c = .counted i g cs}

theorem T_finite : ∀ d, (S.T d).Finite
  | 0 => S.atomSet_finite.image _
  | d + 1 => by
    refine (T_finite d).union ((((Set.finite_lt_nat S.rules.length).prod
      (S.atomSet_finite.prod (lists_finite' _ (T_finite d) S.maxBody))).image
        fun x => CFact.counted x.1 x.2.1 x.2.2).subset ?_)
    rintro c ⟨i, hi, g, hg, cs, hl, hcs, rfl⟩
    exact ⟨(i, g, cs), ⟨hi, hg, hl, hcs⟩, rfl⟩

theorem T_mono {d e : ℕ} (h : d ≤ e) : S.T d ⊆ S.T e := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

variable {S}

/-- The rank of a fact: 0 for an atom, the rank of its predicate for a counted fact. -/
noncomputable def crank (S : CProgram) : CFact → ℕ
  | .plain _ => 0
  | .counted _ g _ => S.rank g.pred

theorem counted_pred {i : ℕ} {g : GAtom} {cs : List CFact} (h : S.CHolds (.counted i g cs)) :
    g.pred ∈ S.heads ∧ S.counted g.pred = true := by
  cases h with
  | counted hr hc ν _ _ _ => exact ⟨List.mem_map_of_mem (mem_rules hr), hc⟩

theorem mem_T (hS : S.safe) (h8 : S.safe8) {c : CFact} (h : S.CHolds c) : c ∈ S.T (crank S c) := by
  induction h with
  | fact hg => exact ⟨_, atom_mem hS (CHolds.fact hg), rfl⟩
  | plain hr hc ν cs hcs hmap _ => exact ⟨_, atom_mem hS (CHolds.plain hr hc ν cs hcs hmap), rfl⟩
  | @counted i r hr hc ν cs hcs hmap ih =>
    have hrS := mem_rules hr
    have hp : r.head.pred ∈ S.heads := List.mem_map_of_mem hrS
    obtain ⟨d, hd⟩ : ∃ d, S.rank r.head.pred = d + 1 :=
      ⟨S.rank r.head.pred - 1, by have := rank_pos hp hc; omega⟩
    show CFact.counted i (r.head.ground ν) cs ∈ S.T (S.rank r.head.pred)
    rw [hd]
    refine Or.inr ⟨i, (List.getElem?_eq_some_iff.mp hr).1, _,
      atom_mem hS (CHolds.counted hr hc ν cs hcs hmap), cs, ?_, fun c hc' => ?_, rfl⟩
    · have := congrArg List.length hmap
      simp only [List.length_map] at this
      rw [this]
      exact ProgramA.le_foldr_max (List.mem_map_of_mem hrS)
    · apply S.T_mono _ (ih c hc')
      cases c with
      | plain g => exact Nat.zero_le _
      | counted j g bs =>
        obtain ⟨a, ha, hag⟩ := body_atom hmap hc'
        have he : S.Edge g.pred r.head.pred := ⟨r, hrS, rfl, a, ha, by
          rw [← show (a.ground ν).pred = a.pred from rfl, hag]; rfl⟩
        have := rank_lt h8 he hp hc
        show S.rank g.pred ≤ d
        omega

/-- **Theorem 2.2**: a safe Datalog^c program without counting-recursive
predicates has a finite model under the minimality principle. -/
theorem finite_model (hS : S.safe) (h8 : S.safe8) : {c | S.CHolds c}.Finite := by
  refine (S.T_finite {q | q ∈ S.heads}.ncard).subset fun c hc => ?_
  refine S.T_mono ?_ (mem_T hS h8 hc)
  cases c with
  | plain g => exact Nat.zero_le _
  | counted j g bs => exact rank_le_card _

/-! ## Statement 5: without the minimality principle, no convergence

Naive evaluation makes every derivation again at every step, and the machine
numbers each fact it derives: a counted fact carries the step that numbered it. -/

/-- A fact of naive evaluation: a counted fact records the step that numbered it. -/
inductive NFact where
  | plain (g : GAtom)
  | counted (step : ℕ) (rule : ℕ) (g : GAtom) (body : List NFact)

def NFact.atom : NFact → GAtom
  | .plain g => g
  | .counted _ _ g _ => g

def NFact.step : NFact → ℕ
  | .plain _ => 0
  | .counted s _ _ _ => s

variable (S)

/-- Step `j` of naive evaluation: every derivation over what is there, counted
facts numbered at step `j`. -/
def naiveStep (j : ℕ) (W : Set NFact) : Set NFact :=
  W ∪ {c | ∃ i r ν cs, S.rules[i]? = some r ∧ (∀ c' ∈ cs, c' ∈ W) ∧
    cs.map NFact.atom = r.body.map (Atom.ground ν) ∧
    c = if S.counted r.head.pred then .counted j i (r.head.ground ν) cs else .plain (r.head.ground ν)}

def naive : ℕ → Set NFact
  | 0 => NFact.plain '' {g | g ∈ S.facts}
  | j + 1 => S.naiveStep (j + 1) (naive j)

variable {S}

theorem naive_mono {j k : ℕ} (h : j ≤ k) : S.naive j ⊆ S.naive k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem naive_step_le : ∀ j, ∀ c ∈ S.naive j, c.step ≤ j
  | 0, _, ⟨_, _, rfl⟩ => Nat.zero_le _
  | j + 1, c, hc => by
    rcases hc with hc | ⟨i, r, ν, cs, _, _, _, rfl⟩
    · exact (naive_step_le j c hc).trans (Nat.le_succ j)
    · split <;> simp [NFact.step]

/-- **Statement 5**: once a counted rule has a derivation, naive evaluation never
converges — every later step numbers it again, as a new fact. -/
theorem naive_diverges {k i : ℕ} {r : CRule} (hr : S.rules[i]? = some r)
    (hc : S.counted r.head.pred = true) {ν : Valuation} {cs : List NFact}
    (hcs : ∀ c ∈ cs, c ∈ S.naive k) (hmap : cs.map NFact.atom = r.body.map (Atom.ground ν)) :
    ∀ j, k ≤ j → S.naive (j + 1) ≠ S.naive j := by
  intro j hkj heq
  have hnew : NFact.counted (j + 1) i (r.head.ground ν) cs ∈ S.naive (j + 1) :=
    Or.inr ⟨i, r, ν, cs, hr, fun c h => naive_mono hkj (hcs c h), hmap, by simp [hc]⟩
  rw [heq] at hnew
  have := naive_step_le j _ hnew
  simp [NFact.step] at this

end CProgram

/-! ## The dissertation's example (§2.4.3)

```
p("a"). p("b"). p("c").
r(N, X) :- p(X).          N : counter
```
-/

def rp : CProgram where
  facts := [⟨"p", ["a"]⟩, ⟨"p", ["b"]⟩, ⟨"p", ["c"]⟩]
  rules := [⟨⟨"r", [.var "X"]⟩, [⟨"p", [.var "X"]⟩]⟩]
  counted p := p == "r"

/-- `r(…, x)` for each `p(x)`: the three counted facts `r(1, "a")`, `r(2, "b")`,
`r(3, "c")`. -/
theorem rp_counts (x : String) (hx : x ∈ ["a", "b", "c"]) :
    rp.CHolds (.counted 0 ⟨"r", [x]⟩ [.plain ⟨"p", [x]⟩]) := by
  have := CProgram.CHolds.counted (S := rp) (i := 0) rfl rfl (fun _ => x) [.plain ⟨"p", [x]⟩]
    (fun c hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact CProgram.CHolds.fact (by simp [rp] at hx ⊢; exact hx))
    rfl
  exact this

theorem rp_safe : rp.safe := by
  intro r hr x hx
  simp only [rp, List.mem_singleton] at hr
  subst hr
  exact ⟨_, List.mem_singleton_self _, hx⟩

theorem rp_safe8 : rp.safe8 := by
  have edge : ∀ q p, rp.Edge q p → p = "r" ∧ q = "p" := by
    rintro q p ⟨r, hr, hp, a, ha, hq⟩
    simp only [rp, List.mem_singleton] at hr
    subst hr
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨hp.symm, hq.symm⟩
  rintro p ⟨-, hrec⟩
  obtain ⟨v, hrt, he⟩ := Relation.TransGen.tail'_iff.mp hrec
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨c, -, hc⟩
  · have := edge _ _ he
    exact absurd (this.1.symm.trans this.2) (by decide)
  · exact absurd ((edge _ _ he).2.symm.trans (edge _ _ hc).1) (by decide)

/-- Theorem 2.2 for the example: its model is finite. -/
theorem rp_finite : {c | rp.CHolds c}.Finite := CProgram.finite_model rp_safe rp_safe8

/-- Statement 5 for the example: naive evaluation of it never converges. -/
theorem rp_naive_diverges : ∀ j, 1 ≤ j → rp.naive (j + 1) ≠ rp.naive j :=
  CProgram.naive_diverges (k := 1) (i := 0) (r := ⟨⟨"r", [.var "X"]⟩, [⟨"p", [.var "X"]⟩]⟩)
    rfl rfl (ν := fun _ => "a") (cs := [.plain ⟨"p", ["a"]⟩])
    (fun c hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact Or.inl ⟨_, by simp [rp], rfl⟩)
    rfl

end DLQ
