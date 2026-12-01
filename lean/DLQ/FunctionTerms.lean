import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import DLQ.PartialAttributives

/-
# Stage 7b. Built-in predicates, function terms and Theorem 2.1 (dissertation §2.4.1–2.4.2)

A rule's head may hold *function terms* `f(t₁, …, tₙ)`, whose values the
machine computes; its body may hold *built-in* predicates (`eq`, `lt`, …) that
the machine decides and that store nothing.

Safety conditions:
* 1 and 6: every variable of the head, the variables of its function terms
  among them, is bound by an atom of the program's own predicates in the body;
* 5: so is every variable of a built-in predicate (`FRule.builtinsBound`);
* 7: no function term stands in the head at a *recursive* argument position.

An argument position `(p, i)` *depends* on `(q, j)` when a rule for `p` has at
`i` a head term holding the variable that an atom `q` of its body holds at `j`;
a position is *recursive* when it depends on itself, through any chain.

Theorem 2.1: a typed Datalog program can be unsafe because of function terms
only if it uses them in the heads at recursive argument positions. Proved here
in the contrapositive (`FProgram.finite_model`): under conditions 1, 6 and 7
the facts the program derives form a finite set. Condition 7 cannot be dropped:
`nat(0). nat(succ(X)) :- nat(X).` derives infinitely many facts
(`nat_infinite`).

The proof ranks each argument position by the function positions that flow
into it. Along a dependency the rank never falls, and through a function term
it rises — else that function position would be recursive. So a value at a
position of rank `d` is built with at most `d` nested function applications
from the program's constants, and there are finitely many such values.

Here function terms are flat, `f(t₁, …, tₙ)` with variables and constants for
arguments, and stand in heads (a function term in a body keeps a model finite,
case 1 of the dissertation's proof). How the machine computes functions and
built-ins is a parameter.
-/

namespace DLQ

/-! ## Syntax and derivation -/

/-- A head term: a variable, a constant, or a function term. -/
inductive HTerm where
  | var (x : Var)
  | const (c : Const)
  | app (f : String) (args : List Term)
  deriving Repr

def HTerm.vars : HTerm → List Var
  | .var x => [x]
  | .const _ => []
  | .app _ ts => ts.flatMap Term.vars

def HTerm.eval (fn : String → List Const → Const) (ν : Valuation) : HTerm → Const
  | .var x => ν x
  | .const c => c
  | .app f ts => fn f (ts.map (Term.eval ν))

/-- A rule: head `p(t₁, …, tₙ)`, atoms of the program's own predicates, and
built-in predicates. -/
structure FRule where
  head : Pred
  hargs : List HTerm
  body : List Atom
  builtins : List Atom
  deriving Repr

structure FProgram where
  facts : List GAtom
  rules : List FRule
  deriving Repr

/-- What the program derives, the machine computing the functions `fn` and
deciding the built-ins `bi`. -/
inductive FDerives (fn : String → List Const → Const) (bi : Pred → List Const → Prop)
    (S : FProgram) : GAtom → Prop
  | fact {g : GAtom} : g ∈ S.facts → FDerives fn bi S g
  | rule {r : FRule} (ν : Valuation) : r ∈ S.rules →
      (∀ a ∈ r.body, FDerives fn bi S (a.ground ν)) →
      (∀ b ∈ r.builtins, bi b.pred (b.ground ν).args) →
      FDerives fn bi S ⟨r.head, r.hargs.map (HTerm.eval fn ν)⟩

/-! ## Safety conditions 1, 5, 6 -/

/-- `x` is bound by an atom of the body. -/
def FRule.binds (r : FRule) (x : Var) : Prop := ∃ a ∈ r.body, ∃ j : ℕ, a.args[j]? = some (.var x)

/-- Conditions 1 and 6: the head's variables, those of its function terms too. -/
def FRule.safe (r : FRule) : Prop := ∀ t ∈ r.hargs, ∀ x ∈ t.vars, r.binds x

/-- Condition 5: the variables of the built-in predicates. -/
def FRule.builtinsBound (r : FRule) : Prop := ∀ b ∈ r.builtins, ∀ x ∈ b.vars, r.binds x

def FProgram.safe (S : FProgram) : Prop := ∀ r ∈ S.rules, r.safe

/-! ## Dependencies between argument positions; condition 7 -/

abbrev Pos := Pred × ℕ

namespace FProgram

variable (S : FProgram)

/-- `u` depends on `v` directly: a rule for `u.1` has at `u.2` a head term
holding the variable that an atom `v.1` of its body holds at `v.2`. -/
def Edge (v u : Pos) : Prop :=
  ∃ r ∈ S.rules, r.head = u.1 ∧ ∃ t, r.hargs[u.2]? = some t ∧
    ∃ a ∈ r.body, a.pred = v.1 ∧ ∃ x, a.args[v.2]? = some (.var x) ∧ x ∈ t.vars

/-- A head position holding a function term. -/
def funPos (u : Pos) : Prop :=
  ∃ r ∈ S.rules, r.head = u.1 ∧ ∃ f ts, r.hargs[u.2]? = some (.app f ts)

/-- A recursive argument position depends on itself. -/
def recursive (u : Pos) : Prop := Relation.TransGen S.Edge u u

/-- Condition 7: no function term at a recursive argument position. -/
def safe7 : Prop := ∀ u, S.funPos u → ¬ S.recursive u

/-! ## The rank of a position -/

/-- The function positions that flow into `u`. -/
def reach (u : Pos) : Set Pos := {w | S.funPos w ∧ Relation.ReflTransGen S.Edge w u}

noncomputable def rank (u : Pos) : ℕ := (S.reach u).ncard

def funPosSet : Set Pos := {u | S.funPos u}

theorem funPosSet_finite : S.funPosSet.Finite := by
  refine (List.finite_toSet (S.rules.flatMap fun r =>
    (List.range r.hargs.length).map fun i => (r.head, i))).subset ?_
  rintro ⟨p, i⟩ ⟨r, hr, hp, f, ts, hi⟩
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, by simp [hp]⟩⟩

theorem reach_finite (u : Pos) : (S.reach u).Finite := S.funPosSet_finite.subset fun _ hw => hw.1

theorem reach_sub {v u : Pos} (h : S.Edge v u) : S.reach v ⊆ S.reach u :=
  fun _ ⟨hw, hr⟩ => ⟨hw, hr.tail h⟩

theorem rank_le {v u : Pos} (h : S.Edge v u) : S.rank v ≤ S.rank u :=
  Set.ncard_le_ncard (S.reach_sub h) (S.reach_finite u)

/-- Through a function term the rank rises: else the function position would
depend on itself. -/
theorem rank_lt (h7 : S.safe7) {v u : Pos} (h : S.Edge v u) (hu : S.funPos u) :
    S.rank v < S.rank u := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨S.reach_sub h, fun heq => ?_⟩)
    (S.reach_finite u)
  have hself : u ∈ S.reach u := ⟨hu, Relation.ReflTransGen.refl⟩
  rw [← heq] at hself
  exact h7 u hu (Relation.TransGen.tail' hself.2 h)

theorem rank_pos {u : Pos} (hu : S.funPos u) : 0 < S.rank u :=
  (Set.ncard_pos (S.reach_finite u)).mpr ⟨u, hu, Relation.ReflTransGen.refl⟩

theorem rank_le_card (u : Pos) : S.rank u ≤ S.funPosSet.ncard :=
  Set.ncard_le_ncard (fun _ hw => hw.1) S.funPosSet_finite

/-! ## The values at each rank -/

def _root_.DLQ.HTerm.consts : HTerm → List Const
  | .var _ => []
  | .const c => [c]
  | .app _ ts => ts.filterMap fun
    | .const c => some c
    | .var _ => none

/-- The constants of the program: of its facts and of its heads. -/
def consts : List Const := S.facts.flatMap (·.args) ++ S.rules.flatMap fun r => r.hargs.flatMap HTerm.consts

def fnames : List String := S.rules.flatMap fun r => r.hargs.filterMap fun
  | .app f _ => some f
  | _ => none

def maxArgs : ℕ := (S.rules.flatMap fun r => r.hargs.map fun
  | .app _ ts => ts.length
  | _ => 0).foldr max 0

/-- The values built with at most `d` nested function applications. -/
def V (fn : String → List Const → Const) : ℕ → Set Const
  | 0 => {c | c ∈ S.consts}
  | d + 1 => V fn d ∪ {c | ∃ f ∈ S.fnames, ∃ cs : List Const, cs.length ≤ S.maxArgs ∧
      (∀ c' ∈ cs, c' ∈ V fn d) ∧ fn f cs = c}

theorem lists_finite (A : Set Const) (hA : A.Finite) (m : ℕ) :
    {l : List Const | l.length ≤ m ∧ ∀ c ∈ l, c ∈ A}.Finite := by
  have : Finite A := hA.to_subtype
  refine ((List.finite_length_le A m).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hc⟩
  refine ⟨l.pmap Subtype.mk hc, show (l.pmap Subtype.mk hc).length ≤ m by simpa using hl, ?_⟩
  simp [List.map_pmap]

theorem atoms_finite (P : List Pred) (m : ℕ) (A : Set Const) (hA : A.Finite) :
    {g : GAtom | g.pred ∈ P ∧ g.args.length ≤ m ∧ ∀ c ∈ g.args, c ∈ A}.Finite := by
  refine (((List.finite_toSet P).prod (lists_finite A hA m)).image
    fun p => (⟨p.1, p.2⟩ : GAtom)).subset ?_
  rintro ⟨p, args⟩ ⟨hp, hl, hc⟩
  exact ⟨(p, args), ⟨hp, hl, hc⟩, rfl⟩

variable (fn : String → List Const → Const)

theorem V_finite : ∀ d, (S.V fn d).Finite
  | 0 => List.finite_toSet _
  | d + 1 => by
    refine (V_finite d).union ((((List.finite_toSet S.fnames).prod
      (lists_finite _ (V_finite d) S.maxArgs)).image fun p => fn p.1 p.2).subset ?_)
    rintro c ⟨f, hf, cs, hl, hcs, rfl⟩
    exact ⟨(f, cs), ⟨hf, hl, hcs⟩, rfl⟩

theorem V_mono {d e : ℕ} (h : d ≤ e) : S.V fn d ⊆ S.V fn e := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem consts_V (d : ℕ) {c : Const} (h : c ∈ S.consts) : c ∈ S.V fn d :=
  S.V_mono fn (Nat.zero_le d) h

/-! ## Theorem 2.1 -/

variable {S fn} {bi : Pred → List Const → Prop}

theorem ground_get {a : Atom} {ν : Valuation} {j : ℕ} {x : Var} (h : a.args[j]? = some (.var x)) :
    (a.ground ν).args[j]? = some (ν x) := by
  simp [Atom.ground, h, Term.eval]

/-- A value at position `(p, i)` of a derived fact is built with at most
`rank (p, i)` nested function applications. -/
theorem derives_values (hS : S.safe) (h7 : S.safe7) {g : GAtom} (h : FDerives fn bi S g) :
    ∀ i c, g.args[i]? = some c → c ∈ S.V fn (S.rank (g.pred, i)) := by
  induction h with
  | fact hg =>
    intro i c hc
    exact S.consts_V fn _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, hg, List.mem_of_getElem? hc⟩))
  | @rule r ν hr _ _ ih =>
    intro i c hc
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    have htm : t ∈ r.hargs := List.mem_of_getElem? ht
    -- a variable of the head term is bound by an atom of the body, along an edge
    have bound : ∀ x ∈ t.vars, ∃ v, S.Edge v (r.head, i) ∧ ν x ∈ S.V fn (S.rank v) := by
      intro x hx
      obtain ⟨a, ha, j, haj⟩ := hS r hr t htm x hx
      exact ⟨(a.pred, j), ⟨r, hr, rfl, t, ht, a, ha, rfl, x, haj, hx⟩,
        ih a ha j (ν x) (ground_get haj)⟩
    cases t with
    | var x =>
      obtain ⟨v, he, hv⟩ := bound x (List.mem_singleton_self _)
      exact S.V_mono fn (S.rank_le he) hv
    | const c =>
      exact S.consts_V fn _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨_, htm, List.mem_singleton_self _⟩⟩))
    | app f ts =>
      have hu : S.funPos (r.head, i) := ⟨r, hr, rfl, f, ts, ht⟩
      obtain ⟨d, hd⟩ : ∃ d, S.rank (r.head, i) = d + 1 :=
        ⟨S.rank (r.head, i) - 1, by have := S.rank_pos hu; omega⟩
      show fn f (ts.map (Term.eval ν)) ∈ S.V fn (S.rank (r.head, i))
      rw [hd]
      refine Or.inr ⟨f, List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨_, htm, rfl⟩⟩,
        ts.map (Term.eval ν), ?_, ?_, rfl⟩
      · rw [List.length_map]
        exact ProgramA.le_foldr_max (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, htm, rfl⟩⟩)
      · intro c' hc'
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hc'
        cases t' with
        | const c =>
          exact S.consts_V fn d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr,
            List.mem_flatMap.mpr ⟨_, htm, List.mem_filterMap.mpr ⟨_, ht', rfl⟩⟩⟩))
        | var x =>
          obtain ⟨v, he, hv⟩ := bound x (List.mem_flatMap.mpr ⟨_, ht', List.mem_singleton_self _⟩)
          have := S.rank_lt h7 he hu
          exact S.V_mono fn (by omega) hv

def preds : List Pred := S.facts.map (·.pred) ++ S.rules.map (·.head)

def maxArity : ℕ := (S.facts.map (·.args.length) ++ S.rules.map (·.hargs.length)).foldr max 0

/-- **Theorem 2.1**, in the contrapositive: a program that keeps safety
conditions 1, 6 and 7 derives finitely many facts, whatever functions the
machine computes and whatever built-ins it decides. -/
theorem finite_model (hS : S.safe) (h7 : S.safe7) : {g | FDerives fn bi S g}.Finite := by
  refine (atoms_finite S.preds S.maxArity _ (S.V_finite fn S.funPosSet.ncard)).subset ?_
  intro g hg
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · cases hg with
    | fact hf => exact List.mem_append_left _ (List.mem_map_of_mem hf)
    | rule ν hr _ _ => exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · cases hg with
    | fact hf => exact ProgramA.le_foldr_max (List.mem_append_left _ (List.mem_map_of_mem hf))
    | rule ν hr _ _ =>
      rw [List.length_map]
      exact ProgramA.le_foldr_max (List.mem_append_right _ (List.mem_map_of_mem hr))
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    exact S.V_mono fn (S.rank_le_card _) (derives_values hS h7 hg i c hi)

end FProgram

/-! ## Condition 7 cannot be dropped

```
nat(0).
nat(succ(X)) :- nat(X).
```
The head position of `nat` holds a function term and depends on itself. With
`succ` adding a stroke, the program derives `nat(0)`, `nat(0|)`, `nat(0||)`, …
-/

def natProg : FProgram where
  facts := [⟨"nat", ["0"]⟩]
  rules := [⟨"nat", [.app "succ" [.var "X"]], [⟨"nat", [.var "X"]⟩], []⟩]

def succFn (_ : String) (cs : List Const) : Const := cs.headD "" ++ "|"

theorem natProg_not_safe7 : ¬ natProg.safe7 := by
  intro h7
  apply h7 ("nat", 0) ⟨_, List.mem_singleton_self _, rfl, "succ", [.var "X"], rfl⟩
  exact Relation.TransGen.single ⟨_, List.mem_singleton_self _, rfl, _, rfl,
    _, List.mem_singleton_self _, rfl, "X", rfl, by simp [HTerm.vars, Term.vars]⟩

/-- The `n`-th numeral: `0` and `n` strokes. -/
def numeral : ℕ → Const
  | 0 => "0"
  | n + 1 => numeral n ++ "|"

theorem numeral_length (n : ℕ) : (numeral n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral, String.length_append, ih]; rfl

theorem nat_infinite : ¬ {g | FDerives succFn (fun _ _ => True) natProg g}.Finite := by
  have hder : ∀ n, FDerives succFn (fun _ _ => True) natProg ⟨"nat", [numeral n]⟩ := by
    intro n
    induction n with
    | zero => exact FDerives.fact (List.mem_singleton_self _)
    | succ n ih =>
      have := FDerives.rule (fn := succFn) (bi := fun _ _ => True) (S := natProg)
        (fun _ => numeral n) (List.mem_singleton_self _)
        (fun a ha => by
          simp only [List.mem_singleton] at ha
          subst ha
          exact ih)
        (fun _ hb => by simp at hb)
      exact this
  refine Set.infinite_of_injective_forall_mem (f := fun n => (⟨"nat", [numeral n]⟩ : GAtom))
    (fun m n h => ?_) hder
  have := congrArg (fun g : GAtom => (g.args.headD "").length) h
  simpa [numeral_length] using this

end DLQ
