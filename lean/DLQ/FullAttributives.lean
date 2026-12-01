import DLQ.Stratified

/-
# Stage 5. Full attributives and the reduction T-α (dissertation §2.3.1)

A rule of Datalog^α may carry attributives — quantifier expressions with their
existential quantifiers dropped — nested to any depth:

  `indep(X) :- node(X), ~[indep(Y), arc(X, Y)].`

The variables of an attributive that occur in the conjunctions outside it are
its *external* variables; the others are *internal*, bound by the attributive's
existential quantifier.

Defined here, as §2.3.1 defines them:
* the truth of a rule with attributives in an interpretation: for every ground
  `θ` making the literals true, if there is (is not) a ground `σ`,
  `dom θ ∩ dom σ = ∅`, making the attributive's literals true, the head is true;
* the reduction `T-α`: an attributive `[Lₙ₊₁, …, Lₙ₊ₘ]` with external variables
  `X₁, …, Xₖ` becomes a new predicate, `p(X₁, …, Xₖ) :- Lₙ₊₁, …, Lₙ₊ₘ`, and the
  rule takes `p(X₁, …, Xₖ)` (for `~[..]`, `not p(X₁, …, Xₖ)`) in its place,
  starting from the innermost attributives;
* safety condition 3: an attributive has at least one external variable.

Proved:
* `ProgramA.reduce_Mneg_model` (Corollary 2.1): `M_I(S) = M¬(T-α(S))` is a model
  of `S` with its attributives — the stratified model of the reduced program
  interprets every new predicate exactly as its attributive;
* `output_reduce`: the dissertation's example of a composite attributive
  reduces to exactly the four rules printed in §2.3.1;
* `RuleA.reduce_holds_iff`, `ProgramA.isModel_iff_reduce` (Proposition 2.1, on
  models): in an interpretation where each new predicate holds exactly where
  its attributive does, a rule with attributives is true iff the rule `T-α`
  makes of it is true, and the rules defining the new predicates are true; so
  such an interpretation is a model of `S` iff it is a model of `T-α(S)`.

The anonymous variable `_` is never external: each occurrence is its own
internal variable.
-/

namespace DLQ

/-! ## Syntax -/

/-- An item of a rule's body: an atom, or an attributive `[..]` (`negated`:
`~[..]`) of items. -/
inductive Item where
  | atom (a : Atom)
  | attr (negated : Bool) (body : List Item)
  deriving Repr

/-- A rule of Datalog^α. -/
structure RuleA where
  head : Atom
  body : List Item
  deriving Repr

structure ProgramA where
  facts : List Atom
  rules : List RuleA
  deriving Repr

mutual
/-- All variables of an item, the nested attributives' too. -/
def Item.vars : Item → List Var
  | .atom a => a.vars
  | .attr _ b => Item.varsL b

def Item.varsL : List Item → List Var
  | [] => []
  | i :: is => i.vars ++ Item.varsL is
end

/-- The variables the atoms of a conjunction bind (not those of its
attributives, nor `_`): the external variables of the attributives in it. -/
def plainVars : List Item → List Var
  | [] => []
  | .atom a :: is => a.vars.filter (· ≠ "_") ++ plainVars is
  | .attr _ _ :: is => plainVars is

/-- The external variables of an attributive of body `b` in context `C`, in
the order they first occur. -/
def extVars (C : List Var) (b : List Item) : List Var :=
  ((Item.varsL b).filter (· ∈ C)).eraseDups

/-! ## Truth (§2.3.1)

`Item.sat I C ν i`: item `i` holds in `I` under `ν`, where `C` are the variables
bound outside it. An attributive holds if some `ν'` that agrees with `ν` on `C`
— the `σ` of the dissertation changes only internal variables — makes its body
hold; `~[..]` if none does. -/

mutual
def Item.sat (I : Interp) (C : List Var) (ν : Valuation) : Item → Prop
  | .atom a => a.ground ν ∈ I
  | .attr negated b =>
    let e := ∃ ν' : Valuation, (∀ x ∈ C, ν' x = ν x) ∧ Item.satL I (C ++ plainVars b) ν' b
    if negated then ¬ e else e

def Item.satL (I : Interp) (C : List Var) (ν : Valuation) : List Item → Prop
  | [] => True
  | i :: is => Item.sat I C ν i ∧ Item.satL I C ν is
end

def RuleA.holds (I : Interp) (r : RuleA) : Prop :=
  ∀ ν, Item.satL I (plainVars r.body) ν r.body → r.head.ground ν ∈ I

def IsModelA (S : ProgramA) (I : Interp) : Prop :=
  {g | ∃ f ∈ S.facts, ∃ ν, f.ground ν = g} ⊆ I ∧ ∀ r ∈ S.rules, r.holds I

/-! ### Truth depends only on an item's own variables -/

theorem Atom.ground_congr {ν ν' : Valuation} (a : Atom) (h : ∀ x ∈ a.vars, ν x = ν' x) :
    a.ground ν = a.ground ν' := by
  obtain ⟨p, args⟩ := a
  simp only [Atom.ground, GAtom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t ht
  cases t with
  | const c => rfl
  | var x => exact h x (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self _⟩)

theorem Item.varsL_cons (i : Item) (is : List Item) :
    Item.varsL (i :: is) = i.vars ++ Item.varsL is := rfl

mutual
theorem Item.sat_congr (I : Interp) (C : List Var) {ν ν' : Valuation} :
    ∀ i : Item, (∀ x ∈ i.vars, ν x = ν' x) → (Item.sat I C ν i ↔ Item.sat I C ν' i)
  | .atom a, h => by
    simp only [Item.sat]
    rw [Atom.ground_congr a h]
  | .attr negated b, h => by
    have key : (∃ μ : Valuation, (∀ x ∈ C, μ x = ν x) ∧ Item.satL I (C ++ plainVars b) μ b) ↔
        (∃ μ : Valuation, (∀ x ∈ C, μ x = ν' x) ∧ Item.satL I (C ++ plainVars b) μ b) := by
      have side : ∀ ν₁ ν₂ : Valuation, (∀ x ∈ Item.varsL b, ν₁ x = ν₂ x) →
          (∃ μ : Valuation, (∀ x ∈ C, μ x = ν₁ x) ∧ Item.satL I (C ++ plainVars b) μ b) →
          (∃ μ : Valuation, (∀ x ∈ C, μ x = ν₂ x) ∧ Item.satL I (C ++ plainVars b) μ b) := by
        intro ν₁ ν₂ h12 ⟨μ, hμ, hs⟩
        classical
        refine ⟨fun x => if x ∈ Item.varsL b then μ x else ν₂ x, fun x hx => ?_, ?_⟩
        · by_cases hxb : x ∈ Item.varsL b
          · simp only [hxb, ite_true]
            rw [hμ x hx, h12 x hxb]
          · simp only [hxb, ite_false]
        · refine (Item.satL_congr I _ b fun x hx => ?_).mp hs
          simp only [hx, ite_true]
      exact ⟨side ν ν' h, side ν' ν fun x hx => (h x hx).symm⟩
    cases negated <;> simp only [Item.sat, key]
  termination_by i => sizeOf i

theorem Item.satL_congr (I : Interp) (C : List Var) {ν ν' : Valuation} :
    ∀ is : List Item, (∀ x ∈ Item.varsL is, ν x = ν' x) → (Item.satL I C ν is ↔ Item.satL I C ν' is)
  | [], _ => Iff.rfl
  | i :: is, h => by
    simp only [Item.satL]
    rw [Item.sat_congr I C i fun x hx => h x (by rw [Item.varsL_cons]; exact List.mem_append_left _ hx),
      Item.satL_congr I C is fun x hx => h x (by rw [Item.varsL_cons]; exact List.mem_append_right _ hx)]
  termination_by is => sizeOf is
end

/-! ## The reduction `T-α`

`Item.red base C i n` reduces item `i` in context `C`: an atom stays; an
attributive becomes `p(X₁, …, Xₖ)` (or `not p(…)`) over its external variables,
with `p` named `base` followed by the next number, after its own body has been
reduced — the innermost attributives come first, as in the dissertation. It
returns the literal, the definitions of the new predicates, and the next number. -/

/-- A new predicate and the attributive it stands for. -/
structure AuxDef where
  pred : Pred
  args : List Var
  ctx : List Var
  body : List Item
  rbody : List Literal

/-- The rule defining a new predicate: `p(X₁, …, Xₖ) :- body`. -/
def AuxDef.rule (d : AuxDef) : Rule := ⟨⟨d.pred, d.args.map .var⟩, d.rbody⟩

mutual
def Item.red (base : String) (C : List Var) : Item → ℕ → Literal × List AuxDef × ℕ
  | .atom a, n => (.pos a, [], n)
  | .attr negated b, n =>
    let r := Item.redL base (C ++ plainVars b) b n
    let p := base ++ toString (r.2.2 + 1)
    let X := extVars C b
    let d : AuxDef := ⟨p, X, C, b, r.1⟩
    let a : Atom := ⟨p, X.map .var⟩
    ((if negated then .neg a else .pos a), r.2.1 ++ [d], r.2.2 + 1)

def Item.redL (base : String) (C : List Var) : List Item → ℕ → List Literal × List AuxDef × ℕ
  | [], n => ([], [], n)
  | i :: is, n =>
    let r₁ := Item.red base C i n
    let r₂ := Item.redL base C is r₁.2.2
    (r₁.1 :: r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2)
end

/-- `T-α(R)`: the rule without attributives, and the definitions of the new
predicates; numbering starts after `n`. -/
def RuleA.reduce (base : String) (n : ℕ) (r : RuleA) : Rule × List AuxDef × ℕ :=
  let x := Item.redL base (plainVars r.body) r.body n
  (⟨r.head, x.1⟩, x.2.1, x.2.2)

/-- `T-α(S)`: every rule reduced, the new predicates numbered through the
whole program, their rules first. -/
def ProgramA.reduceRules (base : String) : List RuleA → ℕ → List Rule × List AuxDef
  | [], _ => ([], [])
  | r :: rs, n =>
    let x := r.reduce base n
    let y := ProgramA.reduceRules base rs x.2.2
    (x.2.1.map AuxDef.rule ++ [x.1] ++ y.1, x.2.1 ++ y.2)

def ProgramA.reduce (base : String) (S : ProgramA) : Program :=
  ⟨S.facts, (ProgramA.reduceRules base S.rules 0).1⟩

def ProgramA.auxDefs (base : String) (S : ProgramA) : List AuxDef :=
  (ProgramA.reduceRules base S.rules 0).2

/-! ### The dissertation's example (§2.3.1)

Excluding proper subsets from a set of sets `N` of points `X`:
```
R:  output(N, X) :- result(N, X),
        ~[result(Alt, _), gt(Alt, N),
          ~[result(Alt, _), result(N, Y), ~[result(Alt, Y)]]]
```
is represented by
```
R1   : p1(Alt, Y) :- result(Alt, Y).
R2-α : p2(Alt, N) :- result(Alt, _), result(N, Y), not p1(Alt, Y).
R3-α : p3(N) :- result(Alt, _), gt(Alt, N), not p2(Alt, N).
R-α  : output(N, X) :- result(N, X), not p3(N).
```
-/

def v (x : String) : Term := .var x

def outputRule : RuleA where
  head := ⟨"output", [v "N", v "X"]⟩
  body := [.atom ⟨"result", [v "N", v "X"]⟩,
           .attr true [.atom ⟨"result", [v "Alt", v "_"]⟩, .atom ⟨"gt", [v "Alt", v "N"]⟩,
             .attr true [.atom ⟨"result", [v "Alt", v "_"]⟩, .atom ⟨"result", [v "N", v "Y"]⟩,
               .attr true [.atom ⟨"result", [v "Alt", v "Y"]⟩]]]]

theorem output_reduce :
    (ProgramA.reduce "p" ⟨[], [outputRule]⟩).rules =
      [ ⟨⟨"p1", [v "Alt", v "Y"]⟩, [.pos ⟨"result", [v "Alt", v "Y"]⟩]⟩,
        ⟨⟨"p2", [v "Alt", v "N"]⟩, [.pos ⟨"result", [v "Alt", v "_"]⟩, .pos ⟨"result", [v "N", v "Y"]⟩,
          .neg ⟨"p1", [v "Alt", v "Y"]⟩]⟩,
        ⟨⟨"p3", [v "N"]⟩, [.pos ⟨"result", [v "Alt", v "_"]⟩, .pos ⟨"gt", [v "Alt", v "N"]⟩,
          .neg ⟨"p2", [v "Alt", v "N"]⟩]⟩,
        ⟨⟨"output", [v "N", v "X"]⟩, [.pos ⟨"result", [v "N", v "X"]⟩, .neg ⟨"p3", [v "N"]⟩]⟩ ] := by
  decide

/-! ## Safety condition 3: every attributive has an external variable -/

def AuxDef.safe (d : AuxDef) : Prop := d.args ≠ []

instance (d : AuxDef) : Decidable d.safe := by unfold AuxDef.safe; infer_instance

example : ∀ d ∈ ProgramA.auxDefs "p" ⟨[], [outputRule]⟩, d.safe := by decide

/-! ## Proposition 2.1, on models

`J` *interprets* a new predicate `p` when `p(c̄)` holds in `J` exactly where its
attributive's body holds for external variables `c̄`. -/

def AuxDef.exact (J : Interp) (d : AuxDef) : Prop :=
  ∀ ν : Valuation, (⟨d.pred, d.args.map ν⟩ : GAtom) ∈ J ↔
    ∃ ν' : Valuation, (∀ x ∈ d.args, ν' x = ν x) ∧ Item.satL J (d.ctx ++ plainVars d.body) ν' d.body

theorem Atom.ground_vars (p : Pred) (X : List Var) (ν : Valuation) :
    Atom.ground ν ⟨p, X.map .var⟩ = ⟨p, X.map ν⟩ := by
  simp only [Atom.ground, List.map_map]
  rfl

/-- An attributive holds iff its new predicate does, where `J` interprets it. -/
theorem attr_sat_iff (J : Interp) (C : List Var) (negated : Bool) (b : List Item)
    (d : AuxDef) (hd : d.args = extVars C b) (hc : d.ctx = C) (hb : d.body = b)
    (hJ : d.exact J) (ν : Valuation) :
    Item.sat J C ν (.attr negated b) ↔
      Literal.sat J ν (if negated then .neg ⟨d.pred, d.args.map .var⟩ else .pos ⟨d.pred, d.args.map .var⟩) := by
  have key : (∃ μ : Valuation, (∀ x ∈ C, μ x = ν x) ∧ Item.satL J (C ++ plainVars b) μ b) ↔
      (⟨d.pred, d.args.map ν⟩ : GAtom) ∈ J := by
    rw [hJ ν, hc, hb, hd]
    constructor
    · rintro ⟨μ, hμ, hs⟩
      refine ⟨μ, fun x hx => hμ x ?_, hs⟩
      have := List.mem_eraseDups.mp hx
      exact (List.mem_filter.mp this).2 |> of_decide_eq_true
    · rintro ⟨μ, hμ, hs⟩
      classical
      refine ⟨fun x => if x ∈ Item.varsL b then μ x else ν x, fun x hx => ?_, ?_⟩
      · by_cases hxb : x ∈ Item.varsL b
        · simp only [hxb, ite_true]
          exact hμ x (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hxb, decide_eq_true hx⟩))
        · simp only [hxb, ite_false]
      · refine (Item.satL_congr J _ b fun x hx => ?_).mp hs
        simp only [hx, ite_true]
  cases negated
  · show (∃ μ : Valuation, (∀ x ∈ C, μ x = ν x) ∧ Item.satL J (C ++ plainVars b) μ b) ↔
      Atom.ground ν ⟨d.pred, d.args.map .var⟩ ∈ J
    rw [Atom.ground_vars, key]
  · show ¬ (∃ μ : Valuation, (∀ x ∈ C, μ x = ν x) ∧ Item.satL J (C ++ plainVars b) μ b) ↔
      Atom.ground ν ⟨d.pred, d.args.map .var⟩ ∉ J
    rw [Atom.ground_vars, key]

/-- `T-α` keeps the truth of a conjunction, where `J` interprets the new
predicates. -/
theorem Item.redL_sat (base : String) (J : Interp) (C : List Var) :
    ∀ (is : List Item) (n : ℕ), (∀ d ∈ (Item.redL base C is n).2.1, d.exact J) →
      ∀ ν, (Item.satL J C ν is ↔ ∀ L ∈ (Item.redL base C is n).1, Literal.sat J ν L)
  | [], _, _, _ => by simp [Item.satL, Item.redL]
  | i :: is, n, hJ, ν => by
    have hJ' : ∀ d ∈ (Item.red base C i n).2.1 ++ (Item.redL base C is (Item.red base C i n).2.2).2.1,
        d.exact J := hJ
    have ih := Item.redL_sat base J C is (Item.red base C i n).2.2
      (fun d hd => hJ' d (List.mem_append_right _ hd)) ν
    have hi : Item.sat J C ν i ↔ Literal.sat J ν (Item.red base C i n).1 := by
      cases i with
      | atom a => rfl
      | attr negated b =>
        let d : AuxDef := ⟨base ++ toString ((Item.redL base (C ++ plainVars b) b n).2.2 + 1),
          extVars C b, C, b, (Item.redL base (C ++ plainVars b) b n).1⟩
        have hmem : d ∈ (Item.red base C (.attr negated b) n).2.1 :=
          show d ∈ _ ++ [d] from List.mem_append_right _ (List.mem_singleton_self _)
        exact attr_sat_iff J C negated b d rfl rfl rfl (hJ' d (List.mem_append_left _ hmem)) ν
    show (Item.sat J C ν i ∧ Item.satL J C ν is) ↔
      ∀ L ∈ (Item.red base C i n).1 :: (Item.redL base C is (Item.red base C i n).2.2).1, Literal.sat J ν L
    rw [List.forall_mem_cons, hi, ih]

mutual
/-- The rules defining the new predicates are true, where `J` interprets them. -/
theorem Item.red_aux_hold (base : String) (J : Interp) (C : List Var) :
    ∀ (i : Item) (n : ℕ), (∀ d ∈ (Item.red base C i n).2.1, d.exact J) →
      ∀ d ∈ (Item.red base C i n).2.1, Rule.holds J d.rule
  | .atom _, _, _, d, hd => by simp [Item.red] at hd
  | .attr negated b, n, hJ, d, hd => by
    have hd' : d ∈ (Item.redL base (C ++ plainVars b) b n).2.1 ++ [_] := hd
    rcases List.mem_append.mp hd' with hd | hd
    · exact Item.redL_aux_hold base J _ b n (fun d' hd' => hJ d' (List.mem_append_left _ hd')) d hd
    · rw [List.mem_singleton] at hd
      subst hd
      have hJd := hJ _ (List.mem_append_right _ (List.mem_singleton_self _))
      intro ν hbody
      show Atom.ground ν ⟨_, List.map Term.var (extVars C b)⟩ ∈ J
      rw [Atom.ground_vars]
      refine (hJd ν).mpr ⟨ν, fun _ _ => rfl, ?_⟩
      exact (Item.redL_sat base J _ b n (fun d' hd' => hJ d' (List.mem_append_left _ hd')) ν).mpr hbody
  termination_by i => sizeOf i

theorem Item.redL_aux_hold (base : String) (J : Interp) (C : List Var) :
    ∀ (is : List Item) (n : ℕ), (∀ d ∈ (Item.redL base C is n).2.1, d.exact J) →
      ∀ d ∈ (Item.redL base C is n).2.1, Rule.holds J d.rule
  | [], _, _, d, hd => by simp [Item.redL] at hd
  | i :: is, n, hJ, d, hd => by
    have hd' : d ∈ (Item.red base C i n).2.1 ++ (Item.redL base C is (Item.red base C i n).2.2).2.1 := hd
    have hJ' : ∀ d ∈ (Item.red base C i n).2.1 ++ (Item.redL base C is (Item.red base C i n).2.2).2.1,
        d.exact J := hJ
    rcases List.mem_append.mp hd' with hd | hd
    · exact Item.red_aux_hold base J C i n (fun d' h => hJ' d' (List.mem_append_left _ h)) d hd
    · exact Item.redL_aux_hold base J C is _ (fun d' h => hJ' d' (List.mem_append_right _ h)) d hd
  termination_by is => sizeOf is
end

/-- Proposition 2.1, for a rule: where `J` interprets the new predicates, a rule
with attributives is true iff the rule `T-α` makes of it is true. -/
theorem RuleA.reduce_holds_iff (base : String) (n : ℕ) (r : RuleA) (J : Interp)
    (hJ : ∀ d ∈ (r.reduce base n).2.1, d.exact J) :
    r.holds J ↔ Rule.holds J (r.reduce base n).1 := by
  unfold RuleA.holds Rule.holds
  refine forall_congr' fun ν => ?_
  rw [Item.redL_sat base J _ r.body n hJ ν]
  rfl

theorem RuleA.reduce_aux_hold (base : String) (n : ℕ) (r : RuleA) (J : Interp)
    (hJ : ∀ d ∈ (r.reduce base n).2.1, d.exact J) :
    ∀ d ∈ (r.reduce base n).2.1, Rule.holds J d.rule :=
  Item.redL_aux_hold base J _ r.body n hJ

theorem ProgramA.reduceRules_iff (base : String) (J : Interp) :
    ∀ (rs : List RuleA) (n : ℕ), (∀ d ∈ (ProgramA.reduceRules base rs n).2, d.exact J) →
      ((∀ r ∈ rs, r.holds J) ↔ ∀ r ∈ (ProgramA.reduceRules base rs n).1, Rule.holds J r)
  | [], _, _ => by simp [ProgramA.reduceRules]
  | r :: rs, n, hJ => by
    have hJ' : ∀ d ∈ (r.reduce base n).2.1 ++ (ProgramA.reduceRules base rs (r.reduce base n).2.2).2,
        d.exact J := hJ
    have h₁ := fun d hd => hJ' d (List.mem_append_left _ hd)
    have ih := ProgramA.reduceRules_iff base J rs _ fun d hd => hJ' d (List.mem_append_right _ hd)
    have haux := RuleA.reduce_aux_hold base n r J h₁
    show _ ↔ ∀ x ∈ (r.reduce base n).2.1.map AuxDef.rule ++ [(r.reduce base n).1] ++
      (ProgramA.reduceRules base rs (r.reduce base n).2.2).1, Rule.holds J x
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, ← ih,
      RuleA.reduce_holds_iff base n r J h₁]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨haux, h1, by simp⟩, h2⟩, fun ⟨⟨_, h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩

/-- Proposition 2.1, for a program: where `J` interprets the new predicates,
`J` is a model of `S` iff it is a model of `T-α(S)`. -/
theorem ProgramA.isModel_iff_reduce (base : String) (S : ProgramA) (J : Interp)
    (hJ : ∀ d ∈ S.auxDefs base, d.exact J) :
    IsModelA S J ↔ IsModel (S.reduce base) J := by
  unfold IsModelA IsModel
  rw [ProgramA.reduceRules_iff base J S.rules 0 hJ]
  rfl


/-! ## Corollary 2.1: `M_I(S) = M¬(T-α(S))` is a model of `S`

The stratified model of `T-α(S)` interprets every new predicate: `p(c̄)` is in
it exactly where the attributive holds — because a new predicate has one rule,
the model satisfies that rule, and every atom of the model is supported. So, by
Proposition 2.1, it is a model of `S` with its attributives. The new predicates
must be new: no fact and no other rule may use their names. -/

section Corollary

set_option linter.unusedSectionVars false

variable {P : Program} {M : Interp} {D : List AuxDef}
  (hM : IsModel P M)
  (hsupp : ∀ g ∈ M, g ∈ P.factSet ∨ ∃ r ∈ P.rules, ∃ ν, (∀ L ∈ r.body, L.sat M ν) ∧ r.head.ground ν = g)
  (hD : ∀ d ∈ D, d.rule ∈ P.rules ∧ (∀ g ∈ P.factSet, g.pred ≠ d.pred) ∧
    ∀ r ∈ P.rules, r.head.pred = d.pred → r = d.rule)
include hM hsupp hD

theorem AuxDef.exact_of_supported (d : AuxDef) (hd : d ∈ D)
    (hinner : ∀ ν, Item.satL M (d.ctx ++ plainVars d.body) ν d.body ↔ ∀ L ∈ d.rbody, L.sat M ν) :
    d.exact M := by
  obtain ⟨hdr, hfact, huniq⟩ := hD d hd
  intro ν
  constructor
  · intro hp
    rcases hsupp _ hp with hf | ⟨r, hr, μ, hb, hg⟩
    · exact absurd rfl (hfact _ hf)
    · have hrd := huniq r hr (congrArg GAtom.pred hg)
      subst hrd
      rw [AuxDef.rule, Atom.ground_vars, GAtom.mk.injEq] at hg
      exact ⟨μ, fun x hx => (List.map_inj_left.mp hg.2) x hx, (hinner μ).mpr hb⟩
  · rintro ⟨μ, hμ, hb⟩
    have := hM.2 _ hdr μ ((hinner μ).mp hb)
    rw [AuxDef.rule, Atom.ground_vars] at this
    rwa [List.map_inj_left.mpr hμ] at this

mutual
theorem Item.red_exact (base : String) (C : List Var) :
    ∀ (i : Item) (n : ℕ), (∀ d ∈ (Item.red base C i n).2.1, d ∈ D) →
      ∀ d ∈ (Item.red base C i n).2.1, d.exact M
  | .atom _, _, _, d, hd => by simp [Item.red] at hd
  | .attr negated b, n, hsub, d, hd => by
    have hinner : ∀ d' ∈ (Item.redL base (C ++ plainVars b) b n).2.1, d'.exact M :=
      Item.redL_exact base _ b n fun d' h => hsub d' (List.mem_append_left _ h)
    have hd' : d ∈ (Item.redL base (C ++ plainVars b) b n).2.1 ++ [_] := hd
    rcases List.mem_append.mp hd' with hd | hd
    · exact hinner d hd
    · rw [List.mem_singleton] at hd
      subst hd
      exact AuxDef.exact_of_supported hM hsupp hD _
        (hsub _ (List.mem_append_right _ (List.mem_singleton_self _)))
        (Item.redL_sat base M _ b n hinner)
  termination_by i => sizeOf i

theorem Item.redL_exact (base : String) (C : List Var) :
    ∀ (is : List Item) (n : ℕ), (∀ d ∈ (Item.redL base C is n).2.1, d ∈ D) →
      ∀ d ∈ (Item.redL base C is n).2.1, d.exact M
  | [], _, _, d, hd => by simp [Item.redL] at hd
  | i :: is, n, hsub, d, hd => by
    have hd' : d ∈ (Item.red base C i n).2.1 ++ (Item.redL base C is (Item.red base C i n).2.2).2.1 := hd
    have hsub' : ∀ d ∈ (Item.red base C i n).2.1 ++
        (Item.redL base C is (Item.red base C i n).2.2).2.1, d ∈ D := hsub
    rcases List.mem_append.mp hd' with hd | hd
    · exact Item.red_exact base C i n (fun d' h => hsub' d' (List.mem_append_left _ h)) d hd
    · exact Item.redL_exact base C is _ (fun d' h => hsub' d' (List.mem_append_right _ h)) d hd
  termination_by is => sizeOf is
end

theorem ProgramA.reduceRules_exact (base : String) :
    ∀ (rs : List RuleA) (n : ℕ), (∀ d ∈ (ProgramA.reduceRules base rs n).2, d ∈ D) →
      ∀ d ∈ (ProgramA.reduceRules base rs n).2, d.exact M
  | [], _, _, d, hd => by simp [ProgramA.reduceRules] at hd
  | r :: rs, n, hsub, d, hd => by
    have hd' : d ∈ (r.reduce base n).2.1 ++ (ProgramA.reduceRules base rs (r.reduce base n).2.2).2 := hd
    have hsub' : ∀ d ∈ (r.reduce base n).2.1 ++
        (ProgramA.reduceRules base rs (r.reduce base n).2.2).2, d ∈ D := hsub
    rcases List.mem_append.mp hd' with hd | hd
    · exact Item.redL_exact hM hsupp hD base _ r.body n
        (fun d' h => hsub' d' (List.mem_append_left _ h)) d hd
    · exact ProgramA.reduceRules_exact base rs _
        (fun d' h => hsub' d' (List.mem_append_right _ h)) d hd

end Corollary

/-- The rule of every new predicate is in `T-α(S)`. -/
theorem ProgramA.reduceRules_aux_mem (base : String) :
    ∀ (rs : List RuleA) (n : ℕ), ∀ d ∈ (ProgramA.reduceRules base rs n).2,
      d.rule ∈ (ProgramA.reduceRules base rs n).1
  | [], _, d, hd => by simp [ProgramA.reduceRules] at hd
  | r :: rs, n, d, hd => by
    have hd' : d ∈ (r.reduce base n).2.1 ++ (ProgramA.reduceRules base rs (r.reduce base n).2.2).2 := hd
    show d.rule ∈ (r.reduce base n).2.1.map AuxDef.rule ++ [(r.reduce base n).1] ++
      (ProgramA.reduceRules base rs (r.reduce base n).2.2).1
    rcases List.mem_append.mp hd' with hd | hd
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd))
    · exact List.mem_append_right _ (ProgramA.reduceRules_aux_mem base rs _ d hd)

/-- Corollary 2.1: where `T-α(S)` is stratified and its new predicates are new,
its stratified model `M_I(S) = M¬(T-α(S))` is a model of `S`. -/
theorem ProgramA.reduce_Mneg_model (base : String) (S : ProgramA) (σ : Stratification (S.reduce base))
    (hfresh : ∀ d ∈ S.auxDefs base, (∀ g ∈ (S.reduce base).factSet, g.pred ≠ d.pred) ∧
      ∀ r ∈ (S.reduce base).rules, r.head.pred = d.pred → r = d.rule) :
    IsModelA S ((S.reduce base).Mneg σ.level) := by
  have hM := Program.Stratification.model σ
  have hsupp := fun g hg => Program.Mneg_supported σ.neg_lt (g := g) hg
  have hD : ∀ d ∈ S.auxDefs base, d.rule ∈ (S.reduce base).rules ∧
      (∀ g ∈ (S.reduce base).factSet, g.pred ≠ d.pred) ∧
      ∀ r ∈ (S.reduce base).rules, r.head.pred = d.pred → r = d.rule :=
    fun d hd => ⟨ProgramA.reduceRules_aux_mem base S.rules 0 d hd, hfresh d hd⟩
  have hexact := ProgramA.reduceRules_exact hM hsupp hD base S.rules 0 (fun d hd => hd)
  exact (ProgramA.isModel_iff_reduce base S _ hexact).mpr hM

end DLQ
