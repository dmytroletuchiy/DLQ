/-
# Stage 1. The syntax of pure Datalog (dissertation §2.1)

Terms, atoms, literals, substitutions and their composition, rules, programs,
and the first two safety conditions (§2.2). Everything here is data: the
meaning of a program comes in stage 2.

Lean notes for this stage:
* `inductive` defines a type by its constructors (a term is a variable or a
  constant); `structure` is a record.
* `deriving DecidableEq, Repr` lets Lean compare values (`decide`) and print
  them (`#eval`).
* A `def` computes; a `theorem` proves. `#eval` runs a `def`, `example` states
  something without naming it.
-/

namespace DLQ

/-! ## Alphabets: Var, Const and Pred

The dissertation takes three infinite alphabets of strings. Constants are
untyped here; the typed universe of §2.4.1 comes later. -/

abbrev Var := String
abbrev Const := String
abbrev Pred := String

/-- A term of pure Datalog is a variable or a constant: no function symbols. -/
inductive Term where
  | var (x : Var)
  | const (c : Const)
  deriving DecidableEq, Repr

/-- An atom `p(t₁, …, tₙ)`. -/
structure Atom where
  pred : Pred
  args : List Term
  deriving DecidableEq, Repr

/-- A literal: an atom or its negation. -/
inductive Literal where
  | pos (a : Atom)
  | neg (a : Atom)
  deriving DecidableEq, Repr

/-! ## Ground terms and variables -/

def Term.isGround : Term → Bool
  | .var _ => false
  | .const _ => true

def Term.vars : Term → List Var
  | .var x => [x]
  | .const _ => []

def Atom.isGround (a : Atom) : Bool := a.args.all Term.isGround

def Atom.vars (a : Atom) : List Var := a.args.flatMap Term.vars

def Literal.atom : Literal → Atom
  | .pos a => a
  | .neg a => a

/-! ## Substitutions (§2.1)

A substitution `θ = {X₁/t₁, …, Xₙ/tₙ}` is kept as the list of its pairs.
`find` looks a variable up; `tθ` is `t.subst θ`. -/

abbrev Subst := List (Var × Term)

def Subst.find : Subst → Var → Option Term
  | [], _ => none
  | (y, t) :: θ, x => if y = x then some t else Subst.find θ x

/-- `tθ`: a variable bound by `θ` is replaced, anything else stays. -/
def Term.subst (θ : Subst) : Term → Term
  | .var x => (θ.find x).getD (.var x)
  | .const c => .const c

def Atom.subst (θ : Subst) (a : Atom) : Atom :=
  { a with args := a.args.map (Term.subst θ) }

def Literal.subst (θ : Subst) : Literal → Literal
  | .pos a => .pos (a.subst θ)
  | .neg a => .neg (a.subst θ)

/-- The dissertation's example: `L = ¬p(a, X, Y, b)`, `θ = {X/c, Y/X}`,
`Lθ = ¬p(a, c, X, b)`. -/
example :
    (Literal.neg ⟨"p", [.const "a", .var "X", .var "Y", .const "b"]⟩).subst
        [("X", .const "c"), ("Y", .var "X")]
      = .neg ⟨"p", [.const "a", .const "c", .var "X", .const "b"]⟩ := by
  decide

/-- The variables a substitution binds. -/
def Subst.dom (θ : Subst) : List Var := θ.map Prod.fst

/-- The composition `θσ` (§2.1): `{X₁/t₁σ, …, Xₙ/tₙσ, Y₁/u₁, …, Yₘ/uₘ}` without
the pairs `Yⱼ/uⱼ` whose `Yⱼ` is one of the `Xᵢ`. -/
def Subst.comp (θ σ : Subst) : Subst :=
  θ.map (fun p => (p.1, p.2.subst σ)) ++ σ.filter (fun p => !θ.dom.contains p.1)

/-! ### Composition acts as one substitution after the other

`t(θσ) = (tθ)σ`. The proof needs three facts about `find`, each by induction
on the list. -/

theorem Subst.find_map (θ : Subst) (f : Term → Term) (x : Var) :
    Subst.find (θ.map (fun p => (p.1, f p.2))) x = (θ.find x).map f := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    obtain ⟨y, t⟩ := p
    simp only [List.map, Subst.find]
    split <;> simp_all

theorem Subst.find_append (θ σ : Subst) (x : Var) :
    Subst.find (θ ++ σ) x = (θ.find x).or (σ.find x) := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    obtain ⟨y, t⟩ := p
    simp only [List.cons_append, Subst.find]
    split <;> simp_all

theorem Subst.find_eq_none (θ : Subst) (x : Var) :
    θ.find x = none ↔ x ∉ θ.dom := by
  induction θ with
  | nil => simp [Subst.find, Subst.dom]
  | cons p θ ih =>
    obtain ⟨y, t⟩ := p
    simp only [Subst.find, Subst.dom, List.map_cons, List.mem_cons] at *
    split <;> simp_all [eq_comm]

theorem Subst.find_filter_not_dom (θ σ : Subst) (x : Var) (hx : x ∉ θ.dom) :
    Subst.find (σ.filter (fun p => !θ.dom.contains p.1)) x = σ.find x := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨y, u⟩ := p
    by_cases hy : y ∈ θ.dom
    · have hne : y ≠ x := fun h => hx (h ▸ hy)
      simp_all [List.filter, Subst.find]
    · simp_all [List.filter, Subst.find]

theorem Term.subst_comp (θ σ : Subst) (t : Term) :
    t.subst (θ.comp σ) = (t.subst θ).subst σ := by
  cases t with
  | const c => rfl
  | var x =>
    show ((θ.comp σ).find x).getD (.var x) = ((θ.find x).getD (.var x)).subst σ
    rw [Subst.comp, Subst.find_append, Subst.find_map]
    cases h : θ.find x with
    | some t => rfl
    | none =>
      rw [Subst.find_filter_not_dom θ σ x ((Subst.find_eq_none θ x).mp h)]
      rfl

/-! ## Rules, goals and programs (§2.1)

A rule `L₀ :- L₁, …, Lₙ` has one positive head and a body of literals; a
restriction is a rule without a head (§2.1, end); a fact is a ground atom. -/

structure Rule where
  head : Atom
  body : List Literal
  deriving DecidableEq, Repr

structure Program where
  facts : List Atom
  rules : List Rule
  deriving Repr

/-- The intensional predicates: those some rule defines. -/
def Program.ipred (S : Program) : List Pred := S.rules.map (·.head.pred)

/-! ## Safety conditions 1 and 2 (§2.2)

1. Every variable of a rule's head occurs in its body (in a positive literal:
   the condition that keeps the model finite).
2. A rule's head predicate is intensional: no fact of the program defines it. -/

def Rule.positiveVars (r : Rule) : List Var :=
  r.body.flatMap fun
    | .pos a => a.vars
    | .neg _ => []

def Rule.safe (r : Rule) : Prop := ∀ x ∈ r.head.vars, x ∈ r.positiveVars

instance (r : Rule) : Decidable r.safe := by unfold Rule.safe; infer_instance

def Program.safe (S : Program) : Prop :=
  (∀ r ∈ S.rules, r.safe) ∧ (∀ f ∈ S.facts, f.pred ∉ S.ipred) ∧ (∀ f ∈ S.facts, f.isGround)

instance (S : Program) : Decidable S.safe := by unfold Program.safe; infer_instance

/-! ### The dissertation's example: brothers (§2.2)

```
father(alexander, dmitriy).
father(alexander, valentin).
brother(X, Y) :- father(Z, X), father(Z, Y), X ≠ Y.
```
`≠` is a built-in predicate (§2.4.1); here it is the atom `ne(X, Y)`. -/

def brothers : Program where
  facts := [⟨"father", [.const "alexander", .const "dmitriy"]⟩,
            ⟨"father", [.const "alexander", .const "valentin"]⟩]
  rules := [{ head := ⟨"brother", [.var "X", .var "Y"]⟩
              body := [.pos ⟨"father", [.var "Z", .var "X"]⟩,
                       .pos ⟨"father", [.var "Z", .var "Y"]⟩,
                       .pos ⟨"ne", [.var "X", .var "Y"]⟩] }]

example : brothers.safe := by decide

/-- A rule whose head variable `Y` the body never binds is unsafe. -/
example : ¬ (Rule.mk ⟨"q", [.var "X", .var "Y"]⟩ [.pos ⟨"p", [.var "X"]⟩]).safe := by decide

end DLQ
