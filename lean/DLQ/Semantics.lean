import Mathlib.Data.Set.Insert
import DLQ.Syntax

/-
# Stage 2. Herbrand interpretations and models (dissertation §2.2)

A Herbrand interpretation is a set of ground atoms: those it makes true. A
ground literal holds in it, a rule holds in it, and a program has it as a
model, exactly as §2.2 defines them.

Lean notes for this stage:
* `Set α` is Mathlib's type of sets; `x ∈ I`, `I ⊆ J`, `I ∩ J`, `⋂₀ 𝓘` are the
  usual notations. A set is a predicate, so `{g | P g}` is a set.
* `Prop` is the type of statements. `∀ ν, … → …` is a statement; proving it is
  writing a function (`intro ν h`).
* `constructor` splits `A ∧ B` into two goals; `rintro ⟨x, hx⟩` takes an `∃`
  or `∧` apart as it introduces it.
-/

namespace DLQ

/-! ## Ground atoms and ground substitutions

A ground atom has constants for arguments. A ground substitution for a rule
gives each of its variables a constant; we take it as a function `ν` from all
variables, of which a rule only reads its own. -/

structure GAtom where
  pred : Pred
  args : List Const
  deriving DecidableEq, Repr

abbrev Valuation := Var → Const

def Term.eval (ν : Valuation) : Term → Const
  | .var x => ν x
  | .const c => c

/-- `aθ` for a ground substitution `θ`. -/
def Atom.ground (ν : Valuation) (a : Atom) : GAtom := ⟨a.pred, a.args.map (Term.eval ν)⟩

/-! ## Interpretations and truth (§2.2)

1. A ground positive fact `G` is true in `ℑ` iff `G ∈ ℑ`; a negative one iff
   `|G| ∉ ℑ`.
2. A rule `L₀ :- L₁, …, Lₙ` is true in `ℑ` iff for every ground substitution
   `θ` under which every `Lᵢθ` is satisfied in `ℑ`, `L₀θ ∈ ℑ`. -/

/-- A Herbrand interpretation: the ground atoms it makes true, `ℑ ⊆ HB`. -/
abbrev Interp := Set GAtom

def Literal.sat (I : Interp) (ν : Valuation) : Literal → Prop
  | .pos a => a.ground ν ∈ I
  | .neg a => a.ground ν ∉ I

def Rule.holds (I : Interp) (r : Rule) : Prop :=
  ∀ ν : Valuation, (∀ L ∈ r.body, L.sat I ν) → r.head.ground ν ∈ I

/-- The facts of `S`, as ground atoms. -/
def Program.factSet (S : Program) : Interp := {g | ∃ f ∈ S.facts, ∃ ν, f.ground ν = g}

/-- `ℑ` is a (Herbrand) model of `S`: its facts and its rules are true in `ℑ`. -/
def IsModel (S : Program) (I : Interp) : Prop :=
  S.factSet ⊆ I ∧ ∀ r ∈ S.rules, r.holds I

/-- `S ⊨ G`: `G` is true in every model of `S`. -/
def Entails (S : Program) (g : GAtom) : Prop := ∀ I, IsModel S I → g ∈ I

/-! ## The dissertation's example (§2.2)

```
p(a).
q(X) :- p(X).
```
`ℑ₁ = {p(a), q(a)}` and `ℑ₂ = {p(a), q(a), q(b)}` are models; `ℑ₁` is minimal.
(Minimality is proved in `DLQ/Fixpoint.lean`, from the least model.) -/

def pq : Program where
  facts := [⟨"p", [.const "a"]⟩]
  rules := [{ head := ⟨"q", [.var "X"]⟩, body := [.pos ⟨"p", [.var "X"]⟩] }]

/-- A ground atom of one argument. -/
def g₁ (p c : String) : GAtom := ⟨p, [c]⟩

def I₁ : Interp := {g₁ "p" "a", g₁ "q" "a"}
def I₂ : Interp := {g₁ "p" "a", g₁ "q" "a", g₁ "q" "b"}

theorem I₁_model : IsModel pq I₁ := by
  constructor
  · rintro _ ⟨f, hf, ν, rfl⟩
    simp only [pq, List.mem_singleton] at hf
    subst hf
    simp [Atom.ground, Term.eval, I₁, g₁]
  · intro r hr ν hbody
    simp only [pq, List.mem_singleton] at hr
    subst hr
    have hp := hbody _ (List.mem_singleton_self _)
    simp [Literal.sat, Atom.ground, Term.eval, I₁, g₁] at hp ⊢
    exact hp

end DLQ
