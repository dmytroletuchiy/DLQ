import Mathlib.Data.List.Forall2
import DLQ.Fixpoint

/-
# Stage 7a. Typed Datalog (dissertation §2.4.1)

Four types of data — string, integer, real, date — and the schema of a
predicate, `p(arg₁ : T₁, …, argₙ : Tₙ)`. Types are *consistent* (coercible)
when they are equal or the first one fits in the second: `date ⊆ string`,
`integer ⊆ real`. Consistency is not commutative: an integer may stand where a
real is expected, not the other way round.

Safety condition 4 asks that the types of a program be consistent, checked
before it is evaluated. Proved here (`Program.M_conforms`): in a program whose
facts fit their schemas and whose rules pass the check, every fact of the model
fits the schema of its predicate — type-correct programs are computed by the
usual, sound and complete, inference, and never produce an ill-typed fact.

How constants are typed (§2.4.1 types them by their spelling: quotes, a
decimal point) is a parameter, `typeOf`, and so are the schemas.
-/

namespace DLQ

/-! ## Types and their consistency -/

inductive Ty where
  | string
  | integer
  | real
  | date
  deriving DecidableEq, Repr

/-- `T₁ ⊆ T₂`: a value of `T₁` may stand where a `T₂` is expected. -/
def Ty.le (a b : Ty) : Prop := a = b ∨ (a = .date ∧ b = .string) ∨ (a = .integer ∧ b = .real)

instance : DecidableRel Ty.le := fun a b => by unfold Ty.le; infer_instance

theorem Ty.le_refl (a : Ty) : a.le a := Or.inl rfl

theorem Ty.le_trans {a b c : Ty} : a.le b → b.le c → a.le c := by
  cases a <;> cases b <;> cases c <;> decide

theorem Ty.le_antisymm {a b : Ty} : a.le b → b.le a → a = b := by
  cases a <;> cases b <;> decide

/-- Consistency is not commutative (§2.4.1). -/
theorem Ty.not_comm : Ty.le .integer .real ∧ ¬ Ty.le .real .integer := by decide

/-! ## Schemas and well-typed programs -/

variable (typeOf : Const → Ty) (schema : Pred → List Ty)

/-- A ground atom fits its predicate's schema: one argument per type, each of a
consistent type. -/
def Conforms (g : GAtom) : Prop :=
  List.Forall₂ (fun c T => (typeOf c).le T) g.args (schema g.pred)

/-- A head term fits a type `T`: a constant of a consistent type, or a variable
that some positive atom of the body holds at a position of a consistent type. -/
def HeadTermOK (r : Rule) (t : Term) (T : Ty) : Prop :=
  match t with
  | .const c => (typeOf c).le T
  | .var x => ∃ a, Literal.pos a ∈ r.body ∧ ∃ T', (Term.var x, T') ∈ List.zip a.args (schema a.pred) ∧ T'.le T

/-- Safety condition 4 for a rule: its head fits the schema of its predicate. -/
def Rule.welltyped (r : Rule) : Prop :=
  List.Forall₂ (HeadTermOK typeOf schema r) r.head.args (schema r.head.pred)

def Program.welltyped (S : Program) : Prop :=
  (∀ f ∈ S.facts, ∀ ν, Conforms typeOf schema (f.ground ν)) ∧ ∀ r ∈ S.rules, r.welltyped typeOf schema

variable {typeOf schema}

/-- A variable held by a fitting atom takes a value of the position's type. -/
theorem conforms_var {a : Atom} {ν : Valuation} (h : Conforms typeOf schema (a.ground ν))
    {x : Var} {T : Ty} (hx : (Term.var x, T) ∈ List.zip a.args (schema a.pred)) :
    (typeOf (ν x)).le T := by
  have hmem : (ν x, T) ∈ List.zip (a.args.map (Term.eval ν)) (schema a.pred) := by
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨_, hx, rfl⟩
  exact (List.forall₂_iff_zip.mp h).2 hmem

/-- Every derived fact fits its schema. -/
theorem Program.derives_conforms {S : Program} (hS : S.welltyped typeOf schema) {g : GAtom}
    (h : Derives S g) : Conforms typeOf schema g := by
  induction h with
  | fact ν hf => exact hS.1 _ hf ν
  | rule ν hr _ ih =>
    show List.Forall₂ _ (_ : List Const) _
    simp only [Atom.ground]
    rw [List.forall₂_map_left_iff]
    refine (hS.2 _ hr).imp fun t T ht => ?_
    cases t with
    | const c => exact ht
    | var x =>
      obtain ⟨a, ha, T', hx, hle⟩ := ht
      exact Ty.le_trans (conforms_var (ih a ha) hx) hle

/-- Safety condition 4 at work: every fact of the model of a well-typed program
fits its schema. -/
theorem Program.M_conforms {S : Program} (hpos : S.positive) (hS : S.welltyped typeOf schema) :
    ∀ g ∈ Program.M hpos, Conforms typeOf schema g :=
  fun _ hg => Program.derives_conforms hS (Program.M_derives hpos hg)

end DLQ
