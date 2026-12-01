import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order
import DLQ.Semantics

/-
# Stage 3. The least model as a fixed point (dissertation §2.2)

For pure Datalog the dissertation defines

  `M(S) = lfp(T_S)`,  `∀ W ⊆ HB : T_S(W) = FACTS(S) ∪ infer(RULES(S) ∪ W)`,

notes that `T_S` is monotone on the complete lattice of subsets of `HB`, so
that by the fixed point theorem it has a least fixed point, and states that
derivation is sound and complete: `S ⊢ G ⟺ S ⊨ G`. All of it is proved here:

* `Program.T_mono`: `T_S` is monotone (for programs without negation);
* `Program.M_model`, `Program.M_least`: `M(S)` is a model, and lies inside
  every model; `Program.M_eq_sInter`: it is the intersection of all models;
* `Program.derives_iff_entails`: `S ⊢ G ⟺ S ⊨ G`;
* `pq_M`: for the example of §2.2, `M(S) = {p(a), q(a)}`, the minimal model.

Lean notes for this stage:
* Mathlib's `OrderHom.lfp f` is the least fixed point of a monotone map `f` on
  a complete lattice (here `Set GAtom`, ordered by `⊆`): `map_lfp` says it is
  fixed, `lfp_le` that it lies below every `a` with `f a ≤ a`.
* An `inductive` predicate (`Derives`) is the set of things its rules build,
  and `induction h` proves something for all of them.
-/

namespace DLQ

/-! ## One step of inference: `infer` and `T_S` -/

/-- `infer(RULES(S) ∪ W)`: the heads of the rules whose bodies hold in `W`. -/
def Program.infer (S : Program) (W : Interp) : Interp :=
  {g | ∃ r ∈ S.rules, ∃ ν, (∀ L ∈ r.body, L.sat W ν) ∧ r.head.ground ν = g}

def Program.T (S : Program) (W : Interp) : Interp := S.factSet ∪ S.infer W

/-- A model is exactly a set that `T_S` does not lead out of: `T_S(ℑ) ⊆ ℑ`.
This holds for every program, negation or not. -/
theorem Program.isModel_iff (S : Program) (I : Interp) : IsModel S I ↔ S.T I ⊆ I := by
  constructor
  · rintro ⟨hf, hr⟩ g (hg | ⟨r, hrS, ν, hb, rfl⟩)
    · exact hf hg
    · exact hr r hrS ν hb
  · intro h
    refine ⟨fun g hg => h (Or.inl hg), fun r hrS ν hb => h (Or.inr ⟨r, hrS, ν, hb, rfl⟩)⟩

/-! ## Monotonicity

Pure Datalog has no negation; with it, adding facts may falsify a body, and
`T_S` is no longer monotone (that is what strata are for, stage 4). -/

def Program.positive (S : Program) : Prop :=
  ∀ r ∈ S.rules, ∀ L ∈ r.body, ∃ a, L = .pos a

theorem Program.T_mono {S : Program} (hS : S.positive) : Monotone S.T := by
  intro W W' hW g hg
  rcases hg with hg | ⟨r, hrS, ν, hb, rfl⟩
  · exact Or.inl hg
  · refine Or.inr ⟨r, hrS, ν, fun L hL => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := hS r hrS L hL
    exact hW (hb _ hL)

/-! ## The least model `M(S) = lfp(T_S)` -/

/-- `T_S` as a monotone map, the form Mathlib's fixed point theorem takes. -/
def Program.TS {S : Program} (hS : S.positive) : Interp →o Interp := ⟨S.T, Program.T_mono hS⟩

/-- The semantics of a pure Datalog program: `M(S) = lfp(T_S)`. -/
def Program.M {S : Program} (hS : S.positive) : Interp := OrderHom.lfp (Program.TS hS)

theorem Program.T_M {S : Program} (hS : S.positive) : S.T (Program.M hS) = Program.M hS :=
  OrderHom.map_lfp (Program.TS hS)

theorem Program.M_model {S : Program} (hS : S.positive) : IsModel S (Program.M hS) :=
  (S.isModel_iff _).mpr (Program.T_M hS).le

theorem Program.M_least {S : Program} (hS : S.positive) {I : Interp} (hI : IsModel S I) :
    Program.M hS ⊆ I :=
  OrderHom.lfp_le (Program.TS hS) ((S.isModel_iff I).mp hI)

/-- The least model is the intersection of all models. -/
theorem Program.M_eq_sInter {S : Program} (hS : S.positive) :
    Program.M hS = ⋂₀ {I | IsModel S I} := by
  apply Set.Subset.antisymm
  · exact Set.subset_sInter fun I hI => Program.M_least hS hI
  · exact Set.sInter_subset_of_mem (Program.M_model hS)

/-- `M(S)` is a minimal model: no smaller set is a model. -/
theorem Program.M_minimal {S : Program} (hS : S.positive) {I : Interp}
    (hI : IsModel S I) (hsub : I ⊆ Program.M hS) : I = Program.M hS :=
  Set.Subset.antisymm hsub (Program.M_least hS hI)

/-! ## Derivation (§2.2): `S ⊢ G` only if

1. `G ∈ S`, or
2. a rule `R ∈ S` and facts `F₁, …, Fₙ` with `S ⊢ Fᵢ` give `G` by one
   elementary production. -/

inductive Derives (S : Program) : GAtom → Prop
  | fact {f : Atom} (ν : Valuation) : f ∈ S.facts → Derives S (f.ground ν)
  | rule {r : Rule} (ν : Valuation) : r ∈ S.rules →
      (∀ a, Literal.pos a ∈ r.body → Derives S (a.ground ν)) → Derives S (r.head.ground ν)

/-- Sound: what is derived holds in the least model. -/
theorem Program.derives_M {S : Program} (hS : S.positive) {g : GAtom} (h : Derives S g) :
    g ∈ Program.M hS := by
  induction h with
  | fact ν hf => exact (Program.M_model hS).1 ⟨_, hf, ν, rfl⟩
  | rule ν hr _ ih =>
    refine (Program.M_model hS).2 _ hr ν fun L hL => ?_
    obtain ⟨a, rfl⟩ := hS _ hr L hL
    exact ih a hL

/-- Complete: what the least model holds is derived — the derived facts form
a model, and the least model lies inside it. -/
theorem Program.M_derives {S : Program} (hS : S.positive) {g : GAtom} (h : g ∈ Program.M hS) :
    Derives S g := by
  have hD : IsModel S {g | Derives S g} := by
    refine ⟨fun g ⟨f, hf, ν, hg⟩ => hg ▸ Derives.fact ν hf, fun r hr ν hb => ?_⟩
    exact Derives.rule ν hr fun a ha => hb _ ha
  exact Program.M_least hS hD h

/-- `S ⊢ G ⟺ S ⊨ G` (§2.2): derivation is sound and complete. -/
theorem Program.derives_iff_entails {S : Program} (hS : S.positive) (g : GAtom) :
    Derives S g ↔ Entails S g := by
  constructor
  · intro h I hI
    exact Program.M_least hS hI (Program.derives_M hS h)
  · intro h
    exact Program.M_derives hS (h _ (Program.M_model hS))

/-! ## The example of §2.2: `M(S) = {p(a), q(a)} = ℑ₁` -/

theorem pq_positive : pq.positive := by
  intro r hr L hL
  simp only [pq, List.mem_singleton] at hr
  subst hr
  simp only [List.mem_singleton] at hL
  exact ⟨_, hL⟩

theorem pq_M : Program.M pq_positive = I₁ := by
  apply Set.Subset.antisymm (Program.M_least pq_positive I₁_model)
  -- p(a) is a fact
  have hp : Derives pq (g₁ "p" "a") :=
    Derives.fact (f := ⟨"p", [.const "a"]⟩) (fun _ => "a") (List.mem_singleton_self _)
  -- q(a) by the rule q(X) :- p(X), with X = a
  have hq : Derives pq (g₁ "q" "a") := by
    refine Derives.rule (r := { head := ⟨"q", [.var "X"]⟩, body := [.pos ⟨"p", [.var "X"]⟩] })
      (fun _ => "a") (List.mem_singleton_self _) fun a ha => ?_
    simp only [List.mem_singleton, Literal.pos.injEq] at ha
    subst ha
    exact hp
  intro g hg
  rcases hg with rfl | rfl
  · exact Program.derives_M pq_positive hp
  · exact Program.derives_M pq_positive hq

/-- `ℑ₁` is a minimal model of the example: every model inside it is it. -/
theorem I₁_minimal {I : Interp} (hI : IsModel pq I) (hsub : I ⊆ I₁) : I = I₁ := by
  rw [← pq_M] at hsub ⊢
  exact Program.M_minimal pq_positive hI hsub

end DLQ
