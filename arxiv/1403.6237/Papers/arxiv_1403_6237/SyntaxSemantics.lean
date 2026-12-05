module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi-Minh-Tam Nguyen, Viet-Trung Vu,
   The-Vinh Doan, Duc-Khanh Tran, "Resolution in Linguistic First Order Logic based on Linear
   Symmetrical Hedge Algebra", arXiv:1403.6237, https://arxiv.org/abs/1403.6237. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_1403_6237.HedgeAlgebra

import Mathlib.Tactic.Cases

/-!
# Syntax and Semantics of Linguistic First-Order Logic

This module formalizes Section 3.1 and the first part of Section 3.2 (`main.tex:176-297`) of
Nguyen, Vu, Doan, and Tran, *Resolution in Linguistic First Order Logic based on Linear Symmetrical
Hedge Algebra* (`arXiv:1403.6237`).

First-order languages and terms reuse Mathlib's canonical `FirstOrder.Language` and
`FirstOrder.Language.Term` carriers.

## Main definitions

- `Atom`, `Literal`, `Formula`, `Clause`, `emptyClause`, `ClauseSet`: syntax of linguistic
  first-order logic (`main.tex:181-225`).
- `Interpretation`: structure `I = ⟨D, A⟩` interpreting function symbols into `D` and predicate
  symbols into a linguistic truth domain `τ` (`interpretation`, `main.tex:233-246`).
- `Interpretation.IsNonNeutral`: predicate requiring predicate valuations to avoid the neutral
  value `W` (matching `defi:truth_domain`, `main.tex:121`, where `X` excludes `W`).
- `evalLitVal`: the four-branch piecewise valuation of a literal `P^α` (`main.tex:259-267`).
- `Interpretation.evalTerm`, `evalAtom`, `evalLiteral`, `evalClause`, `evalFormula`: semantic
  evaluation (`main.tex:250-281`).
- `SatisfiesFormula`, `SatisfiableFormula`, `UnsatisfiableFormula`, `ValidFormula`,
  `LogicalConsequence`, `LogicallyEquivalent` (`main.tex:283-296`, `defi:equivalent`).
- `SatisfiesClause`, `SatisfiesClauseSet`, `SatisfiableClauseSet`, `UnsatisfiableClauseSet`,
  and their non-neutral counterparts `SatisfiableClauseSetNonNeutral` /
  `UnsatisfiableClauseSetNonNeutral`.

## Main results

- `evalLitVal_lt_neutral_iff`, `neutral_lt_evalLitVal_iff`: exact threshold characterizations of
  the four-branch literal truth function.
- `evalLitVal_neutral_left`, `evalLitVal_neutral_right`: exact behavior at `W` underlying the
  formalization-note counterexamples.
- `evalLitVal_contra_of_nonNeutral`: resolution soundness at the literal level when `I(P) ≠ W`,
  `a ⊓ b < W`, and `W < a ⊔ b`.
- `evalClause_lt_neutral_iff`, `neutral_le_evalClause_iff`: clause threshold characterizations.
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe u v w w' w'' t d

/-! ### Syntax of Linguistic First-Order Logic (`main.tex:180-226`) -/

/-- A first-order atom `P(t₁, ..., tₙ)` over language `L` with variables in `V`
(`main.tex:203-205`). -/
structure Atom (L : Language.{u, v}) (V : Type w) : Type max u v w where
  /-- Predicate arity `n`. -/
  arity : ℕ
  /-- Predicate symbol `P` of arity `n`. -/
  rel : L.Relations arity
  /-- Argument tuple `(t₁, ..., tₙ)` of `L`-terms. -/
  args : Fin arity → L.Term V

namespace Atom

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''}

/-- Apply a term substitution `σ : V → L.Term W` to an atom. -/
def subst (σ : V → L.Term W) (A : Atom L V) : Atom L W :=
  ⟨A.arity, A.rel, fun i => (A.args i).subst σ⟩

theorem subst_mk (σ : V → L.Term W) {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term V) :
    (Atom.mk n r args).subst σ = Atom.mk n r (fun i => (args i).subst σ) := by
  unfold subst; rfl

/-- Relabel variables in an atom along `g : V → W`. -/
def relabel (g : V → W) (A : Atom L V) : Atom L W :=
  ⟨A.arity, A.rel, fun i => (A.args i).relabel g⟩

theorem relabel_mk (g : V → W) {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term V) :
    (Atom.mk n r args).relabel g = Atom.mk n r (fun i => (args i).relabel g) := by
  unfold relabel; rfl

/-- The finite set of variables occurring in an atom. -/
def vars [DecidableEq V] (A : Atom L V) : Finset V :=
  Finset.univ.biUnion fun i => (A.args i).varFinset

private theorem term_subst_var (t : L.Term V) : t.subst Language.Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

private theorem term_subst_subst (t : L.Term V) (σ : V → L.Term W) (θ : W → L.Term U) :
    (t.subst σ).subst θ = t.subst (fun v => (σ v).subst θ) := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

private theorem term_relabel_eq_subst (g : V → W) (t : L.Term V) :
    t.relabel g = t.subst (fun v => Language.Term.var (g v)) := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.relabel, Language.Term.subst, ih]

private theorem term_subst_congr [DecidableEq V] {σ₁ σ₂ : V → L.Term W} {t : L.Term V}
    (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var v => exact h v (by simp)
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext j
    exact ih j (fun x hx => h x (by
      simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, hx⟩))

theorem subst_id (A : Atom L V) : A.subst Language.Term.var = A := by
  cases A with | mk n r ts =>
  unfold subst
  congr 1
  funext i
  exact term_subst_var (ts i)

theorem subst_comp (σ : V → L.Term W) (θ : W → L.Term U) (A : Atom L V) :
    (A.subst σ).subst θ = A.subst (fun v => (σ v).subst θ) := by
  cases A with | mk n r ts =>
  unfold subst
  congr 1
  funext i
  exact term_subst_subst (ts i) σ θ

theorem relabel_eq_subst (g : V → W) (A : Atom L V) :
    A.relabel g = A.subst (fun v => Language.Term.var (g v)) := by
  cases A with | mk n r ts =>
  unfold relabel subst
  congr 1
  funext i
  exact term_relabel_eq_subst g (ts i)

theorem relabel_id (A : Atom L V) : A.relabel id = A := by
  cases A with | mk n r ts =>
  unfold relabel
  congr 1
  funext i
  exact Language.Term.relabel_id (ts i)

theorem relabel_relabel (g : V → W) (h : W → U) (A : Atom L V) :
    (A.relabel g).relabel h = A.relabel (h ∘ g) := by
  cases A with | mk n r ts =>
  unfold relabel
  congr 1
  funext i
  exact Language.Term.relabel_relabel g h (ts i)

theorem mem_vars_iff [DecidableEq V] {A : Atom L V} {x : V} :
    x ∈ A.vars ↔ ∃ i : Fin A.arity, x ∈ (A.args i).varFinset := by
  unfold vars
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem subst_congr [DecidableEq V] {σ₁ σ₂ : V → L.Term W} {A : Atom L V}
    (h : ∀ x ∈ A.vars, σ₁ x = σ₂ x) : A.subst σ₁ = A.subst σ₂ := by
  cases A with | mk n r ts =>
  unfold subst
  congr 1
  funext i
  exact term_subst_congr (fun x hx => h x (mem_vars_iff.mpr ⟨i, hx⟩))

theorem subst_relabel (g : V → W) (σ : W → L.Term U) (A : Atom L V) :
    (A.relabel g).subst σ = A.subst (σ ∘ g) := by
  rw [relabel_eq_subst, subst_comp]
  rfl

theorem relabel_subst (σ : V → L.Term W) (g : W → U) (A : Atom L V) :
    (A.subst σ).relabel g = A.subst (fun v => (σ v).relabel g) := by
  rw [relabel_eq_subst, subst_comp]
  congr 1
  funext v
  exact (term_relabel_eq_subst g (σ v)).symm

end Atom

/-- A linguistic literal `A^α` associating an atom `A` with a linguistic truth value `α`
(`main.tex:207-209`). -/
@[ext]
structure Literal (L : Language.{u, v}) (V : Type w) (τ : Type t) : Type max u v w t where
  /-- Underlying atomic formula `A`. -/
  atom : Atom L V
  /-- Associated linguistic truth constant `α`. -/
  val : τ

namespace Literal

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''} {τ : Type t}

/-- Apply a substitution `σ` to a literal (preserving its truth constant `val`). -/
def subst (σ : V → L.Term W) (lit : Literal L V τ) : Literal L W τ :=
  ⟨lit.atom.subst σ, lit.val⟩

/-- Relabel variables in a literal along `g : V → W`. -/
def relabel (g : V → W) (lit : Literal L V τ) : Literal L W τ :=
  ⟨lit.atom.relabel g, lit.val⟩

/-- Variables occurring in a literal. -/
def vars [DecidableEq V] (lit : Literal L V τ) : Finset V :=
  lit.atom.vars

theorem vars_eq_atom_vars [DecidableEq V] (lit : Literal L V τ) : lit.vars = lit.atom.vars := by
  unfold vars; rfl

theorem relabel_atom (g : V → W) (lit : Literal L V τ) :
    (lit.relabel g).atom = lit.atom.relabel g := by
  unfold relabel; rfl

theorem subst_atom (σ : V → L.Term W) (lit : Literal L V τ) :
    (lit.subst σ).atom = lit.atom.subst σ := by
  unfold subst; rfl

theorem subst_val (σ : V → L.Term W) (lit : Literal L V τ) :
    (lit.subst σ).val = lit.val := by
  unfold subst; rfl

theorem subst_id (lit : Literal L V τ) : lit.subst Language.Term.var = lit := by
  ext
  · exact lit.atom.subst_id
  · rfl

theorem subst_comp (σ : V → L.Term W) (θ : W → L.Term U) (lit : Literal L V τ) :
    (lit.subst σ).subst θ = lit.subst (fun v => (σ v).subst θ) := by
  ext
  · exact lit.atom.subst_comp σ θ
  · rfl

theorem relabel_eq_subst (g : V → W) (lit : Literal L V τ) :
    lit.relabel g = lit.subst (fun v => Language.Term.var (g v)) := by
  ext
  · exact lit.atom.relabel_eq_subst g
  · rfl

theorem relabel_id (lit : Literal L V τ) : lit.relabel id = lit := by
  ext
  · exact lit.atom.relabel_id
  · rfl

theorem relabel_relabel (g : V → W) (h : W → U) (lit : Literal L V τ) :
    (lit.relabel g).relabel h = lit.relabel (h ∘ g) := by
  ext
  · exact lit.atom.relabel_relabel g h
  · rfl

theorem subst_congr [DecidableEq V] {σ₁ σ₂ : V → L.Term W} {lit : Literal L V τ}
    (h : ∀ x ∈ lit.vars, σ₁ x = σ₂ x) : lit.subst σ₁ = lit.subst σ₂ := by
  ext
  · exact lit.atom.subst_congr h
  · rfl

theorem subst_relabel (g : V → W) (σ : W → L.Term U) (lit : Literal L V τ) :
    (lit.relabel g).subst σ = lit.subst (σ ∘ g) := by
  ext
  · exact lit.atom.subst_relabel g σ
  · rfl

theorem relabel_subst (σ : V → L.Term W) (g : W → U) (lit : Literal L V τ) :
    (lit.subst σ).relabel g = lit.subst (fun v => (σ v).relabel g) := by
  ext
  · exact lit.atom.relabel_subst σ g
  · rfl

end Literal

/-- Linguistic first-order formulae (`main.tex:211-218`). -/
inductive Formula (L : Language.{u, v}) (V : Type w) (τ : Type t) : Type max u v w t
  /-- Atomic literal `A^α`. -/
  | lit : Literal L V τ → Formula L V τ
  /-- Disjunction `F ∨ G`. -/
  | or : Formula L V τ → Formula L V τ → Formula L V τ
  /-- Conjunction `F ∧ G`. -/
  | and : Formula L V τ → Formula L V τ → Formula L V τ
  /-- Implication `F → G`. -/
  | imp : Formula L V τ → Formula L V τ → Formula L V τ
  /-- Biconditional `F ↔ G`. -/
  | iff : Formula L V τ → Formula L V τ → Formula L V τ
  /-- Negation `¬F`. -/
  | not : Formula L V τ → Formula L V τ
  /-- Universal quantification `(∀x) F`. -/
  | all : V → Formula L V τ → Formula L V τ
  /-- Existential quantification `(∃x) F`. -/
  | ex : V → Formula L V τ → Formula L V τ

/-- A clause is a finite disjunction (`Finset`) of literals (`main.tex:222-224`). -/
abbrev Clause (L : Language.{u, v}) (V : Type w) (τ : Type t) : Type max u v w t :=
  Finset (Literal L V τ)

/-- The empty clause `□` (`main.tex:223`). -/
def emptyClause {L : Language.{u, v}} {V : Type w} {τ : Type t} : Clause L V τ := ∅

/-- A clause set (CNF formula) is a set of clauses (`main.tex:225`). -/
abbrev ClauseSet (L : Language.{u, v}) (V : Type w) (τ : Type t) : Type max u v w t :=
  Set (Clause L V τ)

namespace Clause

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''} {τ : Type t}

/-- Apply a term substitution `σ : V → L.Term W` to every literal of a clause. -/
noncomputable def subst (σ : V → L.Term W) (C : Clause L V τ) : Clause L W τ := by
  classical
  exact C.image (Literal.subst σ)

/-- Relabel variables in a clause along `g : V → W`. -/
noncomputable def relabel (g : V → W) (C : Clause L V τ) : Clause L W τ := by
  classical
  exact C.image (Literal.relabel g)

/-- The finite set of variables occurring in a clause. -/
noncomputable def vars (C : Clause L V τ) : Finset V := by
  classical
  exact C.biUnion (fun lit => lit.vars)

theorem mem_subst_iff {σ : V → L.Term W} {C : Clause L V τ} {lit : Literal L W τ} :
    lit ∈ Clause.subst σ C ↔ ∃ lit₀ ∈ C, lit₀.subst σ = lit := by
  classical
  unfold subst
  simp only [Finset.mem_image]

theorem mem_relabel_iff {g : V → W} {C : Clause L V τ} {lit : Literal L W τ} :
    lit ∈ Clause.relabel g C ↔ ∃ lit₀ ∈ C, lit₀.relabel g = lit := by
  classical
  unfold relabel
  simp only [Finset.mem_image]

theorem mem_vars_iff [DecidableEq V] {C : Clause L V τ} {x : V} :
    x ∈ Clause.vars C ↔ ∃ lit ∈ C, x ∈ lit.vars := by
  classical
  unfold vars
  simp only [Finset.mem_biUnion]
  have heq : ∀ lit : Literal L V τ,
      (x ∈ @Literal.vars L V τ (Classical.decEq V) lit) ↔ x ∈ lit.vars := by
    intro lit
    unfold Literal.vars Atom.vars
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · have hterm : ∀ (t : L.Term V),
          (x ∈ @Language.Term.varFinset L V (Classical.decEq V) t) → x ∈ t.varFinset := by
        intro t
        induction t with
        | var v => simp
        | func f ts ih =>
          simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          rintro ⟨j, hj⟩; exact ⟨j, ih j hj⟩
      exact hterm _ hi
    · have hterm : ∀ (t : L.Term V),
          x ∈ t.varFinset → x ∈ @Language.Term.varFinset L V (Classical.decEq V) t := by
        intro t
        induction t with
        | var v => simp
        | func f ts ih =>
          simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          rintro ⟨j, hj⟩; exact ⟨j, ih j hj⟩
      exact hterm _ hi
  exact ⟨fun ⟨lit, hl, hx⟩ => ⟨lit, hl, (heq lit).mp hx⟩,
    fun ⟨lit, hl, hx⟩ => ⟨lit, hl, (heq lit).mpr hx⟩⟩

theorem subst_empty (σ : V → L.Term W) :
    Clause.subst σ (emptyClause : Clause L V τ) = emptyClause := by
  ext lit
  simp [mem_subst_iff, emptyClause]

theorem subst_eq_empty_iff {σ : V → L.Term W} {C : Clause L V τ} :
    Clause.subst σ C = emptyClause ↔ C = emptyClause := by
  constructor
  · intro h
    ext lit
    simp only [emptyClause, Finset.notMem_empty, iff_false]
    intro hmem
    have hmem' : lit.subst σ ∈ Clause.subst σ C := mem_subst_iff.mpr ⟨lit, hmem, rfl⟩
    rw [h] at hmem'
    exact Finset.notMem_empty _ hmem'
  · rintro rfl
    exact subst_empty σ

theorem subst_id (C : Clause L V τ) : Clause.subst Language.Term.var C = C := by
  ext lit
  simp [mem_subst_iff, Literal.subst_id]

theorem subst_comp (σ : V → L.Term W) (θ : W → L.Term U) (C : Clause L V τ) :
    Clause.subst θ (Clause.subst σ C) = Clause.subst (fun v => (σ v).subst θ) C := by
  ext lit
  simp only [mem_subst_iff]
  constructor
  · rintro ⟨lit₁, ⟨lit₀, hmem, rfl⟩, rfl⟩
    exact ⟨lit₀, hmem, (lit₀.subst_comp σ θ).symm⟩
  · rintro ⟨lit₀, hmem, rfl⟩
    exact ⟨lit₀.subst σ, ⟨lit₀, hmem, rfl⟩, lit₀.subst_comp σ θ⟩

theorem subst_union (σ : V → L.Term W) (C₁ C₂ : Clause L V τ)
    [DecidableEq (Literal L V τ)] [DecidableEq (Literal L W τ)] :
    Clause.subst σ (C₁ ∪ C₂) = Clause.subst σ C₁ ∪ Clause.subst σ C₂ := by
  ext lit
  simp only [mem_subst_iff, Finset.mem_union]
  constructor
  · rintro ⟨lit₀, h | h, rfl⟩
    · exact Or.inl ⟨lit₀, h, rfl⟩
    · exact Or.inr ⟨lit₀, h, rfl⟩
  · rintro (⟨lit₀, h, rfl⟩ | ⟨lit₀, h, rfl⟩)
    · exact ⟨lit₀, Or.inl h, rfl⟩
    · exact ⟨lit₀, Or.inr h, rfl⟩

theorem relabel_eq_subst (g : V → W) (C : Clause L V τ) :
    Clause.relabel g C = Clause.subst (fun v => Language.Term.var (g v)) C := by
  ext lit
  simp only [mem_relabel_iff, mem_subst_iff, Literal.relabel_eq_subst]

theorem subst_congr {σ₁ σ₂ : V → L.Term W} {C : Clause L V τ}
    (h : ∀ x ∈ Clause.vars C, σ₁ x = σ₂ x) :
    Clause.subst σ₁ C = Clause.subst σ₂ C := by
  classical
  ext lit
  simp only [mem_subst_iff]
  constructor <;> rintro ⟨lit₀, hmem, rfl⟩ <;> refine ⟨lit₀, hmem, ?_⟩
  · exact (lit₀.subst_congr (fun x hx => h x (mem_vars_iff.mpr ⟨lit₀, hmem, hx⟩))).symm
  · exact lit₀.subst_congr (fun x hx => h x (mem_vars_iff.mpr ⟨lit₀, hmem, hx⟩))

/-- `C'` is an instance of `C` iff `C' = C σ` for some substitution `σ` (`main.tex:507`). -/
def IsInstance (C' : Clause L W τ) (C : Clause L V τ) : Prop :=
  ∃ σ : V → L.Term W, Clause.subst σ C = C'

theorem isInstance_iff {C' : Clause L W τ} {C : Clause L V τ} :
    Clause.IsInstance C' C ↔ ∃ σ : V → L.Term W, Clause.subst σ C = C' := Iff.rfl

end Clause

/-! ### Semantics of Linguistic First-Order Logic (`main.tex:227-297`) -/

/-- A linguistic interpretation `I = ⟨D, A⟩` over domain `D` and truth domain `τ`
(`interpretation`, `main.tex:233-246`, with `f^A : D^n → D` per `main.tex:254, 319`). -/
@[ext]
structure Interpretation (L : Language.{u, v}) (τ : Type t) (D : Type d) :
    Type max u v t d where
  /-- Interpretation of `n`-ary function symbols (constants are `n = 0`). -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → D) → D
  /-- Interpretation of `n`-ary predicate symbols into the linguistic truth domain `τ`. -/
  relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → D) → τ

/-- A linguistic interpretation is *non-neutral* if no predicate evaluates to the middle value `W`
(matching `defi:truth_domain`, `main.tex:121`, where `P^A : D^n → X = X̄ \ {W}`). -/
def Interpretation.IsNonNeutral {L : Language.{u, v}} {τ : Type t} {D : Type d}
    [LinguisticTruthDomain τ] (I : Interpretation L τ D) : Prop :=
  ∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → D), I.relVal r xs ≠ LinguisticTruthDomain.neutral

theorem Interpretation.isNonNeutral_iff {L : Language.{u, v}} {τ : Type t} {D : Type d}
    [LinguisticTruthDomain τ] {I : Interpretation L τ D} :
    I.IsNonNeutral ↔
      ∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → D),
        I.relVal r xs ≠ LinguisticTruthDomain.neutral := Iff.rfl

/-- Piecewise truth value of a literal `P^{α₂}` when `I(P) = α₁` (`main.tex:259-267`). -/
def evalLitVal {τ : Type t} [LinguisticTruthDomain τ] (α₁ α₂ : τ) : τ :=
  if LinguisticTruthDomain.neutral < α₁ then
    if LinguisticTruthDomain.neutral < α₂ then
      LinguisticTruthDomain.land α₁ α₂
    else
      LinguisticTruthDomain.lor (LinguisticTruthDomain.lneg α₁) α₂
  else
    if LinguisticTruthDomain.neutral < α₂ then
      LinguisticTruthDomain.lor α₁ (LinguisticTruthDomain.lneg α₂)
    else
      LinguisticTruthDomain.lneg (LinguisticTruthDomain.lor α₁ α₂)

section EvalLitVal

variable {τ : Type t} [LinguisticTruthDomain τ]

theorem evalLitVal_of_gt_of_gt {α₁ α₂ : τ}
    (h₁ : LinguisticTruthDomain.neutral < α₁) (h₂ : LinguisticTruthDomain.neutral < α₂) :
    evalLitVal α₁ α₂ = LinguisticTruthDomain.land α₁ α₂ := by
  simp [evalLitVal, h₁, h₂]

theorem evalLitVal_of_gt_of_le {α₁ α₂ : τ}
    (h₁ : LinguisticTruthDomain.neutral < α₁) (h₂ : α₂ ≤ LinguisticTruthDomain.neutral) :
    evalLitVal α₁ α₂ = LinguisticTruthDomain.lor (LinguisticTruthDomain.lneg α₁) α₂ := by
  simp [evalLitVal, h₁, not_lt.mpr h₂]

theorem evalLitVal_of_le_of_gt {α₁ α₂ : τ}
    (h₁ : α₁ ≤ LinguisticTruthDomain.neutral) (h₂ : LinguisticTruthDomain.neutral < α₂) :
    evalLitVal α₁ α₂ = LinguisticTruthDomain.lor α₁ (LinguisticTruthDomain.lneg α₂) := by
  simp [evalLitVal, not_lt.mpr h₁, h₂]

theorem evalLitVal_of_le_of_le {α₁ α₂ : τ}
    (h₁ : α₁ ≤ LinguisticTruthDomain.neutral) (h₂ : α₂ ≤ LinguisticTruthDomain.neutral) :
    evalLitVal α₁ α₂ = LinguisticTruthDomain.lneg (LinguisticTruthDomain.lor α₁ α₂) := by
  simp [evalLitVal, not_lt.mpr h₁, not_lt.mpr h₂]

theorem evalLitVal_neutral_left (α₂ : τ) :
    evalLitVal (LinguisticTruthDomain.neutral : τ) α₂ = LinguisticTruthDomain.neutral := by
  unfold evalLitVal
  simp only [lt_irrefl, ↓reduceIte, LinguisticTruthDomain.lor_eq_sup]
  split_ifs with h
  · exact sup_eq_left.mpr (le_of_lt ((LinguisticTruthDomain.lneg_lt_neutral_iff α₂).mpr h))
  · rw [sup_eq_left.mpr (not_lt.mp h), LinguisticTruthDomain.lneg_neutral]

theorem evalLitVal_neutral_right (α₁ : τ) :
    evalLitVal α₁ (LinguisticTruthDomain.neutral : τ) = LinguisticTruthDomain.neutral := by
  unfold evalLitVal
  simp only [lt_irrefl, ↓reduceIte, LinguisticTruthDomain.lor_eq_sup]
  split_ifs with h
  · exact sup_eq_right.mpr (le_of_lt ((LinguisticTruthDomain.lneg_lt_neutral_iff α₁).mpr h))
  · rw [sup_eq_right.mpr (not_lt.mp h), LinguisticTruthDomain.lneg_neutral]

/-- Exact characterization of when `I(P^{α₂}) < W` (`main.tex:259-267, 287`). -/
theorem evalLitVal_lt_neutral_iff (α₁ α₂ : τ) :
    evalLitVal α₁ α₂ < LinguisticTruthDomain.neutral ↔
      (LinguisticTruthDomain.neutral < α₁ ∧ α₂ < LinguisticTruthDomain.neutral) ∨
      (α₁ < LinguisticTruthDomain.neutral ∧ LinguisticTruthDomain.neutral < α₂) := by
  unfold evalLitVal
  simp only [LinguisticTruthDomain.land_eq_inf, LinguisticTruthDomain.lor_eq_sup]
  split_ifs with h1 h2 h2
  · simp only [inf_lt_iff, not_lt_of_gt h1, not_lt_of_gt h2, false_and, and_false, or_self]
  · have hneg1 : LinguisticTruthDomain.lneg α₁ < LinguisticTruthDomain.neutral :=
      (LinguisticTruthDomain.lneg_lt_neutral_iff α₁).mpr h1
    simp only [sup_lt_iff, hneg1, true_and, h1, not_lt_of_gt h1, false_and, or_false]
  · have hneg2 : LinguisticTruthDomain.lneg α₂ < LinguisticTruthDomain.neutral :=
      (LinguisticTruthDomain.lneg_lt_neutral_iff α₂).mpr h2
    simp only [sup_lt_iff, hneg2, and_true, h1, h2, false_and, false_or]
  · have hle1 : α₁ ≤ LinguisticTruthDomain.neutral := not_lt.mp h1
    have hle2 : α₂ ≤ LinguisticTruthDomain.neutral := not_lt.mp h2
    have hge : LinguisticTruthDomain.neutral ≤ LinguisticTruthDomain.lneg (α₁ ⊔ α₂) :=
      (LinguisticTruthDomain.neutral_le_lneg_iff (α₁ ⊔ α₂)).mpr (sup_le hle1 hle2)
    simp only [not_lt.mpr hge, h1, h2, false_and, and_false, or_self]

/-- Exact characterization of when `I(P^{α₂}) ≥ W` (`main.tex:259-267, 286`). -/
theorem neutral_le_evalLitVal_iff (α₁ α₂ : τ) :
    LinguisticTruthDomain.neutral ≤ evalLitVal α₁ α₂ ↔
      ¬ ((LinguisticTruthDomain.neutral < α₁ ∧ α₂ < LinguisticTruthDomain.neutral) ∨
        (α₁ < LinguisticTruthDomain.neutral ∧ LinguisticTruthDomain.neutral < α₂)) := by
  rw [← not_lt, evalLitVal_lt_neutral_iff]

/-- Exact characterization of when `I(P^{α₂}) > W`. -/
theorem neutral_lt_evalLitVal_iff (α₁ α₂ : τ) :
    LinguisticTruthDomain.neutral < evalLitVal α₁ α₂ ↔
      (LinguisticTruthDomain.neutral < α₁ ∧ LinguisticTruthDomain.neutral < α₂) ∨
      (α₁ < LinguisticTruthDomain.neutral ∧ α₂ < LinguisticTruthDomain.neutral) := by
  unfold evalLitVal
  simp only [LinguisticTruthDomain.land_eq_inf, LinguisticTruthDomain.lor_eq_sup]
  split_ifs with h1 h2 h2
  · simp only [lt_inf_iff, h1, h2, and_self, true_or]
  · have hle : LinguisticTruthDomain.lneg α₁ ⊔ α₂ ≤ LinguisticTruthDomain.neutral :=
      sup_le (le_of_lt ((LinguisticTruthDomain.lneg_lt_neutral_iff α₁).mpr h1)) (not_lt.mp h2)
    simp only [not_lt.mpr hle, h1, h2, not_lt_of_gt h1, and_false, false_and, or_self]
  · have hle : α₁ ⊔ LinguisticTruthDomain.lneg α₂ ≤ LinguisticTruthDomain.neutral :=
      sup_le (not_lt.mp h1) (le_of_lt ((LinguisticTruthDomain.lneg_lt_neutral_iff α₂).mpr h2))
    simp only [not_lt.mpr hle, h1, h2, not_lt_of_gt h2, and_false, false_and, or_self]
  · rw [LinguisticTruthDomain.neutral_lt_lneg_iff, sup_lt_iff]
    simp only [h1, false_and, false_or]

/-- Literal-level soundness for resolution: if `α₁ ≠ W`, `a ∧ b < W`, and `a ∨ b > W`, then at
least one of `evalLitVal α₁ a` and `evalLitVal α₁ b` is strictly below `W`. -/
theorem evalLitVal_contra_of_nonNeutral {α₁ a b : τ}
    (hα₁ : α₁ ≠ LinguisticTruthDomain.neutral)
    (hinf : LinguisticTruthDomain.land a b < LinguisticTruthDomain.neutral)
    (hsup : LinguisticTruthDomain.neutral < LinguisticTruthDomain.lor a b) :
    evalLitVal α₁ a < LinguisticTruthDomain.neutral ∨
      evalLitVal α₁ b < LinguisticTruthDomain.neutral := by
  rw [LinguisticTruthDomain.land_eq_inf, inf_lt_iff] at hinf
  rw [LinguisticTruthDomain.lor_eq_sup, lt_sup_iff] at hsup
  rw [evalLitVal_lt_neutral_iff, evalLitVal_lt_neutral_iff]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · rcases hsup with ha | hb
    · exact Or.inl (Or.inr ⟨hlt, ha⟩)
    · exact Or.inr (Or.inr ⟨hlt, hb⟩)
  · rcases hinf with ha | hb
    · exact Or.inl (Or.inl ⟨hgt, ha⟩)
    · exact Or.inr (Or.inl ⟨hgt, hb⟩)

end EvalLitVal

/-- Complete infimum/supremum operations compatible with a `LinguisticTruthDomain` for evaluating
first-order quantifiers `(∀x) F` and `(∃x) F` (`main.tex:276-277`). -/
class CompleteTruthDomain (τ : Type t) [LinguisticTruthDomain τ] where
  /-- Infimum of a set of truth values. -/
  sInf : Set τ → τ
  /-- Supremum of a set of truth values. -/
  sSup : Set τ → τ
  /-- `sInf` is a lower bound. -/
  sInf_le : ∀ {s : Set τ} {a : τ}, a ∈ s → sInf s ≤ a
  /-- `sInf` is the greatest lower bound. -/
  le_sInf : ∀ {s : Set τ} {b : τ}, (∀ a ∈ s, b ≤ a) → b ≤ sInf s
  /-- `sSup` is an upper bound. -/
  le_sSup : ∀ {s : Set τ} {a : τ}, a ∈ s → a ≤ sSup s
  /-- `sSup` is the least upper bound. -/
  sSup_le : ∀ {s : Set τ} {b : τ}, (∀ a ∈ s, a ≤ b) → sSup s ≤ b

namespace Interpretation

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {τ : Type t} {D : Type d}

/-- Evaluate a term `t` under interpretation `I` and variable assignment `ρ : V → D`
(`main.tex:253-254`). -/
def evalTerm (I : Interpretation L τ D) (ρ : V → D) : L.Term V → D
  | .var v => ρ v
  | .func f ts => I.funMap f fun i => I.evalTerm ρ (ts i)

@[simp]
theorem evalTerm_var (I : Interpretation L τ D) (ρ : V → D) (v : V) :
    I.evalTerm ρ (Language.Term.var v) = ρ v := by
  unfold evalTerm; rfl

@[simp]
theorem evalTerm_func (I : Interpretation L τ D) (ρ : V → D) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) :
    I.evalTerm ρ (Language.Term.func f ts) = I.funMap f fun i => I.evalTerm ρ (ts i) := by
  conv_lhs => unfold evalTerm

theorem evalTerm_subst (I : Interpretation L τ D) (ρ : W → D) (σ : V → L.Term W) (t : L.Term V) :
    I.evalTerm ρ (t.subst σ) = I.evalTerm (fun v => I.evalTerm ρ (σ v)) t := by
  induction t with
  | var v => simp
  | func f ts ih =>
    simp only [Language.Term.subst, evalTerm_func]
    congr 1
    funext i
    exact ih i

theorem evalTerm_relabel (I : Interpretation L τ D) (ρ : W → D) (g : V → W) (t : L.Term V) :
    I.evalTerm ρ (t.relabel g) = I.evalTerm (ρ ∘ g) t := by
  induction t with
  | var v => simp
  | func f ts ih =>
    simp only [Language.Term.relabel, evalTerm_func]
    congr 1
    funext i
    exact ih i

/-- Evaluate an atom `P(t₁, ..., tₙ)` under `I` and `ρ` (`main.tex:255`). -/
def evalAtom (I : Interpretation L τ D) (ρ : V → D) (A : Atom L V) : τ :=
  I.relVal A.rel fun i => I.evalTerm ρ (A.args i)

@[simp]
theorem evalAtom_mk (I : Interpretation L τ D) (ρ : V → D) {n : ℕ}
    (r : L.Relations n) (ts : Fin n → L.Term V) :
    I.evalAtom ρ ⟨n, r, ts⟩ = I.relVal r fun i => I.evalTerm ρ (ts i) := by
  unfold evalAtom; rfl

theorem evalAtom_subst (I : Interpretation L τ D) (ρ : W → D) (σ : V → L.Term W) (A : Atom L V) :
    I.evalAtom ρ (A.subst σ) = I.evalAtom (fun v => I.evalTerm ρ (σ v)) A := by
  cases A with | mk n r ts =>
  unfold evalAtom Atom.subst
  congr 1
  funext i
  exact I.evalTerm_subst ρ σ (ts i)

theorem evalAtom_relabel (I : Interpretation L τ D) (ρ : W → D) (g : V → W) (A : Atom L V) :
    I.evalAtom ρ (A.relabel g) = I.evalAtom (ρ ∘ g) A := by
  cases A with | mk n r ts =>
  unfold evalAtom Atom.relabel
  congr 1
  funext i
  exact I.evalTerm_relabel ρ g (ts i)

section TruthDomain

variable [LinguisticTruthDomain τ]

/-- Evaluate a literal `A^α` under `I` and `ρ` (`main.tex:257-267`). -/
def evalLiteral (I : Interpretation L τ D) (ρ : V → D) (lit : Literal L V τ) : τ :=
  evalLitVal (I.evalAtom ρ lit.atom) lit.val

theorem evalLiteral_subst (I : Interpretation L τ D) (ρ : W → D) (σ : V → L.Term W)
    (lit : Literal L V τ) :
    I.evalLiteral ρ (lit.subst σ) = I.evalLiteral (fun v => I.evalTerm ρ (σ v)) lit := by
  unfold evalLiteral Literal.subst
  rw [I.evalAtom_subst]

theorem evalLiteral_relabel (I : Interpretation L τ D) (ρ : W → D) (g : V → W)
    (lit : Literal L V τ) :
    I.evalLiteral ρ (lit.relabel g) = I.evalLiteral (ρ ∘ g) lit := by
  unfold evalLiteral Literal.relabel
  rw [I.evalAtom_relabel]

/-- Evaluate a clause `L₁ ∨ ... ∨ Lₙ` (and `⊥` for the empty clause `□`) under `I` and `ρ`
(`main.tex:223, 273`). -/
def evalClause (I : Interpretation L τ D) (ρ : V → D) (C : Clause L V τ) : τ :=
  C.sup (I.evalLiteral ρ)

theorem evalClause_empty (I : Interpretation L τ D) (ρ : V → D) :
    I.evalClause ρ (emptyClause : Clause L V τ) = ⊥ := by
  unfold evalClause emptyClause
  exact Finset.sup_empty

theorem evalClause_lt_neutral_iff (I : Interpretation L τ D) (ρ : V → D) (C : Clause L V τ) :
    I.evalClause ρ C < LinguisticTruthDomain.neutral ↔
      ∀ lit ∈ C, I.evalLiteral ρ lit < LinguisticTruthDomain.neutral := by
  unfold evalClause
  exact Finset.sup_lt_iff LinguisticTruthDomain.bot_lt_neutral

theorem neutral_le_evalClause_iff (I : Interpretation L τ D) (ρ : V → D) (C : Clause L V τ) :
    LinguisticTruthDomain.neutral ≤ I.evalClause ρ C ↔
      ∃ lit ∈ C, LinguisticTruthDomain.neutral ≤ I.evalLiteral ρ lit := by
  rw [← not_lt, I.evalClause_lt_neutral_iff]
  push Not
  exact Iff.rfl

theorem evalClause_subst (I : Interpretation L τ D) (ρ : W → D) (σ : V → L.Term W)
    (C : Clause L V τ) :
    I.evalClause ρ (Clause.subst σ C) = I.evalClause (fun v => I.evalTerm ρ (σ v)) C := by
  classical
  unfold evalClause Clause.subst
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun lit _ => ?_
  exact I.evalLiteral_subst ρ σ lit

theorem evalClause_relabel (I : Interpretation L τ D) (ρ : W → D) (g : V → W)
    (C : Clause L V τ) :
    I.evalClause ρ (Clause.relabel g C) = I.evalClause (ρ ∘ g) C := by
  classical
  unfold evalClause Clause.relabel
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun lit _ => ?_
  exact I.evalLiteral_relabel ρ g lit

/-- Evaluate a general linguistic first-order formula under `I` and `ρ` (`main.tex:268-279`). -/
noncomputable def evalFormula [CompleteTruthDomain τ] (I : Interpretation L τ D) :
    (V → D) → Formula L V τ → τ
  | ρ, .lit l => I.evalLiteral ρ l
  | ρ, .or F G => LinguisticTruthDomain.lor (I.evalFormula ρ F) (I.evalFormula ρ G)
  | ρ, .and F G => LinguisticTruthDomain.land (I.evalFormula ρ F) (I.evalFormula ρ G)
  | ρ, .imp F G => LinguisticTruthDomain.limp (I.evalFormula ρ F) (I.evalFormula ρ G)
  | ρ, .iff F G => LinguisticTruthDomain.liff (I.evalFormula ρ F) (I.evalFormula ρ G)
  | ρ, .not F => LinguisticTruthDomain.lneg (I.evalFormula ρ F)
  | ρ, .all x F =>
    CompleteTruthDomain.sInf
      (Set.range fun d : D =>
        I.evalFormula (fun v => by classical exact if v = x then d else ρ v) F)
  | ρ, .ex x F =>
    CompleteTruthDomain.sSup
      (Set.range fun d : D =>
        I.evalFormula (fun v => by classical exact if v = x then d else ρ v) F)

@[simp]
theorem evalFormula_lit [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (l : Literal L V τ) : I.evalFormula ρ (.lit l) = I.evalLiteral ρ l := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_or [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (F G : Formula L V τ) :
    I.evalFormula ρ (.or F G) =
      LinguisticTruthDomain.lor (I.evalFormula ρ F) (I.evalFormula ρ G) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_and [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (F G : Formula L V τ) :
    I.evalFormula ρ (.and F G) =
      LinguisticTruthDomain.land (I.evalFormula ρ F) (I.evalFormula ρ G) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_imp [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (F G : Formula L V τ) :
    I.evalFormula ρ (.imp F G) =
      LinguisticTruthDomain.limp (I.evalFormula ρ F) (I.evalFormula ρ G) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_iff [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (F G : Formula L V τ) :
    I.evalFormula ρ (.iff F G) =
      LinguisticTruthDomain.liff (I.evalFormula ρ F) (I.evalFormula ρ G) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_not [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (F : Formula L V τ) :
    I.evalFormula ρ (.not F) = LinguisticTruthDomain.lneg (I.evalFormula ρ F) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_all [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (x : V) (F : Formula L V τ) :
    I.evalFormula ρ (.all x F) =
      CompleteTruthDomain.sInf
        (Set.range fun d : D =>
          I.evalFormula (fun v => by classical exact if v = x then d else ρ v) F) := by
  conv_lhs => unfold evalFormula

@[simp]
theorem evalFormula_ex [CompleteTruthDomain τ] (I : Interpretation L τ D) (ρ : V → D)
    (x : V) (F : Formula L V τ) :
    I.evalFormula ρ (.ex x F) =
      CompleteTruthDomain.sSup
        (Set.range fun d : D =>
          I.evalFormula (fun v => by classical exact if v = x then d else ρ v) F) := by
  conv_lhs => unfold evalFormula

theorem neutral_le_evalFormula_all_iff [CompleteTruthDomain τ] (I : Interpretation L τ D)
    (ρ : V → D) (x : V) (F : Formula L V τ) :
    LinguisticTruthDomain.neutral ≤ I.evalFormula ρ (.all x F) ↔
      ∀ d : D, LinguisticTruthDomain.neutral ≤
        I.evalFormula (fun v => by classical exact if v = x then d else ρ v) F := by
  conv_lhs => unfold evalFormula
  constructor
  · intro h d
    exact le_trans h (CompleteTruthDomain.sInf_le ⟨d, rfl⟩)
  · intro h
    refine CompleteTruthDomain.le_sInf ?_
    rintro _ ⟨d, rfl⟩
    exact h d

end TruthDomain

end Interpretation

/-! ### Satisfaction, Validity, Consequence, and Logical Equivalence (`main.tex:283-296`) -/

section Satisfaction

variable {L : Language.{u, v}} {V : Type w} {τ : Type t} [LinguisticTruthDomain τ]

/-- `I` satisfies formula `F` under assignment `ρ` iff `I_ρ(F) ≥ W` (`main.tex:286`). -/
def SatisfiesFormulaAt [CompleteTruthDomain τ] {D : Type d} (I : Interpretation L τ D)
    (ρ : V → D) (F : Formula L V τ) : Prop :=
  LinguisticTruthDomain.neutral ≤ I.evalFormula ρ F

theorem satisfiesFormulaAt_iff [CompleteTruthDomain τ] {D : Type d} {I : Interpretation L τ D}
    {ρ : V → D} {F : Formula L V τ} :
    SatisfiesFormulaAt I ρ F ↔ LinguisticTruthDomain.neutral ≤ I.evalFormula ρ F := Iff.rfl

/-- `I` is a model of formula `F` (`I ⊨ F`) iff `I_ρ(F) ≥ W` for all assignments `ρ`
(`main.tex:286`). -/
def SatisfiesFormula [CompleteTruthDomain τ] {D : Type d} (I : Interpretation L τ D)
    (F : Formula L V τ) : Prop :=
  ∀ ρ : V → D, SatisfiesFormulaAt I ρ F

theorem satisfiesFormula_iff [CompleteTruthDomain τ] {D : Type d} {I : Interpretation L τ D}
    {F : Formula L V τ} :
    SatisfiesFormula I F ↔ ∀ ρ : V → D, SatisfiesFormulaAt I ρ F := Iff.rfl

/-- A formula `F` is satisfiable iff it has a model over some nonempty domain `D`
(`main.tex:286`). -/
def SatisfiableFormula [CompleteTruthDomain τ] (F : Formula L V τ) : Prop :=
  ∃ (D : Type max u v w t) (_ : Nonempty D) (I : Interpretation L τ D), SatisfiesFormula I F

/-- A formula `F` is unsatisfiable iff it has no model (`main.tex:287`). -/
def UnsatisfiableFormula [CompleteTruthDomain τ] (F : Formula L V τ) : Prop :=
  ¬ SatisfiableFormula F

/-- A formula `F` is valid iff every interpretation over every nonempty domain satisfies `F`
(`main.tex:288`). -/
def ValidFormula [CompleteTruthDomain τ] (F : Formula L V τ) : Prop :=
  ∀ (D : Type max u v w t) [Nonempty D] (I : Interpretation L τ D), SatisfiesFormula I F

/-- `G` is a logical consequence of `Fs` (`main.tex:289`). -/
def LogicalConsequence [CompleteTruthDomain τ] (Fs : Set (Formula L V τ))
    (G : Formula L V τ) : Prop :=
  ∀ (D : Type max u v w t) [Nonempty D] (I : Interpretation L τ D),
    (∀ F ∈ Fs, SatisfiesFormula I F) → SatisfiesFormula I G

theorem logicalConsequence_iff [CompleteTruthDomain τ] {Fs : Set (Formula L V τ)}
    {G : Formula L V τ} :
    LogicalConsequence Fs G ↔
      ∀ (D : Type max u v w t) [Nonempty D] (I : Interpretation L τ D),
        (∀ F ∈ Fs, SatisfiesFormula I F) → SatisfiesFormula I G := Iff.rfl

/-- Two formulae `F` and `G` are logically equivalent (`F ≡ G`, `defi:equivalent`,
`main.tex:293-296`). -/
def LogicallyEquivalent [CompleteTruthDomain τ] (F G : Formula L V τ) : Prop :=
  LogicalConsequence {F} G ∧ LogicalConsequence {G} F

theorem logicallyEquivalent_iff [CompleteTruthDomain τ] {F G : Formula L V τ} :
    LogicallyEquivalent F G ↔ LogicalConsequence {F} G ∧ LogicalConsequence {G} F := Iff.rfl

/-- `I` satisfies a clause `C` iff `I_ρ(C) ≥ W` for every variable assignment `ρ : V → D`
(`main.tex:286, 333-335`). -/
def SatisfiesClause {D : Type d} (I : Interpretation L τ D) (C : Clause L V τ) : Prop :=
  ∀ ρ : V → D, LinguisticTruthDomain.neutral ≤ I.evalClause ρ C

theorem satisfiesClause_iff {D : Type d} {I : Interpretation L τ D} {C : Clause L V τ} :
    SatisfiesClause I C ↔ ∀ ρ : V → D, LinguisticTruthDomain.neutral ≤ I.evalClause ρ C := Iff.rfl

/-- `I` satisfies a clause set `S` iff `I` satisfies every clause `C ∈ S`. -/
def SatisfiesClauseSet {D : Type d} (I : Interpretation L τ D) (S : ClauseSet L V τ) : Prop :=
  ∀ C ∈ S, SatisfiesClause I C

theorem satisfiesClauseSet_iff {D : Type d} {I : Interpretation L τ D} {S : ClauseSet L V τ} :
    SatisfiesClauseSet I S ↔ ∀ C ∈ S, SatisfiesClause I C := Iff.rfl

/-- Unrestricted satisfiability of a clause set `S` (allowing `I(P) = W`). -/
def SatisfiableClauseSet (S : ClauseSet L V τ) : Prop :=
  ∃ (D : Type max u v w) (_ : Nonempty D) (I : Interpretation L τ D), SatisfiesClauseSet I S

theorem satisfiableClauseSet_iff {S : ClauseSet L V τ} :
    SatisfiableClauseSet S ↔
      ∃ (D : Type max u v w) (_ : Nonempty D) (I : Interpretation L τ D),
        SatisfiesClauseSet I S := Iff.rfl

/-- Unrestricted unsatisfiability of a clause set `S`. -/
def UnsatisfiableClauseSet (S : ClauseSet L V τ) : Prop :=
  ¬ SatisfiableClauseSet S

theorem unsatisfiableClauseSet_iff {S : ClauseSet L V τ} :
    UnsatisfiableClauseSet S ↔ ¬ SatisfiableClauseSet S := Iff.rfl

/-- Non-neutral satisfiability of a clause set `S`: there exists a nonempty domain `D` and a
non-neutral interpretation `I` (`P^A : D^n → X̄ \ {W}`) satisfying `S`. -/
def SatisfiableClauseSetNonNeutral (S : ClauseSet L V τ) : Prop :=
  ∃ (D : Type max u v w) (_ : Nonempty D) (I : Interpretation L τ D),
    I.IsNonNeutral ∧ SatisfiesClauseSet I S

theorem satisfiableClauseSetNonNeutral_iff {S : ClauseSet L V τ} :
    SatisfiableClauseSetNonNeutral S ↔
      ∃ (D : Type max u v w) (_ : Nonempty D) (I : Interpretation L τ D),
        I.IsNonNeutral ∧ SatisfiesClauseSet I S := Iff.rfl

/-- Non-neutral unsatisfiability of a clause set `S`. -/
def UnsatisfiableClauseSetNonNeutral (S : ClauseSet L V τ) : Prop :=
  ¬ SatisfiableClauseSetNonNeutral S

theorem unsatisfiableClauseSetNonNeutral_iff {S : ClauseSet L V τ} :
    UnsatisfiableClauseSetNonNeutral S ↔ ¬ SatisfiableClauseSetNonNeutral S := Iff.rfl

omit [LinguisticTruthDomain τ] in
theorem evalAtom_eq {D : Type d} (I : Interpretation L τ D) (ρ : V → D) (A : Atom L V) :
    I.evalAtom ρ A = I.relVal A.rel (fun i => I.evalTerm ρ (A.args i)) := by
  unfold Interpretation.evalAtom; rfl

theorem evalLiteral_eq {D : Type d} (I : Interpretation L τ D) (ρ : V → D)
    (lit : Literal L V τ) :
    I.evalLiteral ρ lit = evalLitVal (I.evalAtom ρ lit.atom) lit.val := by
  unfold Interpretation.evalLiteral; rfl

theorem evalClause_eq_sup {D : Type d} (I : Interpretation L τ D) (ρ : V → D)
    (C : Clause L V τ) :
    I.evalClause ρ C = C.sup (I.evalLiteral ρ) := by
  unfold Interpretation.evalClause; rfl

omit [LinguisticTruthDomain τ] in
theorem emptyClause_eq_empty : (emptyClause : Clause L V τ) = ∅ := by
  unfold emptyClause; rfl

theorem not_satisfiesClause_empty {D : Type d} [Nonempty D] (I : Interpretation L τ D) :
    ¬ SatisfiesClause I (emptyClause : Clause L V τ) := by
  intro h
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have h1 := h (fun _ => d₀)
  rw [I.evalClause_empty] at h1
  exact not_le_of_gt LinguisticTruthDomain.bot_lt_neutral h1

theorem satisfiesClause_subst {D : Type d} {W : Type w'} {I : Interpretation L τ D}
    {C : Clause L V τ} (h : SatisfiesClause I C) (σ : V → L.Term W) :
    SatisfiesClause I (Clause.subst σ C) := by
  intro ρ
  rw [I.evalClause_subst]
  exact h (fun v => I.evalTerm ρ (σ v))

theorem satisfiesClause_relabel {D : Type d} {W : Type w'} {I : Interpretation L τ D}
    {C : Clause L V τ} (h : SatisfiesClause I C) (g : V → W) :
    SatisfiesClause I (Clause.relabel g C) := by
  intro ρ
  rw [I.evalClause_relabel]
  exact h (ρ ∘ g)

/-- Under unrestricted semantics allowing `I(P) = W`, the constant-`W` interpretation satisfies
every clause set that does not already contain the empty clause `□` (underlying the
formalization-note counterexample for `theo:completeness`). -/
theorem constant_neutral_satisfies_of_empty_not_mem (S : ClauseSet L V τ)
    (hno : emptyClause ∉ S) : SatisfiableClauseSet S := by
  refine ⟨PUnit, ⟨PUnit.unit⟩, ⟨fun _ _ => PUnit.unit, fun _ _ => LinguisticTruthDomain.neutral⟩,
    fun C hC ρ => ?_⟩
  have hne : C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hno (by unfold emptyClause; rw [← hemp]; exact hC)
  rcases hne with ⟨lit, hlit⟩
  rw [Interpretation.neutral_le_evalClause_iff]
  refine ⟨lit, hlit, ?_⟩
  unfold Interpretation.evalLiteral Interpretation.evalAtom
  rw [evalLitVal_neutral_left]

end Satisfaction

end Papers.arxiv_1403_6237
