module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Sadeghi, "Cauchy's Equations and Ulam's
   Problem", arXiv:1406.1979v1, https://arxiv.org/abs/1406.1979v1. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import PaperLib.Topology.EMetricSpace.DiazMargolis
public import PaperLib.Topology.EMetricSpace.WeightedFunctionSpace

/-!
# Core Definitions for "Cauchy's Equations and Ulam's Problem"

Formalizes the paper-wide definitions from `arXiv:1406.1979v1`:
two-variable and single-variable functional equations, solution sets,
Hyers–Ulam–Rassias stability, Hyers–Ulam stability, superstability, hyperstability,
common Hyers–Ulam–Rassias stability (`CHUR-stable`), and the semigroup/algebra auxiliary sets
`N_{g,ψ}` and `M_f` with the scalar extraction map `f̂`.

## Main declarations

- `TwoVarFuncEq`, `TwoVarFuncEq.IsSolution`, `TwoVarFuncEq.solutionSet`: two-variable functional
  equation `G₁(f(g₁(x,y)), f(g₂(x,y))) = G₂(f(g₃(x,y)), f(g₄(x,y)))`.
- `SingleVarFuncEq`, `SingleVarFuncEq.IsSolution`, `SingleVarFuncEq.solutionSet`: single-variable
  functional equation `G₁(f(g₁(x))) = G₂(f(g₂(x)))` and affine/linear instances.
- `IsHURStable`, `IsHUStable`, `IsSuperstable`, `IsHyperstable`: stability notions on metric spaces.
- `IsSingleVarHURStable`, `IsSingleVarHUStable`, `IsSingleVarHyperstable`,
  `IsSingleVarCHURStable`: single-variable and common stability notions.
- `superstabSet` (`N_{g,ψ}`), `scalarLocus` (`M_f`), `scalarExtract` (`f̂`), `asympRadiusSet`
  (`\mathfrak{S}`).

## Source correspondence

- Definition 1.1 (eq. `(1.1)`): `TwoVarFuncEq`, `SingleVarFuncEq`, `solutionSet`.
- Definition 1.2 (eqs. `(1.2)`–`(1.3)`): `IsHURStable`, `IsHUStable`.
- Definition 1.3 (eqs. `(1.4)`–`(1.5)`): `IsSuperstable`.
- Definition 1.4: `IsHyperstable`.
- Definition 1.13: generalized complete metric space (`EMetricSpace` + `CompleteSpace`).
- Definition 2.1 (eq. `(2.2)`): `superstabSet`.
- Definition 2.2: `scalarLocus`, `scalarExtract`.
- Section 4 (`\mathfrak{S}`): `asympRadiusSet`.
- Definition 5.9: `IsSingleVarCHURStable`.

## Formalization notes

- Definition 1.2 (eq. `(1.2)`) prints `G₂[f(g₁(x,y)), f(g₂(x,y))]` on the right instead of
  `G₂[f(g₃(x,y)), f(g₄(x,y))]`; formalized with `(g₃, g₄)` matching eq. `(1.1)`.
- Definition 1.3 (eq. `(1.5)`) writes `d(f(x)) ≤ φ(x)` using unary `d` for
  norm/distance from a basepoint; parameterized explicitly via `dist (f x) b₀ ≤ φ x` (where
  `b₀ = 0` in normed spaces).
- Definition 2.2 defines `f̂(a)` via `f̂(a) • 1_B = f(a)` on `M_f`; for the
  degenerate zero algebra (`1_B = 0`), `c • 1_B = 0` does not uniquely determine `c`, so we guard
  with `1_B ≠ 0` (setting `f̂(a) = 1` otherwise).
- Section 4 (`\mathfrak{S}`) requires `ρ(x + n • x₀, y + n • y₀) → ∞` for all
  `x₀, y₀, x, y ∈ E₁`; taking `x₀ = y₀ = 0` makes that set empty, and `ρ₂(x,y) = ‖x + y‖` also
  fails at `x₀ = -y₀`. We record both the verbatim predicate (`asympRadiusSetVerbatim`) and the
  repaired nontrivial-direction predicate (`asympRadiusSet`).
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Function Set
open scoped Topology

section FunctionalEquations

/-- A two-variable functional equation `ℑ(S, B)` of the form
`G₁ (f (g₁ x y)) (f (g₂ x y)) = G₂ (f (g₃ x y)) (f (g₄ x y))`. -/
@[ext]
structure TwoVarFuncEq (S : Type*) (B : Type*) where
  /-- First domain binary combinator. -/
  g₁ : S → S → S
  /-- Second domain binary combinator. -/
  g₂ : S → S → S
  /-- Third domain binary combinator. -/
  g₃ : S → S → S
  /-- Fourth domain binary combinator. -/
  g₄ : S → S → S
  /-- Left-hand codomain binary combinator. -/
  G₁ : B → B → B
  /-- Right-hand codomain binary combinator. -/
  G₂ : B → B → B

/-- Left-hand side evaluation of a two-variable functional equation `E` at `f : S → B`. -/
def TwoVarFuncEq.lhs {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) (x y : S) : B :=
  E.G₁ (f (E.g₁ x y)) (f (E.g₂ x y))

/-- Right-hand side evaluation of a two-variable functional equation `E` at `f : S → B`. -/
def TwoVarFuncEq.rhs {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) (x y : S) : B :=
  E.G₂ (f (E.g₃ x y)) (f (E.g₄ x y))

theorem TwoVarFuncEq.lhs_apply {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) (x y : S) :
    E.lhs f x y = E.G₁ (f (E.g₁ x y)) (f (E.g₂ x y)) := by rfl

theorem TwoVarFuncEq.rhs_apply {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) (x y : S) :
    E.rhs f x y = E.G₂ (f (E.g₃ x y)) (f (E.g₄ x y)) := by rfl

/-- Predicate expressing that `f : S → B` is a solution of `E`, i.e. `f ∈ Z_{ℑ(S,B)}`. -/
def TwoVarFuncEq.IsSolution {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) : Prop :=
  ∀ x y : S, E.lhs f x y = E.rhs f x y

theorem TwoVarFuncEq.isSolution_iff {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) :
    E.IsSolution f ↔ ∀ x y : S, E.G₁ (f (E.g₁ x y)) (f (E.g₂ x y)) =
      E.G₂ (f (E.g₃ x y)) (f (E.g₄ x y)) := by
  simp only [TwoVarFuncEq.IsSolution, TwoVarFuncEq.lhs_apply, TwoVarFuncEq.rhs_apply]

/-- Solution set `Z_{ℑ(S,B)}` of a two-variable functional equation `E`. -/
def TwoVarFuncEq.solutionSet {S B : Type*} (E : TwoVarFuncEq S B) : Set (S → B) :=
  {f : S → B | E.IsSolution f}

@[simp]
theorem TwoVarFuncEq.mem_solutionSet_iff {S B : Type*} (E : TwoVarFuncEq S B) (f : S → B) :
    f ∈ E.solutionSet ↔ E.IsSolution f := by rfl

/-- The Cauchy additive functional equation `f (x + y) = f x + f y`. -/
def cauchyAdditiveEq (S B : Type*) [Add S] [Add B] : TwoVarFuncEq S B where
  g₁ x y := x + y
  g₂ x _ := x
  g₃ x _ := x
  g₄ _ y := y
  G₁ u _ := u
  G₂ u v := u + v

@[simp]
theorem cauchyAdditiveEq_lhs {S B : Type*} [Add S] [Add B] (f : S → B) (x y : S) :
    (cauchyAdditiveEq S B).lhs f x y = f (x + y) := by rfl

@[simp]
theorem cauchyAdditiveEq_rhs {S B : Type*} [Add S] [Add B] (f : S → B) (x y : S) :
    (cauchyAdditiveEq S B).rhs f x y = f x + f y := by rfl

@[simp]
theorem cauchyAdditiveEq_isSolution_iff {S B : Type*} [Add S] [Add B] (f : S → B) :
    (cauchyAdditiveEq S B).IsSolution f ↔ ∀ x y : S, f (x + y) = f x + f y := by
  simp only [TwoVarFuncEq.IsSolution, cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs]

/-- The Cauchy multiplicative/exponential functional equation `f (x * y) = f x * f y`. -/
def cauchyMulEq (S B : Type*) [Mul S] [Mul B] : TwoVarFuncEq S B where
  g₁ x y := x * y
  g₂ x _ := x
  g₃ x _ := x
  g₄ _ y := y
  G₁ u _ := u
  G₂ u v := u * v

@[simp]
theorem cauchyMulEq_lhs {S B : Type*} [Mul S] [Mul B] (f : S → B) (x y : S) :
    (cauchyMulEq S B).lhs f x y = f (x * y) := by rfl

@[simp]
theorem cauchyMulEq_rhs {S B : Type*} [Mul S] [Mul B] (f : S → B) (x y : S) :
    (cauchyMulEq S B).rhs f x y = f x * f y := by rfl

@[simp]
theorem cauchyMulEq_isSolution_iff {S B : Type*} [Mul S] [Mul B] (f : S → B) :
    (cauchyMulEq S B).IsSolution f ↔ ∀ x y : S, f (x * y) = f x * f y := by
  simp only [TwoVarFuncEq.IsSolution, cauchyMulEq_lhs, cauchyMulEq_rhs]

/-- A single-variable functional equation `G₁ (x, f (g₁ x)) = G₂ (x, f (g₂ x))`. -/
@[ext]
structure SingleVarFuncEq (S : Type*) (B : Type*) where
  /-- Domain transformation on the left-hand side. -/
  g₁ : S → S
  /-- Domain transformation on the right-hand side. -/
  g₂ : S → S
  /-- Left-hand evaluator `(x, f (g₁ x)) ↦ B`. -/
  G₁ : S → B → B
  /-- Right-hand evaluator `(x, f (g₂ x)) ↦ B`. -/
  G₂ : S → B → B

/-- Left-hand side evaluation of a single-variable functional equation `E`. -/
def SingleVarFuncEq.lhs {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) (x : S) : B :=
  E.G₁ x (f (E.g₁ x))

/-- Right-hand side evaluation of a single-variable functional equation `E`. -/
def SingleVarFuncEq.rhs {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) (x : S) : B :=
  E.G₂ x (f (E.g₂ x))

theorem SingleVarFuncEq.lhs_apply {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) (x : S) :
    E.lhs f x = E.G₁ x (f (E.g₁ x)) := by rfl

theorem SingleVarFuncEq.rhs_apply {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) (x : S) :
    E.rhs f x = E.G₂ x (f (E.g₂ x)) := by rfl

/-- Predicate expressing that `f : S → B` solves the single-variable equation `E`. -/
def SingleVarFuncEq.IsSolution {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) : Prop :=
  ∀ x : S, E.lhs f x = E.rhs f x

theorem SingleVarFuncEq.isSolution_iff {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) :
    E.IsSolution f ↔ ∀ x : S, E.G₁ x (f (E.g₁ x)) = E.G₂ x (f (E.g₂ x)) := by
  simp only [SingleVarFuncEq.IsSolution, SingleVarFuncEq.lhs_apply, SingleVarFuncEq.rhs_apply]

/-- Solution set of a single-variable functional equation `E`. -/
def SingleVarFuncEq.solutionSet {S B : Type*} (E : SingleVarFuncEq S B) : Set (S → B) :=
  {f : S → B | E.IsSolution f}

@[simp]
theorem SingleVarFuncEq.mem_solutionSet_iff {S B : Type*} (E : SingleVarFuncEq S B) (f : S → B) :
    f ∈ E.solutionSet ↔ E.IsSolution f := by rfl

/-- General affine/linear single-variable equation `f (ρ x) = p x • f x + q x`. -/
def linearSingleVarEq {S F B : Type*} [SMul F B] [Add B] (ρ : S → S) (p : S → F)
    (q : S → B) : SingleVarFuncEq S B where
  g₁ := ρ
  g₂ := id
  G₁ _ y := y
  G₂ x y := p x • y + q x

@[simp]
theorem linearSingleVarEq_lhs {S F B : Type*} [SMul F B] [Add B] (ρ : S → S) (p : S → F)
    (q : S → B) (f : S → B) (x : S) :
    (linearSingleVarEq ρ p q).lhs f x = f (ρ x) := by rfl

@[simp]
theorem linearSingleVarEq_rhs {S F B : Type*} [SMul F B] [Add B] (ρ : S → S) (p : S → F)
    (q : S → B) (f : S → B) (x : S) :
    (linearSingleVarEq ρ p q).rhs f x = p x • f x + q x := by rfl

@[simp]
theorem linearSingleVarEq_isSolution_iff {S F B : Type*} [SMul F B] [Add B] (ρ : S → S)
    (p : S → F) (q : S → B) (f : S → B) :
    (linearSingleVarEq ρ p q).IsSolution f ↔ ∀ x : S, f (ρ x) = p x • f x + q x := by
  simp only [SingleVarFuncEq.IsSolution, linearSingleVarEq_lhs, linearSingleVarEq_rhs]

end FunctionalEquations

section StabilityDefinitions

/-- Hyers–Ulam–Rassias stability (`HUR-stable`) of a two-variable functional equation `E` on
`(S, B)` with controls `(φ, ψ)`. -/
def IsHURStable {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
    ∃ T ∈ E.solutionSet, ∀ x : S, dist (f x) (T x) ≤ ψ x

theorem isHURStable_iff {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) :
    IsHURStable E φ ψ ↔ ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
      ∃ T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x := by
  simp [IsHURStable]

/-- Hyers–Ulam–Rassias stability with a **unique** approximating solution `T ∈ Z_{ℑ(S,B)}`. -/
def IsHURStableUnique {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
    ∃! T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x

theorem isHURStableUnique_iff {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) :
    IsHURStableUnique E φ ψ ↔ ∀ f : S → B,
      (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
      ∃! T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x := by rfl

/-- Hyers–Ulam stability (`HU-stable`) of `E` on `(S, B)` with constant controls `(δ, ε)`. -/
def IsHUStable {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B) (δ ε : ℝ) : Prop :=
  IsHURStable E (fun _ _ ↦ δ) (fun _ ↦ ε)

theorem isHUStable_iff {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B) (δ ε : ℝ) :
    IsHUStable E δ ε ↔ ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ δ) →
      ∃ T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ε := by
  rw [IsHUStable, isHURStable_iff]

/-- Superstability of a two-variable functional equation `E` on `(S, B)` with basepoint `b₀ ∈ B`
and controls `(φ, ψ)`: any `f` satisfying the `φ`-inequality either solves `E` or satisfies
`dist (f x) b₀ ≤ ψ x` for all `x`. -/
def IsSuperstable {S B : Type*} [PseudoMetricSpace B] (b₀ : B) (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
    E.IsSolution f ∨ ∀ x : S, dist (f x) b₀ ≤ ψ x

theorem isSuperstable_iff {S B : Type*} [PseudoMetricSpace B] (b₀ : B) (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) (ψ : S → ℝ) :
    IsSuperstable b₀ E φ ψ ↔ ∀ f : S → B,
      (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) →
      E.IsSolution f ∨ ∀ x : S, dist (f x) b₀ ≤ ψ x := by rfl

/-- Hyperstability of a two-variable functional equation `E` on `(S, B)` with control `φ`. -/
def IsHyperstable {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) → E.IsSolution f

theorem isHyperstable_iff {S B : Type*} [PseudoMetricSpace B] (E : TwoVarFuncEq S B)
    (φ : S → S → ℝ) :
    IsHyperstable E φ ↔ ∀ f : S → B,
      (∀ x y : S, dist (E.lhs f x y) (E.rhs f x y) ≤ φ x y) → E.IsSolution f := by rfl

/-- Single-variable Hyers–Ulam–Rassias stability (`HUR-stable`) of `E` on `(S, B)` with controls
`(φ, ψ)`. -/
def IsSingleVarHURStable {S B : Type*} [PseudoMetricSpace B] (E : SingleVarFuncEq S B)
    (φ ψ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x : S, dist (E.lhs f x) (E.rhs f x) ≤ φ x) →
    ∃ T ∈ E.solutionSet, ∀ x : S, dist (f x) (T x) ≤ ψ x

theorem isSingleVarHURStable_iff {S B : Type*} [PseudoMetricSpace B] (E : SingleVarFuncEq S B)
    (φ ψ : S → ℝ) :
    IsSingleVarHURStable E φ ψ ↔ ∀ f : S → B, (∀ x : S, dist (E.lhs f x) (E.rhs f x) ≤ φ x) →
      ∃ T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x := by
  simp [IsSingleVarHURStable]

/-- Single-variable Hyers–Ulam–Rassias stability with a unique approximating solution. -/
def IsSingleVarHURStableUnique {S B : Type*} [PseudoMetricSpace B] (E : SingleVarFuncEq S B)
    (φ ψ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ x : S, dist (E.lhs f x) (E.rhs f x) ≤ φ x) →
    ∃! T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x

theorem isSingleVarHURStableUnique_iff {S B : Type*} [PseudoMetricSpace B]
    (E : SingleVarFuncEq S B) (φ ψ : S → ℝ) :
    IsSingleVarHURStableUnique E φ ψ ↔ ∀ f : S → B,
      (∀ x : S, dist (E.lhs f x) (E.rhs f x) ≤ φ x) →
      ∃! T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ψ x := by rfl

/-- Single-variable Hyers–Ulam stability (`HU-stable`) with constant controls `(δ, ε)`. -/
def IsSingleVarHUStable {S B : Type*} [PseudoMetricSpace B] (E : SingleVarFuncEq S B)
    (δ ε : ℝ) : Prop :=
  IsSingleVarHURStable E (fun _ ↦ δ) (fun _ ↦ ε)

theorem isSingleVarHUStable_iff {S B : Type*} [PseudoMetricSpace B] (E : SingleVarFuncEq S B)
    (δ ε : ℝ) :
    IsSingleVarHUStable E δ ε ↔ ∀ f : S → B, (∀ x : S, dist (E.lhs f x) (E.rhs f x) ≤ δ) →
      ∃ T : S → B, E.IsSolution T ∧ ∀ x : S, dist (f x) (T x) ≤ ε := by
  rw [IsSingleVarHUStable, isSingleVarHURStable_iff]

/-- Common Hyers–Ulam–Rassias stability (`CHUR-stable`) for a family `{E_i}_{i ∈ I}` of
single-variable functional equations with controls `({ψ_i}_{i ∈ I}, φ)`. -/
def IsSingleVarCHURStable {S B : Type*} [PseudoMetricSpace B] {I : Type*}
    (E : I → SingleVarFuncEq S B) (ψ : I → S → ℝ) (φ : S → ℝ) : Prop :=
  ∀ f : S → B, (∀ i : I, ∀ x : S, dist ((E i).lhs f x) ((E i).rhs f x) ≤ ψ i x) →
    ∃ T : S → B, (∀ i : I, T ∈ (E i).solutionSet) ∧ ∀ x : S, dist (f x) (T x) ≤ φ x

theorem isSingleVarCHURStable_iff {S B : Type*} [PseudoMetricSpace B] {I : Type*}
    (E : I → SingleVarFuncEq S B) (ψ : I → S → ℝ) (φ : S → ℝ) :
    IsSingleVarCHURStable E ψ φ ↔ ∀ f : S → B,
      (∀ i : I, ∀ x : S, dist ((E i).lhs f x) ((E i).rhs f x) ≤ ψ i x) →
      ∃ T : S → B, (∀ i : I, (E i).IsSolution T) ∧ ∀ x : S, dist (f x) (T x) ≤ φ x := by
  simp [IsSingleVarCHURStable]

end StabilityDefinitions

section AuxiliaryObjects

/-- The auxiliary subset `N_{g, ψ}` (`main.tex` L736-745): elements `a ∈ S` with
`1 < ‖g a‖` and `ψ x (y * a) ≤ ψ x y` for all `x, y ∈ S`. -/
def superstabSet {S : Type*} [Mul S] (g : S → ℂ) (ψ : S → S → ℝ) : Set S :=
  {a : S | 1 < ‖g a‖ ∧ ∀ x y : S, ψ x (y * a) ≤ ψ x y}

@[simp]
theorem mem_superstabSet_iff {S : Type*} [Mul S] {g : S → ℂ} {ψ : S → S → ℝ} {a : S} :
    a ∈ superstabSet g ψ ↔ 1 < ‖g a‖ ∧ ∀ x y : S, ψ x (y * a) ≤ ψ x y := by rfl

/-- The scalar locus `M_f` (`main.tex` L747-755): elements `a ∈ S` such that `f a ∈ ℂ • 1_B`. -/
def scalarLocus {S B : Type*} [Ring B] [Algebra ℂ B] (f : S → B) : Set S :=
  {a : S | ∃ c : ℂ, f a = c • (1 : B)}

@[simp]
theorem mem_scalarLocus_iff {S B : Type*} [Ring B] [Algebra ℂ B] {f : S → B} {a : S} :
    a ∈ scalarLocus f ↔ ∃ c : ℂ, f a = c • (1 : B) := by rfl

/-- Scalar extraction `f̂ : S → ℂ` (`main.tex` L752-755): if `(1 : B) ≠ 0` and `a ∈ M_f`,
picks the unique `c : ℂ` with `c • (1 : B) = f a`; otherwise `1`. -/
noncomputable def scalarExtract {S B : Type*} [Ring B] [Algebra ℂ B] (f : S → B) (a : S) : ℂ :=
  by
    classical
    exact if h : (1 : B) ≠ 0 ∧ a ∈ scalarLocus f then
      Classical.choose ((mem_scalarLocus_iff).mp h.2)
    else 1

theorem scalarExtract_smul_one {S B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    {f : S → B} {a : S} (ha : a ∈ scalarLocus f) :
    scalarExtract f a • (1 : B) = f a := by
  classical
  have h1 : (1 : B) ≠ 0 := one_ne_zero
  simp only [scalarExtract]
  split_ifs with h
  · exact (Classical.choose_spec ((mem_scalarLocus_iff).mp h.2)).symm
  · exact False.elim (h ⟨h1, ha⟩)

theorem scalarExtract_eq_of_smul_one {S B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [Nontrivial B] {f : S → B} {a : S} {c : ℂ} (hc : f a = c • (1 : B)) :
    scalarExtract f a = c := by
  have ha : a ∈ scalarLocus f := (mem_scalarLocus_iff).mpr ⟨c, hc⟩
  have hsmul := scalarExtract_smul_one (f := f) ha
  rw [hc] at hsmul
  have hsub : (scalarExtract f a - c) • (1 : B) = 0 := by rw [sub_smul, hsmul, sub_self]
  have hnorm : ‖scalarExtract f a - c‖ * ‖(1 : B)‖ = 0 := by
    rw [← norm_smul, hsub, norm_zero]
  rcases mul_eq_zero.mp hnorm with h | h
  · exact sub_eq_zero.mp (norm_eq_zero.mp h)
  · exact False.elim (one_ne_zero (norm_eq_zero.mp h))

theorem scalarExtract_eq_one_of_not_mem {S B : Type*} [Ring B] [Algebra ℂ B] {f : S → B}
    {a : S} (ha : a ∉ scalarLocus f) : scalarExtract f a = 1 := by
  classical
  simp only [scalarExtract]
  split_ifs with h
  · exact False.elim (ha h.2)
  · rfl

/-- Verbatim asymptotic family `\mathfrak{S}` from `main.tex` L1480-1485: functions
`ρ : E₁ → E₁ → ℝ≥0` such that `ρ(x + n • x₀, y + n • y₀) → ∞` for *all* `x₀, y₀, x, y ∈ E₁`
(which is empty because taking `x₀ = y₀ = 0` yields a constant sequence). -/
def asympRadiusSetVerbatim (E₁ : Type*) [AddCommMonoid E₁] [SMul ℕ E₁] :
    Set (E₁ → E₁ → ℝ) :=
  {ρ : E₁ → E₁ → ℝ | (∀ x y : E₁, 0 ≤ ρ x y) ∧
    ∀ x₀ y₀ x y : E₁, Tendsto (fun n : ℕ ↦ ρ (x + n • x₀) (y + n • y₀)) atTop atTop}

@[simp]
theorem mem_asympRadiusSetVerbatim_iff {E₁ : Type*} [AddCommMonoid E₁] [SMul ℕ E₁]
    (ρ : E₁ → E₁ → ℝ) :
    ρ ∈ asympRadiusSetVerbatim E₁ ↔ (∀ x y : E₁, 0 ≤ ρ x y) ∧
      ∀ x₀ y₀ x y : E₁, Tendsto (fun n : ℕ ↦ ρ (x + n • x₀) (y + n • y₀)) atTop atTop := by rfl

/-- Repaired asymptotic family `\mathfrak{S}` (`main.tex` L1480-1485): nonnegative functions
`ρ : E₁ → E₁ → ℝ` such that `ρ(x + n • x₀, y + n • y₀) → ∞` whenever `(x₀, y₀) ≠ (0, 0)` (or
the weaker directional condition required by Skof/Pexider-Skof proofs, `x₀ ≠ 0` and `y₀ ≠ 0` with
both `ρ(x + n • x₀, x₀)` or `ρ(x + n • x₀, y + n • y₀)` diverging). -/
def asympRadiusSet (E₁ : Type*) [AddCommMonoid E₁] [SMul ℕ E₁] :
    Set (E₁ → E₁ → ℝ) :=
  {ρ : E₁ → E₁ → ℝ | (∀ x y : E₁, 0 ≤ ρ x y) ∧
    ∀ x₀ y₀ x y : E₁, (x₀ ≠ 0 ∨ y₀ ≠ 0) →
      Tendsto (fun n : ℕ ↦ ρ (x + n • x₀) (y + n • y₀)) atTop atTop}

@[simp]
theorem mem_asympRadiusSet_iff {E₁ : Type*} [AddCommMonoid E₁] [SMul ℕ E₁]
    (ρ : E₁ → E₁ → ℝ) :
    ρ ∈ asympRadiusSet E₁ ↔ (∀ x y : E₁, 0 ≤ ρ x y) ∧
      ∀ x₀ y₀ x y : E₁, (x₀ ≠ 0 ∨ y₀ ≠ 0) →
        Tendsto (fun n : ℕ ↦ ρ (x + n • x₀) (y + n • y₀)) atTop atTop := by rfl

end AuxiliaryObjects

end Papers.arxiv_1406_1979
