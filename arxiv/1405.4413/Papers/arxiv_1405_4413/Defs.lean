module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Leike, Matthias Heizmann, "Geometric
   Series as Nontermination Arguments for Linear Lasso Programs", arXiv:1405.4413,
   https://arxiv.org/abs/1405.4413. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Linear Lasso Programs and Geometric Nontermination Arguments

This module formalizes the foundational definitions of Jan Leike and Matthias Heizmann,
*Geometric Series as Nontermination Arguments for Linear Lasso Programs* (`arXiv:1405.4413`),
Sections 2–5:

- **Definition 1** (`def:linear-lassos`, `main.tex:151–158`): conjunctive linear transition
  relations `A *ᵥ Sum.elim x x' ≤ b`, linear lasso programs `P = (stem, loop)`, and linear loop
  programs (`stem` equivalent to `true`).
- **Definition 2** (`def:nontermination`, `main.tex:160–163`): infinite executions `(x_t)_{t ≥ 0}`.
- **Definition 3** (`def:nt-argument`, `main.tex:172–193`): geometric nontermination arguments
  `N = (x₀, x₁, y, λ)` and their generated geometric-series execution.
- **Section 4** (`main.tex:308–324`): bounded infinite executions (under the standard norm and
  under any norm on `ℝ^n`) and loop fixed points.
- **Section 5.1** (`main.tex:416–422`): recurrence sets.

We also establish that the relation set of every `LinearTransition` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`), and hence both closed and convex in `ℝ^n × ℝ^n`.
-/

public section

namespace Papers.arxiv_1405_4413

open Matrix

/-! ### Linear Transition Relations -/

/-- A conjunctive linear inequality transition relation on `ℝ^n` given by `m` inequalities
`A *ᵥ Sum.elim x x' ≤ b`, representing `A (x; x') ≤ b` in Definition 1 (`def:linear-lassos`,
`main.tex:151–158`). -/
@[ext]
structure LinearTransition (n m : ℕ) where
  /-- Constraint matrix `A ∈ ℝ^{m × (n + n)}` acting on the stacked state vector `(x, x')`. -/
  mat : Matrix (Fin m) (Fin n ⊕ Fin n) ℝ
  /-- Right-hand side bound vector `b ∈ ℝ^m`. -/
  rhs : Fin m → ℝ

namespace LinearTransition

/-- Construct a `LinearTransition` from separate pre-state and post-state matrices `A₁, A₂` and
right-hand side `b`, encoding `A₁ *ᵥ x + A₂ *ᵥ x' ≤ b`. -/
@[expose]
def ofBlocks {n m : ℕ} (matCurr matNext : Matrix (Fin m) (Fin n) ℝ) (rhs : Fin m → ℝ) :
    LinearTransition n m where
  mat := Matrix.fromCols matCurr matNext
  rhs := rhs

/-- The constraint matrix of `ofBlocks A₁ A₂ b` is `Matrix.fromCols A₁ A₂`. -/
@[simp]
theorem ofBlocks_mat {n m : ℕ} (matCurr matNext : Matrix (Fin m) (Fin n) ℝ) (rhs : Fin m → ℝ) :
    (ofBlocks matCurr matNext rhs).mat = Matrix.fromCols matCurr matNext :=
  rfl

/-- The right-hand side of `ofBlocks A₁ A₂ b` is `b`. -/
@[simp]
theorem ofBlocks_rhs {n m : ℕ} (matCurr matNext : Matrix (Fin m) (Fin n) ℝ) (rhs : Fin m → ℝ) :
    (ofBlocks matCurr matNext rhs).rhs = rhs :=
  rfl

/-- The universal (`true`) transition relation on `ℝ^n`, represented by the empty conjunction of
`0` linear inequalities. -/
def trueRel (n : ℕ) : LinearTransition n 0 where
  mat := Matrix.of fun i _ ↦ i.elim0
  rhs := Fin.elim0

/-- A state transition `(x, x')` satisfies `r` iff `r.mat *ᵥ Sum.elim x x' ≤ r.rhs`. -/
def holds {n m : ℕ} (r : LinearTransition n m) (x x' : Fin n → ℝ) : Prop :=
  r.mat *ᵥ Sum.elim x x' ≤ r.rhs

/-- The transition polyhedron `{(x, x') ∈ ℝ^n × ℝ^n | A (x; x') ≤ b}` associated with `r`. -/
def relSet {n m : ℕ} (r : LinearTransition n m) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | r.holds p.1 p.2}

/-- Characterization of `LinearTransition.holds` as a matrix-vector inequality. -/
theorem holds_iff {n m : ℕ} (r : LinearTransition n m) (x x' : Fin n → ℝ) :
    r.holds x x' ↔ r.mat *ᵥ Sum.elim x x' ≤ r.rhs :=
  Iff.rfl

/-- Coordinatewise characterization of `LinearTransition.holds`. -/
theorem holds_iff_forall {n m : ℕ} (r : LinearTransition n m) (x x' : Fin n → ℝ) :
    r.holds x x' ↔ ∀ i : Fin m, (r.mat *ᵥ Sum.elim x x') i ≤ r.rhs i :=
  Iff.rfl

/-- Block-matrix characterization of `LinearTransition.holds` for `ofBlocks`. -/
theorem holds_ofBlocks_iff {n m : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x x' : Fin n → ℝ) :
    (ofBlocks A₁ A₂ b).holds x x' ↔ A₁ *ᵥ x + A₂ *ᵥ x' ≤ b := by
  simp only [holds, ofBlocks_mat, ofBlocks_rhs, Matrix.fromCols_mulVec_sumElim]

/-- Membership in `r.relSet` is equivalent to `r.holds`. -/
theorem mem_relSet_iff {n m : ℕ} (r : LinearTransition n m) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ r.relSet ↔ r.holds p.1 p.2 :=
  Iff.rfl

/-- Every pair of states satisfies the universal transition relation `trueRel`. -/
@[simp]
theorem holds_trueRel {n : ℕ} (x x' : Fin n → ℝ) : (trueRel n).holds x x' := by
  intro i
  exact i.elim0

private def rowAffineFunctional {n m : ℕ} (r : LinearTransition n m) (i : Fin m) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ᴬ[ℝ] ℝ where
  toFun p := (r.mat *ᵥ Sum.elim p.1 p.2) i - r.rhs i
  linear :=
    { toFun := fun p ↦ (r.mat *ᵥ Sum.elim p.1 p.2) i
      map_add' := fun p q ↦ by
        have hsum : Sum.elim (p.1 + q.1) (p.2 + q.2) = Sum.elim p.1 p.2 + Sum.elim q.1 q.2 := by
          ext s
          cases s <;> rfl
        simp only [Prod.fst_add, Prod.snd_add, hsum, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c p ↦ by
        have hsmul : Sum.elim (c • p.1) (c • p.2) = c • Sum.elim p.1 p.2 := by
          ext s
          cases s <;> rfl
        simp only [Prod.smul_fst, Prod.smul_snd, hsmul, Matrix.mulVec_smul, Pi.smul_apply,
          RingHom.id_apply] }
  map_vadd' p v := by
    change (r.mat *ᵥ Sum.elim (v.1 + p.1) (v.2 + p.2)) i - r.rhs i =
      (r.mat *ᵥ Sum.elim v.1 v.2) i + ((r.mat *ᵥ Sum.elim p.1 p.2) i - r.rhs i)
    have hsum : Sum.elim (v.1 + p.1) (v.2 + p.2) = Sum.elim v.1 v.2 + Sum.elim p.1 p.2 := by
      ext s
      cases s <;> rfl
    simp only [hsum, Matrix.mulVec_add, Pi.add_apply]
    ring
  cont := by
    have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (r.mat *ᵥ Sum.elim p.1 p.2) i - r.rhs i) =
      (fun p ↦ (∑ j : Fin n, r.mat i (Sum.inl j) * p.1 j) +
        (∑ j : Fin n, r.mat i (Sum.inr j) * p.2 j) - r.rhs i) := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hfun]
    fun_prop

/-- The relation set `r.relSet` of any `LinearTransition` is a convex polyhedron in `ℝ^n × ℝ^n`
(`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_relSet {n m : ℕ} (r : LinearTransition n m) :
    TauCeti.IsConvexPolyhedron r.relSet := by
  have hEq : r.relSet = {p | ∀ i : Fin m, rowAffineFunctional r i p ≤ 0} := by
    ext p
    simp only [relSet, holds, Set.mem_ofPred_eq]
    constructor
    · intro h i
      exact sub_nonpos.mpr (h i)
    · intro h i
      exact sub_nonpos.mp (h i)
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (rowAffineFunctional r)

/-- The relation set `r.relSet` of any `LinearTransition` is topologically closed. -/
theorem isClosed_relSet {n m : ℕ} (r : LinearTransition n m) : IsClosed r.relSet :=
  r.isConvexPolyhedron_relSet.isClosed

/-- The relation set `r.relSet` of any `LinearTransition` is convex over `ℝ`. -/
theorem convex_relSet {n m : ℕ} (r : LinearTransition n m) : Convex ℝ r.relSet :=
  r.isConvexPolyhedron_relSet.convex

end LinearTransition

/-! ### Linear Lasso Programs, Executions, Fixed Points, and Recurrence Sets -/

/-- A (conjunctive) linear lasso program `P = (stem, loop)` over `ℝ^n`, where `stem` and `loop`
are conjunctive linear inequality transition relations (Definition 1, `def:linear-lassos`,
`main.tex:151–158`). -/
@[ext]
structure LinearLassoProgram (n mStem mLoop : ℕ) where
  /-- Linear transition relation for the stem step `(x₀, x₁) ∈ STEM`. -/
  stem : LinearTransition n mStem
  /-- Linear transition relation for each loop iteration `(x_t, x_{t+1}) ∈ LOOP` (`t ≥ 1`). -/
  loop : LinearTransition n mLoop

namespace LinearLassoProgram

/-- A linear lasso program is a *linear loop program* iff the formula defining `stem` is equivalent
to `true` (Definition 1, `main.tex:157`). -/
def IsLoopProgram {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop) : Prop :=
  ∀ x x' : Fin n → ℝ, P.stem.holds x x'

/-- Canonical constructor for a linear loop program `P = (true, loop)`. -/
@[expose, simps]
def ofLoop {n mLoop : ℕ} (loop : LinearTransition n mLoop) : LinearLassoProgram n 0 mLoop where
  stem := LinearTransition.trueRel n
  loop := loop

/-- Every program constructed by `ofLoop` is a linear loop program. -/
@[simp]
theorem isLoopProgram_ofLoop {n mLoop : ℕ} (loop : LinearTransition n mLoop) :
    (ofLoop loop).IsLoopProgram := by
  intro x x'
  exact LinearTransition.holds_trueRel x x'

/-- Characterization of `IsLoopProgram`. -/
theorem isLoopProgram_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop) :
    P.IsLoopProgram ↔ ∀ x x' : Fin n → ℝ, P.stem.holds x x' :=
  Iff.rfl

/-- An infinite sequence of states `(x_t)_{t ≥ 0}` is an *infinite execution* of `P = (stem, loop)`
iff `(x_0, x_1) ∈ stem` and `(x_t, x_{t+1}) ∈ loop` for all `t ≥ 1` (Definition 2,
`def:nontermination`, `main.tex:160–163`). -/
def IsInfiniteExecution {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (x : ℕ → Fin n → ℝ) : Prop :=
  P.stem.holds (x 0) (x 1) ∧ ∀ t : ℕ, 1 ≤ t → P.loop.holds (x t) (x (t + 1))

/-- Characterization of `IsInfiniteExecution`. -/
theorem isInfiniteExecution_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (x : ℕ → Fin n → ℝ) :
    P.IsInfiniteExecution x ↔
      P.stem.holds (x 0) (x 1) ∧ ∀ t : ℕ, 1 ≤ t → P.loop.holds (x t) (x (t + 1)) :=
  Iff.rfl

/-- An infinite execution `x` is *bounded* (with respect to the standard norm on `ℝ^n`) iff there
exists `d ∈ ℝ` such that `‖x t‖ ≤ d` for all `t` (Section 4, `main.tex:308–311`). -/
def IsBoundedExecution {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (x : ℕ → Fin n → ℝ) : Prop :=
  P.IsInfiniteExecution x ∧ ∃ d : ℝ, ∀ t : ℕ, ‖x t‖ ≤ d

/-- Characterization of `IsBoundedExecution`. -/
theorem isBoundedExecution_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (x : ℕ → Fin n → ℝ) :
    P.IsBoundedExecution x ↔ P.IsInfiniteExecution x ∧ ∃ d : ℝ, ∀ t : ℕ, ‖x t‖ ≤ d :=
  Iff.rfl

/-- An infinite execution `x` is *bounded with respect to a norm `N`* (`Seminorm ℝ (Fin n → ℝ)`)
iff there exists `d ∈ ℝ` such that `N (x t) ≤ d` for all `t` (Section 4, `main.tex:308–311`). -/
def IsBoundedExecutionWithNorm {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (N : Seminorm ℝ (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) : Prop :=
  P.IsInfiniteExecution x ∧ ∃ d : ℝ, ∀ t : ℕ, N (x t) ≤ d

/-- Characterization of `IsBoundedExecutionWithNorm`. -/
theorem isBoundedExecutionWithNorm_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (N : Seminorm ℝ (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) :
    P.IsBoundedExecutionWithNorm N x ↔ P.IsInfiniteExecution x ∧ ∃ d : ℝ, ∀ t : ℕ, N (x t) ≤ d :=
  Iff.rfl

/-- A state `xStar ∈ ℝ^n` is a *fixed point* of `P` iff `(xStar, xStar) ∈ loop`
(Lemma 1, `lem:fixed-point`, `main.tex:322–323`). -/
def IsFixedPoint {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (xStar : Fin n → ℝ) : Prop :=
  P.loop.holds xStar xStar

/-- Characterization of `IsFixedPoint`. -/
theorem isFixedPoint_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (xStar : Fin n → ℝ) :
    P.IsFixedPoint xStar ↔ P.loop.holds xStar xStar :=
  Iff.rfl

/-- A set of states `S ⊆ ℝ^n` is a *recurrence set* for `P = (stem, loop)` iff some state of `S`
lies in the range of `stem` and every state in `S` has a `loop`-successor in `S` (Section 5.1,
`main.tex:416–422`). -/
def IsRecurrenceSet {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (S : Set (Fin n → ℝ)) : Prop :=
  (∃ x x' : Fin n → ℝ, P.stem.holds x x' ∧ x' ∈ S) ∧
    ∀ x ∈ S, ∃ x' ∈ S, P.loop.holds x x'

/-- Characterization of `IsRecurrenceSet`. -/
theorem isRecurrenceSet_iff {n mStem mLoop : ℕ} (P : LinearLassoProgram n mStem mLoop)
    (S : Set (Fin n → ℝ)) :
    P.IsRecurrenceSet S ↔
      (∃ x x' : Fin n → ℝ, P.stem.holds x x' ∧ x' ∈ S) ∧
        ∀ x ∈ S, ∃ x' ∈ S, P.loop.holds x x' :=
  Iff.rfl

end LinearLassoProgram

/-! ### Geometric Nontermination Arguments -/

/-- A *geometric nontermination argument* `N = (x₀, x₁, y, λ)` for a linear lasso program `P`
(Definition 3, `def:nt-argument`, `main.tex:172–193`). -/
@[ext]
structure GeometricNonterminationArgument {n mStem mLoop : ℕ}
    (P : LinearLassoProgram n mStem mLoop) where
  /-- Initial pre-stem state `x₀ ∈ ℝ^n`. -/
  x₀ : Fin n → ℝ
  /-- Post-stem / initial loop state `x₁ ∈ ℝ^n`. -/
  x₁ : Fin n → ℝ
  /-- Step direction vector `y ∈ ℝ^n`. -/
  y : Fin n → ℝ
  /-- Geometric scaling factor `λ ∈ ℝ`. -/
  lam : ℝ
  /-- Domain condition: `λ > 0`. -/
  lam_pos : 0 < lam
  /-- Stem initiation condition `(init)`: `(x₀, x₁) ∈ STEM`. -/
  init : P.stem.holds x₀ x₁
  /-- Base loop transition condition `(point)`: `A (x₁; x₁ + y) ≤ b`. -/
  point : P.loop.holds x₁ (x₁ + y)
  /-- Recession ray condition `(ray)`: `A (y; λ y) ≤ 0`. -/
  ray : P.loop.mat *ᵥ Sum.elim y (lam • y) ≤ 0

namespace GeometricNonterminationArgument

/-- The geometric-series state sequence generated by `N = (x₀, x₁, y, λ)`:
`x₀, x₁, x₁ + y, x₁ + (1 + λ) y, x₁ + (1 + λ + λ²) y, …`
(Theorem 1, `thm:soundness`, `main.tex:204–211`). -/
@[expose]
def exec {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) : ℕ → Fin n → ℝ
  | 0 => N.x₀
  | t + 1 => N.x₁ + ∑ i ∈ Finset.range t, (N.lam ^ i) • N.y

/-- Value of `N.exec` at `t = 0`. -/
@[simp]
theorem exec_zero {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    N.exec 0 = N.x₀ :=
  rfl

/-- Value of `N.exec` at `t + 1`. -/
@[simp]
theorem exec_succ {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) (t : ℕ) :
    N.exec (t + 1) = N.x₁ + ∑ i ∈ Finset.range t, (N.lam ^ i) • N.y :=
  rfl

/-- Value of `N.exec` at `t = 1`: `x₁`. -/
theorem exec_one {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    N.exec 1 = N.x₁ := by
  simp only [exec_succ, Finset.range_zero, Finset.sum_empty, add_zero]

/-- Value of `N.exec` at `t = 2`: `x₁ + y`. -/
theorem exec_two {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    N.exec 2 = N.x₁ + N.y := by
  simp only [exec_succ, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul]

/-- Value of `N.exec` at `t = 3`: `x₁ + (1 + λ) • y`. -/
theorem exec_three {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    N.exec 3 = N.x₁ + (1 + N.lam) • N.y := by
  simp only [exec_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    pow_one, one_smul, add_smul]

/-- Value of `N.exec` at `t = 4`: `x₁ + (1 + λ + λ²) • y`. -/
theorem exec_four {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    N.exec 4 = N.x₁ + (1 + N.lam + N.lam ^ 2) • N.y := by
  simp only [exec_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    pow_one, one_smul, add_smul]

/-- Affine recurrence satisfied by consecutive loop states of `N.exec`:
`N.exec (t + 2) = N.x₁ + N.y + ∑ i ∈ range t, N.lam ^ i • (N.lam • N.y)`. -/
theorem exec_add_two {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) (t : ℕ) :
    N.exec (t + 2) = (N.x₁ + N.y) + ∑ i ∈ Finset.range t, (N.lam ^ i) • (N.lam • N.y) := by
  simp only [exec_succ]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, pow_succ, mul_smul]
  abel

end GeometricNonterminationArgument

/-! ### Helper Identities for Stacked Vectors -/

/-- Addition distributes componentwise through `Sum.elim`. -/
theorem sumElim_add {α β M : Type*} [Add M] (u₁ u₂ : α → M) (v₁ v₂ : β → M) :
    Sum.elim (u₁ + u₂) (v₁ + v₂) = Sum.elim u₁ v₁ + Sum.elim u₂ v₂ := by
  ext s
  cases s <;> rfl

/-- Scalar multiplication distributes componentwise through `Sum.elim`. -/
theorem sumElim_smul {α β R M : Type*} [SMul R M] (c : R) (u : α → M) (v : β → M) :
    Sum.elim (c • u) (c • v) = c • Sum.elim u v := by
  ext s
  cases s <;> rfl

/-- Finite sums distribute componentwise through `Sum.elim`. -/
theorem sumElim_sum {ι α β M : Type*} [AddCommMonoid M] (s : Finset ι)
    (u : ι → α → M) (v : ι → β → M) :
    Sum.elim (∑ i ∈ s, u i) (∑ i ∈ s, v i) = ∑ i ∈ s, Sum.elim (u i) (v i) := by
  ext x
  cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_apply]

end Papers.arxiv_1405_4413
