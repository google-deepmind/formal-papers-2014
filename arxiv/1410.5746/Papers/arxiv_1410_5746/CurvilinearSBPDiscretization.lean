module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Lucas C. Wilcox, "Stable
   Coupling of Nonconforming, High-Order Finite Difference Methods", arXiv:1410.5746v3,
   https://arxiv.org/abs/1410.5746v3, DOI: https://doi.org/10.1137/15M1022823. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curvilinear 2D Geometry and Tensor-Product SBP-SAT Acoustic Discretization

Formalization of the curvilinear metric identities, 1D diagonal SBP operators, 2D tensor-product
SBP operators, SAT edge penalties, and semi-discrete acoustic ODE right-hand sides from Section 3
of Jeremy E. Kozdon and Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order Finite
Difference Methods* (`arXiv:1410.5746v3`):

1. **Continuous 2D curvilinear geometry and metric relations** (Section 3, Eqs. (3.2)--(3.3) &
   Eq. (3.8), lines 542--635): the 2D Jacobian determinant `jacobianDet2D` and $2 \times 2$
   Jacobian matrix `jacobianMatrix2D`, inverse metric derivatives `xi1x1`, `xi1x2`, `xi2x1`,
   `xi2x2` and inverse Jacobian matrix `invJacobianMatrix2D` with the four metric identities and
   two-sided matrix inverse relations, the surface Jacobian `surfaceJacobian` (Eq. (3.8)) with
   positivity, and the outward unit normal components `outwardNormal1`, `outwardNormal2` with
   unit-length normalization and boundary metric identities.
2. **1D diagonal SBP operators and 2D tensor-product SBP-SAT discretization** (Section 3,
   Eqs. (3.12)--(3.19), lines 663--803): diagonal-norm SBP predicate `IsDiagSBPOperator` bridged
   from `IsFSBPOperator`, uniform reference grid `refGridCoord` on $[-1, 1]$, 2D Kronecker norm
   `sbpNorm2D`, differentiation operators `sbpDiff1`, `sbpDiff2`, and stiffness matrices
   `sbpStiff1`, `sbpStiff2` with 2D SBP boundary identities, edge trace operators (`westTrace`,
   `eastTrace`, `southTrace`, `northTrace`, `edgeNormalVel`), SAT penalty vectors
   (`edgeVelPenalty`, `edgePresPenalty`, `liftedPenalty2D`) with unit-vector Kronecker lift
   equivalence (Eqs. (3.16)--(3.17)), and the semi-discrete acoustic ODE right-hand sides
   `sbpAcousticVelRHS` and `sbpAcousticPresRHS` (Eqs. (3.12)--(3.13)).

## Main declarations

- `Papers.arxiv_1410_5746`: `jacobianDet2D`, `jacobianMatrix2D`, `xi1x1`, `xi1x2`, `xi2x1`,
  `xi2x2`, `invJacobianMatrix2D`, `surfaceJacobian`, `outwardNormal1`, `outwardNormal2`,
  `outwardNormal_sq_add_sq`
- `Papers.arxiv_1410_5746`: `IsDiagSBPOperator`, `refGridCoord`, `sbpNorm2D`, `sbpDiff1`,
  `sbpDiff2`, `sbpStiff1`, `sbpStiff2`, `westTrace`, `eastTrace`, `southTrace`, `northTrace`,
  `edgeNormalVel`, `edgeVelPenalty`, `edgePresPenalty`, `liftedPenalty2D`, `sbpAcousticVelRHS`,
  `sbpAcousticPresRHS`

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v3`):
  - Section 3, Jacobian & metric relations (Eqs. (3.2)--(3.3), lines 552--562): `jacobianDet2D`,
    `jacobianMatrix2D`, `xi1x1`, `xi1x2`, `xi2x1`, `xi2x2`, `invJacobianMatrix2D`, `mul_xi1x1`,
    `mul_xi1x2`, `mul_xi2x2`, `mul_xi2x1`, `jacobianMatrix2D_mul_invJacobianMatrix2D`.
  - Section 3, Eq. (3.8) (lines 630--635) & Appendix A, Eq. (A.3) (lines 2457--2460):
    `surfaceJacobian`, `surfaceJacobian_pos`, `outwardNormal1`, `outwardNormal2`,
    `outwardNormal_sq_add_sq`, `mul_xi_eq_outwardNormal1_mul`, `mul_xi_eq_outwardNormal2_mul`.
  - Section 3, tensor-product SBP-SAT discretization (Eqs. (3.12)--(3.13), Eqs. (3.16)--(3.17),
    Eq. (3.19), lines 663--803): `IsDiagSBPOperator`, `refGridCoord`, `sbpNorm2D`, `sbpDiff1`,
    `sbpDiff2`, `sbpStiff1`, `sbpStiff2`, `edgeVelPenalty`, `edgePresPenalty`, `liftedPenalty2D`,
    `liftedPenalty2D_eq_vecKronecker`, `sbpAcousticVelRHS`, `sbpAcousticPresRHS`.

## Formalization Notes

Two typographical discrepancies in Section 3 and Appendix A of `sbp_projection.tex`
(`arXiv:1410.5746v3`) are repaired here and proven unequal to the energy dissipation rate in
`Papers.arxiv_1410_5746.AcousticSingleBlock`:

1. **Transposed coordinate subscripts in outward normal formulas** (Eq. (3.8), lines 633--634,
   and Appendix A, Eq. (A.3), lines 2457--2460): the source writes
   $n_1 = \pm (J / S_J) \partial \xi_i / \partial x_2$ and
   $n_2 = \pm (J / S_J) \partial \xi_i / \partial x_1$ (and correspondingly
   $J \partial \xi_i / \partial x_2 = \pm n_1 S_J$,
   $J \partial \xi_i / \partial x_1 = \pm n_2 S_J$). On an edge $\xi_i = \pm 1$, the outward
   normal is proportional to $\nabla \xi_i = (\partial \xi_i / \partial x_1,
   \partial \xi_i / \partial x_2)$, so the physical coordinate indices are $x_1$ for $n_1$ and
   $x_2$ for $n_2$ (`outwardNormal1`, `outwardNormal2`).
2. **Duplicate factor of $\lambda$ in the pressure edge penalty** (Eq. (3.19), lines 787--789):
   the semi-discrete Hooke's law Eq. (3.13) (line 694) already multiplies
   $-\mathbf{H}^{-1} \mathcal{F}_p$ by $\lambda$, and Appendix A (lines 2420 and 2480) evaluates
   $\mathbf{p}^T \mathcal{F}_p = \sum_K \mathbf{p}_K^T \mathbf{H}_K \mathbf{S}_{JK}
   (\mathbf{v}_K^* - \mathbf{v}_K)$ without an additional $\lambda$ inside $\mathcal{F}_p^K$.
   Accordingly, `edgePresPenalty` omits the duplicate $\lambda$ factor.
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix

/-! ### 1. Continuous 2D Curvilinear Geometry and Metric Relations -/

section CurvilinearGeometry

/-- Two-dimensional Jacobian determinant
$J = x_{1,\xi_1} x_{2,\xi_2} - x_{2,\xi_1} x_{1,\xi_2}$ of a coordinate map
$(\xi_1, \xi_2) \mapsto (x_1, x_2)$. -/
def jacobianDet2D (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) : ℝ :=
  x₁ξ₁ * x₂ξ₂ - x₂ξ₁ * x₁ξ₂

theorem jacobianDet2D_def (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) :
    jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ = x₁ξ₁ * x₂ξ₂ - x₂ξ₁ * x₁ξ₂ := rfl

@[simp, grind =]
theorem jacobianDet2D_one_zero : jacobianDet2D 1 0 0 1 = 1 := by
  norm_num [jacobianDet2D]

@[simp, grind =]
theorem jacobianDet2D_zero_left (x₂ξ₁ x₂ξ₂ : ℝ) : jacobianDet2D 0 0 x₂ξ₁ x₂ξ₂ = 0 := by
  simp [jacobianDet2D]

@[simp, grind =]
theorem jacobianDet2D_zero_right (x₁ξ₁ x₁ξ₂ : ℝ) : jacobianDet2D x₁ξ₁ x₁ξ₂ 0 0 = 0 := by
  simp [jacobianDet2D]

/-- The $2 \times 2$ forward Jacobian matrix
$\begin{pmatrix} x_{1,\xi_1} & x_{1,\xi_2} \\ x_{2,\xi_1} & x_{2,\xi_2} \end{pmatrix}$. -/
def jacobianMatrix2D (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then x₁ξ₁ else x₁ξ₂)
    else (if j = 0 then x₂ξ₁ else x₂ξ₂)

theorem jacobianMatrix2D_def (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) :
    jacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then x₁ξ₁ else x₁ξ₂)
        else (if j = 0 then x₂ξ₁ else x₂ξ₂) := rfl

@[simp, grind =]
theorem jacobianMatrix2D_apply (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) (i j : Fin 2) :
    jacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ i j =
      if i = 0 then (if j = 0 then x₁ξ₁ else x₁ξ₂)
      else (if j = 0 then x₂ξ₁ else x₂ξ₂) := rfl

/-- The determinant of `jacobianMatrix2D` equals `jacobianDet2D`. -/
theorem det_jacobianMatrix2D (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) :
    (jacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂).det = jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ := by
  rw [Matrix.det_fin_two, jacobianDet2D_def]
  simp [jacobianMatrix2D]
  ring

/-- Inverse metric derivative $\partial \xi_1 / \partial x_1 = x_{2,\xi_2} / J$. -/
noncomputable def xi1x1 (J x₂ξ₂ : ℝ) : ℝ := x₂ξ₂ / J

/-- Inverse metric derivative $\partial \xi_1 / \partial x_2 = -x_{1,\xi_2} / J$. -/
noncomputable def xi1x2 (J x₁ξ₂ : ℝ) : ℝ := -x₁ξ₂ / J

/-- Inverse metric derivative $\partial \xi_2 / \partial x_1 = -x_{2,\xi_1} / J$. -/
noncomputable def xi2x1 (J x₂ξ₁ : ℝ) : ℝ := -x₂ξ₁ / J

/-- Inverse metric derivative $\partial \xi_2 / \partial x_2 = x_{1,\xi_1} / J$. -/
noncomputable def xi2x2 (J x₁ξ₁ : ℝ) : ℝ := x₁ξ₁ / J

theorem xi1x1_def (J x₂ξ₂ : ℝ) : xi1x1 J x₂ξ₂ = x₂ξ₂ / J := rfl
theorem xi1x2_def (J x₁ξ₂ : ℝ) : xi1x2 J x₁ξ₂ = -x₁ξ₂ / J := rfl
theorem xi2x1_def (J x₂ξ₁ : ℝ) : xi2x1 J x₂ξ₁ = -x₂ξ₁ / J := rfl
theorem xi2x2_def (J x₁ξ₁ : ℝ) : xi2x2 J x₁ξ₁ = x₁ξ₁ / J := rfl

/-- First metric relation $J (\partial \xi_1 / \partial x_1) = x_{2,\xi_2}$ when $J \neq 0$. -/
@[simp, grind =]
theorem mul_xi1x1 {J : ℝ} (hJ : J ≠ 0) (x₂ξ₂ : ℝ) : J * xi1x1 J x₂ξ₂ = x₂ξ₂ :=
  mul_div_cancel₀ x₂ξ₂ hJ

/-- Second metric relation $J (\partial \xi_1 / \partial x_2) = -x_{1,\xi_2}$ when $J \neq 0$. -/
@[simp, grind =]
theorem mul_xi1x2 {J : ℝ} (hJ : J ≠ 0) (x₁ξ₂ : ℝ) : J * xi1x2 J x₁ξ₂ = -x₁ξ₂ :=
  mul_div_cancel₀ (-x₁ξ₂) hJ

/-- Third metric relation $J (\partial \xi_2 / \partial x_2) = x_{1,\xi_1}$ when $J \neq 0$. -/
@[simp, grind =]
theorem mul_xi2x2 {J : ℝ} (hJ : J ≠ 0) (x₁ξ₁ : ℝ) : J * xi2x2 J x₁ξ₁ = x₁ξ₁ :=
  mul_div_cancel₀ x₁ξ₁ hJ

/-- Fourth metric relation $J (\partial \xi_2 / \partial x_1) = -x_{2,\xi_1}$ when $J \neq 0$. -/
@[simp, grind =]
theorem mul_xi2x1 {J : ℝ} (hJ : J ≠ 0) (x₂ξ₁ : ℝ) : J * xi2x1 J x₂ξ₁ = -x₂ξ₁ :=
  mul_div_cancel₀ (-x₂ξ₁) hJ

/-- The $2 \times 2$ inverse Jacobian matrix built from `xi1x1`, `xi1x2`, `xi2x1`, `xi2x2`. -/
noncomputable def invJacobianMatrix2D (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J := jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then xi1x1 J x₂ξ₂ else xi1x2 J x₁ξ₂)
    else (if j = 0 then xi2x1 J x₂ξ₁ else xi2x2 J x₁ξ₁)

theorem invJacobianMatrix2D_def (x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ) :
    invJacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then xi1x1 (jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂) x₂ξ₂
           else xi1x2 (jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂) x₁ξ₂)
        else
          (if j = 0 then xi2x1 (jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂) x₂ξ₁
           else xi2x2 (jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂) x₁ξ₁) := rfl

/-- Right-inverse relation $(\partial x / \partial \xi)(\partial \xi / \partial x) = I_2$ whenever
`jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ ≠ 0`. -/
theorem jacobianMatrix2D_mul_invJacobianMatrix2D {x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ}
    (hJ : jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ ≠ 0) :
    jacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ * invJacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ = 1 := by
  rw [jacobianDet2D_def] at hJ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, jacobianMatrix2D_apply,
      invJacobianMatrix2D_def, Matrix.of_apply, xi1x1_def, xi1x2_def, xi2x1_def, xi2x2_def,
      jacobianDet2D_def]
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hJ]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hJ]; ring

/-- Left-inverse relation $(\partial \xi / \partial x)(\partial x / \partial \xi) = I_2$ whenever
`jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ ≠ 0`. -/
theorem invJacobianMatrix2D_mul_jacobianMatrix2D {x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ : ℝ}
    (hJ : jacobianDet2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ ≠ 0) :
    invJacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ * jacobianMatrix2D x₁ξ₁ x₁ξ₂ x₂ξ₁ x₂ξ₂ = 1 := by
  rw [jacobianDet2D_def] at hJ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, jacobianMatrix2D_apply,
      invJacobianMatrix2D_def, Matrix.of_apply, xi1x1_def, xi1x2_def, xi2x1_def, xi2x2_def,
      jacobianDet2D_def]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hJ]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hJ]; ring

/-- Surface Jacobian $S_J = J \sqrt{(\partial \xi_i / \partial x_1)^2 +
(\partial \xi_i / \partial x_2)^2}$ along a reference-domain edge $\xi_i = \pm 1$. -/
noncomputable def surfaceJacobian (J ξx₁ ξx₂ : ℝ) : ℝ :=
  J * Real.sqrt (ξx₁ ^ 2 + ξx₂ ^ 2)

theorem surfaceJacobian_def (J ξx₁ ξx₂ : ℝ) :
    surfaceJacobian J ξx₁ ξx₂ = J * Real.sqrt (ξx₁ ^ 2 + ξx₂ ^ 2) := rfl

/-- Non-negativity of `surfaceJacobian` when $J \ge 0$. -/
theorem surfaceJacobian_nonneg {J : ℝ} (hJ : 0 ≤ J) (ξx₁ ξx₂ : ℝ) :
    0 ≤ surfaceJacobian J ξx₁ ξx₂ :=
  mul_nonneg hJ (Real.sqrt_nonneg _)

/-- Strict positivity of `surfaceJacobian` when $J > 0$ and $(\xi_{x_1}, \xi_{x_2}) \neq (0, 0)$. -/
theorem surfaceJacobian_pos {J ξx₁ ξx₂ : ℝ} (hJ : 0 < J) (hξ : ξx₁ ≠ 0 ∨ ξx₂ ≠ 0) :
    0 < surfaceJacobian J ξx₁ ξx₂ := by
  rw [surfaceJacobian_def]
  refine mul_pos hJ (Real.sqrt_pos_of_pos ?_)
  rcases hξ with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg ξx₂)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg ξx₁) (sq_pos_of_ne_zero h2)

/-- First physical component $n_1 = \mathrm{sgn} \cdot (J / S_J) (\partial \xi_i / \partial x_1)$
of the outward pointing unit normal along $\xi_i = \mathrm{sgn} \in \{-1, 1\}$. -/
noncomputable def outwardNormal1 (sgn J sJ ξx₁ : ℝ) : ℝ :=
  sgn * (J / sJ) * ξx₁

/-- Second physical component $n_2 = \mathrm{sgn} \cdot (J / S_J) (\partial \xi_i / \partial x_2)$
of the outward pointing unit normal along $\xi_i = \mathrm{sgn} \in \{-1, 1\}$. -/
noncomputable def outwardNormal2 (sgn J sJ ξx₂ : ℝ) : ℝ :=
  sgn * (J / sJ) * ξx₂

theorem outwardNormal1_def (sgn J sJ ξx₁ : ℝ) :
    outwardNormal1 sgn J sJ ξx₁ = sgn * (J / sJ) * ξx₁ := rfl

theorem outwardNormal2_def (sgn J sJ ξx₂ : ℝ) :
    outwardNormal2 sgn J sJ ξx₂ = sgn * (J / sJ) * ξx₂ := rfl

/-- Unit-length identity $n_1^2 + n_2^2 = 1$ for the outward normal components along
$\xi_i = \mathrm{sgn}$ when $\mathrm{sgn}^2 = 1$, $J > 0$, and $(\xi_{x_1}, \xi_{x_2}) \neq 0$. -/
theorem outwardNormal_sq_add_sq {sgn J ξx₁ ξx₂ : ℝ} (hsgn : sgn ^ 2 = 1) (hJ : 0 < J)
    (hξ : ξx₁ ≠ 0 ∨ ξx₂ ≠ 0) :
    outwardNormal1 sgn J (surfaceJacobian J ξx₁ ξx₂) ξx₁ ^ 2 +
      outwardNormal2 sgn J (surfaceJacobian J ξx₁ ξx₂) ξx₂ ^ 2 = 1 := by
  have hsum_pos : 0 < ξx₁ ^ 2 + ξx₂ ^ 2 := by
    rcases hξ with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg ξx₂)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg ξx₁) (sq_pos_of_ne_zero h2)
  have hsJ_ne : surfaceJacobian J ξx₁ ξx₂ ≠ 0 := (surfaceJacobian_pos hJ hξ).ne'
  have hsq_sJ : surfaceJacobian J ξx₁ ξx₂ ^ 2 = J ^ 2 * (ξx₁ ^ 2 + ξx₂ ^ 2) := by
    rw [surfaceJacobian_def, mul_pow, Real.sq_sqrt hsum_pos.le]
  rw [outwardNormal1_def, outwardNormal2_def]
  have hnum :
      (sgn * (J / surfaceJacobian J ξx₁ ξx₂) * ξx₁) ^ 2 +
        (sgn * (J / surfaceJacobian J ξx₁ ξx₂) * ξx₂) ^ 2 =
      sgn ^ 2 * J ^ 2 * (ξx₁ ^ 2 + ξx₂ ^ 2) / surfaceJacobian J ξx₁ ξx₂ ^ 2 := by
    field_simp [hsJ_ne]
  rw [hnum, hsgn, one_mul, hsq_sJ, div_self (mul_ne_zero (pow_ne_zero 2 hJ.ne') hsum_pos.ne')]

/-- Boundary metric identity $J \xi_{x_1} = \mathrm{sgn} \cdot n_1 S_J$ when $\mathrm{sgn}^2 = 1$
and $S_J \neq 0$. -/
theorem mul_xi_eq_outwardNormal1_mul {sgn J sJ ξx₁ : ℝ} (hsgn : sgn ^ 2 = 1) (hsJ : sJ ≠ 0) :
    J * ξx₁ = sgn * outwardNormal1 sgn J sJ ξx₁ * sJ := by
  rw [outwardNormal1_def]
  have h : sgn * (sgn * (J / sJ) * ξx₁) * sJ = sgn ^ 2 * (J / sJ * sJ) * ξx₁ := by ring
  rw [h, hsgn, div_mul_cancel₀ J hsJ]
  ring

/-- Boundary metric identity $J \xi_{x_2} = \mathrm{sgn} \cdot n_2 S_J$ when $\mathrm{sgn}^2 = 1$
and $S_J \neq 0$. -/
theorem mul_xi_eq_outwardNormal2_mul {sgn J sJ ξx₂ : ℝ} (hsgn : sgn ^ 2 = 1) (hsJ : sJ ≠ 0) :
    J * ξx₂ = sgn * outwardNormal2 sgn J sJ ξx₂ * sJ := by
  rw [outwardNormal2_def]
  have h : sgn * (sgn * (J / sJ) * ξx₂) * sJ = sgn ^ 2 * (J / sJ * sJ) * ξx₂ := by ring
  rw [h, hsgn, div_mul_cancel₀ J hsJ]
  ring

end CurvilinearGeometry

/-! ### 2. 1D Diagonal SBP Operators and 2D Tensor-Product SBP-SAT Discretization -/

section TensorProductSBPDiscretization

/-- Predicate asserting that $(h, D)$ is a one-dimensional diagonal-norm summation-by-parts
operator on `Fin n`: every quadrature weight satisfies $h_i > 0$ and the stiffness matrix
$Q = \mathrm{diag}(h) D$ satisfies $Q + Q^T = R^T B R$. -/
def IsDiagSBPOperator {n : ℕ} (h : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < h i) ∧ stiffnessMatrix h D + (stiffnessMatrix h D)ᵀ = sbpBoundaryOp n

theorem isDiagSBPOperator_def {n : ℕ} (h : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    IsDiagSBPOperator h D =
      ((∀ i, 0 < h i) ∧ stiffnessMatrix h D + (stiffnessMatrix h D)ᵀ = sbpBoundaryOp n) := rfl

@[simp, grind =]
theorem isDiagSBPOperator_iff {n : ℕ} (h : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    IsDiagSBPOperator h D ↔
      (∀ i, 0 < h i) ∧ stiffnessMatrix h D + (stiffnessMatrix h D)ᵀ = sbpBoundaryOp n := Iff.rfl

namespace IsDiagSBPOperator

variable {n : ℕ} {h : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}

/-- Every diagonal quadrature weight of `IsDiagSBPOperator` is strictly positive. -/
theorem weight_pos (hsbp : IsDiagSBPOperator h D) (i : Fin n) : 0 < h i := hsbp.1 i

/-- Summation-by-parts stiffness identity $Q + Q^T = R^T B R$. -/
theorem sbp_eq (hsbp : IsDiagSBPOperator h D) :
    stiffnessMatrix h D + (stiffnessMatrix h D)ᵀ = sbpBoundaryOp n := hsbp.2

/-- The diagonal norm matrix $\mathrm{diag}(h)$ of `IsDiagSBPOperator` is symmetric positive
definite. -/
theorem posDef_diagonal (hsbp : IsDiagSBPOperator h D) : (Matrix.diagonal h).PosDef :=
  Matrix.posDef_diagonal_iff.mpr hsbp.weight_pos

/-- Endpoint discrete integration-by-parts identity
$u^T (Q + Q^T) v = u_{n-1} v_{n-1} - u_0 v_0$ for $n > 0$. -/
theorem discrete_ibp_endpoints (hsbp : IsDiagSBPOperator h D) (hn : 0 < n) (u v : Fin n → ℝ) :
    u ⬝ᵥ (stiffnessMatrix h D *ᵥ v) + v ⬝ᵥ (stiffnessMatrix h D *ᵥ u) =
      u ⟨n - 1, by omega⟩ * v ⟨n - 1, by omega⟩ - u ⟨0, hn⟩ * v ⟨0, hn⟩ := by
  have htr : v ⬝ᵥ (stiffnessMatrix h D *ᵥ u) = u ⬝ᵥ ((stiffnessMatrix h D)ᵀ *ᵥ v) := by
    rw [Matrix.dotProduct_transpose_mulVec]
  rw [htr, ← dotProduct_add, ← Matrix.add_mulVec, hsbp.sbp_eq,
    sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq hn]

end IsDiagSBPOperator

/-- Every function-space diagonal-norm SBP operator `IsFSBPOperator` induces `IsDiagSBPOperator`
by forgetting the function-space exactness clause. -/
theorem isDiagSBPOperator_of_isFSBPOperator {n : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x h : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hsbp : IsFSBPOperator F x h D) :
    IsDiagSBPOperator h D :=
  ⟨hsbp.weight_pos, hsbp.sbp_eq⟩

/-- Equally spaced reference grid coordinate $\xi_k = k (2 / N) - 1$ on $[-1, 1]$ for
$k \in \{0, \dots, N\}$. -/
noncomputable def refGridCoord (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k.1 : ℝ) * (2 / (N : ℝ)) - 1

theorem refGridCoord_def (N : ℕ) :
    refGridCoord N = fun k : Fin (N + 1) ↦ (k.1 : ℝ) * (2 / (N : ℝ)) - 1 := rfl

@[simp, grind =]
theorem refGridCoord_apply (N : ℕ) (k : Fin (N + 1)) :
    refGridCoord N k = (k.1 : ℝ) * (2 / (N : ℝ)) - 1 := rfl

/-- The first node of `refGridCoord N` lies at $-1$. -/
theorem refGridCoord_zero (N : ℕ) : refGridCoord N 0 = -1 := by
  simp

/-- For $N \ge 1$, the last node of `refGridCoord N` lies at $+1$. -/
theorem refGridCoord_last {N : ℕ} (hN : 1 ≤ N) : refGridCoord N (Fin.last N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Fin.val_last, mul_div_cancel₀ 2 hN0]
  norm_num

/-- For $N \ge 1$, `refGridCoord N` forms a closed strictly increasing grid on $[-1, 1]$. -/
theorem isClosedGrid_refGridCoord {N : ℕ} (hN : 1 ≤ N) :
    IsClosedGrid (-1) 1 (refGridCoord N) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 0 < 2 / (N : ℝ) := div_pos zero_lt_two hN_pos
    have hij_cast : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    simp only [refGridCoord_apply]
    linarith [mul_lt_mul_of_pos_right hij_cast hstep]
  · exact refGridCoord_zero N
  · simpa [Fin.last] using refGridCoord_last hN

/-- Two-dimensional Kronecker SBP norm matrix
$\mathbf{H} = \mathrm{diag}(h_1) \otimes \mathrm{diag}(h_2)$ on `Fin n₁ × Fin n₂`. -/
def sbpNorm2D {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.diagonal h₁ ⊗ₖ Matrix.diagonal h₂

theorem sbpNorm2D_def {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) :
    sbpNorm2D h₁ h₂ = Matrix.diagonal h₁ ⊗ₖ Matrix.diagonal h₂ := rfl

/-- `sbpNorm2D h₁ h₂` equals the diagonal matrix of product weights $(k, l) \mapsto
$h_{1,k} h_{2,l}$. -/
theorem sbpNorm2D_eq_diagonal {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) :
    sbpNorm2D h₁ h₂ = Matrix.diagonal (fun q : Fin n₁ × Fin n₂ ↦ h₁ q.1 * h₂ q.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [sbpNorm2D, Matrix.kroneckerMap_apply, Prod.mk.injEq, h1, h2]

@[simp, grind =]
theorem sbpNorm2D_apply {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (p q : Fin n₁ × Fin n₂) :
    sbpNorm2D h₁ h₂ p q = if p = q then h₁ p.1 * h₂ p.2 else 0 := by
  rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_apply]

/-- Positive definiteness of `sbpNorm2D h₁ h₂` when both 1D weight vectors are strictly positive. -/
theorem posDef_sbpNorm2D {n₁ n₂ : ℕ} {h₁ : Fin n₁ → ℝ} {h₂ : Fin n₂ → ℝ}
    (hh₁ : ∀ i, 0 < h₁ i) (hh₂ : ∀ j, 0 < h₂ j) :
    (sbpNorm2D h₁ h₂).PosDef := by
  rw [sbpNorm2D_eq_diagonal]
  exact Matrix.posDef_diagonal_iff.mpr fun q ↦ mul_pos (hh₁ q.1) (hh₂ q.2)

/-- Two-dimensional SBP differentiation matrix $\mathbf{D}_1 = D_1 \otimes I_{n_2}$ in the
$\xi_1$ direction. -/
def sbpDiff1 {n₁ : ℕ} (n₂ : ℕ) (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  D₁ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℝ)

/-- Two-dimensional SBP differentiation matrix $\mathbf{D}_2 = I_{n_1} \otimes D_2$ in the
$\xi_2$ direction. -/
def sbpDiff2 (n₁ : ℕ) {n₂ : ℕ} (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  (1 : Matrix (Fin n₁) (Fin n₁) ℝ) ⊗ₖ D₂

/-- Two-dimensional SBP stiffness matrix $\mathbf{Q}_1 = Q_1 \otimes \mathrm{diag}(h_2)$ in the
$\xi_1$ direction. -/
def sbpStiff1 {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  stiffnessMatrix h₁ D₁ ⊗ₖ Matrix.diagonal h₂

/-- Two-dimensional SBP stiffness matrix $\mathbf{Q}_2 = \mathrm{diag}(h_1) \otimes Q_2$ in the
$\xi_2$ direction. -/
def sbpStiff2 {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.diagonal h₁ ⊗ₖ stiffnessMatrix h₂ D₂

theorem sbpDiff1_def {n₁ : ℕ} (n₂ : ℕ) (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    sbpDiff1 n₂ D₁ = D₁ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℝ) := rfl

theorem sbpDiff2_def (n₁ : ℕ) {n₂ : ℕ} (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    sbpDiff2 n₁ D₂ = (1 : Matrix (Fin n₁) (Fin n₁) ℝ) ⊗ₖ D₂ := rfl

theorem sbpStiff1_def {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    sbpStiff1 h₁ h₂ D₁ = stiffnessMatrix h₁ D₁ ⊗ₖ Matrix.diagonal h₂ := rfl

theorem sbpStiff2_def {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    sbpStiff2 h₁ h₂ D₂ = Matrix.diagonal h₁ ⊗ₖ stiffnessMatrix h₂ D₂ := rfl

/-- Tensor-product stiffness factorization $\mathbf{H} \mathbf{D}_1 = \mathbf{Q}_1$. -/
theorem sbpNorm2D_mul_sbpDiff1 {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    sbpNorm2D h₁ h₂ * sbpDiff1 n₂ D₁ = sbpStiff1 h₁ h₂ D₁ := by
  rw [sbpNorm2D_def, sbpDiff1_def, sbpStiff1_def, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, stiffnessMatrix_def]

/-- Tensor-product stiffness factorization $\mathbf{H} \mathbf{D}_2 = \mathbf{Q}_2$. -/
theorem sbpNorm2D_mul_sbpDiff2 {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    sbpNorm2D h₁ h₂ * sbpDiff2 n₁ D₂ = sbpStiff2 h₁ h₂ D₂ := by
  rw [sbpNorm2D_def, sbpDiff2_def, sbpStiff2_def, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, stiffnessMatrix_def]

/-- Two-dimensional SBP identity $\mathbf{Q}_1 + \mathbf{Q}_1^T = B_{n_1} \otimes
\mathrm{diag}(h_2)$ along the $\xi_1$ coordinate direction. -/
theorem sbpStiff1_add_transpose {n₁ n₂ : ℕ} {h₁ : Fin n₁ → ℝ} (h₂ : Fin n₂ → ℝ)
    {D₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hD₁ : IsDiagSBPOperator h₁ D₁) :
    sbpStiff1 h₁ h₂ D₁ + (sbpStiff1 h₁ h₂ D₁)ᵀ = sbpBoundaryOp n₁ ⊗ₖ Matrix.diagonal h₂ := by
  rw [sbpStiff1_def, ← Matrix.kroneckerMap_transpose, Matrix.diagonal_transpose,
    ← Matrix.add_kronecker, hD₁.sbp_eq]

/-- Two-dimensional SBP identity $\mathbf{Q}_2 + \mathbf{Q}_2^T = \mathrm{diag}(h_1) \otimes
B_{n_2}$ along the $\xi_2$ coordinate direction. -/
theorem sbpStiff2_add_transpose {n₁ n₂ : ℕ} (h₁ : Fin n₁ → ℝ) {h₂ : Fin n₂ → ℝ}
    {D₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hD₂ : IsDiagSBPOperator h₂ D₂) :
    sbpStiff2 h₁ h₂ D₂ + (sbpStiff2 h₁ h₂ D₂)ᵀ = Matrix.diagonal h₁ ⊗ₖ sbpBoundaryOp n₂ := by
  rw [sbpStiff2_def, ← Matrix.kroneckerMap_transpose, Matrix.diagonal_transpose,
    ← Matrix.kronecker_add, hD₂.sbp_eq]

/-- Restriction of a 2D grid function $u$ to the west edge $\xi_1 = -1$ ($k = 0$). -/
def westTrace {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) : Fin (N₂ + 1) → ℝ :=
  fun l ↦ u (0, l)

/-- Restriction of a 2D grid function $u$ to the east edge $\xi_1 = 1$ ($k = N_1$). -/
def eastTrace {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) : Fin (N₂ + 1) → ℝ :=
  fun l ↦ u (Fin.last N₁, l)

/-- Restriction of a 2D grid function $u$ to the south edge $\xi_2 = -1$ ($l = 0$). -/
def southTrace {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) : Fin (N₁ + 1) → ℝ :=
  fun k ↦ u (k, 0)

/-- Restriction of a 2D grid function $u$ to the north edge $\xi_2 = 1$ ($l = N_2$). -/
def northTrace {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) : Fin (N₁ + 1) → ℝ :=
  fun k ↦ u (k, Fin.last N₂)

/-- Outward normal component of velocity $v = n_1 v_1 + n_2 v_2$ along a block edge. -/
def edgeNormalVel {m : ℕ} (n₁ n₂ v₁Edge v₂Edge : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ n₁ i * v₁Edge i + n₂ i * v₂Edge i

theorem westTrace_def {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    westTrace u = fun l ↦ u (0, l) := rfl

theorem eastTrace_def {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    eastTrace u = fun l ↦ u (Fin.last N₁, l) := rfl

theorem southTrace_def {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    southTrace u = fun k ↦ u (k, 0) := rfl

theorem northTrace_def {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    northTrace u = fun k ↦ u (k, Fin.last N₂) := rfl

theorem edgeNormalVel_def {m : ℕ} (n₁ n₂ v₁Edge v₂Edge : Fin m → ℝ) :
    edgeNormalVel n₁ n₂ v₁Edge v₂Edge = fun i ↦ n₁ i * v₁Edge i + n₂ i * v₂Edge i := rfl

@[simp, grind =]
theorem westTrace_apply {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (l : Fin (N₂ + 1)) :
    westTrace u l = u (0, l) := rfl

@[simp, grind =]
theorem eastTrace_apply {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (l : Fin (N₂ + 1)) :
    eastTrace u l = u (Fin.last N₁, l) := rfl

@[simp, grind =]
theorem southTrace_apply {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (k : Fin (N₁ + 1)) :
    southTrace u k = u (k, 0) := rfl

@[simp, grind =]
theorem northTrace_apply {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (k : Fin (N₁ + 1)) :
    northTrace u k = u (k, Fin.last N₂) := rfl

@[simp, grind =]
theorem edgeNormalVel_apply {m : ℕ} (n₁ n₂ v₁Edge v₂Edge : Fin m → ℝ) (i : Fin m) :
    edgeNormalVel n₁ n₂ v₁Edge v₂Edge i = n₁ i * v₁Edge i + n₂ i * v₂Edge i := rfl

/-- Simultaneous-approximation-term (SAT) velocity penalty vector
$\mathcal{F}_{v_i}^K = \mathbf{H}_K \mathbf{S}_{JK} \mathbf{n}_i^K (\mathbf{p}_K^* - \mathbf{p}_K)$
along edge $K$. -/
def edgeVelPenalty {m : ℕ} (h sJ n_i pStar pEdge : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ h k * sJ k * n_i k * (pStar k - pEdge k)

/-- Simultaneous-approximation-term (SAT) pressure penalty vector
$\mathcal{F}_p^K = \mathbf{H}_K \mathbf{S}_{JK} (\mathbf{v}_K^* - \mathbf{v}_K)$ along edge $K$. -/
def edgePresPenalty {m : ℕ} (h sJ vStar vEdge : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ h k * sJ k * (vStar k - vEdge k)

theorem edgeVelPenalty_def {m : ℕ} (h sJ n_i pStar pEdge : Fin m → ℝ) :
    edgeVelPenalty h sJ n_i pStar pEdge =
      fun k ↦ h k * sJ k * n_i k * (pStar k - pEdge k) := rfl

theorem edgePresPenalty_def {m : ℕ} (h sJ vStar vEdge : Fin m → ℝ) :
    edgePresPenalty h sJ vStar vEdge =
      fun k ↦ h k * sJ k * (vStar k - vEdge k) := rfl

@[simp, grind =]
theorem edgeVelPenalty_apply {m : ℕ} (h sJ n_i pStar pEdge : Fin m → ℝ) (k : Fin m) :
    edgeVelPenalty h sJ n_i pStar pEdge k = h k * sJ k * n_i k * (pStar k - pEdge k) := rfl

@[simp, grind =]
theorem edgePresPenalty_apply {m : ℕ} (h sJ vStar vEdge : Fin m → ℝ) (k : Fin m) :
    edgePresPenalty h sJ vStar vEdge k = h k * sJ k * (vStar k - vEdge k) := rfl

/-- Two-dimensional lifted SAT penalty vector combining west, east, south, and north edge
penalties onto `Fin (N₁ + 1) × Fin (N₂ + 1)`. -/
def liftedPenalty2D {N₁ N₂ : ℕ} (fW fE : Fin (N₂ + 1) → ℝ) (fS fN : Fin (N₁ + 1) → ℝ) :
    Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ :=
  fun ⟨k, l⟩ ↦
    (if k = 0 then fW l else 0) + (if k = Fin.last N₁ then fE l else 0) +
      (if l = 0 then fS k else 0) + (if l = Fin.last N₂ then fN k else 0)

theorem liftedPenalty2D_def {N₁ N₂ : ℕ} (fW fE : Fin (N₂ + 1) → ℝ) (fS fN : Fin (N₁ + 1) → ℝ) :
    liftedPenalty2D fW fE fS fN = fun ⟨k, l⟩ ↦
      (if k = 0 then fW l else 0) + (if k = Fin.last N₁ then fE l else 0) +
        (if l = 0 then fS k else 0) + (if l = Fin.last N₂ then fN k else 0) := rfl

@[simp, grind =]
theorem liftedPenalty2D_apply {N₁ N₂ : ℕ} (fW fE : Fin (N₂ + 1) → ℝ) (fS fN : Fin (N₁ + 1) → ℝ)
    (q : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    liftedPenalty2D fW fE fS fN q =
      (if q.1 = 0 then fW q.2 else 0) + (if q.1 = Fin.last N₁ then fE q.2 else 0) +
        (if q.2 = 0 then fS q.1 else 0) + (if q.2 = Fin.last N₂ then fN q.1 else 0) := rfl

/-- Standard first basis vector $\mathbf{e}_0 = [1, 0, \dots, 0]^T$ on `Fin (N + 1)`. -/
def unitVecFirst (N : ℕ) : Fin (N + 1) → ℝ :=
  fun k ↦ if k = 0 then 1 else 0

/-- Standard last basis vector $\mathbf{e}_N = [0, \dots, 0, 1]^T$ on `Fin (N + 1)`. -/
def unitVecLast (N : ℕ) : Fin (N + 1) → ℝ :=
  fun k ↦ if k = Fin.last N then 1 else 0

/-- Tensor-product (Kronecker) vector $a \otimes b$ on `Fin n₁ × Fin n₂`. -/
def vecKronecker {n₁ n₂ : ℕ} (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ) : Fin n₁ × Fin n₂ → ℝ :=
  fun ⟨k, l⟩ ↦ a k * b l

theorem unitVecFirst_def (N : ℕ) : unitVecFirst N = fun k ↦ if k = 0 then 1 else 0 := rfl
theorem unitVecLast_def (N : ℕ) : unitVecLast N = fun k ↦ if k = Fin.last N then 1 else 0 := rfl

theorem vecKronecker_def {n₁ n₂ : ℕ} (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ) :
    vecKronecker a b = fun ⟨k, l⟩ ↦ a k * b l := rfl

@[simp, grind =]
theorem vecKronecker_apply {n₁ n₂ : ℕ} (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ) (q : Fin n₁ × Fin n₂) :
    vecKronecker a b q = a q.1 * b q.2 := rfl

/-- Equivalence of `liftedPenalty2D` with the sum of Kronecker products against the standard
endpoint unit vectors $\mathbf{e}_W \otimes f_W + \mathbf{e}_E \otimes f_E +
f_S \otimes \mathbf{e}_S + f_N \otimes \mathbf{e}_N$. -/
theorem liftedPenalty2D_eq_vecKronecker {N₁ N₂ : ℕ} (fW fE : Fin (N₂ + 1) → ℝ)
    (fS fN : Fin (N₁ + 1) → ℝ) :
    liftedPenalty2D fW fE fS fN =
      vecKronecker (unitVecFirst N₁) fW + vecKronecker (unitVecLast N₁) fE +
        vecKronecker fS (unitVecFirst N₂) + vecKronecker fN (unitVecLast N₂) := by
  ext ⟨k, l⟩
  simp [liftedPenalty2D, vecKronecker, unitVecFirst, unitVecLast, ite_mul, mul_ite]

/-- Inner product of any 2D grid vector $u$ with `liftedPenalty2D fW fE fS fN` decomposes into
the sum of inner products of its four edge traces with `fW`, `fE`, `fS`, and `fN`. -/
theorem dotProduct_liftedPenalty2D {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (fW fE : Fin (N₂ + 1) → ℝ) (fS fN : Fin (N₁ + 1) → ℝ) :
    u ⬝ᵥ liftedPenalty2D fW fE fS fN =
      westTrace u ⬝ᵥ fW + eastTrace u ⬝ᵥ fE + southTrace u ⬝ᵥ fS + northTrace u ⬝ᵥ fN := by
  simp only [dotProduct, liftedPenalty2D_apply, Fintype.sum_prod_type, mul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k l ↦ u (k, l) * (if l = 0 then fS k else 0)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k l ↦ u (k, l) * (if l = Fin.last N₂ then fN k else 0))]
  have hW : (∑ k : Fin (N₁ + 1), ∑ l : Fin (N₂ + 1), u (k, l) * (if k = 0 then fW l else 0)) =
      ∑ l : Fin (N₂ + 1), westTrace u l * fW l := by
    rw [Finset.sum_eq_single 0]
    · simp [westTrace]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE : (∑ k : Fin (N₁ + 1), ∑ l : Fin (N₂ + 1),
      u (k, l) * (if k = Fin.last N₁ then fE l else 0)) =
      ∑ l : Fin (N₂ + 1), eastTrace u l * fE l := by
    rw [Finset.sum_eq_single (Fin.last N₁)]
    · simp [eastTrace]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS : (∑ l : Fin (N₂ + 1), ∑ k : Fin (N₁ + 1), u (k, l) * (if l = 0 then fS k else 0)) =
      ∑ k : Fin (N₁ + 1), southTrace u k * fS k := by
    rw [Finset.sum_eq_single 0]
    · simp [southTrace]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN : (∑ l : Fin (N₂ + 1), ∑ k : Fin (N₁ + 1),
      u (k, l) * (if l = Fin.last N₂ then fN k else 0)) =
      ∑ k : Fin (N₁ + 1), northTrace u k * fN k := by
    rw [Finset.sum_eq_single (Fin.last N₂)]
    · simp [northTrace]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hW, hE, hS, hN]

/-- Explicit inverse of `sbpNorm2D h₁ h₂` when all quadrature weights are nonzero. -/
theorem sbpNorm2D_inv {n₁ n₂ : ℕ} {h₁ : Fin n₁ → ℝ} {h₂ : Fin n₂ → ℝ}
    (hh₁ : ∀ i, h₁ i ≠ 0) (hh₂ : ∀ j, h₂ j ≠ 0) :
    (sbpNorm2D h₁ h₂)⁻¹ = Matrix.diagonal (fun q : Fin n₁ × Fin n₂ ↦ (h₁ q.1 * h₂ q.2)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sbpNorm2D_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (mul_ne_zero (hh₁ p.1) (hh₂ p.2))
  · simp [hpq]

/-- Semi-discrete SBP-SAT velocity right-hand side
$d\mathbf{v}_i / dt = -(\rho \mathbf{J})^{-1} (\mathbf{D}_1 \mathbf{J} \xi_{1,x_i} \mathbf{p} +
\mathbf{D}_2 \mathbf{J} \xi_{2,x_i} \mathbf{p} + \mathbf{H}^{-1} \mathcal{F}_{v_i})$. -/
noncomputable def sbpAcousticVelRHS {n₁ n₂ : ℕ} (ρ : ℝ) (J ξ₁xᵢ ξ₂xᵢ : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (p Fvᵢ : Fin n₁ × Fin n₂ → ℝ) :
    Fin n₁ × Fin n₂ → ℝ :=
  -(Matrix.diagonal (fun q ↦ (ρ * J q)⁻¹) *ᵥ
    (sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p) +
      sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p) +
      (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ))

/-- Semi-discrete SBP-SAT pressure right-hand side
$d\mathbf{p} / dt = -\lambda \mathbf{J}^{-1} (\mathbf{J} \xi_{1,x_1} \mathbf{D}_1 \mathbf{v}_1 +
\mathbf{J} \xi_{2,x_1} \mathbf{D}_2 \mathbf{v}_1 + \mathbf{J} \xi_{1,x_2} \mathbf{D}_1
\mathbf{v}_2 + \mathbf{J} \xi_{2,x_2} \mathbf{D}_2 \mathbf{v}_2 + \mathbf{H}^{-1}
\mathcal{F}_p)$. -/
noncomputable def sbpAcousticPresRHS {n₁ n₂ : ℕ} (lam : ℝ)
    (J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin n₁ × Fin n₂ → ℝ) (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (v₁ v₂ Fp : Fin n₁ × Fin n₂ → ℝ) : Fin n₁ × Fin n₂ → ℝ :=
  -(lam • (Matrix.diagonal (fun q ↦ (J q)⁻¹) *ᵥ
    (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₁) +
      Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₁) +
      Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₂) +
      Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₂) +
      (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp)))

theorem sbpAcousticVelRHS_def {n₁ n₂ : ℕ} (ρ : ℝ) (J ξ₁xᵢ ξ₂xᵢ : Fin n₁ × Fin n₂ → ℝ)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (p Fvᵢ : Fin n₁ × Fin n₂ → ℝ) :
    sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ =
      -(Matrix.diagonal (fun q ↦ (ρ * J q)⁻¹) *ᵥ
        (sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p) +
          sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p) +
          (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ)) := rfl

theorem sbpAcousticPresRHS_def {n₁ n₂ : ℕ} (lam : ℝ)
    (J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin n₁ × Fin n₂ → ℝ) (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (v₁ v₂ Fp : Fin n₁ × Fin n₂ → ℝ) :
    sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp =
      -(lam • (Matrix.diagonal (fun q ↦ (J q)⁻¹) *ᵥ
        (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₂) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₂) +
          (sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp))) := rfl

/-- Equivalence between $v_i' = \mathrm{sbpAcousticVelRHS}$ and the conservation-of-momentum
matrix equation when $\rho \neq 0$ and $J_q \neq 0$. -/
theorem consmon_iff_eq_sbpAcousticVelRHS {n₁ n₂ : ℕ} {ρ : ℝ} {J ξ₁xᵢ ξ₂xᵢ : Fin n₁ × Fin n₂ → ℝ}
    (hρ : ρ ≠ 0) (hJ : ∀ q, J q ≠ 0) (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ)
    (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (vᵢ' p Fvᵢ : Fin n₁ × Fin n₂ → ℝ) :
    ρ • (Matrix.diagonal J *ᵥ vᵢ') +
        sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₁xᵢ q) *ᵥ p) +
        sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun q ↦ J q * ξ₂xᵢ q) *ᵥ p) =
      -((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ) ↔
      vᵢ' = sbpAcousticVelRHS ρ J ξ₁xᵢ ξ₂xᵢ h₁ h₂ D₁ D₂ p Fvᵢ := by
  constructor
  · intro heq
    ext q
    have hq := congr_fun heq q
    have hρJ : ρ * J q ≠ 0 := mul_ne_zero hρ (hJ q)
    simp only [sbpAcousticVelRHS_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at hq ⊢
    rw [← inv_mul_cancel_left₀ hρJ (vᵢ' q), show ρ * J q * vᵢ' q =
      -((sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₁xᵢ r) *ᵥ p)) q +
        (sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₂xᵢ r) *ᵥ p)) q +
        ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ) q) from by linarith, mul_neg]
  · intro hv
    subst hv
    ext q
    have hρJ : ρ * J q ≠ 0 := mul_ne_zero hρ (hJ q)
    simp only [sbpAcousticVelRHS_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal]
    have hmul :
        ρ * (J q * -((ρ * J q)⁻¹ *
          ((sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₁xᵢ r) *ᵥ p)) q +
            (sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₂xᵢ r) *ᵥ p)) q +
            ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ) q))) =
        -((ρ * J q) * (ρ * J q)⁻¹ *
          ((sbpDiff1 n₂ D₁ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₁xᵢ r) *ᵥ p)) q +
            (sbpDiff2 n₁ D₂ *ᵥ (Matrix.diagonal (fun r ↦ J r * ξ₂xᵢ r) *ᵥ p)) q +
            ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fvᵢ) q)) := by ring
    rw [hmul, mul_inv_cancel₀ hρJ]
    ring

/-- Equivalence between $p' = \mathrm{sbpAcousticPresRHS}$ and the semi-discrete Hooke's law
matrix equation when $J_q \neq 0$. -/
theorem hookes_iff_eq_sbpAcousticPresRHS {n₁ n₂ : ℕ} (lam : ℝ)
    {J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin n₁ × Fin n₂ → ℝ} (hJ : ∀ q, J q ≠ 0)
    (h₁ : Fin n₁ → ℝ) (h₂ : Fin n₂ → ℝ) (D₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (D₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (p' v₁ v₂ Fp : Fin n₁ × Fin n₂ → ℝ) :
    Matrix.diagonal J *ᵥ p' +
        lam • (Matrix.diagonal (fun q ↦ J q * ξ₁x₁ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₁ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₁) +
          Matrix.diagonal (fun q ↦ J q * ξ₁x₂ q) *ᵥ (sbpDiff1 n₂ D₁ *ᵥ v₂) +
          Matrix.diagonal (fun q ↦ J q * ξ₂x₂ q) *ᵥ (sbpDiff2 n₁ D₂ *ᵥ v₂)) =
      -(lam • ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp)) ↔
      p' = sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ v₁ v₂ Fp := by
  constructor
  · intro heq
    ext q
    have hq := congr_fun heq q
    simp only [sbpAcousticPresRHS_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at hq ⊢
    rw [← inv_mul_cancel_left₀ (hJ q) (p' q), show J q * p' q =
      -(lam * (J q * ξ₁x₁ q * (sbpDiff1 n₂ D₁ *ᵥ v₁) q +
        J q * ξ₂x₁ q * (sbpDiff2 n₁ D₂ *ᵥ v₁) q +
        J q * ξ₁x₂ q * (sbpDiff1 n₂ D₁ *ᵥ v₂) q +
        J q * ξ₂x₂ q * (sbpDiff2 n₁ D₂ *ᵥ v₂) q +
        ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp) q)) from by linarith]
    ring
  · intro hp
    subst hp
    ext q
    simp only [sbpAcousticPresRHS_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal]
    have hmul :
        J q * -(lam * ((J q)⁻¹ *
          (J q * ξ₁x₁ q * (sbpDiff1 n₂ D₁ *ᵥ v₁) q +
            J q * ξ₂x₁ q * (sbpDiff2 n₁ D₂ *ᵥ v₁) q +
            J q * ξ₁x₂ q * (sbpDiff1 n₂ D₁ *ᵥ v₂) q +
            J q * ξ₂x₂ q * (sbpDiff2 n₁ D₂ *ᵥ v₂) q +
            ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp) q))) =
        -(lam * (J q * (J q)⁻¹) *
          (J q * ξ₁x₁ q * (sbpDiff1 n₂ D₁ *ᵥ v₁) q +
            J q * ξ₂x₁ q * (sbpDiff2 n₁ D₂ *ᵥ v₁) q +
            J q * ξ₁x₂ q * (sbpDiff1 n₂ D₁ *ᵥ v₂) q +
            J q * ξ₂x₂ q * (sbpDiff2 n₁ D₂ *ᵥ v₂) q +
            ((sbpNorm2D h₁ h₂)⁻¹ *ᵥ Fp) q)) := by ring
    rw [hmul, mul_inv_cancel₀ (hJ q)]
    ring

end TensorProductSBPDiscretization

end Papers.arxiv_1410_5746
