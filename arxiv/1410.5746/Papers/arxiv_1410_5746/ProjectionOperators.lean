module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Lucas C. Wilcox, "Stable
   Coupling of Nonconforming, High-Order Finite Difference Methods", arXiv:1410.5746v2,
   https://arxiv.org/abs/1410.5746v2, DOI: https://doi.org/10.1137/15M1022823. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Summation-by-Parts Operators and $\mathbf{H}$-Compatible Projection Operators

Formalization of Section 2, Lemma 2.3, Section 4.1 affine glue scaling and scaled compatibility,
the Mattsson--Carpenter compound-operator consistency relation, and the stencil operators,
parameter counts, and polynomial accuracy conditions of Appendix B from Jeremy E. Kozdon and
Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order Finite Difference Methods*
(`arXiv:1410.5746v2`).

1. **General SBP property and continuous counterpart** (Section 2, Definition 2.1,
   Eqs. (2.1)--(2.2)):
   `IsSBPOperator` for general positive definite norms $H$, inverse-norm recovery $D = H^{-1} Q$,
   discrete SBP identity $\mathbf{f}^T H D \mathbf{f} = \frac{1}{2}(f_N^2 - f_0^2)$, continuous
   $C^1$ counterpart `integral_mul_deriv_eq_half_sub_sq`, and `isSBPOperator_of_isFSBPOperator`.
2. **Glue-grid mass matrices, $\mathbf{H}$-compatible projections, and affine interface scaling**
   (Section 2, Definition 2.2; Section 4.1, Eqs. (4.11)--(4.12)):
   symmetry and positive definiteness of glue Gram matrices via `MeasureTheory.gramMatrix`,
   `IsHCompatibleProjection`, bilinear equivalence, inverse-mass formula
   $P_{f2g} = M^{-1} P_{g2f}^T H$, symmetric transpose helpers, `IsScaledHCompatibleProjection`,
   affine maps `glueFromRef` and `refFromGlue`, `gramMatrix_comp_refFromGlue`, and
   `isScaledHCompatibleProjection_of_ref`.
3. **Hierarchical stacking and compound operators** (Lemma 2.3 and
   Mattsson--Carpenter comparison): closure of $\mathbf{H}$-compatibility under glue-space
   composition and compound consistency $H^- I_{C2F} = I_{F2C}^T H^+$.
4. **Polynomial accuracy, Appendix B stencils & Table 4 counts, and concrete witness**
   (Section 2, Eq. (2.5), and Appendix B): `polyGridVec`,
   `HasProjectionAccuracy`, hierarchical composition `HasProjectionAccuracy.comp`,
   `shiftedIntervalBasis`, stencils `appBInteriorStencil` and `appBBoundaryStencil`, counts
   `appBDofCount`, `appBConstraintCount`, `appBCounts_table4`, and concrete 3-node trapezoidal
   witness `(trap3Pf2g, trap3Pg2f)` satisfying `hasProjectionAccuracy_trap3` with
   $P_{g2f} P_{f2g} \neq I$.

## Main declarations

- `Papers.arxiv_1410_5746`: `IsSBPOperator`, `IsSBPOperator.eq_inv_mul`,
  `IsSBPOperator.dotProduct_mulVec_self`, `integral_mul_deriv_eq_half_sub_sq`,
  `isSBPOperator_of_isFSBPOperator`
- `Papers.arxiv_1410_5746`: `isSymm_glueMassMatrix`, `posDef_glueMassMatrix`,
  `IsHCompatibleProjection`, `IsHCompatibleProjection.mul_eq_transpose_mul`,
  `isHCompatibleProjection_iff_forall_dotProduct`, `isHCompatibleProjection_iff_eq_inv_mul`,
  `isHCompatibleProjection_id`
- `Papers.arxiv_1410_5746`: `IsScaledHCompatibleProjection`,
  `IsScaledHCompatibleProjection.smul_mul_eq_transpose_mul`,
  `IsScaledHCompatibleProjection.mul_eq_inv_smul_transpose_mul`, `glueFromRef`, `refFromGlue`,
  `hasDerivAt_refFromGlue`, `gramMatrix_comp_refFromGlue`, `isScaledHCompatibleProjection_of_ref`
- `Papers.arxiv_1410_5746`: `isHCompatibleProjection_comp`,
  `isHCompatibleProjection_comp_inv`, `projection_accuracy_comp`, `mattssonCarpenter_consistency`
- `Papers.arxiv_1410_5746`: `polyGridVec`, `HasProjectionAccuracy`,
  `HasProjectionAccuracy.comp`, `HasProjectionAccuracy.comp_of_glueInterior_true`,
  `shiftedIntervalBasis`, `appBInteriorStencil`, `appBBoundaryStencil`, `appBDofCount`,
  `appBConstraintCount`, `appBCounts_table4`, `appBConstraintCount_lit_ne_table4`
- `Papers.arxiv_1410_5746`: `trap3H`, `glue2LinearM`, `trap3Pg2f`, `trap3Pf2g`,
  `trap3GluePolyVec`, `isHCompatibleProjection_trap3`, `hasProjectionAccuracy_trap3`,
  `trap3Pg2f_mul_trap3Pf2g_ne_one`, `not_isHCompatibleProjection_zero_right`

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v2`):
  - Section 2, Definition 2.1 & Eqs. (2.1)--(2.2) (lines 189--216): `IsSBPOperator`,
    `IsSBPOperator.eq_inv_mul`, `IsSBPOperator.dotProduct_mulVec_self`,
    `integral_mul_deriv_eq_half_sub_sq`, `isSBPOperator_of_isFSBPOperator`.
  - Section 2, Definition 2.2 & Eq. (2.4) (lines 270--293): `isSymm_glueMassMatrix`,
    `posDef_glueMassMatrix`, `IsHCompatibleProjection`,
    `IsHCompatibleProjection.mul_eq_transpose_mul`, `isHCompatibleProjection_iff_forall_dotProduct`,
    `isHCompatibleProjection_iff_eq_inv_mul`, `isHCompatibleProjection_id`.
  - Section 2, Eq. (2.7) & Lemma 2.3 (lines 482--527): `isHCompatibleProjection_comp`,
    `isHCompatibleProjection_comp_inv`, `projection_accuracy_comp`, `HasProjectionAccuracy.comp`,
    `HasProjectionAccuracy.comp_of_glueInterior_true`.
  - Section 4, Mattsson--Carpenter comparison (lines 1246--1250): `mattssonCarpenter_consistency`.
  - Section 4.1, affine glue-interface transform & scaled compatibility (Eqs. (4.11)--(4.12),
    lines 1268--1328): `IsScaledHCompatibleProjection`,
    `IsScaledHCompatibleProjection.smul_mul_eq_transpose_mul`,
    `IsScaledHCompatibleProjection.mul_eq_inv_smul_transpose_mul`, `glueFromRef`, `refFromGlue`,
    `refFromGlue_glueFromRef`, `glueFromRef_refFromGlue`, `hasDerivAt_refFromGlue`,
    `gramMatrix_comp_refFromGlue`, `isScaledHCompatibleProjection_of_ref`.
  - Section 2, Eq. (2.5) (lines 352--366) & Appendix B (Eqs. (B.1)--(B.3), Table 4,
    lines 2513--2649): `polyGridVec`, `HasProjectionAccuracy`, `shiftedIntervalBasis`,
    `shiftedIntervalBasis_eq_comp_refFromGlue`, `appBInteriorStencil`, `appBBoundaryStencil`,
    `appBDofCount`, `appBConstraintCount`, `appBCounts_table4`,
    `appBConstraintCount_lit_ne_table4`, `trap3GluePolyVec`, `isHCompatibleProjection_trap3`,
    `hasProjectionAccuracy_trap3`, `trap3Pg2f_mul_trap3Pf2g_ne_one`.

## Formalization Notes

In Appendix B (`sbp_projection.tex`, line 2604), the displayed total constraint formula writes
$(s + 1) p_b (n + 1)$ for the final boundary-interval term, whereas line 2600 derives
$r p_b (n + 1)$ and all five rows of Table 4 (lines 2619--2623) evaluate $n_c$ using
$r p_b (n + 1)$ (`appBConstraintCount`, witnessed by `appBConstraintCount_lit_ne_table4`).
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. General Summation-by-Parts Operators -/

section GeneralSBP

/-- A difference matrix $D \in \mathbb{R}^{n \times n}$ satisfies the summation-by-parts (SBP)
property with norm matrix $H$ and stiffness matrix $Q$ if $H$ is symmetric positive definite,
$Q + Q^T = \mathrm{diag}(-1, 0, \dots, 0, 1)$, and $H D = Q$ (equivalently $D = H^{-1} Q$). -/
def IsSBPOperator {n : ℕ} (H Q D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H.PosDef ∧ Q + Qᵀ = sbpBoundaryOp n ∧ H * D = Q

theorem isSBPOperator_def {n : ℕ} (H Q D : Matrix (Fin n) (Fin n) ℝ) :
    IsSBPOperator H Q D = (H.PosDef ∧ Q + Qᵀ = sbpBoundaryOp n ∧ H * D = Q) := rfl

@[simp, grind =] theorem isSBPOperator_iff {n : ℕ} (H Q D : Matrix (Fin n) (Fin n) ℝ) :
    IsSBPOperator H Q D ↔ H.PosDef ∧ Q + Qᵀ = sbpBoundaryOp n ∧ H * D = Q := Iff.rfl

namespace IsSBPOperator

variable {n : ℕ} {H Q D : Matrix (Fin n) (Fin n) ℝ}

/-- The norm matrix $H$ of an SBP operator is symmetric positive definite. -/
theorem posDef (h : IsSBPOperator H Q D) : H.PosDef := h.1

/-- The stiffness matrix $Q$ satisfies the almost skew-symmetry identity $Q + Q^T = R^T B R$. -/
theorem add_transpose (h : IsSBPOperator H Q D) : Q + Qᵀ = sbpBoundaryOp n := h.2.1

/-- The stiffness factorization $H D = Q$. -/
theorem mul_diff (h : IsSBPOperator H Q D) : H * D = Q := h.2.2

/-- Explicit inverse-norm decomposition $D = H^{-1} Q$ for a positive definite SBP norm $H$. -/
theorem eq_inv_mul (h : IsSBPOperator H Q D) : D = H⁻¹ * Q := by
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp h.posDef.isUnit
  calc
    D = (H⁻¹ * H) * D := by rw [Matrix.nonsing_inv_mul H hunit, Matrix.one_mul]
    _ = H⁻¹ * Q := by rw [Matrix.mul_assoc, h.mul_diff]

/-- Discrete integration-by-parts quadratic identity
$\mathbf{f}^T H D \mathbf{f} = \frac{1}{2}(f_{n-1}^2 - f_0^2)$ for any SBP operator on
$n \ge 1$ nodes. -/
theorem dotProduct_mulVec_self (h : IsSBPOperator H Q D) (hn : 0 < n) (f : Fin n → ℝ) :
    f ⬝ᵥ (H *ᵥ (D *ᵥ f)) = (1 / 2 : ℝ) * (f ⟨n - 1, by omega⟩ ^ 2 - f ⟨0, hn⟩ ^ 2) := by
  have hsym : f ⬝ᵥ (Qᵀ *ᵥ f) = f ⬝ᵥ (Q *ᵥ f) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hsum : f ⬝ᵥ (Q *ᵥ f) + f ⬝ᵥ (Qᵀ *ᵥ f) =
      f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ - f ⟨0, hn⟩ * f ⟨0, hn⟩ := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h.add_transpose,
      sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq hn]
  rw [Matrix.mulVec_mulVec, h.mul_diff]
  linarith [sq (f ⟨n - 1, by omega⟩), sq (f ⟨0, hn⟩)]

end IsSBPOperator

/-- Continuous integration-by-parts quadratic identity
$\int_{x_L}^{x_R} f(x) f'(x)\,dx = \frac{1}{2}(f(x_R)^2 - f(x_L)^2)$ for any function $f$ with
continuous derivative $f'$ on the closed interval between $x_L$ and $x_R$. -/
theorem integral_mul_deriv_eq_half_sub_sq {xL xR : ℝ} {f f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Set.uIcc xL xR))
    (hderiv : ∀ x ∈ Set.uIcc xL xR, HasDerivAt f (f' x) x) :
    ∫ x in xL..xR, f x * f' x = (1 / 2 : ℝ) * (f xR ^ 2 - f xL ^ 2) := by
  have hf : ContinuousOn f (Set.uIcc xL xR) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hF : ∀ x ∈ Set.uIcc xL xR,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * f y ^ 2) (f x * f' x) x := fun x hx ↦ by
    convert ((hderiv x hx).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.mul hf').intervalIntegrable]; ring

/-- Every diagonal-norm function-space SBP operator `IsFSBPOperator` satisfies the general
SBP property `IsSBPOperator` with $H = \mathrm{diag}(p)$ and $Q = \mathrm{diag}(p) D$. -/
theorem isSBPOperator_of_isFSBPOperator {n : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (h : IsFSBPOperator F x p D) :
    IsSBPOperator (Matrix.diagonal p) (stiffnessMatrix p D) D :=
  ⟨Matrix.posDef_diagonal_iff.mpr h.weight_pos, h.sbp_eq, rfl⟩

end GeneralSBP

/-! ### 2. Glue-Grid Mass Matrices, $\mathbf{H}$-Compatibility, and Affine Interface Scaling -/

section GlueMassAndCompatibility

variable {n m : ℕ}

/-- The continuous $L^2([a, b])$ glue-grid mass matrix `MeasureTheory.gramMatrix a b ψ` is
symmetric. -/
theorem isSymm_glueMassMatrix (a b : ℝ) (ψ : Fin m → ℝ → ℝ) :
    (MeasureTheory.gramMatrix a b ψ).IsSymm :=
  MeasureTheory.gramMatrix_transpose a b ψ

/-- For continuous basis functions that are linearly independent on $[a, b]$ ($a < b$), the
glue-grid mass matrix `MeasureTheory.gramMatrix a b ψ` is symmetric positive definite. -/
theorem posDef_glueMassMatrix {a b : ℝ} {ψ : Fin m → ℝ → ℝ} (hab : a < b)
    (hcont : ∀ i, ContinuousOn (ψ i) (Set.Icc a b))
    (hli : LinearIndependent ℝ (fun i (x : Set.Icc a b) ↦ ψ i x.1)) :
    (MeasureTheory.gramMatrix a b ψ).PosDef :=
  (MeasureTheory.posDef_gramMatrix_iff_linearIndependent hab hcont).mpr hli

/-- Matrix compatibility condition $P_{g2f}^T H = M P_{f2g}$ defining an $H$-compatible
projection pair $(P_{f2g}, P_{g2f})$ between an $n$-point finite difference grid with norm $H$
and an $m$-DOF glue grid with mass matrix $M$. -/
def IsHCompatibleProjection (H : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (Pf2g : Matrix (Fin m) (Fin n) ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Pg2fᵀ * H = M * Pf2g

theorem isHCompatibleProjection_def (H : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (Pf2g : Matrix (Fin m) (Fin n) ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsHCompatibleProjection H M Pf2g Pg2f = (Pg2fᵀ * H = M * Pf2g) := rfl

@[simp, grind =]
theorem isHCompatibleProjection_iff (H : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (Pf2g : Matrix (Fin m) (Fin n) ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsHCompatibleProjection H M Pf2g Pg2f ↔ Pg2fᵀ * H = M * Pf2g := Iff.rfl

/-- Under symmetric norm $H$ and symmetric mass matrix $M$, $H$-compatibility implies the
transposed operator relation $H P_{g2f} = P_{f2g}^T M$. -/
theorem IsHCompatibleProjection.mul_eq_transpose_mul {H : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {Pf2g : Matrix (Fin m) (Fin n) ℝ}
    {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    (h : IsHCompatibleProjection H M Pf2g Pg2f) (hH : H.IsSymm) (hM : M.IsSymm) :
    H * Pg2f = Pf2gᵀ * M := by
  have ht := congr_arg Matrix.transpose h
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, hM.eq] at ht

/-- Equivalence between the bilinear inner-product definition
$(P_{g2f} \bar{\mathbf{u}})^T H \mathbf{f} = \bar{\mathbf{u}}^T M (P_{f2g} \mathbf{f})$ for all
$\mathbf{f}, \bar{\mathbf{u}}$ and the matrix condition $P_{g2f}^T H = M P_{f2g}$. -/
theorem isHCompatibleProjection_iff_forall_dotProduct (H : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsHCompatibleProjection H M Pf2g Pg2f ↔
      ∀ (f : Fin n → ℝ) (uBar : Fin m → ℝ),
        (Pg2f *ᵥ uBar) ⬝ᵥ (H *ᵥ f) = uBar ⬝ᵥ (M *ᵥ (Pf2g *ᵥ f)) := by
  constructor
  · intro h f uBar
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
  · intro h
    ext i j
    have hij := h (Pi.single j 1) (Pi.single i 1)
    have hlhs : (Pg2f *ᵥ Pi.single i 1) ⬝ᵥ (H *ᵥ Pi.single j 1) = (Pg2fᵀ * H) i j := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm, Matrix.mulVec_mulVec]; simp
    have hrhs : (Pi.single i 1 : Fin m → ℝ) ⬝ᵥ (M *ᵥ (Pf2g *ᵥ Pi.single j 1)) =
        (M * Pf2g) i j := by rw [Matrix.mulVec_mulVec]; simp
    rw [← hlhs, ← hrhs, hij]

/-- When the glue-grid mass matrix $M$ is positive definite, $H$-compatibility uniquely
determines the forward projection $P_{f2g} = M^{-1} P_{g2f}^T H$ from $P_{g2f}$. -/
theorem isHCompatibleProjection_iff_eq_inv_mul {H : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsHCompatibleProjection H M Pf2g Pg2f ↔ Pf2g = M⁻¹ * Pg2fᵀ * H := by
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  constructor
  · intro h
    calc
      Pf2g = (M⁻¹ * M) * Pf2g := by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mul]
      _ = M⁻¹ * Pg2fᵀ * H := by rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  · intro h
    rw [isHCompatibleProjection_iff, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hunit, Matrix.one_mul]

/-- The identity operators $(I, I)$ are $H$-compatible whenever $H = M$. -/
theorem isHCompatibleProjection_id (H : Matrix (Fin n) (Fin n) ℝ) :
    IsHCompatibleProjection H H 1 1 := by simp [isHCompatibleProjection_iff]

/-- Scaled $H$-compatibility condition $\Delta P_{g2f}^T H = M P_{f2g}$ arising from the affine
change of variables between a block face on $[-1, 1]$ and a subinterval of length $2\Delta$ on
the glue grid. -/
def IsScaledHCompatibleProjection (Δ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) : Prop := Δ • (Pg2fᵀ * H) = M * Pf2g

theorem isScaledHCompatibleProjection_def (Δ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsScaledHCompatibleProjection Δ H M Pf2g Pg2f = (Δ • (Pg2fᵀ * H) = M * Pf2g) := rfl

@[simp low, grind =]
theorem isScaledHCompatibleProjection_iff (Δ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsScaledHCompatibleProjection Δ H M Pf2g Pg2f ↔ Δ • (Pg2fᵀ * H) = M * Pf2g := Iff.rfl

/-- At unit scale $\Delta = 1$, scaled $H$-compatibility reduces to `IsHCompatibleProjection`. -/
@[simp] theorem isScaledHCompatibleProjection_one_iff (H : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsScaledHCompatibleProjection 1 H M Pf2g Pg2f ↔ IsHCompatibleProjection H M Pf2g Pg2f := by
  simp [isScaledHCompatibleProjection_iff, isHCompatibleProjection_iff]

/-- Scaled $H$-compatibility with factor $\Delta$ is equivalent to unscaled compatibility with
the rescaled norm matrix $\Delta H$. -/
theorem isScaledHCompatibleProjection_iff_isHCompatibleProjection_smul (Δ : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (Pf2g : Matrix (Fin m) (Fin n) ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ) :
    IsScaledHCompatibleProjection Δ H M Pf2g Pg2f ↔
      IsHCompatibleProjection (Δ • H) M Pf2g Pg2f := by
  simp [isScaledHCompatibleProjection_iff, isHCompatibleProjection_iff, Matrix.mul_smul]

/-- Under symmetric norm $H$ and symmetric mass matrix $M$, scaled $H$-compatibility implies
$\Delta (H P_{g2f}) = P_{f2g}^T M$. -/
theorem IsScaledHCompatibleProjection.smul_mul_eq_transpose_mul {Δ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    {Pf2g : Matrix (Fin m) (Fin n) ℝ} {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    (h : IsScaledHCompatibleProjection Δ H M Pf2g Pg2f) (hH : H.IsSymm) (hM : M.IsSymm) :
    Δ • (H * Pg2f) = Pf2gᵀ * M := by
  have ht := congr_arg Matrix.transpose h
  rwa [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, hM.eq] at ht

/-- Under symmetric norm $H$, symmetric mass matrix $M$, and nonzero scale $\Delta \neq 0$,
scaled $H$-compatibility implies $H P_{g2f} = \Delta^{-1} (P_{f2g}^T M)$. -/
theorem IsScaledHCompatibleProjection.mul_eq_inv_smul_transpose_mul {Δ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    {Pf2g : Matrix (Fin m) (Fin n) ℝ} {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    (h : IsScaledHCompatibleProjection Δ H M Pf2g Pg2f) (hH : H.IsSymm) (hM : M.IsSymm)
    (hΔ : Δ ≠ 0) : H * Pg2f = Δ⁻¹ • (Pf2gᵀ * M) := by
  rw [← h.smul_mul_eq_transpose_mul hH hM, inv_smul_smul₀ hΔ]

/-- Affine reference-to-glue coordinate transform mapping $\xi \in [-1, 1]$ on a block face to
$\eta = \frac{\beta_L (1 - \xi) + \beta_R (1 + \xi)}{2} \in [\beta_L, \beta_R]$ along a
many-to-many glue interface. -/
noncomputable def glueFromRef (βL βR ξ : ℝ) : ℝ := (βL * (1 - ξ) + βR * (1 + ξ)) / 2

theorem glueFromRef_def (βL βR : ℝ) :
    glueFromRef βL βR = fun ξ ↦ (βL * (1 - ξ) + βR * (1 + ξ)) / 2 := rfl

@[simp low, grind =] theorem glueFromRef_apply (βL βR ξ : ℝ) :
    glueFromRef βL βR ξ = (βL * (1 - ξ) + βR * (1 + ξ)) / 2 := rfl

/-- Evaluating `glueFromRef βL βR` at the left reference endpoint $\xi = -1$ gives $\beta_L$. -/
@[simp] theorem glueFromRef_neg_one (βL βR : ℝ) : glueFromRef βL βR (-1) = βL := by
  rw [glueFromRef_apply]; ring

/-- Evaluating `glueFromRef βL βR` at the right reference endpoint $\xi = 1$ gives $\beta_R$. -/
@[simp] theorem glueFromRef_one (βL βR : ℝ) : glueFromRef βL βR 1 = βR := by
  rw [glueFromRef_apply]; ring

/-- Affine glue-to-reference coordinate transform mapping $\eta \in [\beta_L, \beta_R]$ on a
many-to-many glue subinterval back to
$\xi = \frac{(\eta - \beta_R) + (\eta - \beta_L)}{\beta_R - \beta_L} \in [-1, 1]$. -/
noncomputable def refFromGlue (βL βR η : ℝ) : ℝ := ((η - βR) + (η - βL)) / (βR - βL)

theorem refFromGlue_def (βL βR : ℝ) :
    refFromGlue βL βR = fun η ↦ ((η - βR) + (η - βL)) / (βR - βL) := rfl

@[simp, grind =] theorem refFromGlue_apply (βL βR η : ℝ) :
    refFromGlue βL βR η = ((η - βR) + (η - βL)) / (βR - βL) := rfl

/-- On any non-degenerate glue subinterval ($\beta_L \neq \beta_R$), `refFromGlue βL βR` is a
left inverse of `glueFromRef βL βR`. -/
theorem refFromGlue_glueFromRef {βL βR : ℝ} (hβ : βL ≠ βR) (ξ : ℝ) :
    refFromGlue βL βR (glueFromRef βL βR ξ) = ξ := by
  rw [refFromGlue_apply, glueFromRef_apply, div_eq_iff (sub_ne_zero.mpr hβ.symm)]; ring

/-- On any non-degenerate glue subinterval ($\beta_L \neq \beta_R$), `refFromGlue βL βR` is a
right inverse of `glueFromRef βL βR`. -/
theorem glueFromRef_refFromGlue {βL βR : ℝ} (hβ : βL ≠ βR) (η : ℝ) :
    glueFromRef βL βR (refFromGlue βL βR η) = η := by
  have hmul : refFromGlue βL βR η * (βR - βL) = (η - βR) + (η - βL) := by
    rw [refFromGlue_apply]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hβ.symm)
  rw [glueFromRef_apply]; linarith

/-- For $\beta_L \neq \beta_R$, `refFromGlue βL βR` maps $\beta_L$ to $-1$. -/
theorem refFromGlue_left {βL βR : ℝ} (hβ : βL ≠ βR) : refFromGlue βL βR βL = -1 := by
  rw [refFromGlue_apply, div_eq_iff (sub_ne_zero.mpr hβ.symm)]; ring

/-- For $\beta_L \neq \beta_R$, `refFromGlue βL βR` maps $\beta_R$ to $1$. -/
theorem refFromGlue_right {βL βR : ℝ} (hβ : βL ≠ βR) : refFromGlue βL βR βR = 1 := by
  rw [refFromGlue_apply, div_eq_iff (sub_ne_zero.mpr hβ.symm)]; ring

/-- Constant Jacobian derivative $\frac{\partial \xi}{\partial \eta} = \frac{2}{\beta_R - \beta_L}
= \frac{1}{(\beta_R - \beta_L)/2}$ of the affine glue-to-reference transform `refFromGlue`. -/
theorem hasDerivAt_refFromGlue (βL βR η : ℝ) :
    HasDerivAt (refFromGlue βL βR) (2 / (βR - βL)) η ∧
      (2 : ℝ) / (βR - βL) = 1 / ((βR - βL) / 2) := by
  refine ⟨?_, by rw [one_div_div]⟩
  have hlin : refFromGlue βL βR = fun x ↦ (2 / (βR - βL)) * x - (βR + βL) / (βR - βL) := by
    ext x; rw [refFromGlue_apply]; ring
  rw [hlin]
  simpa using ((hasDerivAt_id η).const_mul (2 / (βR - βL))).sub_const ((βR + βL) / (βR - βL))

/-- Pulling a reference basis $\psi$ on $[-1, 1]$ back along `refFromGlue βL βR` to a glue
subinterval $[\beta_L, \beta_R]$ ($\beta_L < \beta_R$) scales its $L^2$ Gram matrix by
$\Delta = \frac{\beta_R - \beta_L}{2}$. -/
theorem gramMatrix_comp_refFromGlue {βL βR : ℝ} (hβ : βL < βR) (ψ : Fin m → ℝ → ℝ) :
    MeasureTheory.gramMatrix βL βR (fun i η ↦ ψ i (refFromGlue βL βR η)) =
      ((βR - βL) / 2) • MeasureTheory.gramMatrix (-1) 1 ψ := by
  have hsub : βR - βL ≠ 0 := sub_ne_zero.mpr hβ.ne'
  have hc : (2 : ℝ) / (βR - βL) ≠ 0 := div_ne_zero two_ne_zero hsub
  ext i k
  simp only [MeasureTheory.gramMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hη (η : ℝ) : refFromGlue βL βR η = (2 / (βR - βL)) * η + (-(βR + βL) / (βR - βL)) := by
    rw [refFromGlue_apply]; ring
  simp_rw [hη]
  have hint := intervalIntegral.integral_comp_mul_add (a := βL) (b := βR)
    (fun ξ ↦ ψ i ξ * ψ k ξ) hc (-(βR + βL) / (βR - βL))
  rw [hint, smul_eq_mul, ← hη βL, ← hη βR, refFromGlue_left hβ.ne, refFromGlue_right hβ.ne, inv_div]

/-- Any projection pair $(P_{f2g}, P_{g2f})$ that is $H$-compatible with the reference Gram
matrix on $[-1, 1]$ satisfies `IsScaledHCompatibleProjection` with scale factor
$\Delta = \frac{\beta_R - \beta_L}{2}$ against the pushed-forward Gram matrix on
$[\beta_L, \beta_R]$ ($\beta_L < \beta_R$). -/
theorem isScaledHCompatibleProjection_of_ref {βL βR : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {ψ : Fin m → ℝ → ℝ} {Pf2g : Matrix (Fin m) (Fin n) ℝ} {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    (h : IsHCompatibleProjection H (MeasureTheory.gramMatrix (-1) 1 ψ) Pf2g Pg2f) (hβ : βL < βR) :
    IsScaledHCompatibleProjection ((βR - βL) / 2) H
      (MeasureTheory.gramMatrix βL βR (fun i η ↦ ψ i (refFromGlue βL βR η))) Pf2g Pg2f := by
  rw [isScaledHCompatibleProjection_iff, gramMatrix_comp_refFromGlue hβ, Matrix.smul_mul, ← h]

end GlueMassAndCompatibility

/-! ### 3. Hierarchical Stacking and Mattsson–Carpenter Compound Operators -/

section StackingAndCompound

/-- Hierarchical composition of $H$-compatible projection operators: if $(P_{f2g_a}, P_{g_a2f})$
is $H$-compatible with symmetric mass matrix $M_a$ and $(P_{g_a2g_b}, P_{g_b2g_a})$ satisfies
$M_a P_{g_b2g_a} = P_{g_a2g_b}^T M_b$ with symmetric $M_b$, then the composed operators
$P_{f2g_b} = P_{g_a2g_b} P_{f2g_a}$ and $P_{g_b2f} = P_{g_a2f} P_{g_b2g_a}$ are $H$-compatible
with $M_b$. -/
theorem isHCompatibleProjection_comp {n ma mb : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {Ma : Matrix (Fin ma) (Fin ma) ℝ} {Mb : Matrix (Fin mb) (Fin mb) ℝ}
    {Pf2ga : Matrix (Fin ma) (Fin n) ℝ} {Pga2f : Matrix (Fin n) (Fin ma) ℝ}
    {Pga2gb : Matrix (Fin mb) (Fin ma) ℝ} {Pgb2ga : Matrix (Fin ma) (Fin mb) ℝ}
    (hMa : Ma.IsSymm) (hMb : Mb.IsSymm)
    (h1 : IsHCompatibleProjection H Ma Pf2ga Pga2f) (h2 : Ma * Pgb2ga = Pga2gbᵀ * Mb) :
    IsHCompatibleProjection H Mb (Pga2gb * Pf2ga) (Pga2f * Pgb2ga) := by
  have h2T : Pgb2gaᵀ * Ma = Mb * Pga2gb := by
    have ht := congr_arg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMa.eq, hMb.eq] at ht
  rw [isHCompatibleProjection_iff, Matrix.transpose_mul, Matrix.mul_assoc, h1,
    ← Matrix.mul_assoc, h2T, Matrix.mul_assoc]

/-- Inverse-mass form of hierarchical stacking: when $M_a$ is symmetric positive definite, $M_b$
is symmetric, and $P_{g_b2g_a} = M_a^{-1} P_{g_a2g_b}^T M_b$, the composed operators
$(P_{g_a2g_b} P_{f2g_a}, P_{g_a2f} P_{g_b2g_a})$ are $H$-compatible with $M_b$. -/
theorem isHCompatibleProjection_comp_inv {n ma mb : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {Ma : Matrix (Fin ma) (Fin ma) ℝ} {Mb : Matrix (Fin mb) (Fin mb) ℝ}
    {Pf2ga : Matrix (Fin ma) (Fin n) ℝ} {Pga2f : Matrix (Fin n) (Fin ma) ℝ}
    {Pga2gb : Matrix (Fin mb) (Fin ma) ℝ} {Pgb2ga : Matrix (Fin ma) (Fin mb) ℝ}
    (hMa : Ma.PosDef) (hMb : Mb.IsSymm)
    (h1 : IsHCompatibleProjection H Ma Pf2ga Pga2f) (h2 : Pgb2ga = Ma⁻¹ * Pga2gbᵀ * Mb) :
    IsHCompatibleProjection H Mb (Pga2gb * Pf2ga) (Pga2f * Pgb2ga) := by
  have hunit : IsUnit Ma.det := (Matrix.isUnit_iff_isUnit_det Ma).mp hMa.isUnit
  have h2' : Ma * Pgb2ga = Pga2gbᵀ * Mb := by
    rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Ma hunit, Matrix.one_mul]
  exact isHCompatibleProjection_comp hMa.isHermitian.eq hMb h1 h2'

/-- Preservation of exactness under hierarchical stacking: if each stage maps the target vectors
exactly, then the composed projection operators map them exactly as well. -/
theorem projection_accuracy_comp {n ma mb : ℕ}
    {Pf2ga : Matrix (Fin ma) (Fin n) ℝ} {Pga2f : Matrix (Fin n) (Fin ma) ℝ}
    {Pga2gb : Matrix (Fin mb) (Fin ma) ℝ} {Pgb2ga : Matrix (Fin ma) (Fin mb) ℝ}
    {f : Fin n → ℝ} {ga : Fin ma → ℝ} {gb : Fin mb → ℝ}
    (hf2ga : Pf2ga *ᵥ f = ga) (hga2f : Pga2f *ᵥ ga = f)
    (hga2gb : Pga2gb *ᵥ ga = gb) (hgb2ga : Pgb2ga *ᵥ gb = ga) :
    (Pga2gb * Pf2ga) *ᵥ f = gb ∧ (Pga2f * Pgb2ga) *ᵥ gb = f :=
  ⟨by rw [← Matrix.mulVec_mulVec, hf2ga, hga2gb], by rw [← Matrix.mulVec_mulVec, hgb2ga, hga2f]⟩

/-- Mattsson–Carpenter compound interpolation consistency: given two $H$-compatible projection
pairs $(P_{f2g}^-, P_{g2f}^-)$ and $(P_{f2g}^+, P_{g2f}^+)$ sharing a symmetric glue mass matrix
$M$, with symmetric SBP norms $H^-$ and $H^+$, the compound operators
$I_{F2C} = P_{g2f}^+ P_{f2g}^-$ and $I_{C2F} = P_{g2f}^- P_{f2g}^+$ satisfy
$H^- I_{C2F} = I_{F2C}^T H^+$. -/
theorem mattssonCarpenter_consistency {nm np mg : ℕ} {HM : Matrix (Fin nm) (Fin nm) ℝ}
    {HP : Matrix (Fin np) (Fin np) ℝ} {M : Matrix (Fin mg) (Fin mg) ℝ}
    {Pf2gM : Matrix (Fin mg) (Fin nm) ℝ} {Pg2fM : Matrix (Fin nm) (Fin mg) ℝ}
    {Pf2gP : Matrix (Fin mg) (Fin np) ℝ} {Pg2fP : Matrix (Fin np) (Fin mg) ℝ}
    (hHM : HM.IsSymm) (hM : M.IsSymm) (hcompM : IsHCompatibleProjection HM M Pf2gM Pg2fM)
    (hcompP : IsHCompatibleProjection HP M Pf2gP Pg2fP) :
    HM * (Pg2fM * Pf2gP) = (Pg2fP * Pf2gM)ᵀ * HP := by
  rw [← Matrix.mul_assoc, hcompM.mul_eq_transpose_mul hHM hM, Matrix.mul_assoc, ← hcompP,
    ← Matrix.mul_assoc, Matrix.transpose_mul]

end StackingAndCompound

/-! ### 4. Polynomial Accuracy, Appendix B Stencils & Counts, and Concrete Witness -/

section PolynomialAccuracyAndWitness

/-- Monomial grid vector $\mathbf{f}_q = [0^q, 1^q, \dots, N^q]^T \in \mathbb{R}^{N+1}$. -/
def polyGridVec {N : ℕ} (q : ℕ) : Fin (N + 1) → ℝ := fun i ↦ (i.1 : ℝ) ^ q

theorem polyGridVec_def {N : ℕ} (q : ℕ) : polyGridVec (N := N) q = fun i ↦ (i.1 : ℝ) ^ q := rfl

@[simp, grind =] theorem polyGridVec_apply {N : ℕ} (q : ℕ) (i : Fin (N + 1)) :
    polyGridVec q i = (i.1 : ℝ) ^ q := rfl

/-- Polynomial projection accuracy predicate: $(P_{f2g}, P_{g2f})$ exactly reproduces monomials of
degree $< q_i$ on interior grid and glue indices and degree $< q_b$ across all grid and glue
indices. -/
def HasProjectionAccuracy {N m : ℕ} (qi qb : ℕ)
    (gridInterior : Fin (N + 1) → Prop) (glueInterior : Fin m → Prop) (gBar : ℕ → Fin m → ℝ)
    (Pf2g : Matrix (Fin m) (Fin (N + 1)) ℝ) (Pg2f : Matrix (Fin (N + 1)) (Fin m) ℝ) : Prop :=
  (∀ q < qi, ∀ i, gridInterior i → (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
  (∀ q < qb, ∀ i, (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
  (∀ q < qi, ∀ j, glueInterior j → (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0) ∧
  (∀ q < qb, ∀ j, (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0)

theorem hasProjectionAccuracy_def {N m : ℕ} (qi qb : ℕ)
    (gridInterior : Fin (N + 1) → Prop) (glueInterior : Fin m → Prop) (gBar : ℕ → Fin m → ℝ)
    (Pf2g : Matrix (Fin m) (Fin (N + 1)) ℝ) (Pg2f : Matrix (Fin (N + 1)) (Fin m) ℝ) :
    HasProjectionAccuracy qi qb gridInterior glueInterior gBar Pf2g Pg2f =
      ((∀ q < qi, ∀ i, gridInterior i → (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
      (∀ q < qb, ∀ i, (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
      (∀ q < qi, ∀ j, glueInterior j → (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0) ∧
      (∀ q < qb, ∀ j, (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0)) := rfl

@[simp, grind =] theorem hasProjectionAccuracy_iff {N m : ℕ} (qi qb : ℕ)
    (gridInterior : Fin (N + 1) → Prop) (glueInterior : Fin m → Prop) (gBar : ℕ → Fin m → ℝ)
    (Pf2g : Matrix (Fin m) (Fin (N + 1)) ℝ) (Pg2f : Matrix (Fin (N + 1)) (Fin m) ℝ) :
    HasProjectionAccuracy qi qb gridInterior glueInterior gBar Pf2g Pg2f ↔
      (∀ q < qi, ∀ i, gridInterior i → (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
      (∀ q < qb, ∀ i, (Pg2f *ᵥ gBar q) i - polyGridVec q i = 0) ∧
      (∀ q < qi, ∀ j, glueInterior j → (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0) ∧
      (∀ q < qb, ∀ j, (Pf2g *ᵥ polyGridVec q) j - gBar q j = 0) := Iff.rfl

namespace HasProjectionAccuracy

variable {N ma mb qi qb : ℕ} {gridInt : Fin (N + 1) → Prop} {glueIntB : Fin mb → Prop}
  {gBarA : ℕ → Fin ma → ℝ} {gBarB : ℕ → Fin mb → ℝ}
  {Pf2ga : Matrix (Fin ma) (Fin (N + 1)) ℝ} {Pga2f : Matrix (Fin (N + 1)) (Fin ma) ℝ}
  {Pga2gb : Matrix (Fin mb) (Fin ma) ℝ} {Pgb2ga : Matrix (Fin ma) (Fin mb) ℝ}

/-- Hierarchical composition of `HasProjectionAccuracy` across nested glue spaces: if
$(P_{f2g_a}, P_{g_a2f})$ is accurate on `glueIntA`, the glue transfer operators
$(P_{g_a2g_b}, P_{g_b2g_a})$ preserve polynomial modal vectors for $q < \max(q_i, q_b)$, and
rows of $P_{g_a2g_b}$ indexed by `glueIntB` are supported on `glueIntA`, then the composed pair
$(P_{g_a2g_b} P_{f2g_a}, P_{g_a2f} P_{g_b2g_a})$ satisfies `HasProjectionAccuracy` on
`glueIntB`. -/
theorem comp {glueIntA : Fin ma → Prop}
    (ha : HasProjectionAccuracy qi qb gridInt glueIntA gBarA Pf2ga Pga2f)
    (hexact : ∀ q < max qi qb, Pga2gb *ᵥ gBarA q = gBarB q ∧ Pgb2ga *ᵥ gBarB q = gBarA q)
    (hsupp : ∀ j, glueIntB j → ∀ i, Pga2gb j i ≠ 0 → glueIntA i) :
    HasProjectionAccuracy qi qb gridInt glueIntB gBarB (Pga2gb * Pf2ga) (Pga2f * Pgb2ga) := by
  rcases ha with ⟨hg2f_i, hg2f_b, hf2g_i, hf2g_b⟩
  refine ⟨fun q hq k hk ↦ ?_, fun q hq k ↦ ?_, fun q hq j hj ↦ ?_, fun q hq j ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, (hexact q (lt_of_lt_of_le hq (le_max_left qi qb))).2]
    exact hg2f_i q hq k hk
  · rw [← Matrix.mulVec_mulVec, (hexact q (lt_of_lt_of_le hq (le_max_right qi qb))).2]
    exact hg2f_b q hq k
  · rw [← Matrix.mulVec_mulVec, ← (hexact q (lt_of_lt_of_le hq (le_max_left qi qb))).1]
    let e : Fin ma → ℝ := Pf2ga *ᵥ polyGridVec q - gBarA q
    have hsub : (Pga2gb *ᵥ (Pf2ga *ᵥ polyGridVec q)) j - (Pga2gb *ᵥ gBarA q) j =
        ∑ i : Fin ma, Pga2gb j i * e i := by
      change (Pga2gb *ᵥ (Pf2ga *ᵥ polyGridVec q) - Pga2gb *ᵥ gBarA q) j = _
      rw [← Matrix.mulVec_sub]; rfl
    rw [hsub]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h0 : Pga2gb j i = 0
    · rw [h0, zero_mul]
    · rw [show e i = 0 from hf2g_i q hq i (hsupp j hj i h0), mul_zero]
  · have hall : Pf2ga *ᵥ polyGridVec q = gBarA q := funext fun i ↦ sub_eq_zero.mp (hf2g_b q hq i)
    rw [← Matrix.mulVec_mulVec, hall,
      (hexact q (lt_of_lt_of_le hq (le_max_right qi qb))).1, sub_self]

/-- Hierarchical composition of `HasProjectionAccuracy` when all intermediate glue degrees of
freedom satisfy interior polynomial accuracy (`glueIntA = fun _ ↦ True`). -/
theorem comp_of_glueInterior_true
    (ha : HasProjectionAccuracy qi qb gridInt (fun _ ↦ True) gBarA Pf2ga Pga2f)
    (hexact : ∀ q < max qi qb, Pga2gb *ᵥ gBarA q = gBarB q ∧ Pgb2ga *ᵥ gBarB q = gBarA q) :
    HasProjectionAccuracy qi qb gridInt glueIntB gBarB (Pga2gb * Pf2ga) (Pga2f * Pgb2ga) :=
  ha.comp hexact fun _ _ _ _ ↦ trivial

end HasProjectionAccuracy

/-- Local basis function $\phi^{(k)}(x) = \phi\left(\frac{x - x_L}{x_R - x_L} -
\frac{x_R - x}{x_R - x_L}\right)$ shifted from $[-1, 1]$ to a single glue-grid subinterval
$[x_L, x_R]$. -/
noncomputable def shiftedIntervalBasis (xL xR : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ ((x - xL) / (xR - xL) - (xR - x) / (xR - xL))

theorem shiftedIntervalBasis_def (xL xR : ℝ) (φ : ℝ → ℝ) :
    shiftedIntervalBasis xL xR φ = fun x ↦ φ ((x - xL) / (xR - xL) - (xR - x) / (xR - xL)) := rfl

@[simp, grind =] theorem shiftedIntervalBasis_apply (xL xR : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    shiftedIntervalBasis xL xR φ x = φ ((x - xL) / (xR - xL) - (xR - x) / (xR - xL)) := rfl

/-- `shiftedIntervalBasis xL xR φ` coincides with precomposing $\phi$ by the affine
glue-to-reference map `refFromGlue xL xR`. -/
theorem shiftedIntervalBasis_eq_comp_refFromGlue (xL xR : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    shiftedIntervalBasis xL xR φ x = φ (refFromGlue xL xR x) := by
  rw [shiftedIntervalBasis_apply, refFromGlue_apply]; exact congr_arg φ (by ring)

/-- For $x_L \neq x_R$, `shiftedIntervalBasis xL xR φ` evaluates at $x_L$ and $x_R$ to
$\phi(-1)$ and $\phi(1)$. -/
theorem shiftedIntervalBasis_endpoints {xL xR : ℝ} (hx : xL ≠ xR) (φ : ℝ → ℝ) :
    shiftedIntervalBasis xL xR φ xL = φ (-1) ∧ shiftedIntervalBasis xL xR φ xR = φ 1 := by
  rw [shiftedIntervalBasis_eq_comp_refFromGlue, shiftedIntervalBasis_eq_comp_refFromGlue,
    refFromGlue_left hx, refFromGlue_right hx]
  exact ⟨rfl, rfl⟩

/-- Symmetric/skew-symmetric interior glue-to-grid projection stencil
$q_k = \sum_{j=1}^l \sum_{i=0}^n \beta_{i j} [(-1)^i \omega_i^{(k - j)} + \omega_i^{(k - 1 + j)}]$
projecting $2 l$ glue intervals of polynomial degree $\le n$ to interior grid node $k$. -/
def appBInteriorStencil {n l : ℕ} (β : Fin (n + 1) → Fin l → ℝ)
    (ω : ℤ → Fin (n + 1) → ℝ) (k : ℤ) : ℝ :=
  ∑ j : Fin l, ∑ i : Fin (n + 1),
    β i j * ((-1 : ℝ) ^ i.1 * ω (k - ((j.1 : ℤ) + 1)) i + ω (k + (j.1 : ℤ)) i)

theorem appBInteriorStencil_def {n l : ℕ} (β : Fin (n + 1) → Fin l → ℝ) (ω : ℤ → Fin (n + 1) → ℝ) :
    appBInteriorStencil β ω = fun k ↦ ∑ j : Fin l, ∑ i : Fin (n + 1),
      β i j * ((-1 : ℝ) ^ i.1 * ω (k - ((j.1 : ℤ) + 1)) i + ω (k + (j.1 : ℤ)) i) := rfl

@[simp, grind =] theorem appBInteriorStencil_apply {n l : ℕ} (β : Fin (n + 1) → Fin l → ℝ)
    (ω : ℤ → Fin (n + 1) → ℝ) (k : ℤ) : appBInteriorStencil β ω k = ∑ j : Fin l, ∑ i : Fin (n + 1),
      β i j * ((-1 : ℝ) ^ i.1 * ω (k - ((j.1 : ℤ) + 1)) i + ω (k + (j.1 : ℤ)) i) := rfl

/-- Boundary glue-to-grid projection stencil
$q_k = \sum_{i=0}^n \sum_{j=0}^{r-1} \alpha_{i j}^{(k)} \omega_i^{(j)}$ for the $s + 1$
near-boundary grid points $k \in \{0, \dots, s\}$ using $r$ boundary glue intervals. -/
def appBBoundaryStencil {s n r : ℕ} (α : Fin (s + 1) → Fin (n + 1) → Fin r → ℝ)
    (ω : ℤ → Fin (n + 1) → ℝ) (k : Fin (s + 1)) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin r, α k i j * ω (j.1 : ℤ) i

theorem appBBoundaryStencil_def {s n r : ℕ} (α : Fin (s + 1) → Fin (n + 1) → Fin r → ℝ)
    (ω : ℤ → Fin (n + 1) → ℝ) :
    appBBoundaryStencil α ω = fun k ↦ ∑ i : Fin (n + 1), ∑ j : Fin r, α k i j * ω (j.1 : ℤ) i := rfl

@[simp, grind =] theorem appBBoundaryStencil_apply {s n r : ℕ}
    (α : Fin (s + 1) → Fin (n + 1) → Fin r → ℝ) (ω : ℤ → Fin (n + 1) → ℝ) (k : Fin (s + 1)) :
    appBBoundaryStencil α ω k = ∑ i : Fin (n + 1), ∑ j : Fin r, α k i j * ω (j.1 : ℤ) i := rfl

/-- Total degree-of-freedom count $n_d = 2 l (n + 1) + r (s + 1) (n + 1)$ for the interior and
boundary glue-to-grid stencil coefficients. -/
def appBDofCount (l r s n : ℕ) : ℕ := 2 * l * (n + 1) + r * (s + 1) * (n + 1)

theorem appBDofCount_def (l r s : ℕ) :
    appBDofCount l r s = fun n ↦ 2 * l * (n + 1) + r * (s + 1) * (n + 1) := rfl

@[simp, grind =] theorem appBDofCount_apply (l r s n : ℕ) :
    appBDofCount l r s n = 2 * l * (n + 1) + r * (s + 1) * (n + 1) := rfl

/-- Total linear constraint count
$n_c = l (n + 1) + p_i + p_i (n + 1) + (s + 1) p_b + r p_b (n + 1)$ combining interior symmetry,
interior polynomial accuracy of order $p_i$, and boundary polynomial accuracy of order $p_b$. -/
def appBConstraintCount (pi pb l r s n : ℕ) : ℕ :=
  l * (n + 1) + pi + pi * (n + 1) + (s + 1) * pb + r * pb * (n + 1)

theorem appBConstraintCount_def (pi pb l r s : ℕ) : appBConstraintCount pi pb l r s =
    fun n ↦ l * (n + 1) + pi + pi * (n + 1) + (s + 1) * pb + r * pb * (n + 1) := rfl

@[simp, grind =] theorem appBConstraintCount_apply (pi pb l r s n : ℕ) :
    appBConstraintCount pi pb l r s n =
      l * (n + 1) + pi + pi * (n + 1) + (s + 1) * pb + r * pb * (n + 1) := rfl

/-- Exact evaluation of all five diagonal-norm SBP projection parameter rows
$(p_i, p_b, l, s + 1, r, n_c, n_d)$ for $p_i \in \{2, 4, 6, 8, 10\}$ with $n = p_i - 1$ and
$s + 1 = r + 1 - l$: $(2, 1, 1, 1, 1, 11, 6)$, $(4, 2, 2, 4, 5, 76, 96)$,
$(6, 3, 3, 6, 8, 222, 324)$, $(8, 4, 4, 9, 12, 524, 928)$, and $(10, 5, 5, 12, 16, 1020, 2020)$. -/
theorem appBCounts_table4 :
    (appBConstraintCount 2 1 1 1 0 1 = 11 ∧ appBDofCount 1 1 0 1 = 6) ∧
    (appBConstraintCount 4 2 2 5 3 3 = 76 ∧ appBDofCount 2 5 3 3 = 96) ∧
    (appBConstraintCount 6 3 3 8 5 5 = 222 ∧ appBDofCount 3 8 5 5 = 324) ∧
    (appBConstraintCount 8 4 4 12 8 7 = 524 ∧ appBDofCount 4 12 8 7 = 928) ∧
    (appBConstraintCount 10 5 5 16 11 9 = 1020 ∧ appBDofCount 5 16 11 9 = 2020) := by decide

/-- For the fourth-order parameter row $(p_i, p_b, l, r, s, n) = (4, 2, 2, 5, 3, 3)$ where
$s + 1 = 4 \neq 5 = r$, substituting $(s + 1) p_b (n + 1)$ in place of $r p_b (n + 1)$ yields
$68 \neq 76 = \mathrm{appBConstraintCount}\,4\,2\,2\,5\,3\,3$. -/
theorem appBConstraintCount_lit_ne_table4 :
    let pi := 4; let pb := 2; let l := 2; let r := 5; let s := 3; let n := 3
    l * (n + 1) + pi + pi * (n + 1) + (s + 1) * pb + (s + 1) * pb * (n + 1) ≠
      appBConstraintCount pi pb l r s n ∧
    appBConstraintCount pi pb l r s n = 76 := by decide

/-- Diagonal trapezoidal SBP norm $H = \mathrm{diag}(1/2, 1, 1/2)$ for a 3-node unit-spaced grid. -/
noncomputable def trap3H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 1, 1 / 2]

theorem trap3H_def : trap3H = Matrix.diagonal ![1 / 2, 1, 1 / 2] := rfl

/-- Mass matrix $M = \mathrm{diag}(1, 1/3, 1, 1/3)$ for the 2-interval piecewise-linear shifted
Legendre glue grid on $[0, 1] \cup [1, 2]$ with local basis $\{1, \phi_1^{(k)}\}$. -/
noncomputable def glue2LinearM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1 / 3, 1, 1 / 3]

theorem glue2LinearM_def : glue2LinearM = Matrix.diagonal ![1, 1 / 3, 1, 1 / 3] := rfl

/-- Concrete glue-to-grid projection matrix $P_{g2f} \in \mathbb{R}^{3 \times 4}$ mapping the
2-interval piecewise-linear Legendre modes $(\omega_0^{(0)}, \omega_1^{(0)}, \omega_0^{(1)},
\omega_1^{(1)})$ to nodal values $(q_0, q_1, q_2)$ on a 3-node unit-spaced grid. -/
noncomputable def trap3Pg2f : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => -1 / 3 | 1, 0 => 1 / 2 | 1, 1 => 1 / 6
    | 1, 2 => 1 / 2 | 1, 3 => -1 / 6 | 2, 2 => 1 | 2, 3 => 1 / 3 | _, _ => 0

theorem trap3Pg2f_def : trap3Pg2f = Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => -1 / 3 | 1, 0 => 1 / 2 | 1, 1 => 1 / 6
    | 1, 2 => 1 / 2 | 1, 3 => -1 / 6 | 2, 2 => 1 | 2, 3 => 1 / 3 | _, _ => 0 := rfl

/-- Concrete grid-to-glue projection matrix
$P_{f2g} = M^{-1} P_{g2f}^T H \in \mathbb{R}^{4 \times 3}$ for the 3-node trapezoidal grid and
2-interval piecewise-linear Legendre glue grid. -/
noncomputable def trap3Pf2g : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 1, 0 => -1 / 2 | 1, 1 => 1 / 2
    | 2, 1 => 1 / 2 | 2, 2 => 1 / 2 | 3, 1 => -1 / 2 | 3, 2 => 1 / 2 | _, _ => 0

theorem trap3Pf2g_def : trap3Pf2g = Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 1, 0 => -1 / 2 | 1, 1 => 1 / 2
    | 2, 1 => 1 / 2 | 2, 2 => 1 / 2 | 3, 1 => -1 / 2 | 3, 2 => 1 / 2 | _, _ => 0 := rfl

/-- The boundary ($k = 0$) and interior ($k = 1$) rows of `trap3Pg2f` arise directly from
`appBBoundaryStencil` ($s = 0, r = 1, n = 1$) with $\alpha = [1, -1/3]$ and `appBInteriorStencil`
($l = 1, n = 1$) with $\beta = [1/2, -1/6]$. -/
theorem trap3Pg2f_eq_appBStencils (uBar : Fin 4 → ℝ) :
    let ω : ℤ → Fin 2 → ℝ := fun m i ↦
      if m = 0 then ![uBar 0, uBar 1] i else if m = 1 then ![uBar 2, uBar 3] i else 0
    (trap3Pg2f *ᵥ uBar) 0 =
      appBBoundaryStencil (s := 0) (n := 1) (r := 1) (fun _ i _ ↦ ![1, -1 / 3] i) ω 0 ∧
    (trap3Pg2f *ᵥ uBar) 1 =
      appBInteriorStencil (n := 1) (l := 1) (fun i _ ↦ ![1 / 2, -1 / 6] i) ω 1 := by
  intro ω; constructor
  · simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply,
      appBBoundaryStencil_apply, Fin.sum_univ_succ, ω]; norm_num
  · simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply,
      appBInteriorStencil_apply, Fin.sum_univ_succ, ω]; norm_num; ring

/-- The 3-node trapezoidal SBP norm `trap3H` is symmetric positive definite. -/
theorem posDef_trap3H : trap3H.PosDef := by
  rw [trap3H_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- The 2-interval piecewise-linear Legendre mass matrix `glue2LinearM` is symmetric positive
definite. -/
theorem posDef_glue2LinearM : glue2LinearM.PosDef := by
  rw [glue2LinearM_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- The explicit 3-node trapezoidal projection pair `(trap3Pf2g, trap3Pg2f)` satisfies the
$H$-compatibility condition $P_{g2f}^T H = M P_{f2g}$. -/
theorem isHCompatibleProjection_trap3 :
    IsHCompatibleProjection trap3H glue2LinearM trap3Pf2g trap3Pg2f := by
  rw [isHCompatibleProjection_iff]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, trap3H_def, glue2LinearM_def,
    trap3Pg2f_def, trap3Pf2g_def, Matrix.diagonal_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, Fin.sum_univ_four]

/-- The explicit 3-node trapezoidal projection pair reproduces constant vectors exactly in both
directions ($P_{f2g} \mathbf{1} = [1, 0, 1, 0]^T$ and $P_{g2f} [1, 0, 1, 0]^T = \mathbf{1}$). -/
theorem trap3_exact_const :
    trap3Pf2g *ᵥ ![1, 1, 1] = ![1, 0, 1, 0] ∧ trap3Pg2f *ᵥ ![1, 0, 1, 0] = ![1, 1, 1] := by
  constructor
  · ext i; simp only [Matrix.mulVec, dotProduct, trap3Pf2g_def, Matrix.of_apply]
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  · ext i; simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply]
    fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- The explicit 3-node trapezoidal projection pair reproduces the linear grid vector
$[-1, 0, 1]^T$ on $\{-1, 0, 1\}$ exactly on the glue grid and at the interior node $i = 1$. -/
theorem trap3_exact_linear_interior :
    trap3Pf2g *ᵥ ![-1, 0, 1] = ![-1 / 2, 1 / 2, 1 / 2, 1 / 2] ∧
      (trap3Pg2f *ᵥ ![-1 / 2, 1 / 2, 1 / 2, 1 / 2]) 1 = 0 := by
  constructor
  · ext i; simp only [Matrix.mulVec, dotProduct, trap3Pf2g_def, Matrix.of_apply]
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  · simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply]
    norm_num [Fin.sum_univ_four]

/-- Exact shifted Legendre modal coefficient vectors $\bar{\mathbf{g}}_q \in \mathbb{R}^4$ of the
monomial $x \mapsto x^q$ on the two-interval glue grid $[0, 1] \cup [1, 2]$ for $q = 0$
(`![1, 0, 1, 0]`) and $q = 1$ (`![1 / 2, 1 / 2, 3 / 2, 1 / 2]`), extended by $0$ for $q \ge 2$. -/
noncomputable def trap3GluePolyVec (q : ℕ) : Fin 4 → ℝ :=
  match q with | 0 => ![1, 0, 1, 0] | 1 => ![1 / 2, 1 / 2, 3 / 2, 1 / 2] | _ => 0

theorem trap3GluePolyVec_def (q : ℕ) : trap3GluePolyVec q =
    match q with | 0 => ![1, 0, 1, 0] | 1 => ![1 / 2, 1 / 2, 3 / 2, 1 / 2] | _ => 0 := rfl

@[simp, grind =] theorem trap3GluePolyVec_zero : trap3GluePolyVec 0 = ![1, 0, 1, 0] := rfl
@[simp, grind =] theorem trap3GluePolyVec_one :
    trap3GluePolyVec 1 = ![1 / 2, 1 / 2, 3 / 2, 1 / 2] := rfl

/-- For degrees $q < 2$, `trap3GluePolyVec q` reconstructs $x \mapsto x^q$ identically on
$[0, 1]$ and $[1, 2]$ in the local shifted Legendre basis $\{1, \phi_1^{(k)}\}$. -/
theorem trap3GluePolyVec_reconstruct {q : ℕ} (hq : q < 2) (x : ℝ) :
    trap3GluePolyVec q 0 * shiftedIntervalBasis 0 1 (fun _ ↦ 1) x +
        trap3GluePolyVec q 1 * shiftedIntervalBasis 0 1 id x = x ^ q ∧
      trap3GluePolyVec q 2 * shiftedIntervalBasis 1 2 (fun _ ↦ 1) x +
        trap3GluePolyVec q 3 * shiftedIntervalBasis 1 2 id x = x ^ q := by
  have hq01 : q = 0 ∨ q = 1 := by omega
  rcases hq01 with rfl | rfl <;>
    simp only [trap3GluePolyVec_zero, trap3GluePolyVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, shiftedIntervalBasis_apply, id_eq] <;>
    constructor <;> ring

/-- Full polynomial accuracy witness (`p_i = 2, p_b = 1`) for `(trap3Pf2g, trap3Pg2f)` on the
3-node grid $\{0, 1, 2\}$ with interior node $i = 1$ and 2-interval linear Legendre glue grid
$[0, 1] \cup [1, 2]$. -/
theorem hasProjectionAccuracy_trap3 :
    HasProjectionAccuracy 2 1 (fun i : Fin 3 ↦ i = 1) (fun _ : Fin 4 ↦ True)
      trap3GluePolyVec trap3Pf2g trap3Pg2f := by
  have hp0 : polyGridVec (N := 2) 0 = ![1, 1, 1] := by ext k; fin_cases k <;> simp
  have hp1 : polyGridVec (N := 2) 1 = ![0, 1, 2] := by ext k; fin_cases k <;> simp
  have hf1 : trap3Pf2g *ᵥ ![0, 1, 2] = ![1 / 2, 1 / 2, 3 / 2, 1 / 2] := by
    ext j; simp only [Matrix.mulVec, dotProduct, trap3Pf2g_def, Matrix.of_apply]
    fin_cases j <;> norm_num [Fin.sum_univ_three]
  rw [hasProjectionAccuracy_iff]
  refine ⟨fun q hq i hi ↦ ?_, fun q hq i ↦ ?_, fun q hq j _ ↦ ?_, fun q hq j ↦ ?_⟩
  · subst hi; rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [hp0, trap3GluePolyVec_zero, trap3_exact_const.2, sub_self]
    · simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply,
        trap3GluePolyVec_one, polyGridVec_apply, Fin.sum_univ_four]; norm_num
  · obtain rfl : q = 0 := by omega
    rw [hp0, trap3GluePolyVec_zero, trap3_exact_const.2, sub_self]
  · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [hp0, trap3GluePolyVec_zero, trap3_exact_const.1, sub_self]
    · rw [hp1, trap3GluePolyVec_one, hf1, sub_self]
  · obtain rfl : q = 0 := by omega
    rw [hp0, trap3GluePolyVec_zero, trap3_exact_const.1, sub_self]

/-- Boundary-accuracy sharpness witness: `(trap3Pf2g, trap3Pg2f)` does not satisfy boundary
polynomial accuracy of order $q_b = 2$, reflecting the boundary order reduction $q_b = 1 < 2$. -/
theorem not_hasProjectionAccuracy_trap3_two_two :
    ¬ HasProjectionAccuracy 2 2 (fun i : Fin 3 ↦ i = 1) (fun _ : Fin 4 ↦ True)
      trap3GluePolyVec trap3Pf2g trap3Pg2f := by
  intro h; have h10 := h.2.1 1 (by omega) 0
  simp only [Matrix.mulVec, dotProduct, trap3Pg2f_def, Matrix.of_apply,
    trap3GluePolyVec_one, polyGridVec_apply, Fin.sum_univ_four] at h10
  norm_num at h10

/-- Non-idempotence witness: for the concrete $H$-compatible projection pair `(trap3Pf2g,
trap3Pg2f)`, the round-trip operator $P_{g2f} P_{f2g}$ is not the identity matrix, exhibiting
non-zero round-trip projection error. -/
theorem trap3Pg2f_mul_trap3Pf2g_ne_one : trap3Pg2f * trap3Pf2g ≠ 1 := by
  intro h; have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, trap3Pg2f_def, trap3Pf2g_def,
    Matrix.of_apply] at h00
  norm_num [Fin.sum_univ_four] at h00

/-- Negative witness: pairing `trap3Pf2g` with the zero glue-to-grid operator fails
$H$-compatibility. -/
theorem not_isHCompatibleProjection_zero_right :
    ¬ IsHCompatibleProjection trap3H glue2LinearM trap3Pf2g 0 := by
  intro h; rw [isHCompatibleProjection_iff, Matrix.transpose_zero, Matrix.zero_mul] at h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.zero_apply, Matrix.mul_apply, glue2LinearM_def, trap3Pf2g_def,
    Matrix.diagonal_apply, Matrix.of_apply] at h00
  norm_num [Fin.sum_univ_four] at h00

end PolynomialAccuracyAndWitness

end Papers.arxiv_1410_5746
