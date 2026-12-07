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

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_1410_5746.AcousticSingleBlock
public import Papers.arxiv_1410_5746.ProjectionOperators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonconforming 1-to-1 and Many-to-Many Curvilinear SBP-SAT Interface Coupling

Formalization of the nonconforming glue-grid interface treatment, 1-to-1 interface energy
stability, coupled two-block curvilinear SBP-SAT ODE stability, and many-to-many multiblock
interface stability from Section 4 (including Section 4.1) of Jeremy E. Kozdon and Lucas C. Wilcox,
*Stable Coupling of Nonconforming, High-Order Finite Difference Methods* (`arXiv:1410.5746v3`):

1. **Surface-Jacobian square-root scaling and 1-to-1 glue projections** (Section 4): diagonal
   scaling matrices, forward glue projections, stabilized target states, and identity recovery.
2. **1-to-1 nonconforming interface stability and coupled two-block ODE stability** (Theorem 4.1):
   glue dissipation reduction, exact interface dissipation, and coupled two-block ODE stability.
3. **Many-to-many interfaces and multiblock glue-grid stability** (Section 4.1, Theorem 4.2):
   scaled projections, block-diagonal glue mass assembly, multiblock fluxes, and 2-to-1 witness.

## Main declarations

- `Papers.arxiv_1410_5746`: `diagSqrt`, `diagInvSqrt`, `glueProjState`,
  `nonconTargetState`, `nonconFluxP`, `nonconFluxV`, `sbpEdgeDissipation_nonconTargetState`,
  `sbpEdgeDissipation_nonconforming_minus`, `sbpEdgeDissipation_nonconforming_add`,
  `sbpEdgeDissipation_nonconforming_add_nonpos`, `sbpEdgeDissipation_nonconforming_add_zero`,
  `hasDerivAt_twoBlockEnergy_nonconforming_nonpos`, `sbpEdgeDissipation_nonconforming_trap3_nonpos`,
  `scaledGlueProjState`, `scaledNonconTargetState`, `sbpEdgeDissipation_scaledNonconTargetState`,
  `stackGlueVec`, `sliceGlueVec`, `manyGlueProjState`, `manyNonconFluxP`, `manyNonconFluxV`,
  `sbpEdgeDissipation_manyToMany_add`, `sbpEdgeDissipation_manyToMany_add_nonpos`,
  `sbpEdgeDissipation_manyToMany_add_zero`, `sbpEdgeDissipation_twoToOne_trap3_nonpos`

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v3`):
  - Section 4 (Eq. (4.1), Eqs. (4.2)--(4.3), lines 1040--1097 & 1126--1139): `diagSqrt`,
    `diagInvSqrt`, `diagSqrt_mul_diagSqrt`, `diagSqrt_mul_diagInvSqrt`, `diagInvSqrt_mul_diagSqrt`,
    `diagonal_mul_diagInvSqrt`, `glueProjState`, `nonconTargetState`, `nonconTargetState_sub`,
    `nonconTargetState_of_proj_eq`, `nonconTargetState_sub_of_proj_eq`, `nonconFluxP`,
    `nonconFluxV`, `nonconFluxP_id_eq_conformingFluxP`, `nonconFluxV_id_eq_conformingFluxV`.
  - Section 4, Theorem 4.1 (Eq. (4.4), Eqs. (4.8)--(4.9), lines 1100--1222):
    `sbpEdgeDissipation_nonconTargetState`, `sbpEdgeDissipation_nonconforming_minus`,
    `sbpEdgeDissipation_nonconforming_add`, `sbpEdgeDissipation_nonconforming_add_nonpos`,
    `sbpEdgeDissipation_nonconforming_add_zero`, `hasDerivAt_twoBlockEnergy_nonconforming_nonpos`,
    `sbpEdgeDissipation_nonconforming_trap3_nonpos`.
  - Section 4.1, Theorem 4.2 (Eqs. (4.14)--(4.21), lines 1290--1434): `scaledGlueProjState`,
    `scaledNonconTargetState`, `scaledNonconTargetState_sub`, `scaledNonconTargetState_of_proj_eq`,
    `scaledNonconTargetState_sub_of_proj_eq`, `sbpEdgeDissipation_scaledNonconTargetState`,
    `stackGlueVec`, `sliceGlueVec`, `manyGlueProjState`,
    `sum_weightedEdgeDissipation_blockDiagonal`, `posDef_reindex_blockDiagonal`,
    `blockDiagonal_reindex_eq`, `manyNonconFluxP`, `manyNonconFluxV`,
    `sbpEdgeDissipation_manyToMany_minus_sum`, `sbpEdgeDissipation_manyToMany_add`,
    `sbpEdgeDissipation_manyToMany_add_nonpos`, `sbpEdgeDissipation_manyToMany_add_zero`,
    `sbpEdgeDissipation_twoToOne_trap3_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Surface-Jacobian Square-Root Scaling and 1-to-1 Glue Projections -/

section OneToOneProjectionsAndFluxes

variable {n mg nM nP : ℕ}

/-- Diagonal matrix $\mathbf{S}_J^{1/2}$ of elementwise square roots of the surface Jacobian. -/
noncomputable def diagSqrt (sJ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (sJ i))
/-- Diagonal matrix $\mathbf{S}_J^{-1/2}$ of inverse square roots of the surface Jacobian. -/
noncomputable def diagInvSqrt (sJ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (sJ i))⁻¹)
theorem diagSqrt_def (sJ : Fin n → ℝ) : diagSqrt sJ = Matrix.diagonal (fun i ↦ √(sJ i)) := rfl
theorem diagInvSqrt_def (sJ : Fin n → ℝ) :
    diagInvSqrt sJ = Matrix.diagonal (fun i ↦ (Real.sqrt (sJ i))⁻¹) := rfl
@[simp, grind =] theorem diagSqrt_apply (sJ : Fin n → ℝ) (i j : Fin n) :
    diagSqrt sJ i j = if i = j then Real.sqrt (sJ i) else 0 := by
  rw [diagSqrt_def, Matrix.diagonal_apply]
@[simp, grind =] theorem diagInvSqrt_apply (sJ : Fin n → ℝ) (i j : Fin n) :
    diagInvSqrt sJ i j = if i = j then (Real.sqrt (sJ i))⁻¹ else 0 := by
  rw [diagInvSqrt_def, Matrix.diagonal_apply]
@[simp, grind =] theorem diagSqrt_mulVec_apply (sJ u : Fin n → ℝ) (i : Fin n) :
    (diagSqrt sJ *ᵥ u) i = Real.sqrt (sJ i) * u i := by rw [diagSqrt_def, Matrix.mulVec_diagonal]
@[simp, grind =] theorem diagInvSqrt_mulVec_apply (sJ u : Fin n → ℝ) (i : Fin n) :
    (diagInvSqrt sJ *ᵥ u) i = (Real.sqrt (sJ i))⁻¹ * u i := by
  rw [diagInvSqrt_def, Matrix.mulVec_diagonal]

/-- Symmetry of the diagonal surface-Jacobian square-root matrix `diagSqrt sJ`. -/
theorem isSymm_diagSqrt (sJ : Fin n → ℝ) : (diagSqrt sJ).IsSymm := Matrix.isSymm_diagonal _
/-- Symmetry of the diagonal inverse square-root matrix `diagInvSqrt sJ`. -/
theorem isSymm_diagInvSqrt (sJ : Fin n → ℝ) : (diagInvSqrt sJ).IsSymm := Matrix.isSymm_diagonal _

/-- Squaring `diagSqrt sJ` recovers `Matrix.diagonal sJ` whenever $S_{J,i} \ge 0$. -/
theorem diagSqrt_mul_diagSqrt {sJ : Fin n → ℝ} (hsJ : ∀ i, 0 ≤ sJ i) :
    diagSqrt sJ * diagSqrt sJ = Matrix.diagonal sJ := by
  rw [diagSqrt_def, Matrix.diagonal_mul_diagonal]
  exact congr_arg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hsJ i))

/-- Right-inverse identity $\mathbf{S}_J^{1/2} \mathbf{S}_J^{-1/2} = I$ when $S_{J,i} > 0$. -/
theorem diagSqrt_mul_diagInvSqrt {sJ : Fin n → ℝ} (hsJ : ∀ i, 0 < sJ i) :
    diagSqrt sJ * diagInvSqrt sJ = 1 := by
  rw [diagSqrt_def, diagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hsJ i))

/-- Left-inverse identity $\mathbf{S}_J^{-1/2} \mathbf{S}_J^{1/2} = I$ when $S_{J,i} > 0$. -/
theorem diagInvSqrt_mul_diagSqrt {sJ : Fin n → ℝ} (hsJ : ∀ i, 0 < sJ i) :
    diagInvSqrt sJ * diagSqrt sJ = 1 := by
  rw [diagInvSqrt_def, diagSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hsJ i))

/-- Identity $\mathbf{S}_J \mathbf{S}_J^{-1/2} = \mathbf{S}_J^{1/2}$ when $S_{J,i} > 0$. -/
theorem diagonal_mul_diagInvSqrt {sJ : Fin n → ℝ} (hsJ : ∀ i, 0 < sJ i) :
    Matrix.diagonal sJ * diagInvSqrt sJ = diagSqrt sJ := by
  rw [← diagSqrt_mul_diagSqrt (fun i ↦ (hsJ i).le), Matrix.mul_assoc,
    diagSqrt_mul_diagInvSqrt hsJ, Matrix.mul_one]

/-- Surface-Jacobian-weighted projection $\bar{\mathbf{u}} = P_{f2g} \mathbf{S}_J^{1/2}
\mathbf{u}$. -/
noncomputable def glueProjState (Pf2g : Matrix (Fin mg) (Fin n) ℝ) (sJ u : Fin n → ℝ) :
    Fin mg → ℝ := Pf2g *ᵥ (diagSqrt sJ *ᵥ u)
theorem glueProjState_def (Pf2g : Matrix (Fin mg) (Fin n) ℝ) (sJ u : Fin n → ℝ) :
    glueProjState Pf2g sJ u = Pf2g *ᵥ (diagSqrt sJ *ᵥ u) := rfl
@[simp, grind =] theorem glueProjState_zero (Pf2g : Matrix (Fin mg) (Fin n) ℝ) (sJ : Fin n → ℝ) :
    glueProjState Pf2g sJ 0 = 0 := by simp [glueProjState_def]
@[simp, grind =] theorem glueProjState_zero_matrix (sJ u : Fin n → ℝ) :
    glueProjState (0 : Matrix (Fin mg) (Fin n) ℝ) sJ u = 0 := by simp [glueProjState_def]
@[simp, grind =] theorem glueProjState_one (sJ u : Fin n → ℝ) :
    glueProjState (1 : Matrix (Fin n) (Fin n) ℝ) sJ u = diagSqrt sJ *ᵥ u := by
  simp [glueProjState_def]

/-- Nonconforming edge target state
$\mathbf{u}^* = \mathbf{S}_J^{-1/2} P_{g2f} (\bar{\mathbf{u}}^* - \bar{\mathbf{u}}) +
\frac{1}{2}(\mathbf{S}_J^{-1/2} P_{g2f} \bar{\mathbf{u}} + \mathbf{u})$. -/
noncomputable def nonconTargetState (Pg2f : Matrix (Fin n) (Fin mg) ℝ) (sJ u : Fin n → ℝ)
    (uBar uBarStar : Fin mg → ℝ) : Fin n → ℝ :=
  diagInvSqrt sJ *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) +
    (1 / 2 : ℝ) • (diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBar) + u)
theorem nonconTargetState_def (Pg2f : Matrix (Fin n) (Fin mg) ℝ) (sJ u : Fin n → ℝ)
    (uBar uBarStar : Fin mg → ℝ) :
    nonconTargetState Pg2f sJ u uBar uBarStar = diagInvSqrt sJ *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) +
      (1 / 2 : ℝ) • (diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBar) + u) := rfl

/-- Penalty-difference representation for `nonconTargetState`. -/
theorem nonconTargetState_sub (Pg2f : Matrix (Fin n) (Fin mg) ℝ) (sJ u : Fin n → ℝ)
    (uBar uBarStar : Fin mg → ℝ) :
    nonconTargetState Pg2f sJ u uBar uBarStar - u = diagInvSqrt sJ *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) +
      (1 / 2 : ℝ) • (diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBar) - u) := by
  ext i; simp only [nonconTargetState_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- When $P_{g2f} \bar{\mathbf{u}} = \mathbf{S}_J^{1/2} \mathbf{u}$ and $S_{J,i} > 0$,
`nonconTargetState` simplifies to $\mathbf{S}_J^{-1/2} P_{g2f} \bar{\mathbf{u}}^*$. -/
theorem nonconTargetState_of_proj_eq {Pg2f : Matrix (Fin n) (Fin mg) ℝ} {sJ u : Fin n → ℝ}
    {uBar : Fin mg → ℝ} (hsJ : ∀ i, 0 < sJ i) (hexact : Pg2f *ᵥ uBar = diagSqrt sJ *ᵥ u)
    (uBarStar : Fin mg → ℝ) :
    nonconTargetState Pg2f sJ u uBar uBarStar = diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBarStar) := by
  have hinv : diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBar) = u := by
    rw [hexact, Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hsJ, Matrix.one_mulVec]
  rw [nonconTargetState_def, Matrix.mulVec_sub, Matrix.mulVec_sub, hinv]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- When $P_{g2f} \bar{\mathbf{u}} = \mathbf{S}_J^{1/2} \mathbf{u}$ and $S_{J,i} > 0$, the penalty
jump reduces to $\mathbf{S}_J^{-1/2} P_{g2f}(\bar{\mathbf{u}}^* - \bar{\mathbf{u}})$. -/
theorem nonconTargetState_sub_of_proj_eq {Pg2f : Matrix (Fin n) (Fin mg) ℝ} {sJ u : Fin n → ℝ}
    {uBar : Fin mg → ℝ} (hsJ : ∀ i, 0 < sJ i) (hexact : Pg2f *ᵥ uBar = diagSqrt sJ *ᵥ u)
    (uBarStar : Fin mg → ℝ) :
    nonconTargetState Pg2f sJ u uBar uBarStar - u =
      diagInvSqrt sJ *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) := by
  have hinv : diagInvSqrt sJ *ᵥ (Pg2f *ᵥ uBar) = u := by
    rw [hexact, Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hsJ, Matrix.one_mulVec]
  rw [nonconTargetState_sub, hinv, sub_self, smul_zero, add_zero]

/-- Coupled 1-to-1 nonconforming interface target pressure $\mathbf{p}^*$ on the minus side. -/
noncomputable def nonconFluxP (α Z : ℝ) (Pf2gM : Matrix (Fin mg) (Fin nM) ℝ)
    (Pg2fM : Matrix (Fin nM) (Fin mg) ℝ) (Pf2gP : Matrix (Fin mg) (Fin nP) ℝ)
    (sJM pM vM : Fin nM → ℝ) (sJP pP vP : Fin nP → ℝ) : Fin nM → ℝ :=
  nonconTargetState Pg2fM sJM pM (glueProjState Pf2gM sJM pM)
    (conformingFluxP α Z (glueProjState Pf2gM sJM pM) (glueProjState Pf2gP sJP pP)
      (glueProjState Pf2gM sJM vM) (glueProjState Pf2gP sJP vP))
theorem nonconFluxP_def (α Z : ℝ) (Pf2gM : Matrix (Fin mg) (Fin nM) ℝ)
    (Pg2fM : Matrix (Fin nM) (Fin mg) ℝ) (Pf2gP : Matrix (Fin mg) (Fin nP) ℝ)
    (sJM pM vM : Fin nM → ℝ) (sJP pP vP : Fin nP → ℝ) :
    nonconFluxP α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP =
      nonconTargetState Pg2fM sJM pM (glueProjState Pf2gM sJM pM)
        (conformingFluxP α Z (glueProjState Pf2gM sJM pM) (glueProjState Pf2gP sJP pP)
          (glueProjState Pf2gM sJM vM) (glueProjState Pf2gP sJP vP)) := rfl

/-- Coupled 1-to-1 nonconforming interface target velocity $\mathbf{v}^*$ on the minus side. -/
noncomputable def nonconFluxV (α Z : ℝ) (Pf2gM : Matrix (Fin mg) (Fin nM) ℝ)
    (Pg2fM : Matrix (Fin nM) (Fin mg) ℝ) (Pf2gP : Matrix (Fin mg) (Fin nP) ℝ)
    (sJM pM vM : Fin nM → ℝ) (sJP pP vP : Fin nP → ℝ) : Fin nM → ℝ :=
  nonconTargetState Pg2fM sJM vM (glueProjState Pf2gM sJM vM)
    (conformingFluxV α Z (glueProjState Pf2gM sJM pM) (glueProjState Pf2gP sJP pP)
      (glueProjState Pf2gM sJM vM) (glueProjState Pf2gP sJP vP))
theorem nonconFluxV_def (α Z : ℝ) (Pf2gM : Matrix (Fin mg) (Fin nM) ℝ)
    (Pg2fM : Matrix (Fin nM) (Fin mg) ℝ) (Pf2gP : Matrix (Fin mg) (Fin nP) ℝ)
    (sJM pM vM : Fin nM → ℝ) (sJP pP vP : Fin nP → ℝ) :
    nonconFluxV α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP =
      nonconTargetState Pg2fM sJM vM (glueProjState Pf2gM sJM vM)
        (conformingFluxV α Z (glueProjState Pf2gM sJM pM) (glueProjState Pf2gP sJP pP)
          (glueProjState Pf2gM sJM vM) (glueProjState Pf2gP sJP vP)) := rfl

/-- Identity projections and matching positive surface Jacobians recover `conformingFluxP`. -/
theorem nonconFluxP_id_eq_conformingFluxP (α Z : ℝ) {sJ : Fin n → ℝ}
    (hsJ : ∀ i, 0 < sJ i) (pM vM pP vP : Fin n → ℝ) :
    nonconFluxP α Z (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 sJ pM vM sJ pP vP =
      conformingFluxP α Z pM pP vM vP := by
  rw [nonconFluxP_def, glueProjState_one, glueProjState_one, glueProjState_one, glueProjState_one,
    nonconTargetState_of_proj_eq hsJ (Matrix.one_mulVec _), Matrix.one_mulVec]
  have hlin : conformingFluxP α Z (diagSqrt sJ *ᵥ pM) (diagSqrt sJ *ᵥ pP) (diagSqrt sJ *ᵥ vM)
      (diagSqrt sJ *ᵥ vP) = diagSqrt sJ *ᵥ conformingFluxP α Z pM pP vM vP := by
    ext i; simp only [conformingFluxP_apply, diagSqrt_mulVec_apply]; ring
  rw [hlin, Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hsJ, Matrix.one_mulVec]

/-- Identity projections and matching positive surface Jacobians recover `conformingFluxV`. -/
theorem nonconFluxV_id_eq_conformingFluxV (α Z : ℝ) {sJ : Fin n → ℝ}
    (hsJ : ∀ i, 0 < sJ i) (pM vM pP vP : Fin n → ℝ) :
    nonconFluxV α Z (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 sJ pM vM sJ pP vP =
      conformingFluxV α Z pM pP vM vP := by
  rw [nonconFluxV_def, glueProjState_one, glueProjState_one, glueProjState_one, glueProjState_one,
    nonconTargetState_of_proj_eq hsJ (Matrix.one_mulVec _), Matrix.one_mulVec]
  have hlin : conformingFluxV α Z (diagSqrt sJ *ᵥ pM) (diagSqrt sJ *ᵥ pP) (diagSqrt sJ *ᵥ vM)
      (diagSqrt sJ *ᵥ vP) = diagSqrt sJ *ᵥ conformingFluxV α Z pM pP vM vP := by
    ext i; simp only [conformingFluxV_apply, diagSqrt_mulVec_apply]; ring
  rw [hlin, Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hsJ, Matrix.one_mulVec]
end OneToOneProjectionsAndFluxes

/-! ### 2. 1-to-1 Nonconforming Interface Stability and Coupled Two-Block ODE Stability -/

section OneToOneStability

private theorem dotProduct_diag_mulVec_nonconTargetState_sub {n mg : ℕ} {h sJ : Fin n → ℝ}
    {M : Matrix (Fin mg) (Fin mg) ℝ} {Pf2g : Matrix (Fin mg) (Fin n) ℝ}
    {Pg2f : Matrix (Fin n) (Fin mg) ℝ} (hMsym : M.IsSymm)
    (hcomp : IsHCompatibleProjection (Matrix.diagonal h) M Pf2g Pg2f)
    (hsJ : ∀ i, 0 < sJ i) (u w : Fin n → ℝ) (wBarStar : Fin mg → ℝ) :
    let W := Matrix.diagonal h * Matrix.diagonal sJ
    let uBar := glueProjState Pf2g sJ u; let wBar := glueProjState Pf2g sJ w
    u ⬝ᵥ (W *ᵥ (nonconTargetState Pg2f sJ w wBar wBarStar - w)) =
      uBar ⬝ᵥ (M *ᵥ (wBarStar - wBar)) + (1 / 2 : ℝ) * (uBar ⬝ᵥ (M *ᵥ wBar) - u ⬝ᵥ (W *ᵥ w)) := by
  intro W uBar wBar
  have hcomm : Matrix.diagonal h * diagSqrt sJ = diagSqrt sJ * Matrix.diagonal h := by
    rw [diagSqrt_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have hW_inv : W * diagInvSqrt sJ * Pg2f = diagSqrt sJ * Pf2gᵀ * M := by
    calc
      W * diagInvSqrt sJ * Pg2f
        = Matrix.diagonal h * (Matrix.diagonal sJ * diagInvSqrt sJ) * Pg2f := by
            rw [Matrix.mul_assoc (Matrix.diagonal h)]
      _ = diagSqrt sJ * (Matrix.diagonal h * Pg2f) := by
            rw [diagonal_mul_diagInvSqrt hsJ, hcomm, Matrix.mul_assoc]
      _ = diagSqrt sJ * Pf2gᵀ * M := by
            rw [hcomp.mul_eq_transpose_mul (Matrix.isSymm_diagonal h) hMsym, Matrix.mul_assoc]
  have hproj (y : Fin mg → ℝ) : u ⬝ᵥ (W *ᵥ (diagInvSqrt sJ *ᵥ (Pg2f *ᵥ y))) = uBar ⬝ᵥ (M *ᵥ y) := by
    calc
      u ⬝ᵥ (W *ᵥ (diagInvSqrt sJ *ᵥ (Pg2f *ᵥ y)))
        = u ⬝ᵥ (diagSqrt sJ *ᵥ (Pf2gᵀ *ᵥ (M *ᵥ y))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW_inv, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec]
      _ = (diagSqrt sJ *ᵥ u) ⬝ᵥ (Pf2gᵀ *ᵥ (M *ᵥ y)) := by
            rw [← Matrix.dotProduct_transpose_mulVec, (isSymm_diagSqrt sJ).eq, dotProduct_comm]
      _ = uBar ⬝ᵥ (M *ᵥ y) := by
            rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm, ← glueProjState_def]
  rw [nonconTargetState_sub, Matrix.mulVec_add, dotProduct_add, hproj (wBarStar - wBar),
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_sub W, dotProduct_sub,
    hproj wBar]

/-- Single-side glue dissipation reduction: for symmetric $M$, $\mathrm{diag}(h)$-compatible
$(P_{f2g}, P_{g2f})$, and $S_{J,i} > 0$, `sbpEdgeDissipation` with `nonconTargetState` equals
`weightedEdgeDissipation M` on the glue grid. -/
theorem sbpEdgeDissipation_nonconTargetState {n mg : ℕ} {h sJ : Fin n → ℝ}
    {M : Matrix (Fin mg) (Fin mg) ℝ} {Pf2g : Matrix (Fin mg) (Fin n) ℝ}
    {Pg2f : Matrix (Fin n) (Fin mg) ℝ} (hMsym : M.IsSymm)
    (hcomp : IsHCompatibleProjection (Matrix.diagonal h) M Pf2g Pg2f)
    (hsJ : ∀ i, 0 < sJ i) (v p : Fin n → ℝ) (vBarStar pBarStar : Fin mg → ℝ) :
    sbpEdgeDissipation h sJ v p
      (nonconTargetState Pg2f sJ v (glueProjState Pf2g sJ v) vBarStar)
      (nonconTargetState Pg2f sJ p (glueProjState Pf2g sJ p) pBarStar) =
    weightedEdgeDissipation M (glueProjState Pf2g sJ v) (glueProjState Pf2g sJ p)
      vBarStar pBarStar := by
  let W := Matrix.diagonal h * Matrix.diagonal sJ
  have hWsym : W.IsSymm := by
    dsimp only [W]; rw [Matrix.diagonal_mul_diagonal]; exact Matrix.isSymm_diagonal _
  have hW_pv : p ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (W *ᵥ p) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hWsym.eq]
  rw [sbpEdgeDissipation_def, weightedEdgeDissipation_eq_diff_of_isSymm hWsym,
    weightedEdgeDissipation_eq_diff_of_isSymm hMsym]
  have hM_pv : glueProjState Pf2g sJ p ⬝ᵥ (M *ᵥ glueProjState Pf2g sJ v) =
      glueProjState Pf2g sJ v ⬝ᵥ (M *ᵥ glueProjState Pf2g sJ p) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hMsym.eq]
  linarith [dotProduct_diag_mulVec_nonconTargetState_sub hMsym hcomp hsJ v p pBarStar,
    dotProduct_diag_mulVec_nonconTargetState_sub hMsym hcomp hsJ p v vBarStar, hW_pv, hM_pv]

section CoupledOneToOne

variable {nM nP mg : ℕ} {hM sJM : Fin nM → ℝ} {hP sJP : Fin nP → ℝ} {M : Matrix (Fin mg) (Fin mg) ℝ}
  {Pf2gM : Matrix (Fin mg) (Fin nM) ℝ} {Pg2fM : Matrix (Fin nM) (Fin mg) ℝ}
  {Pf2gP : Matrix (Fin mg) (Fin nP) ℝ} {Pg2fP : Matrix (Fin nP) (Fin mg) ℝ}

/-- Minus-side energy dissipation rate along a 1-to-1 nonconforming interface. -/
theorem sbpEdgeDissipation_nonconforming_minus (α Z : ℝ) (Pf2gP : Matrix (Fin mg) (Fin nP) ℝ)
    (hMsym : M.IsSymm) (hcompM : IsHCompatibleProjection (Matrix.diagonal hM) M Pf2gM Pg2fM)
    (hsJM : ∀ i, 0 < sJM i) (pM vM : Fin nM → ℝ) (pP vP : Fin nP → ℝ) :
    let pBarM := glueProjState Pf2gM sJM pM; let pBarP := glueProjState Pf2gP sJP pP
    let vBarM := glueProjState Pf2gM sJM vM; let vBarP := glueProjState Pf2gP sJP vP
    sbpEdgeDissipation hM sJM vM pM (nonconFluxV α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP)
      (nonconFluxP α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP) =
    -(1 / 2 : ℝ) * (vBarM ⬝ᵥ (M *ᵥ pBarP)) - (α * Z / 2) * (vBarM ⬝ᵥ (M *ᵥ (vBarP + vBarM))) +
      (1 / 2 : ℝ) * (pBarM ⬝ᵥ (M *ᵥ vBarP)) +
      (α / (2 * Z)) * (pBarM ⬝ᵥ (M *ᵥ (pBarP - pBarM))) := by
  intro pBarM pBarP vBarM vBarP
  rw [nonconFluxV_def, nonconFluxP_def, sbpEdgeDissipation_nonconTargetState hMsym hcompM hsJM,
    weightedEdgeDissipation_conforming_minus hMsym]

/-- Exact sum of minus-side and plus-side energy dissipation rates across a 1-to-1 nonconforming
SBP interface. -/
theorem sbpEdgeDissipation_nonconforming_add (α Z : ℝ) (hMsym : M.IsSymm)
    (hcompM : IsHCompatibleProjection (Matrix.diagonal hM) M Pf2gM Pg2fM)
    (hcompP : IsHCompatibleProjection (Matrix.diagonal hP) M Pf2gP Pg2fP)
    (hsJM : ∀ i, 0 < sJM i) (hsJP : ∀ j, 0 < sJP j) (pM vM : Fin nM → ℝ) (pP vP : Fin nP → ℝ) :
    let pBarM := glueProjState Pf2gM sJM pM; let pBarP := glueProjState Pf2gP sJP pP
    let vBarM := glueProjState Pf2gM sJM vM; let vBarP := glueProjState Pf2gP sJP vP
    sbpEdgeDissipation hM sJM vM pM (nonconFluxV α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP)
        (nonconFluxP α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP) +
      sbpEdgeDissipation hP sJP vP pP (nonconFluxV α Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM)
        (nonconFluxP α Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM) =
    -(α * Z / 2) * ((vBarM + vBarP) ⬝ᵥ (M *ᵥ (vBarM + vBarP))) -
      (α / (2 * Z)) * ((pBarM - pBarP) ⬝ᵥ (M *ᵥ (pBarM - pBarP))) := by
  intro pBarM pBarP vBarM vBarP
  rw [nonconFluxV_def, nonconFluxP_def, nonconFluxV_def, nonconFluxP_def,
    sbpEdgeDissipation_nonconTargetState hMsym hcompM hsJM,
    sbpEdgeDissipation_nonconTargetState hMsym hcompP hsJP,
    weightedEdgeDissipation_conforming_add hMsym]

/-- Non-positivity of total 1-to-1 nonconforming interface dissipation when $M$ is positive
definite, $\alpha \ge 0$, and $Z > 0$. -/
theorem sbpEdgeDissipation_nonconforming_add_nonpos {α Z : ℝ} (hMpos : M.PosDef)
    (hα : 0 ≤ α) (hZ : 0 < Z)
    (hcompM : IsHCompatibleProjection (Matrix.diagonal hM) M Pf2gM Pg2fM)
    (hcompP : IsHCompatibleProjection (Matrix.diagonal hP) M Pf2gP Pg2fP)
    (hsJM : ∀ i, 0 < sJM i) (hsJP : ∀ j, 0 < sJP j) (pM vM : Fin nM → ℝ) (pP vP : Fin nP → ℝ) :
    sbpEdgeDissipation hM sJM vM pM (nonconFluxV α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP)
        (nonconFluxP α Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP) +
      sbpEdgeDissipation hP sJP vP pP (nonconFluxV α Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM)
        (nonconFluxP α Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM) ≤ 0 := by
  have hMsym : M.IsSymm := hMpos.isHermitian.isSymm
  rw [nonconFluxV_def, nonconFluxP_def, nonconFluxV_def, nonconFluxP_def,
    sbpEdgeDissipation_nonconTargetState hMsym hcompM hsJM,
    sbpEdgeDissipation_nonconTargetState hMsym hcompP hsJP]
  exact weightedEdgeDissipation_conforming_add_nonpos hMpos.posSemidef hα hZ _ _ _ _

/-- At $\alpha = 0$ (central flux), a 1-to-1 nonconforming interface conserves energy exactly. -/
theorem sbpEdgeDissipation_nonconforming_add_zero (Z : ℝ) (hMsym : M.IsSymm)
    (hcompM : IsHCompatibleProjection (Matrix.diagonal hM) M Pf2gM Pg2fM)
    (hcompP : IsHCompatibleProjection (Matrix.diagonal hP) M Pf2gP Pg2fP)
    (hsJM : ∀ i, 0 < sJM i) (hsJP : ∀ j, 0 < sJP j) (pM vM : Fin nM → ℝ) (pP vP : Fin nP → ℝ) :
    sbpEdgeDissipation hM sJM vM pM (nonconFluxV 0 Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP)
        (nonconFluxP 0 Z Pf2gM Pg2fM Pf2gP sJM pM vM sJP pP vP) +
      sbpEdgeDissipation hP sJP vP pP (nonconFluxV 0 Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM)
        (nonconFluxP 0 Z Pf2gP Pg2fP Pf2gM sJP pP vP sJM pM vM) = 0 := by
  rw [sbpEdgeDissipation_nonconforming_add 0 Z hMsym hcompM hcompP hsJM hsJP]; simp

end CoupledOneToOne

private theorem totalBlockEnergy_fin_two (E₀ E₁ : ℝ) :
    totalBlockEnergy (Fin.cases E₀ (fun _ ↦ E₁) : Fin 2 → ℝ) = E₀ + E₁ := by
  rw [totalBlockEnergy_def, Fin.sum_univ_two]; rfl

/-- End-to-end total-energy stability of two 2D curvilinear SBP-SAT acoustic blocks coupled across
a nonconforming curved interface (east face of the left block joined to west face of the right
block via `nonconFluxP`/`nonconFluxV`) with zero-pressure `exteriorFluxP`/`exteriorFluxV` on the
six remaining physical boundary faces. -/
theorem hasDerivAt_twoBlockEnergy_nonconforming_nonpos {N₁M N₂M N₁P N₂P mg : ℕ}
    (hN₁M : 1 ≤ N₁M) (hN₂M : 1 ≤ N₂M) (hN₁P : 1 ≤ N₁P) (hN₂P : 1 ≤ N₂P)
    {ρ lam αWM αSM αNM αEP αSP αNP αInt : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hαWM : 0 ≤ αWM) (hαSM : 0 ≤ αSM) (hαNM : 0 ≤ αNM)
    (hαEP : 0 ≤ αEP) (hαSP : 0 ≤ αSP) (hαNP : 0 ≤ αNP) (hαInt : 0 ≤ αInt)
    {JM ξ₁x₁M ξ₁x₂M ξ₂x₁M ξ₂x₂M : Fin (N₁M + 1) × Fin (N₂M + 1) → ℝ} (hJM : ∀ q, 0 < JM q)
    {JP ξ₁x₁P ξ₁x₂P ξ₂x₁P ξ₂x₂P : Fin (N₁P + 1) × Fin (N₂P + 1) → ℝ} (hJP : ∀ q, 0 < JP q)
    {h₁M : Fin (N₁M + 1) → ℝ} {h₂M : Fin (N₂M + 1) → ℝ}
    {D₁M : Matrix (Fin (N₁M + 1)) (Fin (N₁M + 1)) ℝ}
    {D₂M : Matrix (Fin (N₂M + 1)) (Fin (N₂M + 1)) ℝ}
    (hD₁M : IsDiagSBPOperator h₁M D₁M) (hD₂M : IsDiagSBPOperator h₂M D₂M)
    {h₁P : Fin (N₁P + 1) → ℝ} {h₂P : Fin (N₂P + 1) → ℝ}
    {D₁P : Matrix (Fin (N₁P + 1)) (Fin (N₁P + 1)) ℝ}
    {D₂P : Matrix (Fin (N₂P + 1)) (Fin (N₂P + 1)) ℝ}
    (hD₁P : IsDiagSBPOperator h₁P D₁P) (hD₂P : IsDiagSBPOperator h₂P D₂P)
    {M : Matrix (Fin mg) (Fin mg) ℝ} (hMpos : M.PosDef)
    {Pf2gM : Matrix (Fin mg) (Fin (N₂M + 1)) ℝ} {Pg2fM : Matrix (Fin (N₂M + 1)) (Fin mg) ℝ}
    {Pf2gP : Matrix (Fin mg) (Fin (N₂P + 1)) ℝ} {Pg2fP : Matrix (Fin (N₂P + 1)) (Fin mg) ℝ}
    (hcompM : IsHCompatibleProjection (Matrix.diagonal h₂M) M Pf2gM Pg2fM)
    (hcompP : IsHCompatibleProjection (Matrix.diagonal h₂P) M Pf2gP Pg2fP)
    {sJWM n₁WM n₂WM : Fin (N₂M + 1) → ℝ} {sJEM n₁EM n₂EM : Fin (N₂M + 1) → ℝ}
    {sJSM n₁SM n₂SM : Fin (N₁M + 1) → ℝ} {sJNM n₁NM n₂NM : Fin (N₁M + 1) → ℝ}
    {sJWP n₁WP n₂WP : Fin (N₂P + 1) → ℝ} {sJEP n₁EP n₂EP : Fin (N₂P + 1) → ℝ}
    {sJSP n₁SP n₂SP : Fin (N₁P + 1) → ℝ} {sJNP n₁NP n₂NP : Fin (N₁P + 1) → ℝ}
    (hsJWM : ∀ l, 0 ≤ sJWM l) (hsJEM : ∀ l, 0 < sJEM l) (hsJSM : ∀ k, 0 ≤ sJSM k)
    (hsJNM : ∀ k, 0 ≤ sJNM k) (hsJWP : ∀ l, 0 < sJWP l) (hsJEP : ∀ l, 0 ≤ sJEP l)
    (hsJSP : ∀ k, 0 ≤ sJSP k) (hsJNP : ∀ k, 0 ≤ sJNP k)
    (hJWM₁ : ∀ l, JM (0, l) * ξ₁x₁M (0, l) = -n₁WM l * sJWM l)
    (hJWM₂ : ∀ l, JM (0, l) * ξ₁x₂M (0, l) = -n₂WM l * sJWM l)
    (hJEM₁ : ∀ l, JM (Fin.last N₁M, l) * ξ₁x₁M (Fin.last N₁M, l) = n₁EM l * sJEM l)
    (hJEM₂ : ∀ l, JM (Fin.last N₁M, l) * ξ₁x₂M (Fin.last N₁M, l) = n₂EM l * sJEM l)
    (hJSM₁ : ∀ k, JM (k, 0) * ξ₂x₁M (k, 0) = -n₁SM k * sJSM k)
    (hJSM₂ : ∀ k, JM (k, 0) * ξ₂x₂M (k, 0) = -n₂SM k * sJSM k)
    (hJNM₁ : ∀ k, JM (k, Fin.last N₂M) * ξ₂x₁M (k, Fin.last N₂M) = n₁NM k * sJNM k)
    (hJNM₂ : ∀ k, JM (k, Fin.last N₂M) * ξ₂x₂M (k, Fin.last N₂M) = n₂NM k * sJNM k)
    (hJWP₁ : ∀ l, JP (0, l) * ξ₁x₁P (0, l) = -n₁WP l * sJWP l)
    (hJWP₂ : ∀ l, JP (0, l) * ξ₁x₂P (0, l) = -n₂WP l * sJWP l)
    (hJEP₁ : ∀ l, JP (Fin.last N₁P, l) * ξ₁x₁P (Fin.last N₁P, l) = n₁EP l * sJEP l)
    (hJEP₂ : ∀ l, JP (Fin.last N₁P, l) * ξ₁x₂P (Fin.last N₁P, l) = n₂EP l * sJEP l)
    (hJSP₁ : ∀ k, JP (k, 0) * ξ₂x₁P (k, 0) = -n₁SP k * sJSP k)
    (hJSP₂ : ∀ k, JP (k, 0) * ξ₂x₂P (k, 0) = -n₂SP k * sJSP k)
    (hJNP₁ : ∀ k, JP (k, Fin.last N₂P) * ξ₂x₁P (k, Fin.last N₂P) = n₁NP k * sJNP k)
    (hJNP₂ : ∀ k, JP (k, Fin.last N₂P) * ξ₂x₂P (k, Fin.last N₂P) = n₂NP k * sJNP k)
    {v₁M v₂M pM : ℝ → Fin (N₁M + 1) × Fin (N₂M + 1) → ℝ}
    {v₁M' v₂M' pM' : Fin (N₁M + 1) × Fin (N₂M + 1) → ℝ}
    {v₁P v₂P pP : ℝ → Fin (N₁P + 1) × Fin (N₂P + 1) → ℝ}
    {v₁P' v₂P' pP' : Fin (N₁P + 1) × Fin (N₂P + 1) → ℝ} {t : ℝ}
    (hv₁M : HasDerivAt v₁M v₁M' t) (hv₂M : HasDerivAt v₂M v₂M' t) (hpM : HasDerivAt pM pM' t)
    (hv₁P : HasDerivAt v₁P v₁P' t) (hv₂P : HasDerivAt v₂P v₂P' t) (hpP : HasDerivAt pP pP' t)
    (hv₁M_eq : v₁M' = sbpAcousticVelRHS ρ JM ξ₁x₁M ξ₂x₁M h₁M h₂M D₁M D₂M (pM t) (liftedPenalty2D
      (edgeVelPenalty h₂M sJWM n₁WM exteriorFluxP (westTrace (pM t)))
      (edgeVelPenalty h₂M sJEM n₁EM (nonconFluxP αInt (acousticImpedance ρ lam) Pf2gM Pg2fM Pf2gP
        sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t)))
        sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t))))
        (eastTrace (pM t)))
      (edgeVelPenalty h₁M sJSM n₁SM exteriorFluxP (southTrace (pM t)))
      (edgeVelPenalty h₁M sJNM n₁NM exteriorFluxP (northTrace (pM t)))))
    (hv₂M_eq : v₂M' = sbpAcousticVelRHS ρ JM ξ₁x₂M ξ₂x₂M h₁M h₂M D₁M D₂M (pM t) (liftedPenalty2D
      (edgeVelPenalty h₂M sJWM n₂WM exteriorFluxP (westTrace (pM t)))
      (edgeVelPenalty h₂M sJEM n₂EM (nonconFluxP αInt (acousticImpedance ρ lam) Pf2gM Pg2fM Pf2gP
        sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t)))
        sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t))))
        (eastTrace (pM t)))
      (edgeVelPenalty h₁M sJSM n₂SM exteriorFluxP (southTrace (pM t)))
      (edgeVelPenalty h₁M sJNM n₂NM exteriorFluxP (northTrace (pM t)))))
    (hpM_eq : pM' = sbpAcousticPresRHS lam JM ξ₁x₁M ξ₁x₂M ξ₂x₁M ξ₂x₂M h₁M h₂M D₁M D₂M
      (v₁M t) (v₂M t) (liftedPenalty2D
        (edgePresPenalty h₂M sJWM (exteriorFluxV αWM (acousticImpedance ρ lam)
          (edgeNormalVel n₁WM n₂WM (westTrace (v₁M t)) (westTrace (v₂M t))) (westTrace (pM t)))
          (edgeNormalVel n₁WM n₂WM (westTrace (v₁M t)) (westTrace (v₂M t))))
        (edgePresPenalty h₂M sJEM (nonconFluxV αInt (acousticImpedance ρ lam) Pf2gM Pg2fM Pf2gP
          sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t)))
          sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t))))
          (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t))))
        (edgePresPenalty h₁M sJSM (exteriorFluxV αSM (acousticImpedance ρ lam)
          (edgeNormalVel n₁SM n₂SM (southTrace (v₁M t)) (southTrace (v₂M t))) (southTrace (pM t)))
          (edgeNormalVel n₁SM n₂SM (southTrace (v₁M t)) (southTrace (v₂M t))))
        (edgePresPenalty h₁M sJNM (exteriorFluxV αNM (acousticImpedance ρ lam)
          (edgeNormalVel n₁NM n₂NM (northTrace (v₁M t)) (northTrace (v₂M t))) (northTrace (pM t)))
          (edgeNormalVel n₁NM n₂NM (northTrace (v₁M t)) (northTrace (v₂M t))))))
    (hv₁P_eq : v₁P' = sbpAcousticVelRHS ρ JP ξ₁x₁P ξ₂x₁P h₁P h₂P D₁P D₂P (pP t) (liftedPenalty2D
      (edgeVelPenalty h₂P sJWP n₁WP (nonconFluxP αInt (acousticImpedance ρ lam) Pf2gP Pg2fP Pf2gM
        sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t)))
        sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t))))
        (westTrace (pP t)))
      (edgeVelPenalty h₂P sJEP n₁EP exteriorFluxP (eastTrace (pP t)))
      (edgeVelPenalty h₁P sJSP n₁SP exteriorFluxP (southTrace (pP t)))
      (edgeVelPenalty h₁P sJNP n₁NP exteriorFluxP (northTrace (pP t)))))
    (hv₂P_eq : v₂P' = sbpAcousticVelRHS ρ JP ξ₁x₂P ξ₂x₂P h₁P h₂P D₁P D₂P (pP t) (liftedPenalty2D
      (edgeVelPenalty h₂P sJWP n₂WP (nonconFluxP αInt (acousticImpedance ρ lam) Pf2gP Pg2fP Pf2gM
        sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t)))
        sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t))))
        (westTrace (pP t)))
      (edgeVelPenalty h₂P sJEP n₂EP exteriorFluxP (eastTrace (pP t)))
      (edgeVelPenalty h₁P sJSP n₂SP exteriorFluxP (southTrace (pP t)))
      (edgeVelPenalty h₁P sJNP n₂NP exteriorFluxP (northTrace (pP t)))))
    (hpP_eq : pP' = sbpAcousticPresRHS lam JP ξ₁x₁P ξ₁x₂P ξ₂x₁P ξ₂x₂P h₁P h₂P D₁P D₂P
      (v₁P t) (v₂P t) (liftedPenalty2D
        (edgePresPenalty h₂P sJWP (nonconFluxV αInt (acousticImpedance ρ lam) Pf2gP Pg2fP Pf2gM
          sJWP (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t)))
          sJEM (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t))))
          (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t))))
        (edgePresPenalty h₂P sJEP (exteriorFluxV αEP (acousticImpedance ρ lam)
          (edgeNormalVel n₁EP n₂EP (eastTrace (v₁P t)) (eastTrace (v₂P t))) (eastTrace (pP t)))
          (edgeNormalVel n₁EP n₂EP (eastTrace (v₁P t)) (eastTrace (v₂P t))))
        (edgePresPenalty h₁P sJSP (exteriorFluxV αSP (acousticImpedance ρ lam)
          (edgeNormalVel n₁SP n₂SP (southTrace (v₁P t)) (southTrace (v₂P t))) (southTrace (pP t)))
          (edgeNormalVel n₁SP n₂SP (southTrace (v₁P t)) (southTrace (v₂P t))))
        (edgePresPenalty h₁P sJNP (exteriorFluxV αNP (acousticImpedance ρ lam)
          (edgeNormalVel n₁NP n₂NP (northTrace (v₁P t)) (northTrace (v₂P t))) (northTrace (pP t)))
          (edgeNormalVel n₁NP n₂NP (northTrace (v₁P t)) (northTrace (v₂P t)))))) :
    ∃ dEdt : ℝ, HasDerivAt (fun τ ↦ totalBlockEnergy (Fin.cases
      (sbpBlockEnergy ρ lam JM h₁M h₂M (v₁M τ) (v₂M τ) (pM τ))
      (fun _ ↦ sbpBlockEnergy ρ lam JP h₁P h₂P (v₁P τ) (v₂P τ) (pP τ)) : Fin 2 → ℝ)) dEdt t ∧
      IsEnergyStable dEdt := by
  have hdM := hasDerivAt_sbpBlockEnergy hN₁M hN₂M hρ hlam hJM hD₁M hD₂M
    hJWM₁ hJWM₂ hJEM₁ hJEM₂ hJSM₁ hJSM₂ hJNM₁ hJNM₂ hv₁M hv₂M hpM hv₁M_eq hv₂M_eq hpM_eq
  have hdP := hasDerivAt_sbpBlockEnergy hN₁P hN₂P hρ hlam hJP hD₁P hD₂P
    hJWP₁ hJWP₂ hJEP₁ hJEP₂ hJSP₁ hJSP₂ hJNP₁ hJNP₂ hv₁P hv₂P hpP hv₁P_eq hv₂P_eq hpP_eq
  have hfn : (fun τ ↦ totalBlockEnergy (Fin.cases
      (sbpBlockEnergy ρ lam JM h₁M h₂M (v₁M τ) (v₂M τ) (pM τ))
      (fun _ ↦ sbpBlockEnergy ρ lam JP h₁P h₂P (v₁P τ) (v₂P τ) (pP τ)) : Fin 2 → ℝ)) =
      (fun τ ↦ sbpBlockEnergy ρ lam JM h₁M h₂M (v₁M τ) (v₂M τ) (pM τ)) +
        (fun τ ↦ sbpBlockEnergy ρ lam JP h₁P h₂P (v₁P τ) (v₂P τ) (pP τ)) := by
    ext τ; exact totalBlockEnergy_fin_two _ _
  rw [hfn]; refine ⟨_, hdM.add hdP, ?_⟩
  have hZ : 0 < acousticImpedance ρ lam := acousticImpedance_pos hρ hlam
  rw [isEnergyStable_iff]
  linarith [
    sbpEdgeDissipation_exterior_nonpos hαWM hZ (fun j ↦ (hD₂M.weight_pos j).le) hsJWM
      (edgeNormalVel n₁WM n₂WM (westTrace (v₁M t)) (westTrace (v₂M t))) (westTrace (pM t)),
    sbpEdgeDissipation_exterior_nonpos hαSM hZ (fun i ↦ (hD₁M.weight_pos i).le) hsJSM
      (edgeNormalVel n₁SM n₂SM (southTrace (v₁M t)) (southTrace (v₂M t))) (southTrace (pM t)),
    sbpEdgeDissipation_exterior_nonpos hαNM hZ (fun i ↦ (hD₁M.weight_pos i).le) hsJNM
      (edgeNormalVel n₁NM n₂NM (northTrace (v₁M t)) (northTrace (v₂M t))) (northTrace (pM t)),
    sbpEdgeDissipation_exterior_nonpos hαEP hZ (fun j ↦ (hD₂P.weight_pos j).le) hsJEP
      (edgeNormalVel n₁EP n₂EP (eastTrace (v₁P t)) (eastTrace (v₂P t))) (eastTrace (pP t)),
    sbpEdgeDissipation_exterior_nonpos hαSP hZ (fun i ↦ (hD₁P.weight_pos i).le) hsJSP
      (edgeNormalVel n₁SP n₂SP (southTrace (v₁P t)) (southTrace (v₂P t))) (southTrace (pP t)),
    sbpEdgeDissipation_exterior_nonpos hαNP hZ (fun i ↦ (hD₁P.weight_pos i).le) hsJNP
      (edgeNormalVel n₁NP n₂NP (northTrace (v₁P t)) (northTrace (v₂P t))) (northTrace (pP t)),
    sbpEdgeDissipation_nonconforming_add_nonpos hMpos hαInt hZ hcompM hcompP hsJEM hsJWP
      (eastTrace (pM t)) (edgeNormalVel n₁EM n₂EM (eastTrace (v₁M t)) (eastTrace (v₂M t)))
      (westTrace (pP t)) (edgeNormalVel n₁WP n₂WP (westTrace (v₁P t)) (westTrace (v₂P t)))]

/-- Concrete non-idempotent 1-to-1 interface stability witness on `trap3H` and `glue2LinearM`
(`trap3Pg2f * trap3Pf2g ≠ 1`) for any $\alpha \ge 0$, $Z > 0$, and $S_J^\pm > 0$. -/
theorem sbpEdgeDissipation_nonconforming_trap3_nonpos {α Z : ℝ} (hα : 0 ≤ α) (hZ : 0 < Z)
    {sJM sJP : Fin 3 → ℝ} (hsJM : ∀ i, 0 < sJM i) (hsJP : ∀ j, 0 < sJP j)
    (pM vM pP vP : Fin 3 → ℝ) :
    trap3Pg2f * trap3Pf2g ≠ 1 ∧
      sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJM vM pM
          (nonconFluxV α Z trap3Pf2g trap3Pg2f trap3Pf2g sJM pM vM sJP pP vP)
          (nonconFluxP α Z trap3Pf2g trap3Pg2f trap3Pf2g sJM pM vM sJP pP vP) +
        sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJP vP pP
          (nonconFluxV α Z trap3Pf2g trap3Pg2f trap3Pf2g sJP pP vP sJM pM vM)
          (nonconFluxP α Z trap3Pf2g trap3Pg2f trap3Pf2g sJP pP vP sJM pM vM) ≤ 0 := by
  have hcomp : IsHCompatibleProjection (Matrix.diagonal ![1 / 2, 1, 1 / 2])
      glue2LinearM trap3Pf2g trap3Pg2f := by
    have ht := isHCompatibleProjection_trap3; rwa [trap3H_def] at ht
  exact ⟨trap3Pg2f_mul_trap3Pf2g_ne_one, sbpEdgeDissipation_nonconforming_add_nonpos
    posDef_glue2LinearM hα hZ hcomp hcomp hsJM hsJP pM vM pP vP⟩

end OneToOneStability

/-! ### 3. Many-to-Many Interfaces and Multiblock Glue-Grid Stability -/

section ManyToManyInterfaces

section ScaledProjections

variable {n m : ℕ}

/-- Affine-scaled forward glue-grid projection on block $k$ with glue fraction $\Delta$. -/
noncomputable def scaledGlueProjState (Δ : ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (sJ u : Fin n → ℝ) : Fin m → ℝ := glueProjState Pf2g (fun i ↦ sJ i / Δ) u

/-- Affine-scaled nonconforming edge target state on block $k$ with glue fraction $\Delta$. -/
noncomputable def scaledNonconTargetState (Δ : ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ)
    (sJ u : Fin n → ℝ) (uBar uBarStar : Fin m → ℝ) : Fin n → ℝ :=
  nonconTargetState Pg2f (fun i ↦ sJ i / Δ) u uBar uBarStar

theorem scaledGlueProjState_def (Δ : ℝ) (Pf2g : Matrix (Fin m) (Fin n) ℝ) (sJ u : Fin n → ℝ) :
    scaledGlueProjState Δ Pf2g sJ u = glueProjState Pf2g (fun i ↦ sJ i / Δ) u := rfl
theorem scaledNonconTargetState_def (Δ : ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ)
    (sJ u : Fin n → ℝ) (uBar uBarStar : Fin m → ℝ) :
    scaledNonconTargetState Δ Pg2f sJ u uBar uBarStar =
      nonconTargetState Pg2f (fun i ↦ sJ i / Δ) u uBar uBarStar := rfl
@[simp, grind =] theorem scaledGlueProjState_one (Pf2g : Matrix (Fin m) (Fin n) ℝ)
    (sJ u : Fin n → ℝ) : scaledGlueProjState 1 Pf2g sJ u = glueProjState Pf2g sJ u := by
  simp [scaledGlueProjState_def]
@[simp, grind =] theorem scaledNonconTargetState_one (Pg2f : Matrix (Fin n) (Fin m) ℝ)
    (sJ u : Fin n → ℝ) (uBar uBarStar : Fin m → ℝ) :
    scaledNonconTargetState 1 Pg2f sJ u uBar uBarStar =
      nonconTargetState Pg2f sJ u uBar uBarStar := by
  simp [scaledNonconTargetState_def]

/-- Scaled penalty-difference formula for block $k$ on a many-to-many interface. -/
theorem scaledNonconTargetState_sub (Δ : ℝ) (Pg2f : Matrix (Fin n) (Fin m) ℝ)
    (sJ u : Fin n → ℝ) (uBar uBarStar : Fin m → ℝ) :
    scaledNonconTargetState Δ Pg2f sJ u uBar uBarStar - u =
      diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) +
        (1 / 2 : ℝ) • (diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ uBar) - u) :=
  nonconTargetState_sub Pg2f (fun i ↦ sJ i / Δ) u uBar uBarStar

/-- Zero-projection-error reduction for `scaledNonconTargetState` when $\Delta > 0$ and
$S_{J,i} > 0$. -/
theorem scaledNonconTargetState_of_proj_eq {Δ : ℝ} {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    {sJ u : Fin n → ℝ} {uBar : Fin m → ℝ} (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hexact : Pg2f *ᵥ uBar = diagSqrt (fun i ↦ sJ i / Δ) *ᵥ u) (uBarStar : Fin m → ℝ) :
    scaledNonconTargetState Δ Pg2f sJ u uBar uBarStar =
      diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ uBarStar) :=
  nonconTargetState_of_proj_eq (fun i ↦ div_pos (hsJ i) hΔ) hexact uBarStar

/-- Zero-projection-error reduction for the scaled penalty jump when $\Delta > 0$ and
$S_{J,i} > 0$. -/
theorem scaledNonconTargetState_sub_of_proj_eq {Δ : ℝ} {Pg2f : Matrix (Fin n) (Fin m) ℝ}
    {sJ u : Fin n → ℝ} {uBar : Fin m → ℝ} (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hexact : Pg2f *ᵥ uBar = diagSqrt (fun i ↦ sJ i / Δ) *ᵥ u) (uBarStar : Fin m → ℝ) :
    scaledNonconTargetState Δ Pg2f sJ u uBar uBarStar - u =
      diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ (uBarStar - uBar)) :=
  nonconTargetState_sub_of_proj_eq (fun i ↦ div_pos (hsJ i) hΔ) hexact uBarStar

private theorem sbpEdgeDissipation_scale {Δ : ℝ} (hΔ : Δ ≠ 0) (h sJ v p vStar pStar : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p vStar pStar =
      sbpEdgeDissipation (fun i ↦ Δ * h i) (fun i ↦ sJ i / Δ) v p vStar pStar := by
  rw [sbpEdgeDissipation_def, sbpEdgeDissipation_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; ext i; symm; rw [mul_comm Δ, mul_assoc, mul_div_cancel₀ _ hΔ]

/-- Single-block scaled dissipation reduction under symmetric $M^{(k)}$, $\Delta > 0$,
$S_{J,i} > 0$, and `IsScaledHCompatibleProjection`. -/
theorem sbpEdgeDissipation_scaledNonconTargetState {Δ : ℝ} {h sJ : Fin n → ℝ}
    {Mk : Matrix (Fin m) (Fin m) ℝ} {Pf2g : Matrix (Fin m) (Fin n) ℝ}
    {Pg2f : Matrix (Fin n) (Fin m) ℝ} (hMsym : Mk.IsSymm) (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hcomp : IsScaledHCompatibleProjection Δ (Matrix.diagonal h) Mk Pf2g Pg2f)
    (v p : Fin n → ℝ) (vBarStar pBarStar : Fin m → ℝ) :
    sbpEdgeDissipation h sJ v p
      (scaledNonconTargetState Δ Pg2f sJ v (scaledGlueProjState Δ Pf2g sJ v) vBarStar)
      (scaledNonconTargetState Δ Pg2f sJ p (scaledGlueProjState Δ Pf2g sJ p) pBarStar) =
    weightedEdgeDissipation Mk (scaledGlueProjState Δ Pf2g sJ v)
      (scaledGlueProjState Δ Pf2g sJ p) vBarStar pBarStar := by
  have hdiag : Δ • Matrix.diagonal h = Matrix.diagonal (fun i ↦ Δ * h i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hcomp' : IsHCompatibleProjection (Matrix.diagonal (fun i ↦ Δ * h i)) Mk Pf2g Pg2f := by
    rw [← hdiag]; exact (isScaledHCompatibleProjection_iff_isHCompatibleProjection_smul Δ
      (Matrix.diagonal h) Mk Pf2g Pg2f).mp hcomp
  rw [sbpEdgeDissipation_scale hΔ.ne', scaledNonconTargetState_def, scaledNonconTargetState_def,
    scaledGlueProjState_def, scaledGlueProjState_def]
  exact sbpEdgeDissipation_nonconTargetState hMsym hcomp' (fun i ↦ div_pos (hsJ i) hΔ)
    v p vBarStar pBarStar

end ScaledProjections

section GlueStacking
variable {nB : ℕ} {qB mB : Fin nB → ℕ} {mg : ℕ}

/-- Stack per-block glue vectors `uBlock k : Fin (mB k) → ℝ` into `Fin mg → ℝ`. -/
def stackGlueVec (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (uBlock : ∀ k, Fin (mB k) → ℝ) :
    Fin mg → ℝ := fun j ↦ uBlock (e.symm j).1 (e.symm j).2
/-- Extract block $k$'s local glue vector from a global glue vector `uGlobal : Fin mg → ℝ`. -/
def sliceGlueVec (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (uGlobal : Fin mg → ℝ) (k : Fin nB) :
    Fin (mB k) → ℝ := fun i ↦ uGlobal (e ⟨k, i⟩)
theorem stackGlueVec_def (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (uBlock : ∀ k, Fin (mB k) → ℝ) :
    stackGlueVec e uBlock = fun j ↦ uBlock (e.symm j).1 (e.symm j).2 := rfl
theorem sliceGlueVec_def (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (uGlobal : Fin mg → ℝ)
    (k : Fin nB) : sliceGlueVec e uGlobal k = fun i ↦ uGlobal (e ⟨k, i⟩) := rfl
@[simp, grind =] theorem stackGlueVec_apply (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (uBlock : ∀ k, Fin (mB k) → ℝ) (j : Fin mg) :
    stackGlueVec e uBlock j = uBlock (e.symm j).1 (e.symm j).2 := rfl
@[simp, grind =] theorem sliceGlueVec_apply (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (uGlobal : Fin mg → ℝ) (k : Fin nB) (i : Fin (mB k)) :
    sliceGlueVec e uGlobal k i = uGlobal (e ⟨k, i⟩) := rfl
@[simp, grind =] theorem sliceGlueVec_stackGlueVec (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (uBlock : ∀ k, Fin (mB k) → ℝ) (k : Fin nB) :
    sliceGlueVec e (stackGlueVec e uBlock) k = uBlock k := by
  ext i; change (let p := e.symm (e ⟨k, i⟩); uBlock p.1 p.2) = uBlock k i; rw [e.symm_apply_apply]
@[simp, grind =] theorem stackGlueVec_sliceGlueVec (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (uGlobal : Fin mg → ℝ) : stackGlueVec e (sliceGlueVec e uGlobal) = uGlobal := by ext j; simp

private theorem dotProduct_reindex_blockDiagonal_mulVec (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (MBlock : ∀ k, Matrix (Fin (mB k)) (Fin (mB k)) ℝ) (x y : Fin mg → ℝ) :
    x ⬝ᵥ (Matrix.reindex e e (Matrix.blockDiagonal' MBlock) *ᵥ y) =
      ∑ k : Fin nB, sliceGlueVec e x k ⬝ᵥ (MBlock k *ᵥ sliceGlueVec e y k) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    sliceGlueVec_apply]
  rw [← e.sum_comp]; simp only [Equiv.symm_apply_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [← e.sum_comp]; simp only [Equiv.symm_apply_apply, ← Finset.univ_sigma_univ]
  rw [Finset.sum_sigma, Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne MBlock i j hk'.symm, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Summing per-block `weightedEdgeDissipation` against `MBlock k` equals the global
`weightedEdgeDissipation` against the reindexed block-diagonal glue mass matrix $M$. -/
theorem sum_weightedEdgeDissipation_blockDiagonal (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    {MBlock : ∀ k, Matrix (Fin (mB k)) (Fin (mB k)) ℝ} {M : Matrix (Fin mg) (Fin mg) ℝ}
    (hM : Matrix.reindex e e (Matrix.blockDiagonal' MBlock) = M)
    (vB pB : ∀ k, Fin (mB k) → ℝ) (vStar pStar : Fin mg → ℝ) :
    ∑ k : Fin nB, weightedEdgeDissipation (MBlock k) (vB k) (pB k)
      (sliceGlueVec e vStar k) (sliceGlueVec e pStar k) =
    weightedEdgeDissipation M (stackGlueVec e vB) (stackGlueVec e pB) vStar pStar := by
  subst hM; simp only [weightedEdgeDissipation_def, dotProduct_reindex_blockDiagonal_mulVec,
    sliceGlueVec_stackGlueVec, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

/-- Positive definiteness of a reindexed block-diagonal glue mass matrix assembled from positive
definite subinterval mass matrices $M^{(k)}$. -/
theorem posDef_reindex_blockDiagonal (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    {MBlock : ∀ k, Matrix (Fin (mB k)) (Fin (mB k)) ℝ} (hM : ∀ k, (MBlock k).PosDef) :
    (Matrix.reindex e e (Matrix.blockDiagonal' MBlock)).PosDef := by
  have hHerm : (Matrix.reindex e e (Matrix.blockDiagonal' MBlock)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext a b
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hbd : (Matrix.blockDiagonal' MBlock)ᵀ = Matrix.blockDiagonal' MBlock := by
      rw [Matrix.blockDiagonal'_transpose]
      exact congr_arg Matrix.blockDiagonal' (funext fun k ↦ (hM k).isHermitian.isSymm.eq)
    exact congr_fun (congr_fun hbd (e.symm a)) (e.symm b)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial]; rw [dotProduct_reindex_blockDiagonal_mulVec]
  have hex : ∃ k : Fin nB, sliceGlueVec e x k ≠ 0 := by
    by_contra hall; push Not at hall; have h0 : sliceGlueVec e x = 0 := funext hall
    apply hx; rw [← stackGlueVec_sliceGlueVec e x, h0]; rfl
  rcases hex with ⟨k₀, hk₀⟩
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa using (hM k).posSemidef.dotProduct_mulVec_nonneg (sliceGlueVec e x k)
  · simpa using (hM k₀).dotProduct_mulVec_pos hk₀

/-- Stacked global glue projection vector assembled from `scaledGlueProjState` across `nB`
interface blocks. -/
noncomputable def manyGlueProjState (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (Δ : Fin nB → ℝ)
    (Pf2g : ∀ k, Matrix (Fin (mB k)) (Fin (qB k)) ℝ) (sJ u : ∀ k, Fin (qB k) → ℝ) : Fin mg → ℝ :=
  stackGlueVec e (fun k ↦ scaledGlueProjState (Δ k) (Pf2g k) (sJ k) (u k))
theorem manyGlueProjState_def (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg) (Δ : Fin nB → ℝ)
    (Pf2g : ∀ k, Matrix (Fin (mB k)) (Fin (qB k)) ℝ) (sJ u : ∀ k, Fin (qB k) → ℝ) :
    manyGlueProjState e Δ Pf2g sJ u =
      stackGlueVec e (fun k ↦ scaledGlueProjState (Δ k) (Pf2g k) (sJ k) (u k)) := rfl
@[simp, grind =] theorem sliceGlueVec_manyGlueProjState (e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg)
    (Δ : Fin nB → ℝ) (Pf2g : ∀ k, Matrix (Fin (mB k)) (Fin (qB k)) ℝ)
    (sJ u : ∀ k, Fin (qB k) → ℝ) (k : Fin nB) :
    sliceGlueVec e (manyGlueProjState e Δ Pf2g sJ u) k =
      scaledGlueProjState (Δ k) (Pf2g k) (sJ k) (u k) := by
  rw [manyGlueProjState_def, sliceGlueVec_stackGlueVec]
end GlueStacking

/-- Equivalence of assembling the global glue mass matrix $M$ from minus-side or plus-side block
mass matrices integrating the same global glue space. -/
theorem blockDiagonal_reindex_eq {nM nP : ℕ} {mM : Fin nM → ℕ} {mP : Fin nP → ℕ} {mg : ℕ}
    {eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg} {eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg}
    {MM : ∀ k, Matrix (Fin (mM k)) (Fin (mM k)) ℝ} {MP : ∀ l, Matrix (Fin (mP l)) (Fin (mP l)) ℝ}
    {M : Matrix (Fin mg) (Fin mg) ℝ} (hMM : Matrix.reindex eM eM (Matrix.blockDiagonal' MM) = M)
    (hMP : Matrix.reindex eP eP (Matrix.blockDiagonal' MP) = M) :
    Matrix.reindex eM eM (Matrix.blockDiagonal' MM) =
      Matrix.reindex eP eP (Matrix.blockDiagonal' MP) := hMM.trans hMP.symm

section ManyToManyFluxAndStability
variable {nM nP : ℕ} {qM mM : Fin nM → ℕ} {qP mP : Fin nP → ℕ} {mg : ℕ}

/-- Per-block nonconforming target pressure $\mathbf{p}^{*(k)}$ on a many-to-many interface. -/
noncomputable def manyNonconFluxP (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) : Fin (qM k) → ℝ :=
  scaledNonconTargetState (ΔM k) (Pg2fM k) (sJM k) (pM k)
    (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (pM k))
    (sliceGlueVec eM (conformingFluxP α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
      (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
      (manyGlueProjState eP ΔP Pf2gP sJP vP)) k)
theorem manyNonconFluxP_def (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) :
    manyNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k =
      scaledNonconTargetState (ΔM k) (Pg2fM k) (sJM k) (pM k)
        (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (pM k))
        (sliceGlueVec eM (conformingFluxP α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
          (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
          (manyGlueProjState eP ΔP Pf2gP sJP vP)) k) := rfl

/-- Per-block nonconforming target normal velocity $\mathbf{v}^{*(k)}$ on a many-to-many
interface. -/
noncomputable def manyNonconFluxV (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) : Fin (qM k) → ℝ :=
  scaledNonconTargetState (ΔM k) (Pg2fM k) (sJM k) (vM k)
    (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (vM k))
    (sliceGlueVec eM (conformingFluxV α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
      (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
      (manyGlueProjState eP ΔP Pf2gP sJP vP)) k)
theorem manyNonconFluxV_def (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) :
    manyNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k =
      scaledNonconTargetState (ΔM k) (Pg2fM k) (sJM k) (vM k)
        (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (vM k))
        (sliceGlueVec eM (conformingFluxV α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
          (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
          (manyGlueProjState eP ΔP Pf2gP sJP vP)) k) := rfl

private theorem isSymm_block_of_reindex_eq {nB : ℕ} {mB : Fin nB → ℕ}
    {e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg} {MBlock : ∀ k, Matrix (Fin (mB k)) (Fin (mB k)) ℝ}
    {M : Matrix (Fin mg) (Fin mg) ℝ} (hMsym : M.IsSymm)
    (hM_eq : Matrix.reindex e e (Matrix.blockDiagonal' MBlock) = M) (k : Fin nB) :
    (MBlock k).IsSymm := by
  rw [Matrix.IsSymm]; ext i j
  have h1 : Mᵀ (e ⟨k, i⟩) (e ⟨k, j⟩) = M (e ⟨k, i⟩) (e ⟨k, j⟩) := by rw [hMsym.eq]
  simpa [← hM_eq] using h1

section ManyToManyTheorems
variable {ΔM : Fin nM → ℝ} {hM sJM : ∀ k, Fin (qM k) → ℝ}
  {MM : ∀ k, Matrix (Fin (mM k)) (Fin (mM k)) ℝ}
  {Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ}
  {Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ}
  {ΔP : Fin nP → ℝ} {hP sJP : ∀ l, Fin (qP l) → ℝ} {MP : ∀ l, Matrix (Fin (mP l)) (Fin (mP l)) ℝ}
  {Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ}
  {Pg2fP : ∀ l, Matrix (Fin (qP l)) (Fin (mP l)) ℝ} {M : Matrix (Fin mg) (Fin mg) ℝ}

/-- Minus-side total dissipation $\sum_{k=1}^{N^-} \mathcal{D}^{-(k)}$ across $N^-$ blocks on one
side of a many-to-many interface reduces to `weightedEdgeDissipation M` on the glue grid. -/
theorem sbpEdgeDissipation_manyToMany_minus_sum (α Z : ℝ)
    (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg) (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP : ∀ l, Fin (qP l) → ℝ) (hMsym : M.IsSymm)
    (hMM_eq : Matrix.reindex eM eM (Matrix.blockDiagonal' MM) = M) (hΔM : ∀ k, 0 < ΔM k)
    (hsJM : ∀ k i, 0 < sJM k i)
    (hcompM : ∀ k, IsScaledHCompatibleProjection (ΔM k) (Matrix.diagonal (hM k)) (MM k)
      (Pf2gM k) (Pg2fM k)) (pM vM : ∀ k, Fin (qM k) → ℝ) (pP vP : ∀ l, Fin (qP l) → ℝ) :
    let pBarM := manyGlueProjState eM ΔM Pf2gM sJM pM
    let pBarP := manyGlueProjState eP ΔP Pf2gP sJP pP
    let vBarM := manyGlueProjState eM ΔM Pf2gM sJM vM
    let vBarP := manyGlueProjState eP ΔP Pf2gP sJP vP
    ∑ k : Fin nM, sbpEdgeDissipation (hM k) (sJM k) (vM k) (pM k)
      (manyNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)
      (manyNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k) =
    weightedEdgeDissipation M vBarM pBarM (conformingFluxV α Z pBarM pBarP vBarM vBarP)
      (conformingFluxP α Z pBarM pBarP vBarM vBarP) := by
  intro pBarM pBarP vBarM vBarP
  have hterm (k : Fin nM) : sbpEdgeDissipation (hM k) (sJM k) (vM k) (pM k)
      (manyNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)
      (manyNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k) =
      weightedEdgeDissipation (MM k) (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (vM k))
        (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (pM k))
        (sliceGlueVec eM (conformingFluxV α Z pBarM pBarP vBarM vBarP) k)
        (sliceGlueVec eM (conformingFluxP α Z pBarM pBarP vBarM vBarP) k) := by
    rw [manyNonconFluxV_def, manyNonconFluxP_def]; exact sbpEdgeDissipation_scaledNonconTargetState
      (isSymm_block_of_reindex_eq hMsym hMM_eq k) (hΔM k) (hsJM k) (hcompM k) (vM k) (pM k) _ _
  simp_rw [hterm]; exact sum_weightedEdgeDissipation_blockDiagonal eM hMM_eq _ _ _ _

/-- Total energy dissipation rate across a many-to-many nonconforming interface. -/
theorem sbpEdgeDissipation_manyToMany_add (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (hMsym : M.IsSymm)
    (hMM_eq : Matrix.reindex eM eM (Matrix.blockDiagonal' MM) = M)
    (hMP_eq : Matrix.reindex eP eP (Matrix.blockDiagonal' MP) = M) (hΔM : ∀ k, 0 < ΔM k)
    (hΔP : ∀ l, 0 < ΔP l) (hsJM : ∀ k i, 0 < sJM k i) (hsJP : ∀ l j, 0 < sJP l j)
    (hcompM : ∀ k, IsScaledHCompatibleProjection (ΔM k) (Matrix.diagonal (hM k)) (MM k)
      (Pf2gM k) (Pg2fM k))
    (hcompP : ∀ l, IsScaledHCompatibleProjection (ΔP l) (Matrix.diagonal (hP l)) (MP l)
      (Pf2gP l) (Pg2fP l)) (pM vM : ∀ k, Fin (qM k) → ℝ) (pP vP : ∀ l, Fin (qP l) → ℝ) :
    let pBarM := manyGlueProjState eM ΔM Pf2gM sJM pM
    let pBarP := manyGlueProjState eP ΔP Pf2gP sJP pP
    let vBarM := manyGlueProjState eM ΔM Pf2gM sJM vM
    let vBarP := manyGlueProjState eP ΔP Pf2gP sJP vP
    (∑ k : Fin nM, sbpEdgeDissipation (hM k) (sJM k) (vM k) (pM k)
        (manyNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)
        (manyNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)) +
      (∑ l : Fin nP, sbpEdgeDissipation (hP l) (sJP l) (vP l) (pP l)
        (manyNonconFluxV α Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)
        (manyNonconFluxP α Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)) =
    -(α * Z / 2) * ((vBarM + vBarP) ⬝ᵥ (M *ᵥ (vBarM + vBarP))) -
      (α / (2 * Z)) * ((pBarM - pBarP) ⬝ᵥ (M *ᵥ (pBarM - pBarP))) := by
  intro pBarM pBarP vBarM vBarP
  rw [sbpEdgeDissipation_manyToMany_minus_sum α Z eM eP ΔP Pf2gP sJP hMsym hMM_eq hΔM hsJM hcompM
      pM vM pP vP, sbpEdgeDissipation_manyToMany_minus_sum α Z eP eM ΔM Pf2gM sJM hMsym hMP_eq
      hΔP hsJP hcompP pP vP pM vM, weightedEdgeDissipation_conforming_add hMsym]

/-- Non-positivity of total many-to-many interface dissipation for $M > 0$, $\alpha \ge 0$,
$Z > 0$. -/
theorem sbpEdgeDissipation_manyToMany_add_nonpos {α Z : ℝ}
    (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg) (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg)
    (hMpos : M.PosDef) (hα : 0 ≤ α) (hZ : 0 < Z)
    (hMM_eq : Matrix.reindex eM eM (Matrix.blockDiagonal' MM) = M)
    (hMP_eq : Matrix.reindex eP eP (Matrix.blockDiagonal' MP) = M) (hΔM : ∀ k, 0 < ΔM k)
    (hΔP : ∀ l, 0 < ΔP l) (hsJM : ∀ k i, 0 < sJM k i) (hsJP : ∀ l j, 0 < sJP l j)
    (hcompM : ∀ k, IsScaledHCompatibleProjection (ΔM k) (Matrix.diagonal (hM k)) (MM k)
      (Pf2gM k) (Pg2fM k))
    (hcompP : ∀ l, IsScaledHCompatibleProjection (ΔP l) (Matrix.diagonal (hP l)) (MP l)
      (Pf2gP l) (Pg2fP l)) (pM vM : ∀ k, Fin (qM k) → ℝ) (pP vP : ∀ l, Fin (qP l) → ℝ) :
    (∑ k : Fin nM, sbpEdgeDissipation (hM k) (sJM k) (vM k) (pM k)
        (manyNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)
        (manyNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)) +
      (∑ l : Fin nP, sbpEdgeDissipation (hP l) (sJP l) (vP l) (pP l)
        (manyNonconFluxV α Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)
        (manyNonconFluxP α Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)) ≤ 0 := by
  have hMsym : M.IsSymm := hMpos.isHermitian.isSymm
  rw [sbpEdgeDissipation_manyToMany_minus_sum α Z eM eP ΔP Pf2gP sJP hMsym hMM_eq hΔM hsJM hcompM
      pM vM pP vP, sbpEdgeDissipation_manyToMany_minus_sum α Z eP eM ΔM Pf2gM sJM hMsym hMP_eq
      hΔP hsJP hcompP pP vP pM vM]
  exact weightedEdgeDissipation_conforming_add_nonpos hMpos.posSemidef hα hZ _ _ _ _

/-- Central-flux energy conservation ($\alpha = 0$) across a many-to-many nonconforming
interface. -/
theorem sbpEdgeDissipation_manyToMany_add_zero (Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (hMsym : M.IsSymm)
    (hMM_eq : Matrix.reindex eM eM (Matrix.blockDiagonal' MM) = M)
    (hMP_eq : Matrix.reindex eP eP (Matrix.blockDiagonal' MP) = M) (hΔM : ∀ k, 0 < ΔM k)
    (hΔP : ∀ l, 0 < ΔP l) (hsJM : ∀ k i, 0 < sJM k i) (hsJP : ∀ l j, 0 < sJP l j)
    (hcompM : ∀ k, IsScaledHCompatibleProjection (ΔM k) (Matrix.diagonal (hM k)) (MM k)
      (Pf2gM k) (Pg2fM k))
    (hcompP : ∀ l, IsScaledHCompatibleProjection (ΔP l) (Matrix.diagonal (hP l)) (MP l)
      (Pf2gP l) (Pg2fP l)) (pM vM : ∀ k, Fin (qM k) → ℝ) (pP vP : ∀ l, Fin (qP l) → ℝ) :
    (∑ k : Fin nM, sbpEdgeDissipation (hM k) (sJM k) (vM k) (pM k)
        (manyNonconFluxV 0 Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)
        (manyNonconFluxP 0 Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k)) +
      (∑ l : Fin nP, sbpEdgeDissipation (hP l) (sJP l) (vP l) (pP l)
        (manyNonconFluxV 0 Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)
        (manyNonconFluxP 0 Z eP eM ΔP Pf2gP Pg2fP sJP pP vP ΔM Pf2gM sJM pM vM l)) = 0 := by
  rw [sbpEdgeDissipation_manyToMany_add 0 Z eM eP hMsym hMM_eq hMP_eq hΔM hΔP hsJM hsJP
    hcompM hcompP pM vM pP vP]; simp
end ManyToManyTheorems
end ManyToManyFluxAndStability
private def twoByTwoEquivFour : (Σ _ : Fin 2, Fin 2) ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩; invFun j := ⟨⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> fin_cases i <;> decide
  right_inv j := by fin_cases j <;> decide
private def oneByFourEquivFour : (Σ _ : Fin 1, Fin 4) ≃ Fin 4 where
  toFun p := p.2; invFun j := ⟨0, j⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k; rfl
  right_inv _ := rfl
private noncomputable def halfGlue1LinearM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 3]
private noncomputable def halfTrap2Pg2f : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then -1 else 1
private noncomputable def halfTrap2Pf2g : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 / 2 else if j = 0 then -3 / 2 else 3 / 2

/-- Concrete 2-to-1 T-intersection stability witness ($N^- = 2 \neq 1 = N^+$): two 2-node
trapezoidal SBP blocks (`refTrapWeights`, $\Delta^{-(k)} = 1/2$) coupled against one 3-node
trapezoidal SBP block (`trap3H`, $\Delta^{+(0)} = 1$, `trap3Pg2f * trap3Pf2g ≠ 1`) across
`glue2LinearM` have non-positive total interface dissipation for $\alpha \ge 0$, $Z > 0$. -/
theorem sbpEdgeDissipation_twoToOne_trap3_nonpos {α Z : ℝ} (hα : 0 ≤ α) (hZ : 0 < Z)
    {sJM : Fin 2 → Fin 2 → ℝ} {sJP : Fin 1 → Fin 3 → ℝ}
    (hsJM : ∀ k i, 0 < sJM k i) (hsJP : ∀ l j, 0 < sJP l j)
    (pM vM : Fin 2 → Fin 2 → ℝ) (pP vP : Fin 1 → Fin 3 → ℝ) :
    ∃ (eM : (Σ _ : Fin 2, Fin 2) ≃ Fin 4) (eP : (Σ _ : Fin 1, Fin 4) ≃ Fin 4)
      (Pf2gM Pg2fM : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ),
      (∑ k : Fin 2, sbpEdgeDissipation refTrapWeights (sJM k) (vM k) (pM k)
          (manyNonconFluxV α Z eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJM pM vM
            (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJP pP vP k)
          (manyNonconFluxP α Z eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJM pM vM
            (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJP pP vP k)) +
        (∑ l : Fin 1, sbpEdgeDissipation ![1 / 2, 1, 1 / 2] (sJP l) (vP l) (pP l)
          (manyNonconFluxV α Z eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJP pP vP (fun _ ↦ 1 / 2) Pf2gM sJM pM vM l)
          (manyNonconFluxP α Z eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJP pP vP (fun _ ↦ 1 / 2) Pf2gM sJM pM vM l)) ≤ 0 := by
  refine ⟨twoByTwoEquivFour, oneByFourEquivFour, fun _ ↦ halfTrap2Pf2g, fun _ ↦ halfTrap2Pg2f, ?_⟩
  have hMM_eq : Matrix.reindex twoByTwoEquivFour twoByTwoEquivFour
      (Matrix.blockDiagonal' (fun _ : Fin 2 ↦ halfGlue1LinearM)) = glue2LinearM := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoByTwoEquivFour, halfGlue1LinearM, glue2LinearM_def]
  have hMP_eq : Matrix.reindex oneByFourEquivFour oneByFourEquivFour
      (Matrix.blockDiagonal' (fun _ : Fin 1 ↦ glue2LinearM)) = glue2LinearM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [oneByFourEquivFour, glue2LinearM_def]
  have hcompM : ∀ _ : Fin 2, IsScaledHCompatibleProjection (1 / 2 : ℝ)
      (Matrix.diagonal refTrapWeights) halfGlue1LinearM halfTrap2Pf2g halfTrap2Pg2f := fun _ ↦ by
    rw [isScaledHCompatibleProjection_iff]; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      refTrapWeights_def, halfGlue1LinearM, halfTrap2Pg2f, halfTrap2Pf2g, Matrix.diagonal_apply,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  have hcompP : ∀ _ : Fin 1, IsScaledHCompatibleProjection (1 : ℝ)
      (Matrix.diagonal ![1 / 2, 1, 1 / 2]) glue2LinearM trap3Pf2g trap3Pg2f := fun _ ↦ by
    rw [isScaledHCompatibleProjection_one_iff]
    have ht := isHCompatibleProjection_trap3; rwa [trap3H_def] at ht
  exact sbpEdgeDissipation_manyToMany_add_nonpos twoByTwoEquivFour oneByFourEquivFour
    posDef_glue2LinearM hα hZ hMM_eq hMP_eq (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
    hsJM hsJP hcompM hcompP pM vM pP vP

end ManyToManyInterfaces
end Papers.arxiv_1410_5746
