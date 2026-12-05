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

public import Papers.arxiv_1410_5746.NonconformingCoupling
public import Papers.arxiv_1410_5746.BenchmarkSpectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear Triangular Discontinuous Galerkin Coupling with SBP-SAT Methods

Formalization of Section 4.2 (Sections 4.2.1--4.2.2) and joint curved sinusoidal interface
witnesses from Jeremy E. Kozdon and Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order
Finite Difference Methods* (`arXiv:1410.5746v2`):

1. **Curvilinear triangular DG discretization and single-element dissipation** (Section 4.2,
   Lemma 4.3, Eqs. (4.31)--(4.32)): cubature mass/metric matrices `dgMassMatrix`,
   `dgMetricMatrix`, edge traces `dgEdgeNormalVel`, `dgEdgePres`, skew-symmetric loads `dgVelLoad`,
   `dgPresLoad`, explicit ODE RHSs `dgAcousticVelRHS`, `dgAcousticPresRHS`, element energy
   `dgElementEnergy`, edge dissipation `dgEdgeDissipation`, and algebraic/differential energy-rate
   decompositions.
2. **Exterior boundary and DG-to-DG interior numerical fluxes** (Section 4.2.1, Lemmas 4.4--4.5):
   zero-pressure exterior boundary dissipation and conforming DG-to-DG interior dissipation.
3. **SBP-to-DG interface coupling and hybrid ODE stability** (Section 4.2.2, Corollary 4.6):
   `dgInterfaceFraction`, DG nonconforming fluxes `dgNonconFluxP`/`dgNonconFluxV`, zero-error
   equivalence and conforming recovery, single-cell reduction `dgEdgeDissipation_dgNonconFlux`,
   multicell coupling (`manyDgNonconFluxP`/`V`, `sbpDgCoupling_dissipation_add*`), and end-to-end
   hybrid SBP-DG ODE stability (`hasDerivAt_hybridSbpDgEnergy_nonpos`).
4. **Curved sinusoidal interface non-vacuity witnesses**: curved-geometry stability and strict
   dissipation witnesses for 1-to-1 SBP, 2-to-1 T-intersection SBP, and 1-to-2 SBP-DG coupling
   with exact 2-point Gauss--Legendre cubature (`dgGauss2Pg2f`, `dgGauss2Pf2g`).

## Main declarations

- `Papers.arxiv_1410_5746`: `dgMassMatrix`, `dgMetricMatrix`, `isSymm_dgMassMatrix`,
  `isSymm_dgMetricMatrix`, `posDef_dgMassMatrix`, `dgEdgeNormalVel`, `dgEdgePres`, `dgVelLoad`,
  `dgPresLoad`, `dgAcousticVelRHS`, `dgAcousticPresRHS`, `dgConsmon_iff_eq_dgAcousticVelRHS`,
  `dgHookes_iff_eq_dgAcousticPresRHS`, `dgElementEnergy`, `dgElementEnergy_nonneg`,
  `dgElementEnergy_pos`, `dgEdgeDissipation`, `dgEdgeDissipation_eq_sbpEdgeDissipation`,
  `dgEdgeDissipation_eq_weightedEdgeDissipation`, `dgElementEnergyRate`,
  `dgElementEnergyRate_eq_sum_dgEdgeDissipation`, `hasDerivAt_dgElementEnergy`,
  `dgEdgeDissipation_exterior`, `dgEdgeDissipation_exterior_nonpos`,
  `dgEdgeDissipation_exterior_zero`, `conformingFluxV_sub_eq`, `dgEdgeDissipation_interior_add`,
  `dgEdgeDissipation_interior_add_nonpos`, `dgEdgeDissipation_interior_add_zero`,
  `dgInterfaceFraction`, `dgInterfaceFraction_pos`, `dgNonconFluxP`, `dgNonconFluxV`,
  `dgNonconFluxV_sub`, `dgNonconFluxP_eq_scaledNonconTargetState`,
  `dgNonconFluxV_eq_scaledNonconTargetState`, `dgNonconFluxP_id_eq_conformingFluxP`,
  `dgNonconFluxV_id_eq_conformingFluxV`, `dgEdgeDissipation_dgNonconFlux`, `manyDgNonconFluxP`,
  `manyDgNonconFluxV`, `dgEdgeDissipation_manyToMany_sum`, `sbpDgCoupling_dissipation_add`,
  `sbpDgCoupling_dissipation_add_nonpos`, `sbpDgCoupling_dissipation_add_zero`,
  `oneBlockGlueEquiv`, `hasDerivAt_hybridSbpDgEnergy_nonpos`, `dgGauss2Pg2f`, `dgGauss2Pf2g`,
  `dgGauss2Pg2f_mul_dgGauss2Pf2g`, `isScaledHCompatibleProjection_dgGauss2`,
  `sinusoidal_nonconforming_stability_witness`, `sinusoidal_twoToOne_stability_witness`,
  `sinusoidal_sbpDg_stability_witness`

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v2`):
  - Section 4.2 (Eqs. (4.25)--(4.30), Lemma 4.3, Eqs. (4.31)--(4.32), lines 1452--1577):
    `dgMassMatrix`, `dgMetricMatrix`, `isSymm_dgMassMatrix`, `isSymm_dgMetricMatrix`,
    `posDef_dgMassMatrix`, `dgEdgeNormalVel`, `dgEdgePres`, `dgVelLoad`, `dgPresLoad`,
    `dgAcousticVelRHS`, `dgAcousticPresRHS`, `dgConsmon_iff_eq_dgAcousticVelRHS`,
    `dgHookes_iff_eq_dgAcousticPresRHS`, `dgElementEnergy`, `dgElementEnergy_nonneg`,
    `dgElementEnergy_pos`, `dgEdgeDissipation`, `dgEdgeDissipation_eq_sbpEdgeDissipation`,
    `dgEdgeDissipation_eq_weightedEdgeDissipation`, `dgElementEnergyRate`,
    `dgElementEnergyRate_eq_sum_dgEdgeDissipation`, `hasDerivAt_dgElementEnergy`.
  - Section 4.2.1 (Eqs. (4.34)--(4.36), Lemmas 4.4--4.5, Eqs. (4.37)--(4.38), lines 1578--1646):
    `dgEdgeDissipation_exterior`, `dgEdgeDissipation_exterior_nonpos`,
    `dgEdgeDissipation_exterior_zero`, `conformingFluxV_sub_eq`, `dgEdgeDissipation_interior_add`,
    `dgEdgeDissipation_interior_add_nonpos`, `dgEdgeDissipation_interior_add_zero`.
  - Section 4.2.2 (Eqs. (4.41)--(4.42), Eq. (4.44), Corollary 4.6, lines 1648--1746):
    `dgInterfaceFraction`, `dgInterfaceFraction_pos`, `dgNonconFluxP`, `dgNonconFluxV`,
    `dgNonconFluxV_sub`, `dgNonconFluxP_eq_scaledNonconTargetState`,
    `dgNonconFluxV_eq_scaledNonconTargetState`, `dgNonconFluxP_id_eq_conformingFluxP`,
    `dgNonconFluxV_id_eq_conformingFluxV`, `dgEdgeDissipation_dgNonconFlux`, `manyDgNonconFluxP`,
    `manyDgNonconFluxV`, `dgEdgeDissipation_manyToMany_sum`, `sbpDgCoupling_dissipation_add`,
    `sbpDgCoupling_dissipation_add_nonpos`, `sbpDgCoupling_dissipation_add_zero`,
    `hasDerivAt_hybridSbpDgEnergy_nonpos`.
  - Sections 4, 4.1, 4.2.2, 5.1--5.2: `dgGauss2Pg2f`, `dgGauss2Pf2g`,
    `dgGauss2Pg2f_mul_dgGauss2Pf2g`, `isScaledHCompatibleProjection_dgGauss2`,
    `sinusoidal_nonconforming_stability_witness`, `sinusoidal_twoToOne_stability_witness`,
    `sinusoidal_sbpDg_stability_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Curvilinear Triangular DG Discretization and Single-Element Dissipation -/

section SingleElementDG
variable {nVol nCub nE nEC : ℕ}

/-- Elemental cubature mass matrix $\mathbf{M}_J = \mathbf{P}_c^T \mathbf{\Omega}_c \mathbf{J}
\mathbf{P}_c$. -/
def dgMassMatrix (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J : Fin nCub → ℝ) :
    Matrix (Fin nVol) (Fin nVol) ℝ := Pcᵀ * Matrix.diagonal Ωc * Matrix.diagonal J * Pc

/-- Elemental cubature metric matrix $\mathbf{M}_{ij} = \mathbf{P}_c^T \mathbf{\Omega}_c
\mathbf{J} \mathrm{diag}(\partial \xi_i / \partial x_j) \mathbf{P}_c$. -/
def dgMetricMatrix (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J ξx : Fin nCub → ℝ) :
    Matrix (Fin nVol) (Fin nVol) ℝ :=
  Pcᵀ * Matrix.diagonal Ωc * Matrix.diagonal J * Matrix.diagonal ξx * Pc

theorem dgMassMatrix_def (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J : Fin nCub → ℝ) :
    dgMassMatrix Pc Ωc J = Pcᵀ * Matrix.diagonal Ωc * Matrix.diagonal J * Pc := rfl
theorem dgMetricMatrix_def (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J ξx : Fin nCub → ℝ) :
    dgMetricMatrix Pc Ωc J ξx =
      Pcᵀ * Matrix.diagonal Ωc * Matrix.diagonal J * Matrix.diagonal ξx * Pc := rfl

private theorem dgMassMatrix_eq_diag (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J : Fin nCub → ℝ) :
    dgMassMatrix Pc Ωc J = Pcᵀ * Matrix.diagonal (fun q ↦ Ωc q * J q) * Pc := by
  rw [dgMassMatrix_def, Matrix.mul_assoc Pcᵀ, Matrix.diagonal_mul_diagonal]
private theorem dgMetricMatrix_eq_diag (Pc : Matrix (Fin nCub) (Fin nVol) ℝ)
    (Ωc J ξx : Fin nCub → ℝ) :
    dgMetricMatrix Pc Ωc J ξx = Pcᵀ * Matrix.diagonal (fun q ↦ Ωc q * J q * ξx q) * Pc := by
  rw [dgMetricMatrix_def, Matrix.mul_assoc Pcᵀ, Matrix.diagonal_mul_diagonal,
    Matrix.mul_assoc Pcᵀ, Matrix.diagonal_mul_diagonal]

/-- Symmetry of the elemental DG cubature mass matrix `dgMassMatrix`. -/
theorem isSymm_dgMassMatrix (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J : Fin nCub → ℝ) :
    (dgMassMatrix Pc Ωc J).IsSymm := by
  rw [dgMassMatrix_eq_diag, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetry of the elemental DG cubature metric matrix `dgMetricMatrix`. -/
theorem isSymm_dgMetricMatrix (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J ξx : Fin nCub → ℝ) :
    (dgMetricMatrix Pc Ωc J ξx).IsSymm := by
  rw [dgMetricMatrix_eq_diag, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Positive definiteness of `dgMassMatrix` when $\Omega_{c,q} > 0$, $J_q > 0$, and
`Function.Injective Pc.mulVec`. -/
theorem posDef_dgMassMatrix {Pc : Matrix (Fin nCub) (Fin nVol) ℝ} {Ωc J : Fin nCub → ℝ}
    (hΩ : ∀ q, 0 < Ωc q) (hJ : ∀ q, 0 < J q) (hPc : Function.Injective Pc.mulVec) :
    (dgMassMatrix Pc Ωc J).PosDef := by
  have hHerm : (dgMassMatrix Pc Ωc J).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_dgMassMatrix Pc Ωc J)
  have hD : (Matrix.diagonal (fun q ↦ Ωc q * J q)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun q ↦ mul_pos (hΩ q) (hJ q)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial]
  rw [dgMassMatrix_eq_diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  have hPx : Pc *ᵥ x ≠ 0 := fun h0 ↦ hx (hPc (h0.trans (Matrix.mulVec_zero Pc).symm))
  simpa using hD.dotProduct_mulVec_pos hPx

/-- Normal velocity along a DG element edge at cubature points:
$\mathbf{v}_K^- = \mathbf{n}_{1K} \mathbf{P}_{bc} \mathbf{L}_K \mathbf{v}_1 +
\mathbf{n}_{2K} \mathbf{P}_{bc} \mathbf{L}_K \mathbf{v}_2$. -/
def dgEdgeNormalVel (L : Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Matrix (Fin nEC) (Fin nE) ℝ)
    (n₁ n₂ : Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) : Fin nEC → ℝ :=
  Matrix.diagonal n₁ *ᵥ (Pbc *ᵥ (L *ᵥ v₁)) + Matrix.diagonal n₂ *ᵥ (Pbc *ᵥ (L *ᵥ v₂))

/-- Pressure trace along a DG element edge at cubature points:
$\mathbf{p}_K^- = \mathbf{P}_{bc} \mathbf{L}_K \mathbf{p}$. -/
def dgEdgePres (L : Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Matrix (Fin nEC) (Fin nE) ℝ)
    (p : Fin nVol → ℝ) : Fin nEC → ℝ := Pbc *ᵥ (L *ᵥ p)

theorem dgEdgeNormalVel_def (L : Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Matrix (Fin nEC) (Fin nE) ℝ)
    (n₁ n₂ : Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) :
    dgEdgeNormalVel L Pbc n₁ n₂ v₁ v₂ =
      Matrix.diagonal n₁ *ᵥ (Pbc *ᵥ (L *ᵥ v₁)) + Matrix.diagonal n₂ *ᵥ (Pbc *ᵥ (L *ᵥ v₂)) := rfl
theorem dgEdgePres_def (L : Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Matrix (Fin nEC) (Fin nE) ℝ)
    (p : Fin nVol → ℝ) : dgEdgePres L Pbc p = Pbc *ᵥ (L *ᵥ p) := rfl
@[simp, grind =] theorem dgEdgeNormalVel_apply (L : Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Matrix (Fin nEC) (Fin nE) ℝ) (n₁ n₂ : Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ)
    (q : Fin nEC) : dgEdgeNormalVel L Pbc n₁ n₂ v₁ v₂ q =
      n₁ q * (Pbc *ᵥ (L *ᵥ v₁)) q + n₂ q * (Pbc *ᵥ (L *ᵥ v₂)) q := by
  rw [dgEdgeNormalVel_def, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
@[simp, grind =] theorem dgEdgeNormalVel_zero (L : Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Matrix (Fin nEC) (Fin nE) ℝ) (n₁ n₂ : Fin nEC → ℝ) :
    dgEdgeNormalVel L Pbc n₁ n₂ 0 0 = 0 := by simp [dgEdgeNormalVel_def]
@[simp, grind =] theorem dgEdgePres_apply (L : Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Matrix (Fin nEC) (Fin nE) ℝ) (p : Fin nVol → ℝ) (q : Fin nEC) :
    dgEdgePres L Pbc p q = (Pbc *ᵥ (L *ᵥ p)) q := rfl
@[simp, grind =] theorem dgEdgePres_zero (L : Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Matrix (Fin nEC) (Fin nE) ℝ) : dgEdgePres L Pbc 0 = 0 := by simp [dgEdgePres_def]

/-- Skew-symmetric semi-discrete DG momentum right-hand side on a 3-edge curved triangle. -/
def dgVelLoad (D₁ D₂ M₁i M₂i : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (ni Ωbc sJ : Fin 3 → Fin nEC → ℝ) (p : Fin nVol → ℝ) (pStar : Fin 3 → Fin nEC → ℝ) :
    Fin nVol → ℝ :=
  D₁ᵀ *ᵥ (M₁i *ᵥ p) + D₂ᵀ *ᵥ (M₂i *ᵥ p) - ∑ K : Fin 3, (L K)ᵀ *ᵥ ((Pbc K)ᵀ *ᵥ
    (Matrix.diagonal (ni K) *ᵥ ((Matrix.diagonal (Ωbc K) * Matrix.diagonal (sJ K)) *ᵥ pStar K)))

/-- Skew-symmetric semi-discrete DG Hooke's law right-hand side on a 3-edge curved triangle. -/
def dgPresLoad (lam : ℝ) (D₁ D₂ M₁₁ M₂₁ M₁₂ M₂₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (Ωbc sJ : Fin 3 → Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) (vM vStar : Fin 3 → Fin nEC → ℝ) :
    Fin nVol → ℝ :=
  -(lam • (M₁₁ *ᵥ (D₁ *ᵥ v₁) + M₂₁ *ᵥ (D₂ *ᵥ v₁) + M₁₂ *ᵥ (D₁ *ᵥ v₂) + M₂₂ *ᵥ (D₂ *ᵥ v₂))) -
    ∑ K : Fin 3, lam • ((L K)ᵀ *ᵥ ((Pbc K)ᵀ *ᵥ
      ((Matrix.diagonal (Ωbc K) * Matrix.diagonal (sJ K)) *ᵥ (vStar K - vM K))))

theorem dgVelLoad_def (D₁ D₂ M₁i M₂i : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (ni Ωbc sJ : Fin 3 → Fin nEC → ℝ) (p : Fin nVol → ℝ) (pStar : Fin 3 → Fin nEC → ℝ) :
    dgVelLoad D₁ D₂ M₁i M₂i L Pbc ni Ωbc sJ p pStar = D₁ᵀ *ᵥ (M₁i *ᵥ p) + D₂ᵀ *ᵥ (M₂i *ᵥ p) -
      ∑ K : Fin 3, (L K)ᵀ *ᵥ ((Pbc K)ᵀ *ᵥ (Matrix.diagonal (ni K) *ᵥ
        ((Matrix.diagonal (Ωbc K) * Matrix.diagonal (sJ K)) *ᵥ pStar K))) := rfl
theorem dgPresLoad_def (lam : ℝ) (D₁ D₂ M₁₁ M₂₁ M₁₂ M₂₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (Ωbc sJ : Fin 3 → Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) (vM vStar : Fin 3 → Fin nEC → ℝ) :
    dgPresLoad lam D₁ D₂ M₁₁ M₂₁ M₁₂ M₂₂ L Pbc Ωbc sJ v₁ v₂ vM vStar =
      -(lam • (M₁₁ *ᵥ (D₁ *ᵥ v₁) + M₂₁ *ᵥ (D₂ *ᵥ v₁) + M₁₂ *ᵥ (D₁ *ᵥ v₂) + M₂₂ *ᵥ (D₂ *ᵥ v₂))) -
        ∑ K : Fin 3, lam • ((L K)ᵀ *ᵥ ((Pbc K)ᵀ *ᵥ
          ((Matrix.diagonal (Ωbc K) * Matrix.diagonal (sJ K)) *ᵥ (vStar K - vM K)))) := rfl

/-- Explicit semi-discrete DG ODE right-hand side for velocity component $i$:
$\frac{1}{\rho} \mathbf{M}_J^{-1} \mathrm{dgVelLoad}_i$. -/
noncomputable def dgAcousticVelRHS (ρ : ℝ) (Pc : Matrix (Fin nCub) (Fin nVol) ℝ)
    (Ωc J ξ₁xᵢ ξ₂xᵢ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (ni Ωbc sJ : Fin 3 → Fin nEC → ℝ) (p : Fin nVol → ℝ) (pStar : Fin 3 → Fin nEC → ℝ) :
    Fin nVol → ℝ :=
  (1 / ρ) • ((dgMassMatrix Pc Ωc J)⁻¹ *ᵥ dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁xᵢ)
    (dgMetricMatrix Pc Ωc J ξ₂xᵢ) L Pbc ni Ωbc sJ p pStar)

/-- Explicit semi-discrete DG ODE right-hand side for pressure:
$\mathbf{M}_J^{-1} \mathrm{dgPresLoad}$. -/
noncomputable def dgAcousticPresRHS (lam : ℝ) (Pc : Matrix (Fin nCub) (Fin nVol) ℝ)
    (Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (Ωbc sJ : Fin 3 → Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) (vM vStar : Fin 3 → Fin nEC → ℝ) :
    Fin nVol → ℝ :=
  (dgMassMatrix Pc Ωc J)⁻¹ *ᵥ dgPresLoad lam D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
    (dgMetricMatrix Pc Ωc J ξ₂x₁) (dgMetricMatrix Pc Ωc J ξ₁x₂) (dgMetricMatrix Pc Ωc J ξ₂x₂)
    L Pbc Ωbc sJ v₁ v₂ vM vStar

theorem dgAcousticVelRHS_def (ρ : ℝ) (Pc : Matrix (Fin nCub) (Fin nVol) ℝ)
    (Ωc J ξ₁xᵢ ξ₂xᵢ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (ni Ωbc sJ : Fin 3 → Fin nEC → ℝ) (p : Fin nVol → ℝ) (pStar : Fin 3 → Fin nEC → ℝ) :
    dgAcousticVelRHS ρ Pc Ωc J ξ₁xᵢ ξ₂xᵢ D₁ D₂ L Pbc ni Ωbc sJ p pStar =
      (1 / ρ) • ((dgMassMatrix Pc Ωc J)⁻¹ *ᵥ dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁xᵢ)
        (dgMetricMatrix Pc Ωc J ξ₂xᵢ) L Pbc ni Ωbc sJ p pStar) := rfl
theorem dgAcousticPresRHS_def (lam : ℝ) (Pc : Matrix (Fin nCub) (Fin nVol) ℝ)
    (Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (Ωbc sJ : Fin 3 → Fin nEC → ℝ) (v₁ v₂ : Fin nVol → ℝ) (vM vStar : Fin 3 → Fin nEC → ℝ) :
    dgAcousticPresRHS lam Pc Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ D₁ D₂ L Pbc Ωbc sJ v₁ v₂ vM vStar =
      (dgMassMatrix Pc Ωc J)⁻¹ *ᵥ dgPresLoad lam D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
        (dgMetricMatrix Pc Ωc J ξ₂x₁) (dgMetricMatrix Pc Ωc J ξ₁x₂) (dgMetricMatrix Pc Ωc J ξ₂x₂)
        L Pbc Ωbc sJ v₁ v₂ vM vStar := rfl

/-- Equivalence between $\rho \mathbf{M}_J \mathbf{v}_i' = \mathrm{dgVelLoad}_i$ and
$\mathbf{v}_i' = \mathrm{dgAcousticVelRHS}$ when $\mathbf{M}_J > 0$ and $\rho \neq 0$. -/
theorem dgConsmon_iff_eq_dgAcousticVelRHS {ρ : ℝ} {Pc : Matrix (Fin nCub) (Fin nVol) ℝ}
    {Ωc J : Fin nCub → ℝ} (hMJ : (dgMassMatrix Pc Ωc J).PosDef) (hρ : ρ ≠ 0)
    (ξ₁xᵢ ξ₂xᵢ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (ni Ωbc sJ : Fin 3 → Fin nEC → ℝ) (vᵢ' p : Fin nVol → ℝ) (pStar : Fin 3 → Fin nEC → ℝ) :
    ρ • (dgMassMatrix Pc Ωc J *ᵥ vᵢ') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁xᵢ)
        (dgMetricMatrix Pc Ωc J ξ₂xᵢ) L Pbc ni Ωbc sJ p pStar ↔
      vᵢ' = dgAcousticVelRHS ρ Pc Ωc J ξ₁xᵢ ξ₂xᵢ D₁ D₂ L Pbc ni Ωbc sJ p pStar := by
  have hunit : IsUnit (dgMassMatrix Pc Ωc J).det := (Matrix.isUnit_iff_isUnit_det _).mp hMJ.isUnit
  constructor
  · intro h; rw [dgAcousticVelRHS_def, ← h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, smul_smul, one_div_mul_cancel hρ, one_smul]
  · intro h; rw [h, dgAcousticVelRHS_def, Matrix.mulVec_smul, smul_smul, mul_one_div_cancel hρ,
      one_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Equivalence between $\mathbf{M}_J \mathbf{p}' = \mathrm{dgPresLoad}$ and
$\mathbf{p}' = \mathrm{dgAcousticPresRHS}$ when $\mathbf{M}_J > 0$. -/
theorem dgHookes_iff_eq_dgAcousticPresRHS (lam : ℝ) {Pc : Matrix (Fin nCub) (Fin nVol) ℝ}
    {Ωc J : Fin nCub → ℝ} (hMJ : (dgMassMatrix Pc Ωc J).PosDef)
    (ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin nCub → ℝ) (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ) (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ)
    (Ωbc sJ : Fin 3 → Fin nEC → ℝ) (p' v₁ v₂ : Fin nVol → ℝ) (vM vStar : Fin 3 → Fin nEC → ℝ) :
    dgMassMatrix Pc Ωc J *ᵥ p' = dgPresLoad lam D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
        (dgMetricMatrix Pc Ωc J ξ₂x₁) (dgMetricMatrix Pc Ωc J ξ₁x₂) (dgMetricMatrix Pc Ωc J ξ₂x₂)
        L Pbc Ωbc sJ v₁ v₂ vM vStar ↔
      p' = dgAcousticPresRHS lam Pc Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ D₁ D₂ L Pbc Ωbc sJ v₁ v₂ vM vStar := by
  have hunit : IsUnit (dgMassMatrix Pc Ωc J).det := (Matrix.isUnit_iff_isUnit_det _).mp hMJ.isUnit
  constructor
  · intro h; rw [dgAcousticPresRHS_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  · intro h; rw [h, dgAcousticPresRHS_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]

/-- Discrete acoustic energy of a single DG element. -/
noncomputable def dgElementEnergy (ρ lam : ℝ) (MJ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (v₁ v₂ p : Fin nVol → ℝ) : ℝ :=
  (ρ / 2) * (v₁ ⬝ᵥ (MJ *ᵥ v₁)) + (ρ / 2) * (v₂ ⬝ᵥ (MJ *ᵥ v₂)) +
    (1 / (2 * lam)) * (p ⬝ᵥ (MJ *ᵥ p))
theorem dgElementEnergy_def (ρ lam : ℝ) (MJ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (v₁ v₂ p : Fin nVol → ℝ) : dgElementEnergy ρ lam MJ v₁ v₂ p =
      (ρ / 2) * (v₁ ⬝ᵥ (MJ *ᵥ v₁)) + (ρ / 2) * (v₂ ⬝ᵥ (MJ *ᵥ v₂)) +
        (1 / (2 * lam)) * (p ⬝ᵥ (MJ *ᵥ p)) := rfl

/-- Non-negativity of `dgElementEnergy` when $\mathbf{M}_J \ge 0$ and $\rho, \lambda \ge 0$. -/
theorem dgElementEnergy_nonneg {ρ lam : ℝ} {MJ : Matrix (Fin nVol) (Fin nVol) ℝ}
    (hMJ : MJ.PosSemidef) (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (v₁ v₂ p : Fin nVol → ℝ) :
    0 ≤ dgElementEnergy ρ lam MJ v₁ v₂ p := by
  have h1 : 0 ≤ v₁ ⬝ᵥ (MJ *ᵥ v₁) := by simpa using hMJ.dotProduct_mulVec_nonneg v₁
  have h2 : 0 ≤ v₂ ⬝ᵥ (MJ *ᵥ v₂) := by simpa using hMJ.dotProduct_mulVec_nonneg v₂
  have h3 : 0 ≤ p ⬝ᵥ (MJ *ᵥ p) := by simpa using hMJ.dotProduct_mulVec_nonneg p
  rw [dgElementEnergy_def]
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hρ zero_le_two) h1)
    (mul_nonneg (div_nonneg hρ zero_le_two) h2))
    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hlam)) h3)

/-- Strict positivity of `dgElementEnergy` when $\mathbf{M}_J > 0$, $\rho > 0$, $\lambda > 0$,
and at least one field $(\mathbf{v}_1, \mathbf{v}_2, \mathbf{p})$ is nonzero. -/
theorem dgElementEnergy_pos {ρ lam : ℝ} {MJ : Matrix (Fin nVol) (Fin nVol) ℝ} (hMJ : MJ.PosDef)
    (hρ : 0 < ρ) (hlam : 0 < lam) {v₁ v₂ p : Fin nVol → ℝ} (hne : v₁ ≠ 0 ∨ v₂ ≠ 0 ∨ p ≠ 0) :
    0 < dgElementEnergy ρ lam MJ v₁ v₂ p := by
  have h1 : 0 ≤ v₁ ⬝ᵥ (MJ *ᵥ v₁) := by simpa using hMJ.posSemidef.dotProduct_mulVec_nonneg v₁
  have h2 : 0 ≤ v₂ ⬝ᵥ (MJ *ᵥ v₂) := by simpa using hMJ.posSemidef.dotProduct_mulVec_nonneg v₂
  have h3 : 0 ≤ p ⬝ᵥ (MJ *ᵥ p) := by simpa using hMJ.posSemidef.dotProduct_mulVec_nonneg p
  have hc1 : 0 < ρ / 2 := div_pos hρ zero_lt_two
  have hc2 : 0 < 1 / (2 * lam) := div_pos zero_lt_one (mul_pos zero_lt_two hlam)
  rw [dgElementEnergy_def]
  rcases hne with hv₁ | hv₂ | hp
  · have hp1 : 0 < v₁ ⬝ᵥ (MJ *ᵥ v₁) := by simpa using hMJ.dotProduct_mulVec_pos hv₁
    nlinarith
  · have hp2 : 0 < v₂ ⬝ᵥ (MJ *ᵥ v₂) := by simpa using hMJ.dotProduct_mulVec_pos hv₂
    nlinarith
  · have hp3 : 0 < p ⬝ᵥ (MJ *ᵥ p) := by simpa using hMJ.dotProduct_mulVec_pos hp
    nlinarith

/-- Single-edge DG energy dissipation rate
$\mathcal{D}_K = -(\mathbf{v}_K^-)^T \mathbf{\Omega}_{bc} \mathbf{S}_{JK} \mathbf{p}_K^* -
(\mathbf{p}_K^-)^T \mathbf{\Omega}_{bc} \mathbf{S}_{JK} (\mathbf{v}_K^* - \mathbf{v}_K^-)$. -/
def dgEdgeDissipation (Ωbc sJ vM pM vStar pStar : Fin nEC → ℝ) : ℝ :=
  -(vM ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ pStar)) -
    pM ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ (vStar - vM))
theorem dgEdgeDissipation_def (Ωbc sJ vM pM vStar pStar : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM vStar pStar =
      -(vM ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ pStar)) -
        pM ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ (vStar - vM)) := rfl

/-- Equivalence between `dgEdgeDissipation` and `weightedEdgeDissipation` with weight
$\mathbf{\Omega}_{bc} \mathbf{S}_J$. -/
theorem dgEdgeDissipation_eq_weightedEdgeDissipation (Ωbc sJ vM pM vStar pStar : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM vStar pStar =
      weightedEdgeDissipation (Matrix.diagonal Ωbc * Matrix.diagonal sJ) vM pM vStar pStar := by
  let W := Matrix.diagonal Ωbc * Matrix.diagonal sJ
  have hWsym : W.IsSymm := by
    dsimp only [W]; rw [Matrix.diagonal_mul_diagonal]; exact Matrix.isSymm_diagonal _
  have h1 : pM ⬝ᵥ (W *ᵥ vStar) = vStar ⬝ᵥ (W *ᵥ pM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hWsym.eq]
  have h2 : pM ⬝ᵥ (W *ᵥ vM) = vM ⬝ᵥ (W *ᵥ pM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hWsym.eq]
  rw [dgEdgeDissipation_def, weightedEdgeDissipation_def]
  change -(vM ⬝ᵥ (W *ᵥ pStar)) - pM ⬝ᵥ (W *ᵥ (vStar - vM)) =
    -(vM ⬝ᵥ (W *ᵥ pStar)) + vM ⬝ᵥ (W *ᵥ pM) - vStar ⬝ᵥ (W *ᵥ pM)
  rw [Matrix.mulVec_sub, dotProduct_sub, h1, h2]; ring

/-- Equivalence between `dgEdgeDissipation` and `sbpEdgeDissipation`. -/
theorem dgEdgeDissipation_eq_sbpEdgeDissipation (Ωbc sJ vM pM vStar pStar : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM vStar pStar = sbpEdgeDissipation Ωbc sJ vM pM vStar pStar := by
  rw [dgEdgeDissipation_eq_weightedEdgeDissipation, sbpEdgeDissipation_def]

/-- Instantaneous discrete energy rate of a single DG element. -/
noncomputable def dgElementEnergyRate (ρ lam : ℝ) (MJ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (v₁ v₂ p v₁' v₂' p' : Fin nVol → ℝ) : ℝ :=
  ρ * (v₁ ⬝ᵥ (MJ *ᵥ v₁')) + ρ * (v₂ ⬝ᵥ (MJ *ᵥ v₂')) + (1 / lam) * (p ⬝ᵥ (MJ *ᵥ p'))
theorem dgElementEnergyRate_def (ρ lam : ℝ) (MJ : Matrix (Fin nVol) (Fin nVol) ℝ)
    (v₁ v₂ p v₁' v₂' p' : Fin nVol → ℝ) :
    dgElementEnergyRate ρ lam MJ v₁ v₂ p v₁' v₂' p' = ρ * (v₁ ⬝ᵥ (MJ *ᵥ v₁')) +
      ρ * (v₂ ⬝ᵥ (MJ *ᵥ v₂')) + (1 / lam) * (p ⬝ᵥ (MJ *ᵥ p')) := rfl

private theorem dotProduct_transpose_symm_mulVec {D M : Matrix (Fin nVol) (Fin nVol) ℝ}
    (hM : M.IsSymm) (v p : Fin nVol → ℝ) : v ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ p)) = p ⬝ᵥ (M *ᵥ (D *ᵥ v)) := by
  calc v ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ p)) = (M *ᵥ p) ⬝ᵥ (D *ᵥ v) := by
        rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = p ⬝ᵥ (M *ᵥ (D *ᵥ v)) := by rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hM.eq]

private theorem dotProduct_lift_mulVec (L : Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Matrix (Fin nEC) (Fin nE) ℝ) (u : Fin nVol → ℝ) (w : Fin nEC → ℝ) :
    u ⬝ᵥ (Lᵀ *ᵥ (Pbcᵀ *ᵥ w)) = (Pbc *ᵥ (L *ᵥ u)) ⬝ᵥ w := by
  calc u ⬝ᵥ (Lᵀ *ᵥ (Pbcᵀ *ᵥ w)) = (L *ᵥ u) ⬝ᵥ (Pbcᵀ *ᵥ w) := by
        rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = (Pbc *ᵥ (L *ᵥ u)) ⬝ᵥ w := by rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem hasDerivAt_dgQuadForm {MJ : Matrix (Fin nVol) (Fin nVol) ℝ} (hMJ : MJ.IsSymm)
    {u : ℝ → Fin nVol → ℝ} {u' : Fin nVol → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ (MJ *ᵥ u τ)) (2 * (u t ⬝ᵥ (MJ *ᵥ u'))) t := by
  have hcoord : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t := hasDerivAt_pi.mp hu
  have hmv : ∀ i, HasDerivAt (fun τ ↦ ∑ j, MJ i j * u τ j) (∑ j, MJ i j * u' j) t :=
    fun i ↦ HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (MJ i j)
  have hprod : HasDerivAt (fun τ ↦ ∑ i, u τ i * ∑ j, MJ i j * u τ j)
      (∑ i, (u' i * ∑ j, MJ i j * u t j + u t i * ∑ j, MJ i j * u' j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hmv i)
  have hval : (∑ i, (u' i * ∑ j, MJ i j * u t j + u t i * ∑ j, MJ i j * u' j)) =
      2 * (u t ⬝ᵥ (MJ *ᵥ u')) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i, u' i * ∑ j, MJ i j * u t j) = u' ⬝ᵥ (MJ *ᵥ u t) := rfl
    have h2 : (∑ i, u t i * ∑ j, MJ i j * u' j) = u t ⬝ᵥ (MJ *ᵥ u') := rfl
    have hsym : u' ⬝ᵥ (MJ *ᵥ u t) = u t ⬝ᵥ (MJ *ᵥ u') := by
      rw [← Matrix.dotProduct_transpose_mulVec, hMJ.eq]
    rw [h1, h2, hsym]; ring
  rwa [hval] at hprod

/-- Instantaneous algebraic energy-rate decomposition for a single curved triangular DG element:
all volume terms cancel identically by metric-matrix symmetry for any $\mathbf{D}_1, \mathbf{D}_2$
and $\lambda \neq 0$, leaving $\sum_{K : \mathrm{Fin}\,3} \mathcal{D}_K$. -/
theorem dgElementEnergyRate_eq_sum_dgEdgeDissipation {ρ lam : ℝ} (hlam : lam ≠ 0)
    (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin nCub → ℝ)
    (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ) (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ) (n₁ n₂ Ωbc sJ : Fin 3 → Fin nEC → ℝ)
    (v₁ v₂ p v₁' v₂' p' : Fin nVol → ℝ) (vStar pStar : Fin 3 → Fin nEC → ℝ)
    (hv₁_eq : ρ • (dgMassMatrix Pc Ωc J *ᵥ v₁') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
      (dgMetricMatrix Pc Ωc J ξ₂x₁) L Pbc n₁ Ωbc sJ p pStar)
    (hv₂_eq : ρ • (dgMassMatrix Pc Ωc J *ᵥ v₂') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₂)
      (dgMetricMatrix Pc Ωc J ξ₂x₂) L Pbc n₂ Ωbc sJ p pStar)
    (hp_eq : dgMassMatrix Pc Ωc J *ᵥ p' = dgPresLoad lam D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
      (dgMetricMatrix Pc Ωc J ξ₂x₁) (dgMetricMatrix Pc Ωc J ξ₁x₂) (dgMetricMatrix Pc Ωc J ξ₂x₂)
      L Pbc Ωbc sJ v₁ v₂ (fun K ↦ dgEdgeNormalVel (L K) (Pbc K) (n₁ K) (n₂ K) v₁ v₂) vStar) :
    dgElementEnergyRate ρ lam (dgMassMatrix Pc Ωc J) v₁ v₂ p v₁' v₂' p' =
      ∑ K : Fin 3, dgEdgeDissipation (Ωbc K) (sJ K)
        (dgEdgeNormalVel (L K) (Pbc K) (n₁ K) (n₂ K) v₁ v₂) (dgEdgePres (L K) (Pbc K) p)
        (vStar K) (pStar K) := by
  let W : Fin 3 → Matrix (Fin nEC) (Fin nEC) ℝ :=
    fun K ↦ Matrix.diagonal (Ωbc K) * Matrix.diagonal (sJ K)
  let vM : Fin 3 → Fin nEC → ℝ := fun K ↦ dgEdgeNormalVel (L K) (Pbc K) (n₁ K) (n₂ K) v₁ v₂
  have hvel (ξ₁xᵢ ξ₂xᵢ : Fin nCub → ℝ) (ni : Fin 3 → Fin nEC → ℝ) (u u' : Fin nVol → ℝ)
      (hu : ρ • (dgMassMatrix Pc Ωc J *ᵥ u') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁xᵢ)
        (dgMetricMatrix Pc Ωc J ξ₂xᵢ) L Pbc ni Ωbc sJ p pStar) :
      ρ * (u ⬝ᵥ (dgMassMatrix Pc Ωc J *ᵥ u')) =
        p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₁xᵢ *ᵥ (D₁ *ᵥ u)) +
          p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₂xᵢ *ᵥ (D₂ *ᵥ u)) -
          ∑ K : Fin 3, (Matrix.diagonal (ni K) *ᵥ (Pbc K *ᵥ (L K *ᵥ u))) ⬝ᵥ (W K *ᵥ pStar K) := by
    rw [← smul_eq_mul, ← dotProduct_smul, hu, dgVelLoad_def, dotProduct_sub, dotProduct_add,
      dotProduct_transpose_symm_mulVec (isSymm_dgMetricMatrix Pc Ωc J ξ₁xᵢ),
      dotProduct_transpose_symm_mulVec (isSymm_dgMetricMatrix Pc Ωc J ξ₂xᵢ), dotProduct_sum]
    congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [dotProduct_lift_mulVec, ← Matrix.dotProduct_transpose_mulVec,
      Matrix.diagonal_transpose, dotProduct_comm]
  have h1 := hvel ξ₁x₁ ξ₂x₁ n₁ v₁ v₁' hv₁_eq
  have h2 := hvel ξ₁x₂ ξ₂x₂ n₂ v₂ v₂' hv₂_eq
  have h3 : (1 / lam) * (p ⬝ᵥ (dgMassMatrix Pc Ωc J *ᵥ p')) =
      -(p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₁x₁ *ᵥ (D₁ *ᵥ v₁)) +
        p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₂x₁ *ᵥ (D₂ *ᵥ v₁)) +
        p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₁x₂ *ᵥ (D₁ *ᵥ v₂)) +
        p ⬝ᵥ (dgMetricMatrix Pc Ωc J ξ₂x₂ *ᵥ (D₂ *ᵥ v₂))) -
        ∑ K : Fin 3, dgEdgePres (L K) (Pbc K) p ⬝ᵥ (W K *ᵥ (vStar K - vM K)) := by
    rw [hp_eq, dgPresLoad_def, dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_sum, mul_sub, mul_neg, ← mul_assoc, one_div_mul_cancel hlam, one_mul,
      Finset.mul_sum]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hlam, one_mul]
    congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [dotProduct_lift_mulVec, ← dgEdgePres_def]
  rw [dgElementEnergyRate_def, h1, h2, h3]
  have hsum : -(∑ K : Fin 3, (Matrix.diagonal (n₁ K) *ᵥ (Pbc K *ᵥ (L K *ᵥ v₁))) ⬝ᵥ (W K *ᵥ pStar K))
      - (∑ K : Fin 3, (Matrix.diagonal (n₂ K) *ᵥ (Pbc K *ᵥ (L K *ᵥ v₂))) ⬝ᵥ (W K *ᵥ pStar K))
      - (∑ K : Fin 3, dgEdgePres (L K) (Pbc K) p ⬝ᵥ (W K *ᵥ (vStar K - vM K))) =
      ∑ K : Fin 3, dgEdgeDissipation (Ωbc K) (sJ K) (vM K) (dgEdgePres (L K) (Pbc K) p)
        (vStar K) (pStar K) := by
    simp only [dgEdgeDissipation_def, vM, dgEdgeNormalVel_def, add_dotProduct, W,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  linarith

/-- Single-element DG energy dissipation theorem: along any differentiable trajectory solving the
skew-symmetric semi-discrete DG equations with $\lambda \neq 0$, the time derivative of
`dgElementEnergy` equals $\sum_{K : \mathrm{Fin}\,3} \mathcal{D}_K$. -/
theorem hasDerivAt_dgElementEnergy {ρ lam : ℝ} (hlam : lam ≠ 0)
    (Pc : Matrix (Fin nCub) (Fin nVol) ℝ) (Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin nCub → ℝ)
    (D₁ D₂ : Matrix (Fin nVol) (Fin nVol) ℝ) (L : Fin 3 → Matrix (Fin nE) (Fin nVol) ℝ)
    (Pbc : Fin 3 → Matrix (Fin nEC) (Fin nE) ℝ) (n₁ n₂ Ωbc sJ : Fin 3 → Fin nEC → ℝ)
    {v₁ v₂ p : ℝ → Fin nVol → ℝ} {v₁' v₂' p' : Fin nVol → ℝ} {t : ℝ}
    (vStar pStar : Fin 3 → Fin nEC → ℝ)
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (hp : HasDerivAt p p' t)
    (hv₁_eq : ρ • (dgMassMatrix Pc Ωc J *ᵥ v₁') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
      (dgMetricMatrix Pc Ωc J ξ₂x₁) L Pbc n₁ Ωbc sJ (p t) pStar)
    (hv₂_eq : ρ • (dgMassMatrix Pc Ωc J *ᵥ v₂') = dgVelLoad D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₂)
      (dgMetricMatrix Pc Ωc J ξ₂x₂) L Pbc n₂ Ωbc sJ (p t) pStar)
    (hp_eq : dgMassMatrix Pc Ωc J *ᵥ p' = dgPresLoad lam D₁ D₂ (dgMetricMatrix Pc Ωc J ξ₁x₁)
      (dgMetricMatrix Pc Ωc J ξ₂x₁) (dgMetricMatrix Pc Ωc J ξ₁x₂) (dgMetricMatrix Pc Ωc J ξ₂x₂)
      L Pbc Ωbc sJ (v₁ t) (v₂ t)
      (fun K ↦ dgEdgeNormalVel (L K) (Pbc K) (n₁ K) (n₂ K) (v₁ t) (v₂ t)) vStar) :
    HasDerivAt (fun τ ↦ dgElementEnergy ρ lam (dgMassMatrix Pc Ωc J) (v₁ τ) (v₂ τ) (p τ))
      (∑ K : Fin 3, dgEdgeDissipation (Ωbc K) (sJ K)
        (dgEdgeNormalVel (L K) (Pbc K) (n₁ K) (n₂ K) (v₁ t) (v₂ t))
        (dgEdgePres (L K) (Pbc K) (p t)) (vStar K) (pStar K)) t := by
  have hsym := isSymm_dgMassMatrix Pc Ωc J
  have hd := (((hasDerivAt_dgQuadForm hsym hv₁).const_mul (ρ / 2)).add
    ((hasDerivAt_dgQuadForm hsym hv₂).const_mul (ρ / 2))).add
    ((hasDerivAt_dgQuadForm hsym hp).const_mul (1 / (2 * lam)))
  have hrate : (ρ / 2) * (2 * (v₁ t ⬝ᵥ (dgMassMatrix Pc Ωc J *ᵥ v₁'))) +
      (ρ / 2) * (2 * (v₂ t ⬝ᵥ (dgMassMatrix Pc Ωc J *ᵥ v₂'))) +
      (1 / (2 * lam)) * (2 * (p t ⬝ᵥ (dgMassMatrix Pc Ωc J *ᵥ p'))) =
      dgElementEnergyRate ρ lam (dgMassMatrix Pc Ωc J) (v₁ t) (v₂ t) (p t) v₁' v₂' p' := by
    rw [dgElementEnergyRate_def]; field_simp [hlam]
  rw [hrate, dgElementEnergyRate_eq_sum_dgEdgeDissipation hlam Pc Ωc J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂
    D₁ D₂ L Pbc n₁ n₂ Ωbc sJ (v₁ t) (v₂ t) (p t) v₁' v₂' p' vStar pStar hv₁_eq hv₂_eq hp_eq] at hd
  exact hd
end SingleElementDG

/-! ### 2. Exterior Boundary and DG-to-DG Interior Numerical Fluxes -/

section ExteriorAndInteriorDGFluxes
variable {nEC m : ℕ}

/-- Exterior zero-pressure boundary edge dissipation for a DG element. -/
theorem dgEdgeDissipation_exterior (Ωbc sJ : Fin nEC → ℝ) (α Z : ℝ) (vK pK : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vK pK (exteriorFluxV α Z vK pK) exteriorFluxP =
      -(α / Z) * (pK ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ pK)) := by
  rw [dgEdgeDissipation_eq_sbpEdgeDissipation, sbpEdgeDissipation_exterior]

/-- Non-positivity of exterior zero-pressure DG edge dissipation when $\alpha \ge 0$, $Z > 0$,
$\Omega_{bc,q} \ge 0$, and $S_{J,q} \ge 0$. -/
theorem dgEdgeDissipation_exterior_nonpos {Ωbc sJ : Fin nEC → ℝ} {α Z : ℝ} (hα : 0 ≤ α)
    (hZ : 0 < Z) (hΩ : ∀ q, 0 ≤ Ωbc q) (hsJ : ∀ q, 0 ≤ sJ q) (vK pK : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vK pK (exteriorFluxV α Z vK pK) exteriorFluxP ≤ 0 := by
  rw [dgEdgeDissipation_eq_sbpEdgeDissipation]
  exact sbpEdgeDissipation_exterior_nonpos hα hZ hΩ hsJ vK pK

/-- Central exterior boundary flux ($\alpha = 0$) conserves DG edge energy exactly. -/
@[simp, grind =] theorem dgEdgeDissipation_exterior_zero (Ωbc sJ : Fin nEC → ℝ) (Z : ℝ)
    (vK pK : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vK pK (exteriorFluxV 0 Z vK pK) exteriorFluxP = 0 := by
  rw [dgEdgeDissipation_eq_sbpEdgeDissipation, sbpEdgeDissipation_exterior_zero]

/-- Jump form of the conforming numerical normal-velocity flux:
$\mathbf{v}^* - \mathbf{v}^- = -\frac{1}{2}(\mathbf{v}^+ + \mathbf{v}^-) -
\frac{\alpha}{2 Z}(\mathbf{p}^+ - \mathbf{p}^-)$. -/
theorem conformingFluxV_sub_eq (α Z : ℝ) (pM pP vM vP : Fin m → ℝ) :
    conformingFluxV α Z pM pP vM vP - vM =
      -(1 / 2 : ℝ) • (vP + vM) - (α / (2 * Z)) • (pP - pM) := by
  ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, conformingFluxV_apply]
  ring

/-- Sum of energy dissipation rates on both sides of a conforming DG-to-DG interior edge. -/
theorem dgEdgeDissipation_interior_add (Ωbc sJ : Fin nEC → ℝ) (α Z : ℝ)
    (pM pP vM vP : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      dgEdgeDissipation Ωbc sJ vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) =
    -(α * Z / 2) * ((vM + vP) ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ (vM + vP))) -
      (α / (2 * Z)) * ((pM - pP) ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ (pM - pP))) := by
  rw [dgEdgeDissipation_eq_sbpEdgeDissipation, dgEdgeDissipation_eq_sbpEdgeDissipation,
    sbpEdgeDissipation_conforming_add]

/-- Non-positivity of total conforming DG-to-DG interior edge dissipation when $\alpha \ge 0$,
$Z > 0$, $\Omega_{bc,q} \ge 0$, and $S_{J,q} \ge 0$. -/
theorem dgEdgeDissipation_interior_add_nonpos {Ωbc sJ : Fin nEC → ℝ} {α Z : ℝ} (hα : 0 ≤ α)
    (hZ : 0 < Z) (hΩ : ∀ q, 0 ≤ Ωbc q) (hsJ : ∀ q, 0 ≤ sJ q) (pM pP vM vP : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM
        (conformingFluxV α Z pM pP vM vP) (conformingFluxP α Z pM pP vM vP) +
      dgEdgeDissipation Ωbc sJ vP pP
        (conformingFluxV α Z pP pM vP vM) (conformingFluxP α Z pP pM vP vM) ≤ 0 := by
  rw [dgEdgeDissipation_eq_sbpEdgeDissipation, dgEdgeDissipation_eq_sbpEdgeDissipation]
  exact sbpEdgeDissipation_conforming_add_nonpos hα hZ hΩ hsJ pM pP vM vP

/-- Central conforming DG-to-DG interior flux ($\alpha = 0$) conserves interface energy exactly. -/
@[simp, grind =] theorem dgEdgeDissipation_interior_add_zero (Ωbc sJ : Fin nEC → ℝ) (Z : ℝ)
    (pM pP vM vP : Fin nEC → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM
        (conformingFluxV 0 Z pM pP vM vP) (conformingFluxP 0 Z pM pP vM vP) +
      dgEdgeDissipation Ωbc sJ vP pP
        (conformingFluxV 0 Z pP pM vP vM) (conformingFluxP 0 Z pP pM vP vM) = 0 := by
  rw [dgEdgeDissipation_interior_add]; simp
end ExteriorAndInteriorDGFluxes

/-! ### 3. SBP-to-DG Interface Coupling and Hybrid ODE Stability -/

section SBPDGCoupling

/-- Glue-grid interface length fraction $\Delta^- = (\eta_2 - \eta_1) / \gamma$. -/
noncomputable def dgInterfaceFraction (η₁ η₂ γ : ℝ) : ℝ := (η₂ - η₁) / γ
theorem dgInterfaceFraction_def (η₁ η₂ γ : ℝ) :
    dgInterfaceFraction η₁ η₂ γ = (η₂ - η₁) / γ := rfl
@[simp, grind =] theorem dgInterfaceFraction_apply (η₁ η₂ γ : ℝ) :
    dgInterfaceFraction η₁ η₂ γ = (η₂ - η₁) / γ := rfl
/-- Positivity of `dgInterfaceFraction η₁ η₂ γ` when $\eta_1 < \eta_2$ and $\gamma > 0$. -/
theorem dgInterfaceFraction_pos {η₁ η₂ γ : ℝ} (hη : η₁ < η₂) (hγ : 0 < γ) :
    0 < dgInterfaceFraction η₁ η₂ γ := div_pos (sub_pos.mpr hη) hγ

section SingleCellDGNonconFlux
variable {nEC m : ℕ}

/-- Nonconforming DG numerical pressure flux
$\mathbf{p}^* = (\mathbf{S}_J^- / \Delta^-)^{-1/2} \mathbf{P}_{g2f}^- \bar{\mathbf{p}}^*$. -/
noncomputable def dgNonconFluxP (Δ : ℝ) (Pg2f : Matrix (Fin nEC) (Fin m) ℝ) (sJ : Fin nEC → ℝ)
    (pBarStar : Fin m → ℝ) : Fin nEC → ℝ :=
  diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ pBarStar)

/-- Nonconforming DG numerical normal-velocity flux
$\mathbf{v}^* = \mathbf{v}^- + (\mathbf{S}_J^- / \Delta^-)^{-1/2} \mathbf{P}_{g2f}^-
(\bar{\mathbf{v}}^* - \bar{\mathbf{v}}^-)$. -/
noncomputable def dgNonconFluxV (Δ : ℝ) (Pg2f : Matrix (Fin nEC) (Fin m) ℝ) (sJ vM : Fin nEC → ℝ)
    (vBarM vBarStar : Fin m → ℝ) : Fin nEC → ℝ :=
  vM + diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ (vBarStar - vBarM))

theorem dgNonconFluxP_def (Δ : ℝ) (Pg2f : Matrix (Fin nEC) (Fin m) ℝ) (sJ : Fin nEC → ℝ)
    (pBarStar : Fin m → ℝ) :
    dgNonconFluxP Δ Pg2f sJ pBarStar = diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ pBarStar) := rfl
theorem dgNonconFluxV_def (Δ : ℝ) (Pg2f : Matrix (Fin nEC) (Fin m) ℝ) (sJ vM : Fin nEC → ℝ)
    (vBarM vBarStar : Fin m → ℝ) : dgNonconFluxV Δ Pg2f sJ vM vBarM vBarStar =
      vM + diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ (vBarStar - vBarM)) := rfl
@[simp, grind =] theorem dgNonconFluxV_sub (Δ : ℝ) (Pg2f : Matrix (Fin nEC) (Fin m) ℝ)
    (sJ vM : Fin nEC → ℝ) (vBarM vBarStar : Fin m → ℝ) :
    dgNonconFluxV Δ Pg2f sJ vM vBarM vBarStar - vM =
      diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ (vBarStar - vBarM)) := by
  rw [dgNonconFluxV_def, add_sub_cancel_left]

/-- Under zero round-trip projection error ($\mathbf{P}_{g2f} \mathbf{P}_{f2g} = \mathbf{I}$),
$\Delta > 0$, and $S_{J,i} > 0$, `dgNonconFluxP` coincides with `scaledNonconTargetState`. -/
theorem dgNonconFluxP_eq_scaledNonconTargetState {Δ : ℝ} {Pf2g : Matrix (Fin m) (Fin nEC) ℝ}
    {Pg2f : Matrix (Fin nEC) (Fin m) ℝ} {sJ : Fin nEC → ℝ} (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hproj : Pg2f * Pf2g = 1) (pM : Fin nEC → ℝ) (pBarStar : Fin m → ℝ) :
    dgNonconFluxP Δ Pg2f sJ pBarStar =
      scaledNonconTargetState Δ Pg2f sJ pM (scaledGlueProjState Δ Pf2g sJ pM) pBarStar := by
  have hexact : Pg2f *ᵥ scaledGlueProjState Δ Pf2g sJ pM = diagSqrt (fun i ↦ sJ i / Δ) *ᵥ pM := by
    rw [scaledGlueProjState_def, glueProjState_def, Matrix.mulVec_mulVec, hproj, Matrix.one_mulVec]
  rw [dgNonconFluxP_def, scaledNonconTargetState_of_proj_eq hΔ hsJ hexact]

/-- Under zero round-trip projection error ($\mathbf{P}_{g2f} \mathbf{P}_{f2g} = \mathbf{I}$),
$\Delta > 0$, and $S_{J,i} > 0$, `dgNonconFluxV` coincides with `scaledNonconTargetState`. -/
theorem dgNonconFluxV_eq_scaledNonconTargetState {Δ : ℝ} {Pf2g : Matrix (Fin m) (Fin nEC) ℝ}
    {Pg2f : Matrix (Fin nEC) (Fin m) ℝ} {sJ : Fin nEC → ℝ} (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hproj : Pg2f * Pf2g = 1) (vM : Fin nEC → ℝ) (vBarStar : Fin m → ℝ) :
    dgNonconFluxV Δ Pg2f sJ vM (scaledGlueProjState Δ Pf2g sJ vM) vBarStar =
      scaledNonconTargetState Δ Pg2f sJ vM (scaledGlueProjState Δ Pf2g sJ vM) vBarStar := by
  have hexact : Pg2f *ᵥ scaledGlueProjState Δ Pf2g sJ vM = diagSqrt (fun i ↦ sJ i / Δ) *ᵥ vM := by
    rw [scaledGlueProjState_def, glueProjState_def, Matrix.mulVec_mulVec, hproj, Matrix.one_mulVec]
  have hsub := scaledNonconTargetState_sub_of_proj_eq hΔ hsJ hexact vBarStar
  rw [dgNonconFluxV_def, ← hsub, add_sub_cancel]

/-- Conforming DG-to-DG recovery for `dgNonconFluxP` when $\Delta = 1$,
$\mathbf{P}_{f2g} = \mathbf{P}_{g2f} = \mathbf{I}$, and $S_J^- = S_J^+ > 0$. -/
theorem dgNonconFluxP_id_eq_conformingFluxP (α Z : ℝ) {sJ : Fin nEC → ℝ} (hsJ : ∀ i, 0 < sJ i)
    (pM vM pP vP : Fin nEC → ℝ) :
    dgNonconFluxP 1 (1 : Matrix (Fin nEC) (Fin nEC) ℝ) sJ
      (conformingFluxP α Z (scaledGlueProjState 1 1 sJ pM) (scaledGlueProjState 1 1 sJ pP)
        (scaledGlueProjState 1 1 sJ vM) (scaledGlueProjState 1 1 sJ vP)) =
      conformingFluxP α Z pM pP vM vP := by
  rw [dgNonconFluxP_eq_scaledNonconTargetState zero_lt_one hsJ (Matrix.one_mul 1) pM,
    scaledNonconTargetState_one, scaledGlueProjState_one, scaledGlueProjState_one,
    scaledGlueProjState_one, scaledGlueProjState_one, ← nonconFluxP_def,
    nonconFluxP_id_eq_conformingFluxP α Z hsJ]

/-- Conforming DG-to-DG recovery for `dgNonconFluxV` when $\Delta = 1$,
$\mathbf{P}_{f2g} = \mathbf{P}_{g2f} = \mathbf{I}$, and $S_J^- = S_J^+ > 0$. -/
theorem dgNonconFluxV_id_eq_conformingFluxV (α Z : ℝ) {sJ : Fin nEC → ℝ} (hsJ : ∀ i, 0 < sJ i)
    (pM vM pP vP : Fin nEC → ℝ) :
    dgNonconFluxV 1 (1 : Matrix (Fin nEC) (Fin nEC) ℝ) sJ vM (scaledGlueProjState 1 1 sJ vM)
      (conformingFluxV α Z (scaledGlueProjState 1 1 sJ pM) (scaledGlueProjState 1 1 sJ pP)
        (scaledGlueProjState 1 1 sJ vM) (scaledGlueProjState 1 1 sJ vP)) =
      conformingFluxV α Z pM pP vM vP := by
  rw [dgNonconFluxV_eq_scaledNonconTargetState zero_lt_one hsJ (Matrix.one_mul 1) vM,
    scaledNonconTargetState_one, scaledGlueProjState_one, scaledGlueProjState_one,
    scaledGlueProjState_one, scaledGlueProjState_one, ← nonconFluxV_def,
    nonconFluxV_id_eq_conformingFluxV α Z hsJ]

/-- Single-DG-cell scaled dissipation reduction under symmetric $\mathbf{M}^{(k)}$, $\Delta > 0$,
$S_{J,i} > 0$, and $\Delta \mathbf{P}_{g2f}^T \mathbf{\Omega}_{bc} = \mathbf{M}^{(k)}
\mathbf{P}_{f2g}$. -/
theorem dgEdgeDissipation_dgNonconFlux {Δ : ℝ} {Ωbc sJ : Fin nEC → ℝ}
    {Mk : Matrix (Fin m) (Fin m) ℝ} {Pf2g : Matrix (Fin m) (Fin nEC) ℝ}
    {Pg2f : Matrix (Fin nEC) (Fin m) ℝ} (hMsym : Mk.IsSymm) (hΔ : 0 < Δ) (hsJ : ∀ i, 0 < sJ i)
    (hcomp : IsScaledHCompatibleProjection Δ (Matrix.diagonal Ωbc) Mk Pf2g Pg2f)
    (vM pM : Fin nEC → ℝ) (vBarStar pBarStar : Fin m → ℝ) :
    dgEdgeDissipation Ωbc sJ vM pM
      (dgNonconFluxV Δ Pg2f sJ vM (scaledGlueProjState Δ Pf2g sJ vM) vBarStar)
      (dgNonconFluxP Δ Pg2f sJ pBarStar) =
    weightedEdgeDissipation Mk (scaledGlueProjState Δ Pf2g sJ vM)
      (scaledGlueProjState Δ Pf2g sJ pM) vBarStar pBarStar := by
  have hsJΔ : ∀ i, 0 < sJ i / Δ := fun i ↦ div_pos (hsJ i) hΔ
  have hdiag_sJ : Matrix.diagonal sJ = Δ • Matrix.diagonal (fun i ↦ sJ i / Δ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, mul_div_cancel₀ _ hΔ.ne']
  have hcomm : Matrix.diagonal Ωbc * diagSqrt (fun i ↦ sJ i / Δ) =
      diagSqrt (fun i ↦ sJ i / Δ) * Matrix.diagonal Ωbc := by
    rw [diagSqrt_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have hmat : Matrix.diagonal Ωbc * Matrix.diagonal sJ * diagInvSqrt (fun i ↦ sJ i / Δ) * Pg2f =
      diagSqrt (fun i ↦ sJ i / Δ) * Pf2gᵀ * Mk := by
    calc Matrix.diagonal Ωbc * Matrix.diagonal sJ * diagInvSqrt (fun i ↦ sJ i / Δ) * Pg2f
          = Δ • (Matrix.diagonal Ωbc * (Matrix.diagonal (fun i ↦ sJ i / Δ) *
              diagInvSqrt (fun i ↦ sJ i / Δ)) * Pg2f) := by
              rw [hdiag_sJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
                Matrix.mul_assoc (Matrix.diagonal Ωbc)]
      _ = diagSqrt (fun i ↦ sJ i / Δ) * (Δ • (Matrix.diagonal Ωbc * Pg2f)) := by
            rw [diagonal_mul_diagInvSqrt hsJΔ, hcomm, Matrix.mul_assoc, Matrix.mul_smul]
      _ = diagSqrt (fun i ↦ sJ i / Δ) * Pf2gᵀ * Mk := by
            rw [hcomp.smul_mul_eq_transpose_mul (Matrix.isSymm_diagonal Ωbc) hMsym,
              Matrix.mul_assoc]
  have hproj (u : Fin nEC → ℝ) (y : Fin m → ℝ) :
      u ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ
        (diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ y))) =
      scaledGlueProjState Δ Pf2g sJ u ⬝ᵥ (Mk *ᵥ y) := by
    calc u ⬝ᵥ ((Matrix.diagonal Ωbc * Matrix.diagonal sJ) *ᵥ
            (diagInvSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pg2f *ᵥ y)))
          = u ⬝ᵥ (diagSqrt (fun i ↦ sJ i / Δ) *ᵥ (Pf2gᵀ *ᵥ (Mk *ᵥ y))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec]
      _ = (diagSqrt (fun i ↦ sJ i / Δ) *ᵥ u) ⬝ᵥ (Pf2gᵀ *ᵥ (Mk *ᵥ y)) := by
            rw [← Matrix.dotProduct_transpose_mulVec, (isSymm_diagSqrt _).eq, dotProduct_comm]
      _ = scaledGlueProjState Δ Pf2g sJ u ⬝ᵥ (Mk *ᵥ y) := by
            rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm, ← glueProjState_def,
              ← scaledGlueProjState_def]
  have h1 : scaledGlueProjState Δ Pf2g sJ pM ⬝ᵥ (Mk *ᵥ vBarStar) =
      vBarStar ⬝ᵥ (Mk *ᵥ scaledGlueProjState Δ Pf2g sJ pM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hMsym.eq]
  have h2 : scaledGlueProjState Δ Pf2g sJ pM ⬝ᵥ (Mk *ᵥ scaledGlueProjState Δ Pf2g sJ vM) =
      scaledGlueProjState Δ Pf2g sJ vM ⬝ᵥ (Mk *ᵥ scaledGlueProjState Δ Pf2g sJ pM) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hMsym.eq]
  rw [dgEdgeDissipation_def, dgNonconFluxV_sub, dgNonconFluxP_def, hproj vM pBarStar,
    hproj pM (vBarStar - scaledGlueProjState Δ Pf2g sJ vM), weightedEdgeDissipation_def,
    Matrix.mulVec_sub, dotProduct_sub, h1, h2]; ring
end SingleCellDGNonconFlux

section ManyToManySBPDG
variable {nM nP : ℕ} {qM mM : Fin nM → ℕ} {qP mP : Fin nP → ℕ} {mg : ℕ}

/-- Per-cell nonconforming DG target pressure $\mathbf{p}^{*(k)}$ on a multicell interface. -/
noncomputable def manyDgNonconFluxP (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) : Fin (qM k) → ℝ :=
  dgNonconFluxP (ΔM k) (Pg2fM k) (sJM k)
    (sliceGlueVec eM (conformingFluxP α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
      (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
      (manyGlueProjState eP ΔP Pf2gP sJP vP)) k)

/-- Per-cell nonconforming DG target normal velocity $\mathbf{v}^{*(k)}$ on a multicell
interface. -/
noncomputable def manyDgNonconFluxV (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) : Fin (qM k) → ℝ :=
  dgNonconFluxV (ΔM k) (Pg2fM k) (sJM k) (vM k)
    (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (vM k))
    (sliceGlueVec eM (conformingFluxV α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
      (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
      (manyGlueProjState eP ΔP Pf2gP sJP vP)) k)

theorem manyDgNonconFluxP_def (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) :
    manyDgNonconFluxP α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k =
      dgNonconFluxP (ΔM k) (Pg2fM k) (sJM k)
        (sliceGlueVec eM (conformingFluxP α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
          (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
          (manyGlueProjState eP ΔP Pf2gP sJP vP)) k) := rfl
theorem manyDgNonconFluxV_def (α Z : ℝ) (eM : (Σ k : Fin nM, Fin (mM k)) ≃ Fin mg)
    (eP : (Σ l : Fin nP, Fin (mP l)) ≃ Fin mg) (ΔM : Fin nM → ℝ)
    (Pf2gM : ∀ k, Matrix (Fin (mM k)) (Fin (qM k)) ℝ)
    (Pg2fM : ∀ k, Matrix (Fin (qM k)) (Fin (mM k)) ℝ) (sJM pM vM : ∀ k, Fin (qM k) → ℝ)
    (ΔP : Fin nP → ℝ) (Pf2gP : ∀ l, Matrix (Fin (mP l)) (Fin (qP l)) ℝ)
    (sJP pP vP : ∀ l, Fin (qP l) → ℝ) (k : Fin nM) :
    manyDgNonconFluxV α Z eM eP ΔM Pf2gM Pg2fM sJM pM vM ΔP Pf2gP sJP pP vP k =
      dgNonconFluxV (ΔM k) (Pg2fM k) (sJM k) (vM k)
        (scaledGlueProjState (ΔM k) (Pf2gM k) (sJM k) (vM k))
        (sliceGlueVec eM (conformingFluxV α Z (manyGlueProjState eM ΔM Pf2gM sJM pM)
          (manyGlueProjState eP ΔP Pf2gP sJP pP) (manyGlueProjState eM ΔM Pf2gM sJM vM)
          (manyGlueProjState eP ΔP Pf2gP sJP vP)) k) := rfl

private theorem isSymm_block_of_reindex {nB : ℕ} {mB : Fin nB → ℕ}
    {e : (Σ k : Fin nB, Fin (mB k)) ≃ Fin mg} {MBlock : ∀ k, Matrix (Fin (mB k)) (Fin (mB k)) ℝ}
    {M : Matrix (Fin mg) (Fin mg) ℝ} (hMsym : M.IsSymm)
    (hM_eq : Matrix.reindex e e (Matrix.blockDiagonal' MBlock) = M) (k : Fin nB) :
    (MBlock k).IsSymm := by
  rw [Matrix.IsSymm]; ext i j
  have h1 : Mᵀ (e ⟨k, i⟩) (e ⟨k, j⟩) = M (e ⟨k, i⟩) (e ⟨k, j⟩) := by rw [hMsym.eq]
  simpa [← hM_eq] using h1

section SBPDGCouplingTheorems
variable {nSBP nDG : ℕ} {qSBP mSBP : Fin nSBP → ℕ} {qDG mDG : Fin nDG → ℕ}
  {ΔSBP : Fin nSBP → ℝ} {hSBP sJSBP : ∀ k, Fin (qSBP k) → ℝ}
  {MSBP : ∀ k, Matrix (Fin (mSBP k)) (Fin (mSBP k)) ℝ}
  {Pf2gSBP : ∀ k, Matrix (Fin (mSBP k)) (Fin (qSBP k)) ℝ}
  {Pg2fSBP : ∀ k, Matrix (Fin (qSBP k)) (Fin (mSBP k)) ℝ}
  {ΔDG : Fin nDG → ℝ} {Ωbc sJDG : ∀ l, Fin (qDG l) → ℝ}
  {MDG : ∀ l, Matrix (Fin (mDG l)) (Fin (mDG l)) ℝ}
  {Pf2gDG : ∀ l, Matrix (Fin (mDG l)) (Fin (qDG l)) ℝ}
  {Pg2fDG : ∀ l, Matrix (Fin (qDG l)) (Fin (mDG l)) ℝ} {M : Matrix (Fin mg) (Fin mg) ℝ}

/-- Total DG-side energy dissipation across `nDG` element edges reduces to
`weightedEdgeDissipation M` on the global glue grid. -/
theorem dgEdgeDissipation_manyToMany_sum (α Z : ℝ)
    (eDG : (Σ l : Fin nDG, Fin (mDG l)) ≃ Fin mg)
    (eSBP : (Σ k : Fin nSBP, Fin (mSBP k)) ≃ Fin mg)
    (ΔSBP : Fin nSBP → ℝ) (Pf2gSBP : ∀ k, Matrix (Fin (mSBP k)) (Fin (qSBP k)) ℝ)
    (sJSBP : ∀ k, Fin (qSBP k) → ℝ) (hMsym : M.IsSymm)
    (hMDG_eq : Matrix.reindex eDG eDG (Matrix.blockDiagonal' MDG) = M)
    (hΔDG : ∀ l, 0 < ΔDG l) (hsJDG : ∀ l q, 0 < sJDG l q)
    (hcompDG : ∀ l, IsScaledHCompatibleProjection (ΔDG l) (Matrix.diagonal (Ωbc l)) (MDG l)
      (Pf2gDG l) (Pg2fDG l)) (pDG vDG : ∀ l, Fin (qDG l) → ℝ) (pSBP vSBP : ∀ k, Fin (qSBP k) → ℝ) :
    let pBarDG := manyGlueProjState eDG ΔDG Pf2gDG sJDG pDG
    let pBarSBP := manyGlueProjState eSBP ΔSBP Pf2gSBP sJSBP pSBP
    let vBarDG := manyGlueProjState eDG ΔDG Pf2gDG sJDG vDG
    let vBarSBP := manyGlueProjState eSBP ΔSBP Pf2gSBP sJSBP vSBP
    ∑ l : Fin nDG, dgEdgeDissipation (Ωbc l) (sJDG l) (vDG l) (pDG l)
      (manyDgNonconFluxV α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
      (manyDgNonconFluxP α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
      = weightedEdgeDissipation M vBarDG pBarDG
          (conformingFluxV α Z pBarDG pBarSBP vBarDG vBarSBP)
          (conformingFluxP α Z pBarDG pBarSBP vBarDG vBarSBP) := by
  intro pBarDG pBarSBP vBarDG vBarSBP
  have hterm (l : Fin nDG) : dgEdgeDissipation (Ωbc l) (sJDG l) (vDG l) (pDG l)
      (manyDgNonconFluxV α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
      (manyDgNonconFluxP α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
      = weightedEdgeDissipation (MDG l) (scaledGlueProjState (ΔDG l) (Pf2gDG l) (sJDG l) (vDG l))
          (scaledGlueProjState (ΔDG l) (Pf2gDG l) (sJDG l) (pDG l))
          (sliceGlueVec eDG (conformingFluxV α Z pBarDG pBarSBP vBarDG vBarSBP) l)
          (sliceGlueVec eDG (conformingFluxP α Z pBarDG pBarSBP vBarDG vBarSBP) l) := by
    rw [manyDgNonconFluxV_def, manyDgNonconFluxP_def]
    exact dgEdgeDissipation_dgNonconFlux (isSymm_block_of_reindex hMsym hMDG_eq l)
      (hΔDG l) (hsJDG l) (hcompDG l) (vDG l) (pDG l) _ _
  simp_rw [hterm]; exact sum_weightedEdgeDissipation_blockDiagonal eDG hMDG_eq _ _ _ _

/-- Exact total interface energy dissipation rate coupling `nSBP` SBP blocks against `nDG` curved
DG element edges. -/
theorem sbpDgCoupling_dissipation_add (α Z : ℝ)
    (eSBP : (Σ k : Fin nSBP, Fin (mSBP k)) ≃ Fin mg) (eDG : (Σ l : Fin nDG, Fin (mDG l)) ≃ Fin mg)
    (hMsym : M.IsSymm) (hMSBP_eq : Matrix.reindex eSBP eSBP (Matrix.blockDiagonal' MSBP) = M)
    (hMDG_eq : Matrix.reindex eDG eDG (Matrix.blockDiagonal' MDG) = M)
    (hΔSBP : ∀ k, 0 < ΔSBP k) (hΔDG : ∀ l, 0 < ΔDG l)
    (hsJSBP : ∀ k i, 0 < sJSBP k i) (hsJDG : ∀ l q, 0 < sJDG l q)
    (hcompSBP : ∀ k, IsScaledHCompatibleProjection (ΔSBP k) (Matrix.diagonal (hSBP k)) (MSBP k)
      (Pf2gSBP k) (Pg2fSBP k))
    (hcompDG : ∀ l, IsScaledHCompatibleProjection (ΔDG l) (Matrix.diagonal (Ωbc l)) (MDG l)
      (Pf2gDG l) (Pg2fDG l)) (pSBP vSBP : ∀ k, Fin (qSBP k) → ℝ) (pDG vDG : ∀ l, Fin (qDG l) → ℝ) :
    let pBarSBP := manyGlueProjState eSBP ΔSBP Pf2gSBP sJSBP pSBP
    let pBarDG := manyGlueProjState eDG ΔDG Pf2gDG sJDG pDG
    let vBarSBP := manyGlueProjState eSBP ΔSBP Pf2gSBP sJSBP vSBP
    let vBarDG := manyGlueProjState eDG ΔDG Pf2gDG sJDG vDG
    (∑ k : Fin nSBP, sbpEdgeDissipation (hSBP k) (sJSBP k) (vSBP k) (pSBP k)
        (manyNonconFluxV α Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)
        (manyNonconFluxP α Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)) +
      (∑ l : Fin nDG, dgEdgeDissipation (Ωbc l) (sJDG l) (vDG l) (pDG l)
        (manyDgNonconFluxV α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
        (manyDgNonconFluxP α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)) =
    -(α * Z / 2) * ((vBarSBP + vBarDG) ⬝ᵥ (M *ᵥ (vBarSBP + vBarDG))) -
      (α / (2 * Z)) * ((pBarSBP - pBarDG) ⬝ᵥ (M *ᵥ (pBarSBP - pBarDG))) := by
  intro pBarSBP pBarDG vBarSBP vBarDG
  rw [sbpEdgeDissipation_manyToMany_minus_sum α Z eSBP eDG ΔDG Pf2gDG sJDG hMsym hMSBP_eq hΔSBP
      hsJSBP hcompSBP pSBP vSBP pDG vDG,
    dgEdgeDissipation_manyToMany_sum α Z eDG eSBP ΔSBP Pf2gSBP sJSBP hMsym hMDG_eq hΔDG hsJDG
      hcompDG pDG vDG pSBP vSBP,
    weightedEdgeDissipation_conforming_add hMsym]

/-- Non-positivity of total coupled SBP-DG interface energy dissipation when $\mathbf{M} > 0$,
$\alpha \ge 0$, and $Z > 0$. -/
theorem sbpDgCoupling_dissipation_add_nonpos {α Z : ℝ}
    (eSBP : (Σ k : Fin nSBP, Fin (mSBP k)) ≃ Fin mg) (eDG : (Σ l : Fin nDG, Fin (mDG l)) ≃ Fin mg)
    (hMpos : M.PosDef) (hα : 0 ≤ α) (hZ : 0 < Z)
    (hMSBP_eq : Matrix.reindex eSBP eSBP (Matrix.blockDiagonal' MSBP) = M)
    (hMDG_eq : Matrix.reindex eDG eDG (Matrix.blockDiagonal' MDG) = M)
    (hΔSBP : ∀ k, 0 < ΔSBP k) (hΔDG : ∀ l, 0 < ΔDG l)
    (hsJSBP : ∀ k i, 0 < sJSBP k i) (hsJDG : ∀ l q, 0 < sJDG l q)
    (hcompSBP : ∀ k, IsScaledHCompatibleProjection (ΔSBP k) (Matrix.diagonal (hSBP k)) (MSBP k)
      (Pf2gSBP k) (Pg2fSBP k))
    (hcompDG : ∀ l, IsScaledHCompatibleProjection (ΔDG l) (Matrix.diagonal (Ωbc l)) (MDG l)
      (Pf2gDG l) (Pg2fDG l)) (pSBP vSBP : ∀ k, Fin (qSBP k) → ℝ) (pDG vDG : ∀ l, Fin (qDG l) → ℝ) :
    (∑ k : Fin nSBP, sbpEdgeDissipation (hSBP k) (sJSBP k) (vSBP k) (pSBP k)
        (manyNonconFluxV α Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)
        (manyNonconFluxP α Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)) +
      (∑ l : Fin nDG, dgEdgeDissipation (Ωbc l) (sJDG l) (vDG l) (pDG l)
        (manyDgNonconFluxV α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
        (manyDgNonconFluxP α Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)) ≤ 0 := by
  have hMsym : M.IsSymm := hMpos.isHermitian.isSymm
  rw [sbpEdgeDissipation_manyToMany_minus_sum α Z eSBP eDG ΔDG Pf2gDG sJDG hMsym hMSBP_eq hΔSBP
      hsJSBP hcompSBP pSBP vSBP pDG vDG,
    dgEdgeDissipation_manyToMany_sum α Z eDG eSBP ΔSBP Pf2gSBP sJSBP hMsym hMDG_eq hΔDG hsJDG
      hcompDG pDG vDG pSBP vSBP]
  exact weightedEdgeDissipation_conforming_add_nonpos hMpos.posSemidef hα hZ _ _ _ _

/-- Central-flux energy conservation ($\alpha = 0$) across a coupled SBP-DG interface. -/
theorem sbpDgCoupling_dissipation_add_zero (Z : ℝ)
    (eSBP : (Σ k : Fin nSBP, Fin (mSBP k)) ≃ Fin mg) (eDG : (Σ l : Fin nDG, Fin (mDG l)) ≃ Fin mg)
    (hMsym : M.IsSymm) (hMSBP_eq : Matrix.reindex eSBP eSBP (Matrix.blockDiagonal' MSBP) = M)
    (hMDG_eq : Matrix.reindex eDG eDG (Matrix.blockDiagonal' MDG) = M)
    (hΔSBP : ∀ k, 0 < ΔSBP k) (hΔDG : ∀ l, 0 < ΔDG l)
    (hsJSBP : ∀ k i, 0 < sJSBP k i) (hsJDG : ∀ l q, 0 < sJDG l q)
    (hcompSBP : ∀ k, IsScaledHCompatibleProjection (ΔSBP k) (Matrix.diagonal (hSBP k)) (MSBP k)
      (Pf2gSBP k) (Pg2fSBP k))
    (hcompDG : ∀ l, IsScaledHCompatibleProjection (ΔDG l) (Matrix.diagonal (Ωbc l)) (MDG l)
      (Pf2gDG l) (Pg2fDG l)) (pSBP vSBP : ∀ k, Fin (qSBP k) → ℝ) (pDG vDG : ∀ l, Fin (qDG l) → ℝ) :
    (∑ k : Fin nSBP, sbpEdgeDissipation (hSBP k) (sJSBP k) (vSBP k) (pSBP k)
        (manyNonconFluxV 0 Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)
        (manyNonconFluxP 0 Z eSBP eDG ΔSBP Pf2gSBP Pg2fSBP sJSBP pSBP vSBP
          ΔDG Pf2gDG sJDG pDG vDG k)) +
      (∑ l : Fin nDG, dgEdgeDissipation (Ωbc l) (sJDG l) (vDG l) (pDG l)
        (manyDgNonconFluxV 0 Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)
        (manyDgNonconFluxP 0 Z eDG eSBP ΔDG Pf2gDG Pg2fDG sJDG pDG vDG
          ΔSBP Pf2gSBP sJSBP pSBP vSBP l)) = 0 := by
  rw [sbpDgCoupling_dissipation_add 0 Z eSBP eDG hMsym hMSBP_eq hMDG_eq hΔSBP hΔDG hsJSBP hsJDG
    hcompSBP hcompDG pSBP vSBP pDG vDG]; simp
end SBPDGCouplingTheorems
end ManyToManySBPDG

/-- Canonical equivalence `(Σ _ : Fin 1, Fin mg) ≃ Fin mg` for a single full-interface block. -/
def oneBlockGlueEquiv (mg : ℕ) : (Σ _ : Fin 1, Fin mg) ≃ Fin mg where
  toFun p := p.2; invFun j := ⟨0, j⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k; rfl
  right_inv _ := rfl

private theorem reindex_oneBlockGlueEquiv {mg : ℕ} (M : Matrix (Fin mg) (Fin mg) ℝ) :
    Matrix.reindex (oneBlockGlueEquiv mg) (oneBlockGlueEquiv mg)
      (Matrix.blockDiagonal' (fun _ : Fin 1 ↦ M)) = M := by ext i j; simp [oneBlockGlueEquiv]

/-- End-to-end total-energy stability of a hybrid SBP-DG coupled semi-discrete acoustic ODE:
one 2D curvilinear SBP-SAT block coupled along its east face to `nDG` curved triangular DG
elements along their `K = 0` face, with zero-pressure exterior boundary fluxes on all remaining
faces. -/
theorem hasDerivAt_hybridSbpDgEnergy_nonpos {N₁ N₂ nDG mg : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {nVol nCub nE nEC mDG : Fin nDG → ℕ} {ρ lam αW αS αN αInt ΔSBP : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hαW : 0 ≤ αW) (hαS : 0 ≤ αS) (hαN : 0 ≤ αN)
    (hαInt : 0 ≤ αInt) (hΔSBP : 0 < ΔSBP)
    {αDGExt : Fin nDG → Fin 3 → ℝ} (hαDGExt : ∀ l K, K ≠ 0 → 0 ≤ αDGExt l K)
    {J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ} (hJ : ∀ q, 0 < J q)
    {h₁ : Fin (N₁ + 1) → ℝ} {h₂ : Fin (N₂ + 1) → ℝ}
    {D₁ : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ} {D₂ : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ}
    (hD₁ : IsDiagSBPOperator h₁ D₁) (hD₂ : IsDiagSBPOperator h₂ D₂)
    {sJW n₁W n₂W sJE n₁E n₂E : Fin (N₂ + 1) → ℝ} {sJS n₁S n₂S sJN n₁N n₂N : Fin (N₁ + 1) → ℝ}
    (hsJW : ∀ l, 0 ≤ sJW l) (hsJE : ∀ l, 0 < sJE l) (hsJS : ∀ k, 0 ≤ sJS k) (hsJN : ∀ k, 0 ≤ sJN k)
    (hJW₁ : ∀ l, J (0, l) * ξ₁x₁ (0, l) = -n₁W l * sJW l)
    (hJW₂ : ∀ l, J (0, l) * ξ₁x₂ (0, l) = -n₂W l * sJW l)
    (hJE₁ : ∀ l, J (Fin.last N₁, l) * ξ₁x₁ (Fin.last N₁, l) = n₁E l * sJE l)
    (hJE₂ : ∀ l, J (Fin.last N₁, l) * ξ₁x₂ (Fin.last N₁, l) = n₂E l * sJE l)
    (hJS₁ : ∀ k, J (k, 0) * ξ₂x₁ (k, 0) = -n₁S k * sJS k)
    (hJS₂ : ∀ k, J (k, 0) * ξ₂x₂ (k, 0) = -n₂S k * sJS k)
    (hJN₁ : ∀ k, J (k, Fin.last N₂) * ξ₂x₁ (k, Fin.last N₂) = n₁N k * sJN k)
    (hJN₂ : ∀ k, J (k, Fin.last N₂) * ξ₂x₂ (k, Fin.last N₂) = n₂N k * sJN k)
    {Pc : ∀ l, Matrix (Fin (nCub l)) (Fin (nVol l)) ℝ}
    {Ωc JDG ξ₁x₁DG ξ₁x₂DG ξ₂x₁DG ξ₂x₂DG : ∀ l, Fin (nCub l) → ℝ}
    (hMJ : ∀ l, (dgMassMatrix (Pc l) (Ωc l) (JDG l)).PosDef)
    {D₁DG D₂DG : ∀ l, Matrix (Fin (nVol l)) (Fin (nVol l)) ℝ}
    {L : ∀ l, Fin 3 → Matrix (Fin (nE l)) (Fin (nVol l)) ℝ}
    {Pbc : ∀ l, Fin 3 → Matrix (Fin (nEC l)) (Fin (nE l)) ℝ}
    {n₁DG n₂DG Ωbc sJDG : ∀ l, Fin 3 → Fin (nEC l) → ℝ}
    (hΩbc : ∀ l K q, 0 ≤ Ωbc l K q) (hsJDG_int : ∀ l q, 0 < sJDG l 0 q)
    (hsJDG_ext : ∀ l K, K ≠ 0 → ∀ q, 0 ≤ sJDG l K q)
    {M : Matrix (Fin mg) (Fin mg) ℝ} (hMpos : M.PosDef)
    {Pf2gSBP : Matrix (Fin mg) (Fin (N₂ + 1)) ℝ} {Pg2fSBP : Matrix (Fin (N₂ + 1)) (Fin mg) ℝ}
    (hcompSBP : IsScaledHCompatibleProjection ΔSBP (Matrix.diagonal h₂) M Pf2gSBP Pg2fSBP)
    (eDG : (Σ l : Fin nDG, Fin (mDG l)) ≃ Fin mg)
    {MDG : ∀ l, Matrix (Fin (mDG l)) (Fin (mDG l)) ℝ}
    (hMDG_eq : Matrix.reindex eDG eDG (Matrix.blockDiagonal' MDG) = M)
    {ΔDG : Fin nDG → ℝ} (hΔDG : ∀ l, 0 < ΔDG l)
    {Pf2gDG : ∀ l, Matrix (Fin (mDG l)) (Fin (nEC l)) ℝ}
    {Pg2fDG : ∀ l, Matrix (Fin (nEC l)) (Fin (mDG l)) ℝ}
    (hcompDG : ∀ l, IsScaledHCompatibleProjection (ΔDG l) (Matrix.diagonal (Ωbc l 0)) (MDG l)
      (Pf2gDG l) (Pg2fDG l))
    {v₁S v₂S pS : ℝ → Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    {v₁S' v₂S' pS' : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    {v₁DG v₂DG pDG : ∀ l, ℝ → Fin (nVol l) → ℝ} {v₁DG' v₂DG' pDG' : ∀ l, Fin (nVol l) → ℝ} {t : ℝ}
    (hv₁S : HasDerivAt v₁S v₁S' t) (hv₂S : HasDerivAt v₂S v₂S' t) (hpS : HasDerivAt pS pS' t)
    (hv₁DG : ∀ l, HasDerivAt (v₁DG l) (v₁DG' l) t) (hv₂DG : ∀ l, HasDerivAt (v₂DG l) (v₂DG' l) t)
    (hpDG : ∀ l, HasDerivAt (pDG l) (pDG' l) t)
    (hv₁S_eq : v₁S' = sbpAcousticVelRHS ρ J ξ₁x₁ ξ₂x₁ h₁ h₂ D₁ D₂ (pS t) (liftedPenalty2D
      (edgeVelPenalty h₂ sJW n₁W exteriorFluxP (westTrace (pS t)))
      (edgeVelPenalty h₂ sJE n₁E (manyNonconFluxP αInt (acousticImpedance ρ lam)
        (oneBlockGlueEquiv mg) eDG (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ Pg2fSBP) (fun _ ↦ sJE)
        (fun _ ↦ eastTrace (pS t)) (fun _ ↦ edgeNormalVel n₁E n₂E (eastTrace (v₁S t))
          (eastTrace (v₂S t))) ΔDG Pf2gDG (fun l ↦ sJDG l 0)
        (fun l ↦ dgEdgePres (L l 0) (Pbc l 0) (pDG l t))
        (fun l ↦ dgEdgeNormalVel (L l 0) (Pbc l 0) (n₁DG l 0) (n₂DG l 0) (v₁DG l t) (v₂DG l t)) 0)
        (eastTrace (pS t)))
      (edgeVelPenalty h₁ sJS n₁S exteriorFluxP (southTrace (pS t)))
      (edgeVelPenalty h₁ sJN n₁N exteriorFluxP (northTrace (pS t)))))
    (hv₂S_eq : v₂S' = sbpAcousticVelRHS ρ J ξ₁x₂ ξ₂x₂ h₁ h₂ D₁ D₂ (pS t) (liftedPenalty2D
      (edgeVelPenalty h₂ sJW n₂W exteriorFluxP (westTrace (pS t)))
      (edgeVelPenalty h₂ sJE n₂E (manyNonconFluxP αInt (acousticImpedance ρ lam)
        (oneBlockGlueEquiv mg) eDG (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ Pg2fSBP) (fun _ ↦ sJE)
        (fun _ ↦ eastTrace (pS t)) (fun _ ↦ edgeNormalVel n₁E n₂E (eastTrace (v₁S t))
          (eastTrace (v₂S t))) ΔDG Pf2gDG (fun l ↦ sJDG l 0)
        (fun l ↦ dgEdgePres (L l 0) (Pbc l 0) (pDG l t))
        (fun l ↦ dgEdgeNormalVel (L l 0) (Pbc l 0) (n₁DG l 0) (n₂DG l 0) (v₁DG l t) (v₂DG l t)) 0)
        (eastTrace (pS t)))
      (edgeVelPenalty h₁ sJS n₂S exteriorFluxP (southTrace (pS t)))
      (edgeVelPenalty h₁ sJN n₂N exteriorFluxP (northTrace (pS t)))))
    (hpS_eq : pS' = sbpAcousticPresRHS lam J ξ₁x₁ ξ₁x₂ ξ₂x₁ ξ₂x₂ h₁ h₂ D₁ D₂ (v₁S t) (v₂S t)
      (liftedPenalty2D
        (edgePresPenalty h₂ sJW (exteriorFluxV αW (acousticImpedance ρ lam)
          (edgeNormalVel n₁W n₂W (westTrace (v₁S t)) (westTrace (v₂S t))) (westTrace (pS t)))
          (edgeNormalVel n₁W n₂W (westTrace (v₁S t)) (westTrace (v₂S t))))
        (edgePresPenalty h₂ sJE (manyNonconFluxV αInt (acousticImpedance ρ lam)
          (oneBlockGlueEquiv mg) eDG (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ Pg2fSBP)
          (fun _ ↦ sJE) (fun _ ↦ eastTrace (pS t)) (fun _ ↦ edgeNormalVel n₁E n₂E
            (eastTrace (v₁S t)) (eastTrace (v₂S t))) ΔDG Pf2gDG (fun l ↦ sJDG l 0)
          (fun l ↦ dgEdgePres (L l 0) (Pbc l 0) (pDG l t))
          (fun l ↦ dgEdgeNormalVel (L l 0) (Pbc l 0) (n₁DG l 0) (n₂DG l 0) (v₁DG l t) (v₂DG l t)) 0)
          (edgeNormalVel n₁E n₂E (eastTrace (v₁S t)) (eastTrace (v₂S t))))
        (edgePresPenalty h₁ sJS (exteriorFluxV αS (acousticImpedance ρ lam)
          (edgeNormalVel n₁S n₂S (southTrace (v₁S t)) (southTrace (v₂S t))) (southTrace (pS t)))
          (edgeNormalVel n₁S n₂S (southTrace (v₁S t)) (southTrace (v₂S t))))
        (edgePresPenalty h₁ sJN (exteriorFluxV αN (acousticImpedance ρ lam)
          (edgeNormalVel n₁N n₂N (northTrace (v₁S t)) (northTrace (v₂S t))) (northTrace (pS t)))
          (edgeNormalVel n₁N n₂N (northTrace (v₁S t)) (northTrace (v₂S t))))))
    (hv₁DG_eq : ∀ l, v₁DG' l = dgAcousticVelRHS ρ (Pc l) (Ωc l) (JDG l) (ξ₁x₁DG l) (ξ₂x₁DG l)
      (D₁DG l) (D₂DG l) (L l) (Pbc l) (n₁DG l) (Ωbc l) (sJDG l) (pDG l t)
      (fun K ↦ if K = 0 then manyDgNonconFluxP αInt (acousticImpedance ρ lam) eDG
        (oneBlockGlueEquiv mg) ΔDG Pf2gDG Pg2fDG (fun j ↦ sJDG j 0)
        (fun j ↦ dgEdgePres (L j 0) (Pbc j 0) (pDG j t))
        (fun j ↦ dgEdgeNormalVel (L j 0) (Pbc j 0) (n₁DG j 0) (n₂DG j 0) (v₁DG j t) (v₂DG j t))
        (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ sJE) (fun _ ↦ eastTrace (pS t))
        (fun _ ↦ edgeNormalVel n₁E n₂E (eastTrace (v₁S t)) (eastTrace (v₂S t))) l
      else exteriorFluxP))
    (hv₂DG_eq : ∀ l, v₂DG' l = dgAcousticVelRHS ρ (Pc l) (Ωc l) (JDG l) (ξ₁x₂DG l) (ξ₂x₂DG l)
      (D₁DG l) (D₂DG l) (L l) (Pbc l) (n₂DG l) (Ωbc l) (sJDG l) (pDG l t)
      (fun K ↦ if K = 0 then manyDgNonconFluxP αInt (acousticImpedance ρ lam) eDG
        (oneBlockGlueEquiv mg) ΔDG Pf2gDG Pg2fDG (fun j ↦ sJDG j 0)
        (fun j ↦ dgEdgePres (L j 0) (Pbc j 0) (pDG j t))
        (fun j ↦ dgEdgeNormalVel (L j 0) (Pbc j 0) (n₁DG j 0) (n₂DG j 0) (v₁DG j t) (v₂DG j t))
        (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ sJE) (fun _ ↦ eastTrace (pS t))
        (fun _ ↦ edgeNormalVel n₁E n₂E (eastTrace (v₁S t)) (eastTrace (v₂S t))) l
      else exteriorFluxP))
    (hpDG_eq : ∀ l, pDG' l = dgAcousticPresRHS lam (Pc l) (Ωc l) (JDG l)
      (ξ₁x₁DG l) (ξ₁x₂DG l) (ξ₂x₁DG l) (ξ₂x₂DG l) (D₁DG l) (D₂DG l) (L l) (Pbc l) (Ωbc l)
      (sJDG l) (v₁DG l t) (v₂DG l t)
      (fun K ↦ dgEdgeNormalVel (L l K) (Pbc l K) (n₁DG l K) (n₂DG l K) (v₁DG l t) (v₂DG l t))
      (fun K ↦ if K = 0 then manyDgNonconFluxV αInt (acousticImpedance ρ lam) eDG
        (oneBlockGlueEquiv mg) ΔDG Pf2gDG Pg2fDG (fun j ↦ sJDG j 0)
        (fun j ↦ dgEdgePres (L j 0) (Pbc j 0) (pDG j t))
        (fun j ↦ dgEdgeNormalVel (L j 0) (Pbc j 0) (n₁DG j 0) (n₂DG j 0) (v₁DG j t) (v₂DG j t))
        (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ sJE) (fun _ ↦ eastTrace (pS t))
        (fun _ ↦ edgeNormalVel n₁E n₂E (eastTrace (v₁S t)) (eastTrace (v₂S t))) l
      else exteriorFluxV (αDGExt l K) (acousticImpedance ρ lam)
        (dgEdgeNormalVel (L l K) (Pbc l K) (n₁DG l K) (n₂DG l K) (v₁DG l t) (v₂DG l t))
        (dgEdgePres (L l K) (Pbc l K) (pDG l t)))) :
    ∃ dEdt : ℝ, HasDerivAt (fun τ ↦ sbpBlockEnergy ρ lam J h₁ h₂ (v₁S τ) (v₂S τ) (pS τ) +
        ∑ l : Fin nDG, dgElementEnergy ρ lam (dgMassMatrix (Pc l) (Ωc l) (JDG l))
          (v₁DG l τ) (v₂DG l τ) (pDG l τ)) dEdt t ∧ IsEnergyStable dEdt := by
  let Z := acousticImpedance ρ lam; let pE := eastTrace (pS t)
  let vE := edgeNormalVel n₁E n₂E (eastTrace (v₁S t)) (eastTrace (v₂S t))
  let pEdge : ∀ l, Fin 3 → Fin (nEC l) → ℝ := fun l K ↦ dgEdgePres (L l K) (Pbc l K) (pDG l t)
  let vEdge : ∀ l, Fin 3 → Fin (nEC l) → ℝ :=
    fun l K ↦ dgEdgeNormalVel (L l K) (Pbc l K) (n₁DG l K) (n₂DG l K) (v₁DG l t) (v₂DG l t)
  let pIntDG : ∀ l, Fin (nEC l) → ℝ := fun l ↦ manyDgNonconFluxP αInt Z eDG (oneBlockGlueEquiv mg)
    ΔDG Pf2gDG Pg2fDG (fun j ↦ sJDG j 0) (fun j ↦ pEdge j 0) (fun j ↦ vEdge j 0)
    (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ sJE) (fun _ ↦ pE) (fun _ ↦ vE) l
  let vIntDG : ∀ l, Fin (nEC l) → ℝ := fun l ↦ manyDgNonconFluxV αInt Z eDG (oneBlockGlueEquiv mg)
    ΔDG Pf2gDG Pg2fDG (fun j ↦ sJDG j 0) (fun j ↦ pEdge j 0) (fun j ↦ vEdge j 0)
    (fun _ ↦ ΔSBP) (fun _ ↦ Pf2gSBP) (fun _ ↦ sJE) (fun _ ↦ pE) (fun _ ↦ vE) l
  have hdS := hasDerivAt_sbpBlockEnergy hN₁ hN₂ hρ hlam hJ hD₁ hD₂
    hJW₁ hJW₂ hJE₁ hJE₂ hJS₁ hJS₂ hJN₁ hJN₂ hv₁S hv₂S hpS hv₁S_eq hv₂S_eq hpS_eq
  have hdDG : ∀ l : Fin nDG, HasDerivAt (fun τ ↦ dgElementEnergy ρ lam
      (dgMassMatrix (Pc l) (Ωc l) (JDG l)) (v₁DG l τ) (v₂DG l τ) (pDG l τ))
      (∑ K : Fin 3, dgEdgeDissipation (Ωbc l K) (sJDG l K) (vEdge l K) (pEdge l K)
        (if K = 0 then vIntDG l else exteriorFluxV (αDGExt l K) Z (vEdge l K) (pEdge l K))
        (if K = 0 then pIntDG l else exteriorFluxP)) t := fun l ↦
    hasDerivAt_dgElementEnergy hlam.ne' (Pc l) (Ωc l) (JDG l) (ξ₁x₁DG l) (ξ₁x₂DG l) (ξ₂x₁DG l)
      (ξ₂x₂DG l) (D₁DG l) (D₂DG l) (L l) (Pbc l) (n₁DG l) (n₂DG l) (Ωbc l) (sJDG l) _ _
      (hv₁DG l) (hv₂DG l) (hpDG l)
      ((dgConsmon_iff_eq_dgAcousticVelRHS (hMJ l) hρ.ne' _ _ _ _ _ _ _ _ _ _ _ _).mpr (hv₁DG_eq l))
      ((dgConsmon_iff_eq_dgAcousticVelRHS (hMJ l) hρ.ne' _ _ _ _ _ _ _ _ _ _ _ _).mpr (hv₂DG_eq l))
      ((dgHookes_iff_eq_dgAcousticPresRHS lam (hMJ l) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        (hpDG_eq l))
  refine ⟨_, hdS.add (HasDerivAt.fun_sum fun l _ ↦ hdDG l), ?_⟩
  have hZ : 0 < Z := acousticImpedance_pos hρ hlam
  rw [isEnergyStable_iff]
  have hDG_split : (∑ l : Fin nDG, ∑ K : Fin 3, dgEdgeDissipation (Ωbc l K) (sJDG l K)
        (vEdge l K) (pEdge l K)
        (if K = 0 then vIntDG l else exteriorFluxV (αDGExt l K) Z (vEdge l K) (pEdge l K))
        (if K = 0 then pIntDG l else exteriorFluxP)) =
      (∑ l : Fin nDG, dgEdgeDissipation (Ωbc l 0) (sJDG l 0) (vEdge l 0) (pEdge l 0)
        (vIntDG l) (pIntDG l)) +
      (∑ l : Fin nDG, (dgEdgeDissipation (Ωbc l 1) (sJDG l 1) (vEdge l 1) (pEdge l 1)
          (exteriorFluxV (αDGExt l 1) Z (vEdge l 1) (pEdge l 1)) exteriorFluxP +
        dgEdgeDissipation (Ωbc l 2) (sJDG l 2) (vEdge l 2) (pEdge l 2)
          (exteriorFluxV (αDGExt l 2) Z (vEdge l 2) (pEdge l 2)) exteriorFluxP)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Fin.sum_univ_three]; simp [add_assoc]
  have hDG_ext : (∑ l : Fin nDG, (dgEdgeDissipation (Ωbc l 1) (sJDG l 1) (vEdge l 1) (pEdge l 1)
        (exteriorFluxV (αDGExt l 1) Z (vEdge l 1) (pEdge l 1)) exteriorFluxP +
      dgEdgeDissipation (Ωbc l 2) (sJDG l 2) (vEdge l 2) (pEdge l 2)
        (exteriorFluxV (αDGExt l 2) Z (vEdge l 2) (pEdge l 2)) exteriorFluxP)) ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦ add_nonpos
      (dgEdgeDissipation_exterior_nonpos (hαDGExt l 1 (by decide)) hZ (hΩbc l 1)
        (hsJDG_ext l 1 (by decide)) _ _)
      (dgEdgeDissipation_exterior_nonpos (hαDGExt l 2 (by decide)) hZ (hΩbc l 2)
        (hsJDG_ext l 2 (by decide)) _ _)
  have hint := sbpDgCoupling_dissipation_add_nonpos (oneBlockGlueEquiv mg) eDG hMpos hαInt hZ
    (reindex_oneBlockGlueEquiv M) hMDG_eq (fun _ ↦ hΔSBP) hΔDG (fun _ ↦ hsJE) hsJDG_int
    (fun _ ↦ hcompSBP) hcompDG (fun _ ↦ pE) (fun _ ↦ vE) (fun l ↦ pEdge l 0) (fun l ↦ vEdge l 0)
  rw [Fin.sum_univ_one] at hint; rw [hDG_split]
  linarith [
    sbpEdgeDissipation_exterior_nonpos hαW hZ (fun j ↦ (hD₂.weight_pos j).le) hsJW
      (edgeNormalVel n₁W n₂W (westTrace (v₁S t)) (westTrace (v₂S t))) (westTrace (pS t)),
    sbpEdgeDissipation_exterior_nonpos hαS hZ (fun i ↦ (hD₁.weight_pos i).le) hsJS
      (edgeNormalVel n₁S n₂S (southTrace (v₁S t)) (southTrace (v₂S t))) (southTrace (pS t)),
    sbpEdgeDissipation_exterior_nonpos hαN hZ (fun i ↦ (hD₁.weight_pos i).le) hsJN
      (edgeNormalVel n₁N n₂N (northTrace (v₁S t)) (northTrace (v₂S t))) (northTrace (pS t)),
    hDG_ext, hint]

end SBPDGCoupling

/-! ### 4. Curved Sinusoidal Interface Non-Vacuity Witnesses -/

section CurvedSinusoidalWitnesses

/-- Two-point Gauss--Legendre glue-to-face evaluation matrix evaluating $\{1, \xi\}$ at
$\xi = \pm 1/\sqrt{3}$. -/
noncomputable def dgGauss2Pg2f : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -(Real.sqrt 3)⁻¹], ![1, (Real.sqrt 3)⁻¹]]

/-- Two-point Gauss--Legendre face-to-glue projection matrix mapping nodal values at
$\xi = \pm 1/\sqrt{3}$ to linear Legendre coefficients. -/
noncomputable def dgGauss2Pf2g : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2], ![-(Real.sqrt 3) / 2, (Real.sqrt 3) / 2]]

theorem dgGauss2Pg2f_def :
    dgGauss2Pg2f = Matrix.of ![![1, -(Real.sqrt 3)⁻¹], ![1, (Real.sqrt 3)⁻¹]] := rfl
theorem dgGauss2Pf2g_def :
    dgGauss2Pf2g = Matrix.of ![![1 / 2, 1 / 2], ![-(Real.sqrt 3) / 2, (Real.sqrt 3) / 2]] := rfl

/-- Exact zero round-trip projection error $\mathbf{P}_{g2f} \mathbf{P}_{f2g} = \mathbf{I}$ for
the 2-point Gauss--Legendre linear DG boundary cubature pair. -/
theorem dgGauss2Pg2f_mul_dgGauss2Pf2g : dgGauss2Pg2f * dgGauss2Pf2g = 1 := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  simp only [Matrix.mul_apply, dgGauss2Pg2f_def, dgGauss2Pf2g_def, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs] <;> ring

/-- Exact scaled cubature compatibility $\frac{1}{2} \mathbf{P}_{g2f}^T \mathrm{diag}(1, 1) =
\mathrm{diag}(1, 1/3) \mathbf{P}_{f2g}$ for the 2-point Gauss--Legendre linear DG boundary
cubature pair on a half-interface ($\Delta = 1/2$). -/
theorem isScaledHCompatibleProjection_dgGauss2 :
    IsScaledHCompatibleProjection (1 / 2 : ℝ) (Matrix.diagonal ![1, 1])
      (Matrix.diagonal ![1, 1 / 3]) dgGauss2Pf2g dgGauss2Pg2f := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [isScaledHCompatibleProjection_iff]; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    dgGauss2Pg2f_def, dgGauss2Pf2g_def, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs] <;> nlinarith [hsq]

private def dgTwoByTwoEquivFour : (Σ _ : Fin 2, Fin 2) ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := ⟨⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> fin_cases i <;> decide
  right_inv j := by fin_cases j <;> decide

private noncomputable def dgHalfLinearM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 3]
private noncomputable def halfTrap2FacePg2f : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then -1 else 1
private noncomputable def halfTrap2FacePf2g : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 / 2 else if j = 0 then -3 / 2 else 3 / 2

private theorem reindex_dgTwoByTwoEquivFour_halfLinearM :
    Matrix.reindex dgTwoByTwoEquivFour dgTwoByTwoEquivFour
      (Matrix.blockDiagonal' (fun _ : Fin 2 ↦ dgHalfLinearM)) = glue2LinearM := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dgTwoByTwoEquivFour, dgHalfLinearM, glue2LinearM_def]

private theorem trap3_glueProj_ones_ne_zero {sJ : Fin 3 → ℝ} (hsJ : ∀ i, 0 < sJ i) :
    glueProjState trap3Pf2g sJ ![1, 1, 1] ≠ 0 := by
  intro h0
  have hcoord : (glueProjState trap3Pf2g sJ ![1, 1, 1]) 0 = 0 := congr_fun h0 0
  rw [glueProjState_def] at hcoord
  have hval : (trap3Pf2g *ᵥ (diagSqrt sJ *ᵥ ![1, 1, 1])) 0 =
      (1 / 2 : ℝ) * Real.sqrt (sJ 0) + (1 / 2 : ℝ) * Real.sqrt (sJ 1) := by
    change ∑ j : Fin 3, trap3Pf2g 0 j * (diagSqrt sJ *ᵥ ![1, 1, 1]) j = _
    rw [Fin.sum_univ_three]
    simp only [diagSqrt_mulVec_apply, trap3Pf2g_def, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_one]
    norm_num
  have ha : 0 < Real.sqrt (sJ 0) := Real.sqrt_pos.mpr (hsJ 0)
  have hb : 0 < Real.sqrt (sJ 1) := Real.sqrt_pos.mpr (hsJ 1)
  linarith

private theorem half_sinusoidal_sJ_pos (nodes : Fin 2 → ℝ) (k i : Fin 2) :
    0 < (if k = 0 then xi1SurfaceJacobian rightBottomBlockX1 rightBottomBlockX2 (-1) (nodes i)
      else xi1SurfaceJacobian rightTopBlockX1 rightTopBlockX2 (-1) (nodes i)) := by
  fin_cases k
  · simp only [Fin.zero_eta, ↓reduceIte, xi1SurfaceJacobian_rightBottomBlock_west]
    exact mul_pos (by norm_num) (interfaceCurveSpeed_pos _)
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, xi1SurfaceJacobian_rightTopBlock_west]
    exact mul_pos (by norm_num) (interfaceCurveSpeed_pos _)

private theorem manyGlueProj_trap3_ones_pos {sJ : Fin 1 → Fin 3 → ℝ} (hsJ : ∀ l i, 0 < sJ l i) :
    0 < manyGlueProjState (oneBlockGlueEquiv 4) (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJ
        (fun _ ↦ ![1, 1, 1]) ⬝ᵥ (glue2LinearM *ᵥ manyGlueProjState (oneBlockGlueEquiv 4)
        (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJ (fun _ ↦ ![1, 1, 1])) := by
  have hne : manyGlueProjState (oneBlockGlueEquiv 4) (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJ
      (fun _ ↦ ![1, 1, 1]) ≠ 0 := by
    intro h0; apply trap3_glueProj_ones_ne_zero (hsJ 0)
    have hs := congr_arg (fun w ↦ sliceGlueVec (oneBlockGlueEquiv 4) w 0) h0
    rw [sliceGlueVec_manyGlueProjState, scaledGlueProjState_one] at hs; exact hs
  simpa using posDef_glue2LinearM.dotProduct_mulVec_pos hne

private theorem isScaledHCompatibleProjection_trap3_one :
    ∀ _ : Fin 1, IsScaledHCompatibleProjection (1 : ℝ) (Matrix.diagonal ![1 / 2, 1, 1 / 2])
      glue2LinearM trap3Pf2g trap3Pg2f := fun _ ↦ by
  rw [isScaledHCompatibleProjection_one_iff]
  have ht := isHCompatibleProjection_trap3; rwa [trap3H_def] at ht

/-- Curved sinusoidal 1-to-1 nonconforming SBP interface stability witness: across the curved
interface `leftBlockCoord 1 ξ₂ = rightBlockCoord (-1) ξ₂`, the non-idempotent 3-node trapezoidal
pair (`trap3Pg2f * trap3Pf2g ≠ 1`) is energy-dissipative (`≤ 0`) for all $\alpha \ge 0$, $Z > 0$,
and strictly dissipative (`< 0`) at $\alpha = 1$, $Z = 1$ on a concrete nonzero state. -/
theorem sinusoidal_nonconforming_stability_witness :
    let sJ : Fin 3 → ℝ :=
      ![interfaceCurveSpeed (-1), interfaceCurveSpeed 0, interfaceCurveSpeed 1]
    (∀ ξ₂ : ℝ, leftBlockCoord 1 ξ₂ = rightBlockCoord (-1) ξ₂) ∧
    interfaceCurveSpeed 0 ≠ interfaceCurveSpeed (1 / 2) ∧
    (∀ i : Fin 3,
      xi1SurfaceJacobian leftBlockX1 leftBlockX2 1 (![-1, 0, 1] i) = sJ i ∧
      xi1SurfaceJacobian rightBlockX1 rightBlockX2 (-1) (![-1, 0, 1] i) = sJ i) ∧
    trap3Pg2f * trap3Pf2g ≠ 1 ∧
    (∀ (α Z : ℝ), 0 ≤ α → 0 < Z → ∀ (pM vM pP vP : Fin 3 → ℝ),
      sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJ vM pM
          (nonconFluxV α Z trap3Pf2g trap3Pg2f trap3Pf2g sJ pM vM sJ pP vP)
          (nonconFluxP α Z trap3Pf2g trap3Pg2f trap3Pf2g sJ pM vM sJ pP vP) +
        sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJ vP pP
          (nonconFluxV α Z trap3Pf2g trap3Pg2f trap3Pf2g sJ pP vP sJ pM vM)
          (nonconFluxP α Z trap3Pf2g trap3Pg2f trap3Pf2g sJ pP vP sJ pM vM) ≤ 0) ∧
    sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJ 0 ![1, 1, 1]
        (nonconFluxV 1 1 trap3Pf2g trap3Pg2f trap3Pf2g sJ ![1, 1, 1] 0 sJ 0 0)
        (nonconFluxP 1 1 trap3Pf2g trap3Pg2f trap3Pf2g sJ ![1, 1, 1] 0 sJ 0 0) +
      sbpEdgeDissipation ![1 / 2, 1, 1 / 2] sJ 0 0
        (nonconFluxV 1 1 trap3Pf2g trap3Pg2f trap3Pf2g sJ 0 0 sJ ![1, 1, 1] 0)
        (nonconFluxP 1 1 trap3Pf2g trap3Pg2f trap3Pf2g sJ 0 0 sJ ![1, 1, 1] 0) < 0 := by
  intro sJ
  have hsJ : ∀ i : Fin 3, 0 < sJ i := fun i ↦ by fin_cases i <;> exact interfaceCurveSpeed_pos _
  have hcomp : IsHCompatibleProjection (Matrix.diagonal ![1 / 2, 1, 1 / 2]) glue2LinearM trap3Pf2g
      trap3Pg2f := (isScaledHCompatibleProjection_one_iff _ _ _ _).mp
        (isScaledHCompatibleProjection_trap3_one 0)
  refine ⟨leftBlockCoord_east_eq_rightBlockCoord_west, interfaceCurveSpeed_nonconst,
    fun i ↦ by fin_cases i <;> simp [sJ], trap3Pg2f_mul_trap3Pf2g_ne_one,
    fun α Z hα hZ pM vM pP vP ↦
      (sbpEdgeDissipation_nonconforming_trap3_nonpos hα hZ hsJ hsJ pM vM pP vP).2, ?_⟩
  rw [sbpEdgeDissipation_nonconforming_add 1 1 posDef_glue2LinearM.isHermitian.isSymm
    hcomp hcomp hsJ hsJ]
  simp only [glueProjState_zero, add_zero, sub_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
    zero_sub]
  have hpos : 0 < glueProjState trap3Pf2g sJ ![1, 1, 1] ⬝ᵥ
      (glue2LinearM *ᵥ glueProjState trap3Pf2g sJ ![1, 1, 1]) := by
    simpa using posDef_glue2LinearM.dotProduct_mulVec_pos (trap3_glueProj_ones_ne_zero hsJ)
  linarith

/-- Curved sinusoidal 2-to-1 T-intersection SBP interface stability witness: couples the east face
of `leftBlockCoord` ($\Delta = 1$) against the west faces of `rightBottomBlockCoord` and
`rightTopBlockCoord` ($\Delta = 1/2$) with exact surface Jacobians satisfying
$S_J / (1/2) = S_J^{\mathrm{curve}}(\eta)$, proving non-positivity for all $\alpha \ge 0$,
$Z > 0$, and strict negativity at $\alpha = 1$, $Z = 1$ on a concrete nonzero state. -/
theorem sinusoidal_twoToOne_stability_witness :
    let sJLeft : Fin 1 → Fin 3 → ℝ :=
      fun _ i ↦ xi1SurfaceJacobian leftBlockX1 leftBlockX2 1 (![-1, 0, 1] i)
    let sJRight : Fin 2 → Fin 2 → ℝ := fun k i ↦
      if k = 0 then xi1SurfaceJacobian rightBottomBlockX1 rightBottomBlockX2 (-1) (![-1, 1] i)
      else xi1SurfaceJacobian rightTopBlockX1 rightTopBlockX2 (-1) (![-1, 1] i)
    (∀ ξ₂ : ℝ, rightBottomBlockCoord (-1) ξ₂ = leftBlockCoord 1 ((ξ₂ - 1) / 2)) ∧
    (∀ ξ₂ : ℝ, rightTopBlockCoord (-1) ξ₂ = leftBlockCoord 1 ((ξ₂ + 1) / 2)) ∧
    (∀ i : Fin 2, sJRight 0 i / (1 / 2) = interfaceCurveSpeed ((![-1, 1] i - 1) / 2)) ∧
    (∀ i : Fin 2, sJRight 1 i / (1 / 2) = interfaceCurveSpeed ((![-1, 1] i + 1) / 2)) ∧
    ∃ (eM : (Σ _ : Fin 2, Fin 2) ≃ Fin 4) (eP : (Σ _ : Fin 1, Fin 4) ≃ Fin 4)
      (Pf2gM Pg2fM : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ),
      (∀ (α Z : ℝ), 0 ≤ α → 0 < Z → ∀ (pM vM : Fin 2 → Fin 2 → ℝ) (pP vP : Fin 1 → Fin 3 → ℝ),
        (∑ k : Fin 2, sbpEdgeDissipation refTrapWeights (sJRight k) (vM k) (pM k)
            (manyNonconFluxV α Z eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJRight pM vM
              (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJLeft pP vP k)
            (manyNonconFluxP α Z eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJRight pM vM
              (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJLeft pP vP k)) +
          (∑ l : Fin 1, sbpEdgeDissipation ![1 / 2, 1, 1 / 2] (sJLeft l) (vP l) (pP l)
            (manyNonconFluxV α Z eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
              sJLeft pP vP (fun _ ↦ 1 / 2) Pf2gM sJRight pM vM l)
            (manyNonconFluxP α Z eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
              sJLeft pP vP (fun _ ↦ 1 / 2) Pf2gM sJRight pM vM l)) ≤ 0) ∧
      (∑ k : Fin 2, sbpEdgeDissipation refTrapWeights (sJRight k) 0 0
          (manyNonconFluxV 1 1 eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJRight 0 0
            (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJLeft (fun _ ↦ ![1, 1, 1]) 0 k)
          (manyNonconFluxP 1 1 eM eP (fun _ ↦ 1 / 2) Pf2gM Pg2fM sJRight 0 0
            (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJLeft (fun _ ↦ ![1, 1, 1]) 0 k)) +
        (∑ l : Fin 1, sbpEdgeDissipation ![1 / 2, 1, 1 / 2] (sJLeft l) 0 ![1, 1, 1]
          (manyNonconFluxV 1 1 eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJLeft (fun _ ↦ ![1, 1, 1]) 0 (fun _ ↦ 1 / 2) Pf2gM sJRight 0 0 l)
          (manyNonconFluxP 1 1 eP eM (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJLeft (fun _ ↦ ![1, 1, 1]) 0 (fun _ ↦ 1 / 2) Pf2gM sJRight 0 0 l)) < 0 := by
  intro sJLeft sJRight
  have hsJLeft : ∀ l i, 0 < sJLeft l i := fun _ i ↦ by
    dsimp only [sJLeft]; rw [xi1SurfaceJacobian_leftBlock_east]; exact interfaceCurveSpeed_pos _
  have hsJRight : ∀ k i, 0 < sJRight k i := fun k i ↦ half_sinusoidal_sJ_pos ![-1, 1] k i
  have hcompM : ∀ _ : Fin 2, IsScaledHCompatibleProjection (1 / 2 : ℝ)
      (Matrix.diagonal refTrapWeights) dgHalfLinearM halfTrap2FacePf2g halfTrap2FacePg2f :=
    fun _ ↦ by
      rw [isScaledHCompatibleProjection_iff]; ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        refTrapWeights_def, dgHalfLinearM, halfTrap2FacePg2f, halfTrap2FacePf2g,
        Matrix.diagonal_apply, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  refine ⟨rightBottomBlockCoord_west, rightTopBlockCoord_west,
    fun i ↦ by
      dsimp only [sJRight]; simp only [↓reduceIte, xi1SurfaceJacobian_rightBottomBlock_west]; ring,
    fun i ↦ by
      dsimp only [sJRight]; have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, xi1SurfaceJacobian_rightTopBlock_west]; ring,
    dgTwoByTwoEquivFour, oneBlockGlueEquiv 4, fun _ ↦ halfTrap2FacePf2g, fun _ ↦ halfTrap2FacePg2f,
    fun α Z hα hZ pM vM pP vP ↦ sbpEdgeDissipation_manyToMany_add_nonpos dgTwoByTwoEquivFour
      (oneBlockGlueEquiv 4) posDef_glue2LinearM hα hZ reindex_dgTwoByTwoEquivFour_halfLinearM
      (reindex_oneBlockGlueEquiv glue2LinearM) (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
      hsJRight hsJLeft hcompM isScaledHCompatibleProjection_trap3_one pM vM pP vP, ?_⟩
  have hadd := sbpEdgeDissipation_manyToMany_add 1 1 dgTwoByTwoEquivFour (oneBlockGlueEquiv 4)
    posDef_glue2LinearM.isHermitian.isSymm reindex_dgTwoByTwoEquivFour_halfLinearM
    (reindex_oneBlockGlueEquiv glue2LinearM) (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
    hsJRight hsJLeft hcompM isScaledHCompatibleProjection_trap3_one 0 0 (fun _ ↦ ![1, 1, 1]) 0
  simp only [Pi.zero_apply] at hadd; rw [hadd]
  have hzM : manyGlueProjState dgTwoByTwoEquivFour (fun _ ↦ 1 / 2)
      (fun _ ↦ halfTrap2FacePf2g) sJRight 0 = 0 := by
    ext j; simp [manyGlueProjState_def, scaledGlueProjState_def]
  have hzP : manyGlueProjState (oneBlockGlueEquiv 4) (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJLeft 0 = 0 :=
    by ext j; simp [manyGlueProjState_def, scaledGlueProjState_def]
  rw [hzM, hzP]
  simp only [add_zero, zero_sub, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg]
  linarith [manyGlueProj_trap3_ones_pos hsJLeft]

/-- Curved sinusoidal SBP-to-DG interface stability witness: couples the 3-node trapezoidal SBP
block on the east face of `leftBlockCoord` (`trap3Pg2f * trap3Pf2g ≠ 1`) against two curved
linear DG element edges covering $[-1, 0]$ and $[0, 1]$ ($\Delta = 1/2$) with exact 2-point
Gauss--Legendre boundary cubature (`Ωbc = ![1, 1]`, `dgGauss2Pg2f * dgGauss2Pf2g = 1`), proving
non-positivity for all $\alpha \ge 0$, $Z > 0$, and strict negativity at $\alpha = 1$, $Z = 1$ on
a concrete nonzero state. -/
theorem sinusoidal_sbpDg_stability_witness :
    let glNodes : Fin 2 → ℝ := ![-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]
    let sJSBP : Fin 1 → Fin 3 → ℝ :=
      fun _ i ↦ xi1SurfaceJacobian leftBlockX1 leftBlockX2 1 (![-1, 0, 1] i)
    let sJDG : Fin 2 → Fin 2 → ℝ := fun l q ↦
      if l = 0 then xi1SurfaceJacobian rightBottomBlockX1 rightBottomBlockX2 (-1) (glNodes q)
      else xi1SurfaceJacobian rightTopBlockX1 rightTopBlockX2 (-1) (glNodes q)
    let ΔDG : Fin 2 → ℝ := fun l ↦
      if l = 0 then dgInterfaceFraction (-1) 0 2 else dgInterfaceFraction 0 1 2
    ΔDG 0 = 1 / 2 ∧ ΔDG 1 = 1 / 2 ∧
    dgGauss2Pg2f * dgGauss2Pf2g = 1 ∧
    IsScaledHCompatibleProjection (1 / 2 : ℝ) (Matrix.diagonal ![1, 1])
      (Matrix.diagonal ![1, 1 / 3]) dgGauss2Pf2g dgGauss2Pg2f ∧
    trap3Pg2f * trap3Pf2g ≠ 1 ∧
    (∀ q : Fin 2, sJDG 0 q / ΔDG 0 = interfaceCurveSpeed (glueFromRef (-1) 0 (glNodes q))) ∧
    (∀ q : Fin 2, sJDG 1 q / ΔDG 1 = interfaceCurveSpeed (glueFromRef 0 1 (glNodes q))) ∧
    ∃ (eSBP : (Σ _ : Fin 1, Fin 4) ≃ Fin 4) (eDG : (Σ _ : Fin 2, Fin 2) ≃ Fin 4),
      (∀ (α Z : ℝ), 0 ≤ α → 0 < Z → ∀ (pSBP vSBP : Fin 1 → Fin 3 → ℝ)
        (pDG vDG : Fin 2 → Fin 2 → ℝ),
        (∑ k : Fin 1, sbpEdgeDissipation ![1 / 2, 1, 1 / 2] (sJSBP k) (vSBP k) (pSBP k)
            (manyNonconFluxV α Z eSBP eDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
              sJSBP pSBP vSBP ΔDG (fun _ ↦ dgGauss2Pf2g) sJDG pDG vDG k)
            (manyNonconFluxP α Z eSBP eDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
              sJSBP pSBP vSBP ΔDG (fun _ ↦ dgGauss2Pf2g) sJDG pDG vDG k)) +
          (∑ l : Fin 2, dgEdgeDissipation ![1, 1] (sJDG l) (vDG l) (pDG l)
            (manyDgNonconFluxV α Z eDG eSBP ΔDG (fun _ ↦ dgGauss2Pf2g) (fun _ ↦ dgGauss2Pg2f)
              sJDG pDG vDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJSBP pSBP vSBP l)
            (manyDgNonconFluxP α Z eDG eSBP ΔDG (fun _ ↦ dgGauss2Pf2g) (fun _ ↦ dgGauss2Pg2f)
              sJDG pDG vDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJSBP pSBP vSBP l)) ≤ 0) ∧
      (∑ k : Fin 1, sbpEdgeDissipation ![1 / 2, 1, 1 / 2] (sJSBP k) 0 ![1, 1, 1]
          (manyNonconFluxV 1 1 eSBP eDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJSBP (fun _ ↦ ![1, 1, 1]) 0 ΔDG (fun _ ↦ dgGauss2Pf2g) sJDG 0 0 k)
          (manyNonconFluxP 1 1 eSBP eDG (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) (fun _ ↦ trap3Pg2f)
            sJSBP (fun _ ↦ ![1, 1, 1]) 0 ΔDG (fun _ ↦ dgGauss2Pf2g) sJDG 0 0 k)) +
        (∑ l : Fin 2, dgEdgeDissipation ![1, 1] (sJDG l) 0 0
          (manyDgNonconFluxV 1 1 eDG eSBP ΔDG (fun _ ↦ dgGauss2Pf2g) (fun _ ↦ dgGauss2Pg2f)
            sJDG 0 0 (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJSBP (fun _ ↦ ![1, 1, 1]) 0 l)
          (manyDgNonconFluxP 1 1 eDG eSBP ΔDG (fun _ ↦ dgGauss2Pf2g) (fun _ ↦ dgGauss2Pg2f)
            sJDG 0 0 (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJSBP (fun _ ↦ ![1, 1, 1]) 0 l)) < 0 := by
  intro glNodes sJSBP sJDG ΔDG
  have hΔ0 : ΔDG 0 = 1 / 2 := by simp [ΔDG]
  have hΔ1 : ΔDG 1 = 1 / 2 := by simp [ΔDG]
  have hΔDG_eq : ∀ l : Fin 2, ΔDG l = 1 / 2 := fun l ↦ by fin_cases l <;> [exact hΔ0; exact hΔ1]
  have hΔDG_pos : ∀ l : Fin 2, 0 < ΔDG l := fun l ↦ by rw [hΔDG_eq l]; norm_num
  have hsJSBP : ∀ k i, 0 < sJSBP k i := fun _ i ↦ by
    dsimp only [sJSBP]; rw [xi1SurfaceJacobian_leftBlock_east]; exact interfaceCurveSpeed_pos _
  have hsJDG : ∀ l q, 0 < sJDG l q := fun l q ↦ half_sinusoidal_sJ_pos glNodes l q
  have hcompDG : ∀ l : Fin 2, IsScaledHCompatibleProjection (ΔDG l)
      (Matrix.diagonal ![1, 1]) dgHalfLinearM dgGauss2Pf2g dgGauss2Pg2f := fun l ↦ by
    rw [hΔDG_eq l]; exact isScaledHCompatibleProjection_dgGauss2
  refine ⟨hΔ0, hΔ1, dgGauss2Pg2f_mul_dgGauss2Pf2g, isScaledHCompatibleProjection_dgGauss2,
    trap3Pg2f_mul_trap3Pf2g_ne_one,
    fun q ↦ by
      rw [hΔ0]; dsimp only [sJDG]
      simp only [↓reduceIte, xi1SurfaceJacobian_rightBottomBlock_west, glueFromRef_apply]
      rw [mul_div_cancel_left₀ _ (by norm_num)]; congr 1; ring,
    fun q ↦ by
      rw [hΔ1]; dsimp only [sJDG]; have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, xi1SurfaceJacobian_rightTopBlock_west, glueFromRef_apply]
      rw [mul_div_cancel_left₀ _ (by norm_num)]; congr 1; ring,
    oneBlockGlueEquiv 4, dgTwoByTwoEquivFour,
    fun α Z hα hZ pSBP vSBP pDG vDG ↦ sbpDgCoupling_dissipation_add_nonpos (oneBlockGlueEquiv 4)
      dgTwoByTwoEquivFour posDef_glue2LinearM hα hZ (reindex_oneBlockGlueEquiv glue2LinearM)
      reindex_dgTwoByTwoEquivFour_halfLinearM (fun _ ↦ zero_lt_one) hΔDG_pos hsJSBP hsJDG
      isScaledHCompatibleProjection_trap3_one hcompDG pSBP vSBP pDG vDG, ?_⟩
  have hadd := sbpDgCoupling_dissipation_add 1 1 (oneBlockGlueEquiv 4) dgTwoByTwoEquivFour
    posDef_glue2LinearM.isHermitian.isSymm (reindex_oneBlockGlueEquiv glue2LinearM)
    reindex_dgTwoByTwoEquivFour_halfLinearM (fun _ ↦ zero_lt_one) hΔDG_pos hsJSBP hsJDG
    isScaledHCompatibleProjection_trap3_one hcompDG (fun _ ↦ ![1, 1, 1]) 0 0 0
  simp only [Pi.zero_apply] at hadd; rw [hadd]
  have hzS : manyGlueProjState (oneBlockGlueEquiv 4) (fun _ ↦ 1) (fun _ ↦ trap3Pf2g) sJSBP 0 = 0 :=
    by ext j; simp [manyGlueProjState_def, scaledGlueProjState_def]
  have hzD : manyGlueProjState dgTwoByTwoEquivFour ΔDG (fun _ ↦ dgGauss2Pf2g) sJDG 0 = 0 := by
    ext j; simp [manyGlueProjState_def, scaledGlueProjState_def]
  rw [hzS, hzD]
  simp only [add_zero, sub_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_sub]
  linarith [manyGlueProj_trap3_ones_pos hsJSBP]

end CurvedSinusoidalWitnesses
end Papers.arxiv_1410_5746
