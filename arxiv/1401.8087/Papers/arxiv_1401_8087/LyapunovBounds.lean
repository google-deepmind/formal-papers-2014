module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Bierkens,
   "Non-reversible Metropolis-Hastings", arXiv:1401.8087 (arXiv:1401.8087v4),
   https://arxiv.org/abs/1401.8087 (Stat. Comput. 26, 1213-1228, 2016,
   DOI: 10.1007/s11222-015-9598-x). Original paper copyright (c) 2014 Joris Bierkens,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Bounds and Lyapunov Estimates for Non-Reversible Gaussian Proposals

This module formalizes the continuous-time Ornstein–Uhlenbeck spectral bounds from Section 4.3
and the discrete-time Lyapunov and covariance estimates from Appendix B of Joris Bierkens,
*Non-reversible Metropolis–Hastings* (`arXiv:1401.8087v4`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1401.8087».ouDrift`, `Papers.«arxiv-1401.8087».ouDrift_mul_add_mul_transpose`,
  `Papers.«arxiv-1401.8087».isHurwitzStable_ouDrift`,
  `Papers.«arxiv-1401.8087».infiniteControllabilityGramian_ouDrift_eq`,
  `Papers.«arxiv-1401.8087».tendsto_continuousControllabilityGramian_ouDrift`,
  `Papers.«arxiv-1401.8087».spectralAbscissa`,
  `Papers.«arxiv-1401.8087».spectralAbscissa_ouDrift_le_neg_inv`,
  `Papers.«arxiv-1401.8087».neg_trace_inv_div_card_le_spectralAbscissa_ouDrift`.
* `Papers.«arxiv-1401.8087».stepsizeBoundDenom`, `Papers.«arxiv-1401.8087».ouConstC1`,
  `Papers.«arxiv-1401.8087».ouConstC2`, `Papers.«arxiv-1401.8087».ouConstC1_le_ouConstC2`,
  `Papers.«arxiv-1401.8087».stepsizeBoundDenom_le_ouConstC2`,
  `Papers.«arxiv-1401.8087».exists_nonreversible_ouConstC1_eq_ouConstC2`.
* `Papers.«arxiv-1401.8087».isSchurStable_one_add_smul_ouDrift`,
  `Papers.«arxiv-1401.8087».spectralRadius_one_add_smul_ouDrift_lt_one`,
  `Papers.«arxiv-1401.8087».ouDiscLyapunovSol`, `Papers.«arxiv-1401.8087».ouDiscLyapunovSol_eq`,
  `Papers.«arxiv-1401.8087».eq_ouDiscLyapunovSol_of_eq`,
  `Papers.«arxiv-1401.8087».posDef_ouDiscLyapunovSol`,
  `Papers.«arxiv-1401.8087».ouJointCovMatrix`, `Papers.«arxiv-1401.8087».det_ouJointCovMatrix`,
  `Papers.«arxiv-1401.8087».ouJointCovMatrixInv`,
  `Papers.«arxiv-1401.8087».ouJointCovMatrix_inv_eq`,
  `Papers.«arxiv-1401.8087».posDef_ouJointCovMatrix`.
* `Papers.«arxiv-1401.8087».smul_le_ouDiscLyapunovSol`,
  `Papers.«arxiv-1401.8087».ouDiscLyapunovSol_eq_add_infiniteControllabilityGramian`,
  `Papers.«arxiv-1401.8087».vWeightedOpNorm`, `Papers.«arxiv-1401.8087».inner_inv_mul_ouDrift_le`,
  `Papers.«arxiv-1401.8087».vWeightedOpNorm_exp_smul_ouDrift_le`,
  `Papers.«arxiv-1401.8087».l2_opNorm_ouDrift_mul_ouDiscLyapunovSol_mul_transpose_le`,
  `Papers.«arxiv-1401.8087».ouDiscLyapunovSol_le_upper_smul`,
  `Papers.«arxiv-1401.8087».ouDiscLyapunovSol_le_self_and_inv_le`,
  `Papers.«arxiv-1401.8087».exists_posDef_vWeightedOpNorm_ouDrift_conj_gt`.

## Source correspondence

* Section 4.3: Eq. (21), continuous Lyapunov identity, covariance convergence, spectral bound
  $\mathfrak{s}(B) \le \mathfrak{s}(-V^{-1})$, constants $C_1, C_2$ (Eq. (25)), and Eq. (23):
  `ouDrift`, `isHurwitzStable_ouDrift`, `tendsto_continuousControllabilityGramian_ouDrift`,
  `spectralAbscissa_ouDrift_le_neg_inv`, `neg_trace_inv_div_card_le_spectralAbscissa_ouDrift`,
  `ouConstC1`, `ouConstC2`, `ouDiscLyapunovSol`, `ouDiscLyapunovSol_eq`.
* Appendix B: Lemma B.1, Eq. (40), Lemma B.2, Eq. (42), Lemma B.3, and Lemma B.4:
  `isSchurStable_one_add_smul_ouDrift`, `det_ouJointCovMatrix`, `ouJointCovMatrix_inv_eq`,
  `posDef_ouJointCovMatrix`, `smul_le_ouDiscLyapunovSol`, `inner_inv_mul_ouDrift_le`,
  `vWeightedOpNorm_exp_smul_ouDrift_le`, `l2_opNorm_ouDrift_mul_ouDiscLyapunovSol_mul_transpose_le`,
  `ouDiscLyapunovSol_le_upper_smul`.

## Formalization Notes

* In Lemma B.4, the source writes $0 \le C_1 < C_2$, whereas equality $C_1 = C_2$ occurs even for
  non-reversible skew-symmetric matrices (witnessed by
  `exists_nonreversible_ouConstC1_eq_ouConstC2`); the upper bounds hold for all $0 < C_1 \le C_2$.
* In the proof of Lemma B.4(iii), the source bounds $\|B X B'\|_V$ by $\|B\|_V^2 \|X\|_V$,
  conflating $B'$ with the $V$-adjoint (refuted on positive definite matrices by
  `exists_posDef_vWeightedOpNorm_ouDrift_conj_gt`). Both (iii) and (iv) hold for all
  $0 < h < 2 / C_2$ and are proved directly via $B V B^{\top} \le C_1 I$ and Stein monotonicity.
-/

public section

noncomputable section

namespace Papers.arxiv_1401_8087

open Filter Matrix Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Private Helpers -/

section PrivateHelpers

private lemma re_im_ne_zero {ι : Type*} {v : ι → ℂ} (hv : v ≠ 0) :
    (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
  by_contra h; push Not at h
  exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))

variable {ι : Type*} [Fintype ι]

private lemma dot_mulVec_tr (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma dot_skew_zero {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) (u : ι → ℝ) :
    u ⬝ᵥ (S *ᵥ u) = 0 := by
  have h1 := dot_mulVec_tr S u u
  rw [hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (S *ᵥ u) u] at h1; linarith

private lemma dot_skew_comm {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) (u v : ι → ℝ) :
    v ⬝ᵥ (S *ᵥ u) = -(u ⬝ᵥ (S *ᵥ v)) := by
  have h1 := dot_mulVec_tr S v u
  rwa [hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (S *ᵥ v) u] at h1

private lemma dot_eq_norm_sq (u : ι → ℝ) : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma dot_self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [dot_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hx (by simpa using congrArg WithLp.ofLp h))

private lemma re_im_dot_pos {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (fun i ↦ (v i).re) ⬝ᵥ (fun i ↦ (v i).re) + (fun i ↦ (v i).im) ⬝ᵥ (fun i ↦ (v i).im) := by
  have h1 : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (fun i ↦ (v i).re) := by
    rw [dot_eq_norm_sq]; exact sq_nonneg _
  have h2 : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (fun i ↦ (v i).im) := by
    rw [dot_eq_norm_sq]; exact sq_nonneg _
  rcases re_im_ne_zero hv with ha | hb
  · exact add_pos_of_pos_of_nonneg (dot_self_pos ha) h2
  · exact add_pos_of_nonneg_of_pos h1 (dot_self_pos hb)

private lemma eigenpair_re_im (A : Matrix ι ι ℝ) (z : ℂ) (v : ι → ℂ)
    (h : (A.map Complex.ofRealHom) *ᵥ v = z • v) :
    A *ᵥ (fun i ↦ (v i).re) = z.re • (fun i ↦ (v i).re) - z.im • (fun i ↦ (v i).im) ∧
    A *ᵥ (fun i ↦ (v i).im) = z.im • (fun i ↦ (v i).re) + z.re • (fun i ↦ (v i).im) := by
  constructor <;> funext i
  · simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun h i)
  · have hi := congrArg Complex.im (congrFun h i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofRealHom_eq_coe, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at hi ⊢; linarith

private lemma eigenpair_re_im_quad (A : Matrix ι ι ℝ) (z : ℂ) (v : ι → ℂ)
    (h : (A.map Complex.ofRealHom) *ᵥ v = z • v) :
    let a : ι → ℝ := fun i ↦ (v i).re
    let b : ι → ℝ := fun i ↦ (v i).im
    a ⬝ᵥ (A *ᵥ a) + b ⬝ᵥ (A *ᵥ b) = z.re * (a ⬝ᵥ a + b ⬝ᵥ b) ∧
    a ⬝ᵥ (A *ᵥ b) - b ⬝ᵥ (A *ᵥ a) = z.im * (a ⬝ᵥ a + b ⬝ᵥ b) := by
  obtain ⟨hre, him⟩ := eigenpair_re_im A z v h
  dsimp only
  rw [hre, him]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (fun i ↦ (v i).im) (fun i ↦ (v i).re)]
  exact ⟨by ring, by ring⟩

private lemma four_sq_skew_le {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) (u₁ u₂ : ι → ℝ) :
    (2 * (u₁ ⬝ᵥ (S *ᵥ u₂))) ^ 2 ≤
      (u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂) * ((S *ᵥ u₁) ⬝ᵥ (S *ᵥ u₁) + (S *ᵥ u₂) ⬝ᵥ (S *ᵥ u₂)) := by
  have inner_eq (x y : ι → ℝ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have h1 : |u₁ ⬝ᵥ (S *ᵥ u₂)| ≤ ‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 (S *ᵥ u₂)‖ := by
    rw [← inner_eq]; exact abs_real_inner_le_norm _ _
  have h2 : |u₁ ⬝ᵥ (S *ᵥ u₂)| ≤ ‖WithLp.toLp 2 u₂‖ * ‖WithLp.toLp 2 (S *ᵥ u₁)‖ := by
    rw [← abs_neg, ← dot_skew_comm hS, ← inner_eq]; exact abs_real_inner_le_norm _ _
  have hsq : (2 * (u₁ ⬝ᵥ (S *ᵥ u₂))) ^ 2 ≤
      (‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 (S *ᵥ u₂)‖ +
        ‖WithLp.toLp 2 u₂‖ * ‖WithLp.toLp 2 (S *ᵥ u₁)‖) ^ 2 := by
    rw [show (2 * (u₁ ⬝ᵥ (S *ᵥ u₂))) ^ 2 = (2 * |u₁ ⬝ᵥ (S *ᵥ u₂)|) ^ 2 by
      rw [mul_pow, mul_pow, sq_abs]]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [dot_eq_norm_sq u₁, dot_eq_norm_sq u₂, dot_eq_norm_sq (S *ᵥ u₁), dot_eq_norm_sq (S *ᵥ u₂)]
  nlinarith [sq_nonneg (‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 (S *ᵥ u₁)‖ -
    ‖WithLp.toLp 2 u₂‖ * ‖WithLp.toLp 2 (S *ᵥ u₂)‖)]

variable [DecidableEq ι]

private lemma posDef_inv_symm {V : Matrix ι ι ℝ} (hV : V.PosDef) : (V⁻¹)ᵀ = V⁻¹ :=
  hV.inv.isHermitian.isSymm.eq

private lemma rpow_half_inv_half {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (1 / 2) V * posSemidefRpow (-1 / 2) V = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring,
    posSemidefRpow_zero_of_posDef hV]

private lemma rpow_inv_half_half {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (-1 / 2) V * posSemidefRpow (1 / 2) V = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring,
    posSemidefRpow_zero_of_posDef hV]

private lemma rpow_half_half {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (1 / 2) V * posSemidefRpow (1 / 2) V = V := by
  rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring,
    posSemidefRpow_one hV.isHermitian]

private lemma rpow_inv_half_sq {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (-1 / 2) V * posSemidefRpow (-1 / 2) V = V⁻¹ := by
  have h1 : posSemidefRpow (-1) V * V = 1 := by
    calc posSemidefRpow (-1) V * V = posSemidefRpow (-1) V * posSemidefRpow 1 V := by
          rw [posSemidefRpow_one hV.isHermitian]
      _ = posSemidefRpow 0 V := by
          rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 : ℝ) + 1 = 0 by ring]
      _ = 1 := posSemidefRpow_zero_of_posDef hV
  rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring]
  exact (Matrix.inv_eq_left_inv h1).symm

private lemma rpow_inv_half_self {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (-1 / 2) V * V = posSemidefRpow (1 / 2) V := by
  calc posSemidefRpow (-1 / 2) V * V
      = posSemidefRpow (-1 / 2) V * (posSemidefRpow (1 / 2) V * posSemidefRpow (1 / 2) V) := by
        rw [rpow_half_half hV]
    _ = posSemidefRpow (1 / 2) V := by
        rw [← Matrix.mul_assoc, rpow_inv_half_half hV, Matrix.one_mul]

private lemma rpow_self_inv_half {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    V * posSemidefRpow (-1 / 2) V = posSemidefRpow (1 / 2) V := by
  calc V * posSemidefRpow (-1 / 2) V
      = (posSemidefRpow (1 / 2) V * posSemidefRpow (1 / 2) V) * posSemidefRpow (-1 / 2) V := by
        rw [rpow_half_half hV]
    _ = posSemidefRpow (1 / 2) V := by
        rw [Matrix.mul_assoc, rpow_half_inv_half hV, Matrix.mul_one]

private lemma rpow_half_inv {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    posSemidefRpow (1 / 2) V * V⁻¹ = posSemidefRpow (-1 / 2) V := by
  rw [← rpow_inv_half_sq hV, ← Matrix.mul_assoc, rpow_half_inv_half hV, Matrix.one_mul]

private lemma rpow_inv_half_right {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    V⁻¹ * posSemidefRpow (1 / 2) V = posSemidefRpow (-1 / 2) V := by
  rw [← rpow_inv_half_sq hV, Matrix.mul_assoc, rpow_inv_half_half hV, Matrix.mul_one]

private lemma dot_mulVec_le_norm (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 : x ⬝ᵥ (A *ᵥ x) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [v, dotProduct_comm]
  rw [h1, dot_eq_norm_sq]
  calc ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A v) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

private lemma l2_opNorm_posDef_pos [Nonempty ι] {V : Matrix ι ι ℝ} (hV : V.PosDef) : 0 < ‖V‖ := by
  rw [hV.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact lt_of_lt_of_le hV.minEigenvalue_pos hV.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma l2_opNorm_le_of_psd_le_smul {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hle : H ≤ c • (1 : Matrix ι ι ℝ)) : ‖H‖ ≤ c := by
  by_cases hne : Nonempty ι
  · rw [hH.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨k, hk⟩ := hH.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hk]
    let v : EuclideanSpace ℝ ι := hH.isHermitian.eigenvectorBasis k
    have hv_eig : H *ᵥ v.ofLp = hH.isHermitian.eigenvalues k • v.ofLp := by
      simpa [v] using hH.isHermitian.mulVec_eigenvectorBasis k
    have hnonneg := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v.ofLp
    have hdot_one : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [dot_eq_norm_sq]; simp [v]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_eig, hdot_one, mul_one] at hnonneg
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simpa [Subsingleton.elim H 0] using hc

private lemma conjugate_eigenpair {V : Matrix ι ι ℝ} (hV : V.PosDef) (M : Matrix ι ι ℝ)
    {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (hmv : (M.map Complex.ofRealHom) *ᵥ v = z • v) :
    let P := posSemidefRpow (-1 / 2) V
    let Q := posSemidefRpow (1 / 2) V
    let w := (P.map Complex.ofRealHom) *ᵥ v
    w ≠ 0 ∧ ((P * M * Q).map Complex.ofRealHom) *ᵥ w = z • w := by
  intro P Q w
  have hQP : (Q.map Complex.ofRealHom) * (P.map Complex.ofRealHom) = 1 := by
    rw [← Matrix.map_mul, rpow_half_inv_half hV]
    exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  refine ⟨fun hw0 ↦ hv ?_, ?_⟩
  · have h1 := congrArg ((Q.map Complex.ofRealHom) *ᵥ ·) hw0
    rwa [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  · dsimp only [w]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hQP, Matrix.mul_one, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul]

end PrivateHelpers

/-! ### 1. Continuous-Time Non-Reversible OU Drift and Spectral Bound -/

section ContinuousOU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-reversible Ornstein–Uhlenbeck drift matrix $B = -(I + S) V^{-1}$. -/
def ouDrift (V S : Matrix ι ι ℝ) : Matrix ι ι ℝ := -(1 + S) * V⁻¹

/-- Definitional unfolding of `ouDrift`. -/
theorem ouDrift_def (V S : Matrix ι ι ℝ) : ouDrift V S = -(1 + S) * V⁻¹ := by rfl

@[simp, grind =]
theorem ouDrift_apply (V S : Matrix ι ι ℝ) (i j : ι) :
    ouDrift V S i j = (-(1 + S) * V⁻¹) i j := by rfl

/-- Transpose of the OU drift when $V \succ 0$ and $S^{\top} = -S$:
$B^{\top} = -V^{-1} (I - S)$. -/
theorem transpose_ouDrift {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    (ouDrift V S)ᵀ = -V⁻¹ * (1 - S) := by
  rw [ouDrift_def, Matrix.transpose_mul, posDef_inv_symm hV, Matrix.transpose_neg,
    Matrix.transpose_add, Matrix.transpose_one, hS, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]

/-- Continuous-time Lyapunov identity $B V + V B^{\top} = -2 I$. -/
theorem ouDrift_mul_add_mul_transpose {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    ouDrift V S * V + V * (ouDrift V S)ᵀ = -(2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  rw [transpose_ouDrift hV hS, ouDrift_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hV.det_pos.ne'.isUnit, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV.det_pos.ne'.isUnit,
    Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

/-- The non-reversible OU drift $B = -(I + S) V^{-1}$ is Hurwitz stable. -/
theorem isHurwitzStable_ouDrift {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    (ouDrift V S).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  obtain ⟨hw_ne, hB_eig⟩ := conjugate_eigenpair hV (ouDrift V S) hv hmv
  let P := posSemidefRpow (-1 / 2) V
  let Btilde := P * ouDrift V S * posSemidefRpow (1 / 2) V
  have hBtilde : Btilde = -V⁻¹ - P * S * P := by
    dsimp only [Btilde, P]
    rw [ouDrift_def, Matrix.mul_assoc, Matrix.mul_assoc, rpow_inv_half_right hV, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, rpow_inv_half_sq hV,
      neg_add, sub_eq_add_neg, Matrix.mul_assoc]
  have hPSP : (P * S * P)ᵀ = -(P * S * P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_posSemidefRpow (-1 / 2) V).eq, hS,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hquad (u : ι → ℝ) : u ⬝ᵥ (Btilde *ᵥ u) = -(u ⬝ᵥ (V⁻¹ *ᵥ u)) := by
    rw [hBtilde, Matrix.sub_mulVec, dotProduct_sub, dot_skew_zero hPSP u, sub_zero,
      Matrix.neg_mulVec, dotProduct_neg]
  have hre := (eigenpair_re_im_quad Btilde z _ hB_eig).1
  rw [hquad, hquad] at hre
  have hpos := re_im_dot_pos hw_ne
  let a : ι → ℝ := fun i ↦ (((P.map Complex.ofRealHom) *ᵥ v) i).re
  let b : ι → ℝ := fun i ↦ (((P.map Complex.ofRealHom) *ᵥ v) i).im
  have ha0 : 0 ≤ a ⬝ᵥ (V⁻¹ *ᵥ a) := by
    simpa only [star_trivial] using hV.inv.posSemidef.dotProduct_mulVec_nonneg a
  have hb0 : 0 ≤ b ⬝ᵥ (V⁻¹ *ᵥ b) := by
    simpa only [star_trivial] using hV.inv.posSemidef.dotProduct_mulVec_nonneg b
  have hVpos : 0 < a ⬝ᵥ (V⁻¹ *ᵥ a) + b ⬝ᵥ (V⁻¹ *ᵥ b) := by
    rcases re_im_ne_zero hw_ne with ha | hb
    · have ha_pos : 0 < a ⬝ᵥ (V⁻¹ *ᵥ a) := by
        simpa only [star_trivial] using hV.inv.dotProduct_mulVec_pos ha
      linarith
    · have hb_pos : 0 < b ⬝ᵥ (V⁻¹ *ᵥ b) := by
        simpa only [star_trivial] using hV.inv.dotProduct_mulVec_pos hb
      linarith
  change -(a ⬝ᵥ (V⁻¹ *ᵥ a)) + -(b ⬝ᵥ (V⁻¹ *ᵥ b)) = z.re * (a ⬝ᵥ a + b ⬝ᵥ b) at hre
  change 0 < a ⬝ᵥ a + b ⬝ᵥ b at hpos
  nlinarith

/-- The target covariance `V` equals the infinite-horizon controllability Gramian
$2 \int_0^{\infty} e^{Bs} e^{B^{\top} s}\,ds$ of the non-reversible OU diffusion. -/
theorem infiniteControllabilityGramian_ouDrift_eq {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) :
    infiniteControllabilityGramian (ouDrift V S) (Real.sqrt 2 • (1 : Matrix ι ι ℝ)) = V := by
  symm
  refine
    (isHurwitzStable_ouDrift hV hS).eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  rw [ouDrift_mul_add_mul_transpose hV hS, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num),
    neg_smul]

/-- Convergence of the finite-horizon OU covariance
$\mathrm{Cov}(X(t)) = 2 \int_0^t e^{Bs} e^{B^{\top} s}\,ds$ to $V$ as $t \to \infty$. -/
theorem tendsto_continuousControllabilityGramian_ouDrift {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) :
    Tendsto (continuousControllabilityGramian (ouDrift V S) (Real.sqrt 2 • (1 : Matrix ι ι ℝ)))
      atTop (𝓝 V) := by
  simpa [infiniteControllabilityGramian_ouDrift_eq hV hS] using
    (isHurwitzStable_ouDrift hV hS).tendsto_continuousControllabilityGramian
      (Real.sqrt 2 • (1 : Matrix ι ι ℝ))

/-- The spectral abscissa $\mathfrak{s}(A) = \max\{\Re\lambda : \lambda \in \sigma(A)\}$. -/
def spectralAbscissa (A : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (A.map Complex.ofRealHom))

/-- Definitional unfolding of `spectralAbscissa`. -/
theorem spectralAbscissa_def (A : Matrix ι ι ℝ) :
    spectralAbscissa A = sSup (Complex.re '' spectrum ℂ (A.map Complex.ofRealHom)) := by rfl

/-- Every complex eigenvalue of `A` has real part at most `spectralAbscissa A`. -/
theorem re_le_spectralAbscissa {A : Matrix ι ι ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (A.map Complex.ofRealHom)) : z.re ≤ spectralAbscissa A :=
  le_csSup ((spectrum.isCompact (A.map Complex.ofRealHom)).image Complex.continuous_re).bddAbove
    ⟨z, hz, rfl⟩

/-- The spectral abscissa is attained by a complex eigenvalue of `A`. -/
theorem exists_mem_spectrum_re_eq_spectralAbscissa [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re = spectralAbscissa A :=
  ((spectrum.isCompact (A.map Complex.ofRealHom)).image Complex.continuous_re).sSup_mem
    ((spectrum.nonempty (A.map Complex.ofRealHom)).image Complex.re)

/-- For a real symmetric matrix, its spectral abscissa equals its largest eigenvalue. -/
theorem spectralAbscissa_eq_maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    spectralAbscissa A = hA.maxEigenvalue := by
  apply le_antisymm
  · obtain ⟨z, hz, hzr⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
    obtain ⟨v, hv, hmv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    have hre := (eigenpair_re_im_quad A z v hmv).1
    have hpos := re_im_dot_pos hv
    rw [← hzr]
    nlinarith [hA.dotProduct_le_maxEigenvalue_mul (fun i ↦ (v i).re),
      hA.dotProduct_le_maxEigenvalue_mul (fun i ↦ (v i).im)]
  · obtain ⟨k, hk⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hk]
    have hμ : (hA.eigenvalues k : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      let u : ι → ℝ := (hA.eigenvectorBasis k).ofLp
      refine ⟨fun i ↦ (u i : ℂ), fun h0 ↦ ?_, funext fun i ↦ ?_⟩
      · have hnorm := hA.eigenvectorBasis.orthonormal.1 k
        have hu0 : hA.eigenvectorBasis k = 0 :=
          WithLp.ofLp_injective 2 (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
        simp [hu0] at hnorm
      · have hu := congrArg Complex.ofReal (congrFun (hA.mulVec_eigenvectorBasis k) i)
        simpa [u, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using hu
    simpa using re_le_spectralAbscissa hμ

/-- Adding a skew-symmetric perturbation $-S V^{-1}$ never worsens the spectral abscissa:
$\mathfrak{s}(B) \le \mathfrak{s}(-V^{-1})$. -/
theorem spectralAbscissa_ouDrift_le_neg_inv [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) : spectralAbscissa (ouDrift V S) ≤ spectralAbscissa (-V⁻¹) := by
  rw [spectralAbscissa_eq_maxEigenvalue hV.inv.isHermitian.neg]
  obtain ⟨z, hz, hzr⟩ := exists_mem_spectrum_re_eq_spectralAbscissa (ouDrift V S)
  obtain ⟨v, hv, hmv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  obtain ⟨hw_ne, hB_eig⟩ := conjugate_eigenpair hV (ouDrift V S) hv hmv
  let P := posSemidefRpow (-1 / 2) V
  let Btilde := P * ouDrift V S * posSemidefRpow (1 / 2) V
  have hBtilde : Btilde = -V⁻¹ - P * S * P := by
    dsimp only [Btilde, P]
    rw [ouDrift_def, Matrix.mul_assoc, Matrix.mul_assoc, rpow_inv_half_right hV, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, rpow_inv_half_sq hV,
      neg_add, sub_eq_add_neg, Matrix.mul_assoc]
  have hPSP : (P * S * P)ᵀ = -(P * S * P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_posSemidefRpow (-1 / 2) V).eq, hS,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hquad (u : ι → ℝ) : u ⬝ᵥ (Btilde *ᵥ u) = u ⬝ᵥ ((-V⁻¹) *ᵥ u) := by
    rw [hBtilde, Matrix.sub_mulVec, dotProduct_sub, dot_skew_zero hPSP u, sub_zero]
  have hre := (eigenpair_re_im_quad Btilde z ((P.map Complex.ofRealHom) *ᵥ v) hB_eig).1
  rw [hquad, hquad] at hre
  have hpos := re_im_dot_pos hw_ne
  have ha := hV.inv.isHermitian.neg.dotProduct_le_maxEigenvalue_mul
    (fun i ↦ (((P.map Complex.ofRealHom) *ᵥ v) i).re)
  have hb := hV.inv.isHermitian.neg.dotProduct_le_maxEigenvalue_mul
    (fun i ↦ (((P.map Complex.ofRealHom) *ᵥ v) i).im)
  rw [← hzr]; dsimp only [P] at hre ha hb; nlinarith

/-- Trace lower bound on the spectral abscissa: $-\mathrm{tr}(V^{-1}) / n \le \mathfrak{s}(B)$. -/
theorem neg_trace_inv_div_card_le_spectralAbscissa_ouDrift [Nonempty ι] {V S : Matrix ι ι ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) :
    -(V⁻¹).trace / (Fintype.card ι : ℝ) ≤ spectralAbscissa (ouDrift V S) := by
  have htr_skew : (S * V⁻¹).trace = 0 := by
    have h1 : (S * V⁻¹).trace = ((S * V⁻¹)ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [Matrix.transpose_mul, posDef_inv_symm hV, hS, Matrix.mul_neg, Matrix.trace_neg,
      Matrix.trace_mul_comm V⁻¹ S] at h1; linarith
  have htr_B : (ouDrift V S).trace = -(V⁻¹).trace := by
    rw [ouDrift_def, Matrix.neg_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_neg,
      Matrix.trace_add, htr_skew, add_zero]
  let Bℂ : Matrix ι ι ℂ := (ouDrift V S).map Complex.ofRealHom
  have hcard_roots : Bℂ.charpoly.roots.card = Fintype.card ι := by
    rw [← (IsAlgClosed.splits Bℂ.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  have hroot_le : ∀ z ∈ Bℂ.charpoly.roots, z.re ≤ spectralAbscissa (ouDrift V S) := fun z hz ↦ by
    refine re_le_spectralAbscissa (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ?_)
    have heval : Bℂ.charpoly.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at heval
    obtain ⟨v, hv, hmv⟩ := heval
    exact ⟨v, hv, by simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv⟩
  have hsum_re (m : Multiset ℂ) (hm : ∀ z ∈ m, z.re ≤ spectralAbscissa (ouDrift V S)) :
      m.sum.re ≤ (m.card : ℝ) * spectralAbscissa (ouDrift V S) := by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [hm a (Multiset.mem_cons_self a s), ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have htr_re : (Bℂ.trace).re = (ouDrift V S).trace := by simp [Bℂ, Matrix.trace, Matrix.diag]
  rw [div_le_iff₀ hcard_pos, ← htr_B, ← htr_re, Matrix.trace_eq_sum_roots_charpoly Bℂ]
  simpa [hcard_roots, mul_comm] using hsum_re Bℂ.charpoly.roots hroot_le

end ContinuousOU

/-! ### 2. Constants $C_1$, $C_2$, Step-Size Bound, and Equality Witness -/

section StepSizeConstants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Denominator $\|V^{-1/2} (I - S^2) V^{-1/2}\|$ controlling the discrete step-size threshold. -/
def stepsizeBoundDenom (V S : Matrix ι ι ℝ) : ℝ :=
  ‖posSemidefRpow (-1 / 2) V * (1 - S ^ 2) * posSemidefRpow (-1 / 2) V‖

/-- Definitional unfolding of `stepsizeBoundDenom`. -/
theorem stepsizeBoundDenom_def (V S : Matrix ι ι ℝ) :
    stepsizeBoundDenom V S =
      ‖posSemidefRpow (-1 / 2) V * (1 - S ^ 2) * posSemidefRpow (-1 / 2) V‖ := by rfl

/-- Constant $C_1 = \|V^{-1/2} (I + S) V^{-1} (I - S) V^{1/2}\|$. -/
def ouConstC1 (V S : Matrix ι ι ℝ) : ℝ :=
  ‖posSemidefRpow (-1 / 2) V * (1 + S) * V⁻¹ * (1 - S) * posSemidefRpow (1 / 2) V‖

/-- Definitional unfolding of `ouConstC1`. -/
theorem ouConstC1_def (V S : Matrix ι ι ℝ) :
    ouConstC1 V S =
      ‖posSemidefRpow (-1 / 2) V * (1 + S) * V⁻¹ * (1 - S) * posSemidefRpow (1 / 2) V‖ := by rfl

/-- Constant $C_2 = \|V^{-1/2} (I + S) V^{-1/2}\|^2 \|V\|$. -/
def ouConstC2 (V S : Matrix ι ι ℝ) : ℝ :=
  ‖posSemidefRpow (-1 / 2) V * (1 + S) * posSemidefRpow (-1 / 2) V‖ ^ 2 * ‖V‖

/-- Definitional unfolding of `ouConstC2`. -/
theorem ouConstC2_def (V S : Matrix ι ι ℝ) :
    ouConstC2 V S =
      ‖posSemidefRpow (-1 / 2) V * (1 + S) * posSemidefRpow (-1 / 2) V‖ ^ 2 * ‖V‖ := by rfl

/-- Positivity of $\|V^{-1/2} (I - S^2) V^{-1/2}\|$. -/
theorem stepsizeBoundDenom_pos [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    0 < stepsizeBoundDenom V S := by
  have h1S2 : ((1 : Matrix ι ι ℝ) - S ^ 2).PosDef := by
    rw [sub_eq_add_neg, show -S ^ 2 = Sᵀ * S by rw [hS, Matrix.neg_mul, sq]]
    exact Matrix.PosDef.one.add_posSemidef
      (by simpa using Matrix.posSemidef_conjTranspose_mul_self S)
  have hconj := h1S2.conjTranspose_mul_mul_same
    (posSemidefRpow_posDef hV (-1 / 2)).mulVec_injective
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_posSemidefRpow (-1 / 2) V).eq] at hconj
  exact l2_opNorm_posDef_pos hconj

/-- Positivity of $C_1$ when $V \succ 0$ and $S^{\top} = -S$. -/
theorem ouConstC1_pos [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    0 < ouConstC1 V S := by
  rw [ouConstC1_def, norm_pos_iff]; intro h0
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  have hmid : (1 + S) * V⁻¹ * (1 - S) = 0 := by
    have h1 : Q * (P * (1 + S) * V⁻¹ * (1 - S) * Q) * P = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : Q * (P * (1 + S) * V⁻¹ * (1 - S) * Q) * P =
        (Q * P) * ((1 + S) * V⁻¹ * (1 - S)) * (Q * P) := by simp only [Matrix.mul_assoc]
    rwa [h2, rpow_half_inv_half hV, Matrix.one_mul, Matrix.mul_one] at h1
  have h1S : 1 - S = (1 + S)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hS, sub_eq_add_neg]
  have hpos : ((1 + S) * V⁻¹ * (1 - S)).PosDef := by
    rw [h1S]
    have hinj : Function.Injective (1 + S).vecMul := fun x y hxy ↦ by
      have h1 : (x - y) ⬝ᵥ ((x - y) ᵥ* (1 + S)) = 0 := by
        rw [Matrix.sub_vecMul, sub_eq_zero.mpr hxy, dotProduct_zero]
      rw [← Matrix.mulVec_transpose, ← h1S, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dot_skew_zero hS, sub_zero] at h1
      by_contra hne; exact (dot_self_pos (sub_ne_zero.mpr hne)).ne' h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hV.inv.mul_mul_conjTranspose_same hinj
  have hdiag := hpos.diag_pos (i := Classical.arbitrary ι); rw [hmid] at hdiag
  exact lt_irrefl 0 hdiag

private lemma rpow_one_add_skew_transpose {V S : Matrix ι ι ℝ} (hS : Sᵀ = -S) :
    (posSemidefRpow (-1 / 2) V * (1 + S) * posSemidefRpow (-1 / 2) V)ᵀ =
      posSemidefRpow (-1 / 2) V * (1 - S) * posSemidefRpow (-1 / 2) V := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_posSemidefRpow (-1 / 2) V).eq,
    Matrix.transpose_add, Matrix.transpose_one, hS, sub_eq_add_neg, Matrix.mul_assoc]

/-- Step-size denominator upper bound $\|V^{-1/2} (I - S^2) V^{-1/2}\| \le C_2$. -/
theorem stepsizeBoundDenom_le_ouConstC2 {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    stepsizeBoundDenom V S ≤ ouConstC2 V S := by
  let P := posSemidefRpow (-1 / 2) V; let M := P * (1 + S) * P
  have hfactor : P * (1 - S ^ 2) * P = M * V * Mᵀ := by
    have hsq : (1 : Matrix ι ι ℝ) - S ^ 2 = (1 + S) * (1 - S) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sq]; abel
    have hPV : P * V * P = 1 := by
      rw [Matrix.mul_assoc, rpow_self_inv_half hV, rpow_inv_half_half hV]
    rw [hsq, rpow_one_add_skew_transpose hS]
    calc P * ((1 + S) * (1 - S)) * P = P * (1 + S) * (P * V * P) * (1 - S) * P := by
          rw [hPV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M * V * (P * (1 - S) * P) := by dsimp only [M]; simp only [Matrix.mul_assoc]
  rw [stepsizeBoundDenom_def, ouConstC2_def]
  change ‖P * (1 - S ^ 2) * P‖ ≤ ‖M‖ ^ 2 * ‖V‖; rw [hfactor]
  calc ‖M * V * Mᵀ‖ ≤ ‖M * V‖ * ‖Mᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖M‖ * ‖V‖) * ‖Mᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul M V) (norm_nonneg _)
    _ = ‖M‖ ^ 2 * ‖V‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; ring

/-- Comparison $C_1 \le C_2$ for every positive definite $V$ and skew-symmetric $S$. -/
theorem ouConstC1_le_ouConstC2 {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    ouConstC1 V S ≤ ouConstC2 V S := by
  let P := posSemidefRpow (-1 / 2) V; let M := P * (1 + S) * P
  have hfactor : P * (1 + S) * V⁻¹ * (1 - S) * posSemidefRpow (1 / 2) V = M * Mᵀ * V := by
    rw [rpow_one_add_skew_transpose hS]
    calc P * (1 + S) * V⁻¹ * (1 - S) * posSemidefRpow (1 / 2) V
        = P * (1 + S) * (P * P) * (1 - S) * (P * V) := by
          rw [rpow_inv_half_sq hV, rpow_inv_half_self hV]
      _ = M * (P * (1 - S) * P) * V := by dsimp only [M]; simp only [Matrix.mul_assoc]
  rw [ouConstC1_def, ouConstC2_def]
  change ‖P * (1 + S) * V⁻¹ * (1 - S) * posSemidefRpow (1 / 2) V‖ ≤ ‖M‖ ^ 2 * ‖V‖; rw [hfactor]
  calc ‖M * Mᵀ * V‖ ≤ ‖M * Mᵀ‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖M‖ * ‖Mᵀ‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul M Mᵀ) (norm_nonneg _)
    _ = ‖M‖ ^ 2 * ‖V‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; ring

/-- Positivity of $C_2$ when $V \succ 0$ and $S^{\top} = -S$. -/
theorem ouConstC2_pos [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    0 < ouConstC2 V S :=
  lt_of_lt_of_le (ouConstC1_pos hV hS) (ouConstC1_le_ouConstC2 hV hS)

/-- Non-reversible witness refuting $C_1 < C_2$: taking $V = I_2$ and a nonzero $2 \times 2$
skew-symmetric matrix $S$ yields $C_1 = C_2$. -/
theorem exists_nonreversible_ouConstC1_eq_ouConstC2 :
    ∃ (V S : Matrix (Fin 2) (Fin 2) ℝ),
      V.PosDef ∧ Sᵀ = -S ∧ S ≠ 0 ∧ ouConstC1 V S = ouConstC2 V S := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hS_T : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  refine ⟨V, S, Matrix.PosDef.one, hS_T, fun h0 ↦ by simpa [S] using congrFun (congrFun h0 0) 1, ?_⟩
  have hVinv : V⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hV1 : ‖V‖ = 1 := by
    dsimp only [V]; rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hconj : (1 + S)ᴴ = 1 - S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_one,
      hS_T, sub_eq_add_neg]
  rw [ouConstC1_def, ouConstC2_def, posSemidefRpow_one_matrix, posSemidefRpow_one_matrix, hVinv,
    hV1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, mul_one, ← hconj, sq,
    ← Matrix.l2_opNorm_conjTranspose (1 + S), ← Matrix.l2_opNorm_conjTranspose_mul_self (1 + S)ᴴ,
    Matrix.conjTranspose_conjTranspose]

end StepSizeConstants

/-! ### 3. Discrete-Time Stability, Lyapunov Solution $R$, and Block Covariance $M$ -/

section DiscreteLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under $0 < h < 2 / \|V^{-1/2} (I - S^2) V^{-1/2}\|$, the drift update $I + h B$ is Schur
stable. -/
theorem isSchurStable_one_add_smul_ouDrift {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S)
    {h : ℝ} (hh0 : 0 < h) (hh : h * stepsizeBoundDenom V S < 2) :
    (1 + h • ouDrift V S).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  obtain ⟨v, hv, hmv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  obtain ⟨hw_ne, hAtilde_eig⟩ := conjugate_eigenpair hV (1 + h • ouDrift V S) hv hmv
  let P := posSemidefRpow (-1 / 2) V
  let Atilde := P * (1 + h • ouDrift V S) * posSemidefRpow (1 / 2) V
  have hAtilde : Atilde = 1 - h • (P * (1 + S) * P) := by
    dsimp only [Atilde, P]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, rpow_inv_half_half hV, ouDrift_def,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, rpow_inv_half_right hV,
      Matrix.neg_mul, Matrix.mul_neg, smul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  let w : ι → ℂ := (P.map Complex.ofRealHom) *ᵥ v
  let w₁ : ι → ℝ := fun i ↦ (w i).re; let w₂ : ι → ℝ := fun i ↦ (w i).im
  let u₁ : ι → ℝ := P *ᵥ w₁; let u₂ : ι → ℝ := P *ᵥ w₂
  have hw_pos : 0 < w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂ := re_im_dot_pos hw_ne
  have hP_inj := (posSemidefRpow_posDef hV (-1 / 2)).mulVec_injective
  have hu_pos : 0 < u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂ := by
    have h1 : 0 ≤ u₁ ⬝ᵥ u₁ := by rw [dot_eq_norm_sq]; exact sq_nonneg _
    have h2 : 0 ≤ u₂ ⬝ᵥ u₂ := by rw [dot_eq_norm_sq]; exact sq_nonneg _
    rcases re_im_ne_zero hw_ne with hw1 | hw2
    · exact add_pos_of_pos_of_nonneg (dot_self_pos fun h0 ↦
        hw1 (hP_inj (by rw [Matrix.mulVec_zero]; exact h0))) h2
    · exact add_pos_of_nonneg_of_pos h1 (dot_self_pos fun h0 ↦
        hw2 (hP_inj (by rw [Matrix.mulVec_zero]; exact h0)))
  have hdotP (x y : ι → ℝ) :
      x ⬝ᵥ ((P * (1 + S) * P) *ᵥ y) = (P *ᵥ x) ⬝ᵥ ((1 + S) *ᵥ (P *ᵥ y)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_tr,
      (isSymm_posSemidefRpow (-1 / 2) V).eq]
  obtain ⟨hre_q, him_q⟩ := eigenpair_re_im_quad Atilde lam w hAtilde_eig
  have hre_id : lam.re * (w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂) =
      (w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂) - h * (u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂) := by
    rw [← hre_q, hAtilde]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hdotP, Matrix.add_mulVec, dotProduct_add, dot_skew_zero hS,
      add_zero]; dsimp only [w₁, w₂, u₁, u₂]; ring
  have him_id : lam.im * (w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂) = -h * (2 * (u₁ ⬝ᵥ (S *ᵥ u₂))) := by
    rw [← him_q, hAtilde]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hdotP, Matrix.add_mulVec, dotProduct_add]
    change w₁ ⬝ᵥ w₂ - h * (u₁ ⬝ᵥ u₂ + u₁ ⬝ᵥ (S *ᵥ u₂)) -
        (w₂ ⬝ᵥ w₁ - h * (u₂ ⬝ᵥ u₁ + u₂ ⬝ᵥ (S *ᵥ u₁))) = _
    rw [dotProduct_comm w₂ w₁, dotProduct_comm u₂ u₁, dot_skew_comm hS u₁ u₂]; ring
  have hquad_bound (x : ι → ℝ) :
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + (S *ᵥ (P *ᵥ x)) ⬝ᵥ (S *ᵥ (P *ᵥ x)) ≤
        stepsizeBoundDenom V S * (x ⬝ᵥ x) := by
    have hS_sq : (S *ᵥ (P *ᵥ x)) ⬝ᵥ (S *ᵥ (P *ᵥ x)) = -((P *ᵥ x) ⬝ᵥ (S ^ 2 *ᵥ (P *ᵥ x))) := by
      rw [dot_mulVec_tr, hS, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, ← sq,
        dotProduct_comm]
    have heq : x ⬝ᵥ ((P * (1 - S ^ 2) * P) *ᵥ x) =
        (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + (S *ᵥ (P *ᵥ x)) ⬝ᵥ (S *ᵥ (P *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_tr,
        (isSymm_posSemidefRpow (-1 / 2) V).eq, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, hS_sq]; dsimp only [P]; ring
    rw [← heq, stepsizeBoundDenom_def]; exact dot_mulVec_le_norm (P * (1 - S ^ 2) * P) x
  set W : ℝ := w₁ ⬝ᵥ w₁ + w₂ ⬝ᵥ w₂
  set α : ℝ := u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂
  set β : ℝ := (S *ᵥ u₁) ⬝ᵥ (S *ᵥ u₁) + (S *ᵥ u₂) ⬝ᵥ (S *ᵥ u₂)
  have hαβ : α + β ≤ stepsizeBoundDenom V S * W := by
    have h1 := hquad_bound w₁; have h2 := hquad_bound w₂; dsimp only [W, α, β, u₁, u₂]; linarith
  have him_sq : (lam.im * W) ^ 2 ≤ h ^ 2 * α * β := by
    rw [him_id, neg_mul, neg_sq, mul_pow]
    linarith [mul_le_mul_of_nonneg_left (four_sq_skew_le hS u₁ u₂) (sq_nonneg h)]
  have hnorm_sq_W : ‖lam‖ ^ 2 * W ^ 2 < W ^ 2 := by
    have hprod : ‖lam‖ ^ 2 * W ^ 2 = (lam.re * W) ^ 2 + (lam.im * W) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hprod, hre_id]
    have hstep : h * (α + β) < 2 * W :=
      (mul_le_mul_of_nonneg_left hαβ hh0.le).trans_lt
        (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hh hw_pos)
    nlinarith [mul_lt_mul_of_pos_left hstep (mul_pos hh0 hu_pos)]
  have hnorm_sq_lt : ‖lam‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hw_pos]
  nlinarith [norm_nonneg lam]

/-- Spectral-radius criterion: $\mathfrak{r}(I + h B) < 1$ for
$0 < h < 2 / \|V^{-1/2} (I - S^2) V^{-1/2}\|$. -/
theorem spectralRadius_one_add_smul_ouDrift_lt_one [Nonempty ι] {V S : Matrix ι ι ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h : ℝ} (hh0 : 0 < h)
    (hh : h < 2 / stepsizeBoundDenom V S) :
    spectralRadius ℂ ((1 + h • ouDrift V S).map Complex.ofRealHom) < 1 := by
  rw [← Matrix.isSchurStable_iff_spectralRadius_lt_one]
  exact isSchurStable_one_add_smul_ouDrift hV hS hh0
    ((lt_div_iff₀ (stepsizeBoundDenom_pos hV hS)).mp hh)

/-- The discrete-time Lyapunov covariance matrix $R$ solving
$R = 2 h \sigma^2 I + (I + h B) R (I + h B)^{\top}$. -/
def ouDiscLyapunovSol (V S : Matrix ι ι ℝ) (h σ : ℝ) : Matrix ι ι ℝ :=
  Matrix.steinSeries (1 + h • ouDrift V S)ᵀ ((2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `ouDiscLyapunovSol`. -/
theorem ouDiscLyapunovSol_def (V S : Matrix ι ι ℝ) (h σ : ℝ) :
    ouDiscLyapunovSol V S h σ =
      Matrix.steinSeries (1 + h • ouDrift V S)ᵀ ((2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ)) := by rfl

/-- `ouDiscLyapunovSol V S h σ` solves $R = 2 h \sigma^2 I + (I + h B) R (I + h B)^{\top}$. -/
theorem ouDiscLyapunovSol_eq {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) :
    ouDiscLyapunovSol V S h σ =
      (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) +
        (1 + h • ouDrift V S) * ouDiscLyapunovSol V S h σ * (1 + h • ouDrift V S)ᵀ := by
  have hst := hschur.transpose.steinLinearMap_steinSeries ((2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ))
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hst
  exact eq_add_of_sub_eq hst

/-- Uniqueness of the discrete-time Lyapunov solution when $I + h B$ is Schur stable. -/
theorem eq_ouDiscLyapunovSol_of_eq {V S X : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable)
    (hX : X = (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) +
      (1 + h • ouDrift V S) * X * (1 + h • ouDrift V S)ᵀ) :
    X = ouDiscLyapunovSol V S h σ := by
  refine hschur.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]; exact sub_eq_of_eq_add hX

/-- Positive definiteness of $R$ for $h > 0$, $\sigma > 0$. -/
theorem posDef_ouDiscLyapunovSol {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (ouDiscLyapunovSol V S h σ).PosDef :=
  hschur.transpose.posDef_steinSeries (Matrix.PosDef.one.smul (by positivity))

/-- The $2n \times 2n$ joint Gaussian covariance matrix
$M = \begin{pmatrix} R & R (I + h B^{\top}) \\ (I + h B) R & R \end{pmatrix}$ on `ι ⊕ ι`. -/
def ouJointCovMatrix (V S : Matrix ι ι ℝ) (h σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (ouDiscLyapunovSol V S h σ)
    (ouDiscLyapunovSol V S h σ * (1 + h • ouDrift V S)ᵀ)
    ((1 + h • ouDrift V S) * ouDiscLyapunovSol V S h σ) (ouDiscLyapunovSol V S h σ)

/-- Definitional unfolding of `ouJointCovMatrix`. -/
theorem ouJointCovMatrix_def (V S : Matrix ι ι ℝ) (h σ : ℝ) :
    ouJointCovMatrix V S h σ =
      Matrix.fromBlocks (ouDiscLyapunovSol V S h σ)
        (ouDiscLyapunovSol V S h σ * (1 + h • ouDrift V S)ᵀ)
        ((1 + h • ouDrift V S) * ouDiscLyapunovSol V S h σ) (ouDiscLyapunovSol V S h σ) := by rfl

/-- Explicit block inverse of `ouJointCovMatrix` with $A = I + h B$ and $c = (2 h \sigma^2)^{-1}$.
-/
def ouJointCovMatrixInv (V S : Matrix ι ι ℝ) (h σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  let A := 1 + h • ouDrift V S
  let c := (2 * h * σ ^ 2)⁻¹
  Matrix.fromBlocks ((ouDiscLyapunovSol V S h σ)⁻¹ + c • (Aᵀ * A)) ((-c) • Aᵀ) ((-c) • A)
    (c • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `ouJointCovMatrixInv`. -/
theorem ouJointCovMatrixInv_def (V S : Matrix ι ι ℝ) (h σ : ℝ) :
    ouJointCovMatrixInv V S h σ =
      Matrix.fromBlocks
        ((ouDiscLyapunovSol V S h σ)⁻¹ +
          (2 * h * σ ^ 2)⁻¹ • ((1 + h • ouDrift V S)ᵀ * (1 + h • ouDrift V S)))
        ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S)ᵀ)
        ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S))
        ((2 * h * σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) := by rfl

/-- Block determinant identity $\det M = (2 h \sigma^2)^n \det R$. -/
theorem det_ouJointCovMatrix {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (ouJointCovMatrix V S h σ).det =
      (2 * h * σ ^ 2) ^ Fintype.card ι * (ouDiscLyapunovSol V S h σ).det := by
  let R := ouDiscLyapunovSol V S h σ; let A := 1 + h • ouDrift V S
  have hR_pos : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  let _ : Invertible R := Matrix.invertibleOfIsUnitDet R hR_pos.det_pos.ne'.isUnit
  rw [ouJointCovMatrix_def]
  change (Matrix.fromBlocks R (R * Aᵀ) (A * R) R).det = (2 * h * σ ^ 2) ^ Fintype.card ι * R.det
  rw [Matrix.det_fromBlocks₁₁]
  have hschur_comp : R - A * R * ⅟R * (R * Aᵀ) = (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) := by
    calc R - A * R * ⅟R * (R * Aᵀ) = R - A * (R * ⅟R) * R * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = R - A * R * Aᵀ := by rw [mul_invOf_self, Matrix.mul_one]
      _ = (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) := sub_eq_of_eq_add (ouDiscLyapunovSol_eq hschur)
  rw [hschur_comp, Matrix.det_smul, Matrix.det_one, mul_one, mul_comm]

/-- Verification of the explicit inverse block formula for $M^{-1}$. -/
theorem ouJointCovMatrix_inv_eq {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (ouJointCovMatrix V S h σ)⁻¹ = ouJointCovMatrixInv V S h σ := by
  let R := ouDiscLyapunovSol V S h σ; let A := 1 + h • ouDrift V S; let c := (2 * h * σ ^ 2)⁻¹
  have hR_inv : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul _ (posDef_ouDiscLyapunovSol hschur hh hσ).det_pos.ne'.isUnit
  have hc_mul : c * (2 * h * σ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hlyap : R - A * R * Aᵀ = (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) :=
    sub_eq_of_eq_add (ouDiscLyapunovSol_eq hschur)
  refine Matrix.inv_eq_left_inv ?_
  rw [ouJointCovMatrixInv_def, ouJointCovMatrix_def]
  change Matrix.fromBlocks (R⁻¹ + c • (Aᵀ * A)) ((-c) • Aᵀ) ((-c) • A) (c • 1) *
      Matrix.fromBlocks R (R * Aᵀ) (A * R) R = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
  · simp only [Matrix.add_mul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_assoc, hR_inv,
      add_neg_cancel_right]
  · calc (R⁻¹ + c • (Aᵀ * A)) * (R * Aᵀ) + (-c) • Aᵀ * R
        = R⁻¹ * R * Aᵀ + c • (Aᵀ * (A * R * Aᵀ)) - c • (Aᵀ * R) := by
          simp only [Matrix.add_mul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_assoc,
            sub_eq_add_neg]
      _ = Aᵀ - c • (Aᵀ * (R - A * R * Aᵀ)) := by
          rw [hR_inv, Matrix.one_mul, Matrix.mul_sub, smul_sub]; abel
      _ = 0 := by
          rw [hlyap, Matrix.mul_smul, Matrix.mul_one, smul_smul, hc_mul, one_smul, sub_self]
  · simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
  · calc (-c) • A * (R * Aᵀ) + c • 1 * R = c • (R - A * R * Aᵀ) := by
          simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
            smul_sub]; abel
      _ = 1 := by rw [hlyap, smul_smul, hc_mul, one_smul]

/-- Positive definiteness of the $2n \times 2n$ joint covariance matrix $M$. -/
theorem posDef_ouJointCovMatrix {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (ouJointCovMatrix V S h σ).PosDef := by
  let R := ouDiscLyapunovSol V S h σ; let A := 1 + h • ouDrift V S; let c := (2 * h * σ ^ 2)⁻¹
  have hR_pos : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hMinv_pos : (ouJointCovMatrixInv V S h σ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [ouJointCovMatrixInv_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_one]
      rw [posDef_inv_symm hR_pos]
    · let x : ι → ℝ := z ∘ Sum.inl; let y : ι → ℝ := z ∘ Sum.inr
      have hquad : star z ⬝ᵥ (ouJointCovMatrixInv V S h σ *ᵥ z) =
          x ⬝ᵥ (R⁻¹ *ᵥ x) + c * ((y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x)) := by
        have hdot_elim (a b c' d : ι → ℝ) :
            Sum.elim a b ⬝ᵥ Sum.elim c' d = a ⬝ᵥ c' + b ⬝ᵥ d := by
          simp [dotProduct, Fintype.sum_sum_type]
        rw [star_trivial, (Sum.elim_comp_inl_inr z).symm, ouJointCovMatrixInv_def]
        change Sum.elim x y ⬝ᵥ (Matrix.fromBlocks (R⁻¹ + c • (Aᵀ * A)) ((-c) • Aᵀ)
            ((-c) • A) (c • 1) *ᵥ Sum.elim x y) = _
        rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hdot_elim]
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
          Matrix.neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
          smul_eq_mul, sub_dotProduct]
        have h1 : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, dot_mulVec_tr, Matrix.transpose_transpose]
        have h2 : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
          rw [dot_mulVec_tr, Matrix.transpose_transpose]
        rw [h1, h2, dotProduct_comm y (A *ᵥ x)]; ring
      rw [hquad]
      have hx0 : 0 ≤ x ⬝ᵥ (R⁻¹ *ᵥ x) := by
        simpa using hR_pos.inv.posSemidef.dotProduct_mulVec_nonneg x
      have hy0 : 0 ≤ (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) := by rw [dot_eq_norm_sq]; exact sq_nonneg _
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy0' ↦ hz (funext fun s ↦ by
          cases s with | inl i => exact congrFun hx i | inr i => exact congrFun hy0' i)
        have hpos : 0 < c * ((y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x)) :=
          mul_pos hc_pos (dot_self_pos (by simpa [hx] using hy))
        linarith
      · linarith [show 0 < x ⬝ᵥ (R⁻¹ *ᵥ x) by simpa using hR_pos.inv.dotProduct_mulVec_pos hx,
          mul_nonneg hc_pos.le hy0]
  have hM_det : IsUnit (ouJointCovMatrix V S h σ).det := by
    rw [det_ouJointCovMatrix hschur hh hσ]
    exact (mul_pos (pow_pos (by positivity) _) hR_pos.det_pos).ne'.isUnit
  have hinv_inv : (ouJointCovMatrixInv V S h σ)⁻¹ = ouJointCovMatrix V S h σ := by
    rw [← ouJointCovMatrix_inv_eq hschur hh hσ, Matrix.nonsing_inv_nonsing_inv _ hM_det]
  rw [← hinv_inv]; exact hMinv_pos.inv

end DiscreteLyapunov

/-! ### 4. Lower Bound on $R$, Weighted Semigroup Decay, and Upper Bounds -/

section LyapunovEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma expand_one_add_smul_conj (B X : Matrix ι ι ℝ) (h : ℝ) :
    (1 + h • B) * X * (1 + h • B)ᵀ = X + h • (B * X + X * Bᵀ) + (h ^ 2) • (B * X * Bᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, smul_add]
  abel

private lemma isSchurStable_of_lt_two_div_C2 [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) {h : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) :
    (1 + h • ouDrift V S).IsSchurStable :=
  isSchurStable_one_add_smul_ouDrift hV hS hh0
    ((mul_le_mul_of_nonneg_left (stepsizeBoundDenom_le_ouConstC2 hV hS) hh0.le).trans_lt
      ((lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh))

/-- Continuous-time Lyapunov equation satisfied by $R$:
$B R + R B^{\top} = -(2 \sigma^2 I + h B R B^{\top})$. -/
theorem ouDrift_mul_ouDiscLyapunovSol_add_transpose {V S : Matrix ι ι ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : h ≠ 0) :
    ouDrift V S * ouDiscLyapunovSol V S h σ + ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ =
      -((2 * σ ^ 2) • (1 : Matrix ι ι ℝ) +
        h • (ouDrift V S * ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ)) := by
  let B := ouDrift V S; let R := ouDiscLyapunovSol V S h σ
  have hmul :
      h • (B * R + R * Bᵀ + ((2 * σ ^ 2) • (1 : Matrix ι ι ℝ) + h • (B * R * Bᵀ))) = 0 := by
    have h1 : (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) +
        (R + h • (B * R + R * Bᵀ) + h ^ 2 • (B * R * Bᵀ)) = R := by
      rw [← expand_one_add_smul_conj]; exact (ouDiscLyapunovSol_eq hschur).symm
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    nlinarith
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hmul).resolve_left hh)

/-- Exact infinite-horizon controllability Gramian decomposition
$R = \sigma^2 V + \int_0^{\infty} e^{Bs} (h B R B^{\top}) e^{B^{\top} s}\,ds$. -/
theorem ouDiscLyapunovSol_eq_add_infiniteControllabilityGramian {V S : Matrix ι ι ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h σ : ℝ} (hschur : (1 + h • ouDrift V S).IsSchurStable)
    (hh : 0 < h) (hσ : 0 < σ) :
    ouDiscLyapunovSol V S h σ =
      σ ^ 2 • V +
        infiniteControllabilityGramian (ouDrift V S)
          (Real.sqrt h • (ouDrift V S * posSemidefRpow (1 / 2) (ouDiscLyapunovSol V S h σ))) := by
  let B := ouDrift V S; let R := ouDiscLyapunovSol V S h σ
  have hdiff : B * (R - σ ^ 2 • V) + (R - σ ^ 2 • V) * Bᵀ =
      -((Real.sqrt h • (B * posSemidefRpow (1 / 2) R)) *
        (Real.sqrt h • (B * posSemidefRpow (1 / 2) R))ᵀ) := by
    have hfact : (Real.sqrt h • (B * posSemidefRpow (1 / 2) R)) *
        (Real.sqrt h • (B * posSemidefRpow (1 / 2) R))ᵀ = h • (B * R * Bᵀ) := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, (isSymm_posSemidefRpow (1 / 2) R).eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hh.le, Matrix.mul_assoc,
        ← Matrix.mul_assoc (posSemidefRpow (1 / 2) R),
        rpow_half_half (posDef_ouDiscLyapunovSol hschur hh hσ), ← Matrix.mul_assoc]
    rw [hfact, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc B * R - σ ^ 2 • (B * V) + (R * Bᵀ - σ ^ 2 • (V * Bᵀ))
        = (B * R + R * Bᵀ) - σ ^ 2 • (B * V + V * Bᵀ) := by rw [smul_add]; abel
      _ = -((2 * σ ^ 2) • (1 : Matrix ι ι ℝ) + h • (B * R * Bᵀ)) -
            σ ^ 2 • (-(2 : ℝ) • (1 : Matrix ι ι ℝ)) := by
          rw [ouDrift_mul_ouDiscLyapunovSol_add_transpose (σ := σ) hschur hh.ne',
            ouDrift_mul_add_mul_transpose hV hS]
      _ = -(h • (B * R * Bᵀ)) := by rw [smul_smul, mul_neg, neg_smul, mul_comm (σ ^ 2) 2]; abel
  exact eq_add_of_sub_eq'
    ((isHurwitzStable_ouDrift hV hS).eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      hdiff)

/-- Loewner lower bound $\sigma^2 V \preceq R$ for the discrete-time Lyapunov covariance $R$. -/
theorem smul_le_ouDiscLyapunovSol {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    σ ^ 2 • V ≤ ouDiscLyapunovSol V S h σ := by
  rw [Matrix.le_iff, ouDiscLyapunovSol_eq_add_infiniteControllabilityGramian hV hS hschur hh hσ,
    add_sub_cancel_left]
  exact Matrix.posSemidef_infiniteControllabilityGramian _ _

/-- Determinant lower bound $(\sigma^2)^n \det V \le \det R$. -/
theorem det_smul_le_det_ouDiscLyapunovSol {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S)
    {h σ : ℝ} (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (σ ^ 2) ^ Fintype.card ι * V.det ≤ (ouDiscLyapunovSol V S h σ).det := by
  simpa [Matrix.det_smul] using
    (hV.posSemidef.smul (sq_nonneg σ)).det_le_det (smul_le_ouDiscLyapunovSol hV hS hschur hh hσ)

/-- The $V$-weighted norm $\|x\|_V = \sqrt{\langle x, V^{-1} x \rangle}$ equals
$\|V^{-1/2} x\|_2$. -/
theorem weightedNorm_inv_eq_norm_posSemidefRpow {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm V⁻¹ x = ‖(posSemidefRpow (-1 / 2) V).toEuclideanLin x‖ :=
  Matrix.weightedNorm_eq_norm_toEuclideanLin
    (by rw [(isSymm_posSemidefRpow (-1 / 2) V).eq]; exact rpow_inv_half_sq hV) x

/-- Operator norm induced by the $V$-weighted norm: $\|K\|_V = \|V^{-1/2} K V^{1/2}\|$. -/
def vWeightedOpNorm (V K : Matrix ι ι ℝ) : ℝ :=
  ‖posSemidefRpow (-1 / 2) V * K * posSemidefRpow (1 / 2) V‖

/-- Definitional unfolding of `vWeightedOpNorm`. -/
theorem vWeightedOpNorm_def (V K : Matrix ι ι ℝ) :
    vWeightedOpNorm V K = ‖posSemidefRpow (-1 / 2) V * K * posSemidefRpow (1 / 2) V‖ := by rfl

/-- Submultiplicative action of `vWeightedOpNorm`: $\|K x\|_V \le \|K\|_V \|x\|_V$. -/
theorem weightedNorm_inv_toEuclideanLin_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (K : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm V⁻¹ (K.toEuclideanLin x) ≤
      vWeightedOpNorm V K * Matrix.weightedNorm V⁻¹ x := by
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  rw [weightedNorm_inv_eq_norm_posSemidefRpow hV, weightedNorm_inv_eq_norm_posSemidefRpow hV,
    vWeightedOpNorm_def]
  have hcomp : P.toEuclideanLin (K.toEuclideanLin x) =
      (P * K * Q).toEuclideanLin (P.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2
    change P *ᵥ (K *ᵥ x.ofLp) = (P * K * Q) *ᵥ (P *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      rpow_half_inv_half hV, Matrix.mul_one]
  rw [hcomp]; exact Matrix.l2_opNorm_mulVec (P * K * Q) (P.toEuclideanLin x)

/-- Strict dissipativity of the OU drift in the $V$-weighted inner product:
$\langle x, B x \rangle_V \le -\|x\|_V^2 / \|V\|$. -/
theorem inner_inv_mul_ouDrift_le [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) (x : EuclideanSpace ℝ ι) :
    ⟪x, (V⁻¹ * ouDrift V S).toEuclideanLin x⟫_ℝ ≤ -(Matrix.weightedNorm V⁻¹ x) ^ 2 / ‖V‖ := by
  let y : EuclideanSpace ℝ ι := (posSemidefRpow (-1 / 2) V).toEuclideanLin x
  let z : EuclideanSpace ℝ ι := (V⁻¹).toEuclideanLin x
  have hy_eq : y = (posSemidefRpow (1 / 2) V).toEuclideanLin z := by
    apply WithLp.ofLp_injective 2
    change posSemidefRpow (-1 / 2) V *ᵥ x.ofLp = posSemidefRpow (1 / 2) V *ᵥ (V⁻¹ *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, rpow_half_inv hV]
  have hhalf_sq : ‖posSemidefRpow (1 / 2) V‖ ^ 2 = ‖V‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, (isHermitian_posSemidefRpow (1 / 2) V).eq,
      rpow_half_half hV]
  have hy_sq_le : ‖y‖ ^ 2 ≤ ‖V‖ * ‖z‖ ^ 2 := by
    calc ‖y‖ ^ 2 ≤ (‖posSemidefRpow (1 / 2) V‖ * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by rw [hy_eq]; exact Matrix.l2_opNorm_mulVec _ z) 2
      _ = ‖V‖ * ‖z‖ ^ 2 := by rw [mul_pow, hhalf_sq]
  have hinner : ⟪x, (V⁻¹ * ouDrift V S).toEuclideanLin x⟫_ℝ = -‖z‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ((V⁻¹ * ouDrift V S) *ᵥ x.ofLp) ⬝ᵥ x.ofLp = -‖z‖ ^ 2
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, dot_mulVec_tr, posDef_inv_symm hV, ouDrift_def,
      Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, dotProduct_add, dot_skew_zero hS, add_zero, dot_eq_norm_sq]; rfl
  rw [hinner, weightedNorm_inv_eq_norm_posSemidefRpow hV, neg_div, neg_le_neg_iff,
    div_le_iff₀ (l2_opNorm_posDef_pos hV)]
  dsimp only [y] at hy_sq_le; linarith

/-- Alternate form of the $V$-weighted dissipativity estimate:
$\langle V^{-1} x, B x \rangle \le -\|x\|_V^2 / \|V\|$. -/
theorem inner_inv_toEuclideanLin_ouDrift_le [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) (x : EuclideanSpace ℝ ι) :
    ⟪(V⁻¹).toEuclideanLin x, (ouDrift V S).toEuclideanLin x⟫_ℝ ≤
      -(Matrix.weightedNorm V⁻¹ x) ^ 2 / ‖V‖ := by
  have heq : ⟪(V⁻¹).toEuclideanLin x, (ouDrift V S).toEuclideanLin x⟫_ℝ =
      ⟪x, (V⁻¹ * ouDrift V S).toEuclideanLin x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (ouDrift V S *ᵥ x.ofLp) ⬝ᵥ (V⁻¹ *ᵥ x.ofLp) =
      ((V⁻¹ * ouDrift V S) *ᵥ x.ofLp) ⬝ᵥ x.ofLp
    rw [dotProduct_comm _ x.ofLp, ← Matrix.mulVec_mulVec, dot_mulVec_tr, posDef_inv_symm hV,
      dotProduct_comm]
  rw [heq]; exact inner_inv_mul_ouDrift_le hV hS x

/-- Exponential contraction of the OU semigroup in the $V$-weighted operator norm:
$\|e^{s B}\|_V \le e^{-s / \|V\|}$ for all $s \ge 0$. -/
theorem vWeightedOpNorm_exp_smul_ouDrift_le [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) {s : ℝ} (hs : 0 ≤ s) :
    vWeightedOpNorm V (NormedSpace.exp (s • ouDrift V S)) ≤ Real.exp (-s / ‖V‖) := by
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  let Btilde := P * ouDrift V S * Q
  have hconj : P * NormedSpace.exp (s • ouDrift V S) * Q = NormedSpace.exp (s • Btilde) := by
    have h1 := Matrix.exp_conj P (s • ouDrift V S) (posSemidefRpow_posDef hV (-1 / 2)).isUnit
    rw [Matrix.inv_eq_left_inv (rpow_half_inv_half hV)] at h1
    rw [← h1]; congr 1; dsimp only [Btilde, P, Q]; rw [Matrix.mul_smul, Matrix.smul_mul]
  have hdiss : (Btilde + (1 / ‖V‖) • (1 : Matrix ι ι ℝ)).IsDissipative := by
    rw [Matrix.isDissipative_iff]; intro y
    let x : EuclideanSpace ℝ ι := Q.toEuclideanLin y
    have hy_eq : P.toEuclideanLin x = y := by
      apply WithLp.ofLp_injective 2; change P *ᵥ (Q *ᵥ y.ofLp) = y.ofLp
      rw [Matrix.mulVec_mulVec, rpow_inv_half_half hV, Matrix.one_mulVec]
    have hinner_eq :
        ⟪y, Btilde.toEuclideanLin y⟫_ℝ = ⟪x, (V⁻¹ * ouDrift V S).toEuclideanLin x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (Btilde *ᵥ y.ofLp) ⬝ᵥ y.ofLp =
        ((V⁻¹ * ouDrift V S) *ᵥ (Q *ᵥ y.ofLp)) ⬝ᵥ (Q *ᵥ y.ofLp)
      rw [dotProduct_comm _ y.ofLp, dotProduct_comm _ (Q *ᵥ y.ofLp)]
      symm
      have hQT : Qᵀ = Q := (isSymm_posSemidefRpow (1 / 2) V).eq
      rw [← hQT, ← dot_mulVec_tr Q, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc Q, rpow_half_inv hV, hQT]
    have hbound := inner_inv_mul_ouDrift_le hV hS x
    rw [weightedNorm_inv_eq_norm_posSemidefRpow hV, hy_eq, ← hinner_eq, neg_div] at hbound
    have hsplit : ⟪y, (Btilde + (1 / ‖V‖) • (1 : Matrix ι ι ℝ)).toEuclideanLin y⟫_ℝ =
        ⟪y, Btilde.toEuclideanLin y⟫_ℝ + ‖y‖ ^ 2 / ‖V‖ := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        show (1 : Matrix ι ι ℝ).toEuclideanLin y = y from
          WithLp.ofLp_injective 2 (Matrix.one_mulVec y.ofLp),
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, one_div_mul_eq_div]
    rw [hsplit]; linarith
  have hexp_le_one :
      ‖NormedSpace.exp (s • (Btilde + (1 / ‖V‖) • (1 : Matrix ι ι ℝ)))‖ ≤ 1 :=
    (Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp hdiss) s hs
  have hexp_split : NormedSpace.exp (s • (Btilde + (1 / ‖V‖) • (1 : Matrix ι ι ℝ))) =
      Real.exp (s / ‖V‖) • NormedSpace.exp (s • Btilde) := by
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      .restrictScalars ℚ ℝ _
    refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective ?_
    change Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (s • (Btilde + (1 / ‖V‖) • (1 : Matrix ι ι ℝ)))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Real.exp (s / ‖V‖) • NormedSpace.exp (s • Btilde))
    have hcomm : Commute (s • Matrix.toEuclideanCLM (𝕜 := ℝ) Btilde)
        ((s / ‖V‖) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :=
      ((Commute.one_right _).smul_left s).smul_right (s / ‖V‖)
    rw [Matrix.toEuclideanCLM_exp_smul, map_add, map_smul, map_one, smul_add, smul_smul,
      mul_one_div, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      map_smul, Matrix.toEuclideanCLM_exp_smul, mul_smul_comm, mul_one]
  rw [vWeightedOpNorm_def, hconj]
  rw [hexp_split, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hexp_le_one
  have hmul := mul_le_mul_of_nonneg_left hexp_le_one (Real.exp_pos (-s / ‖V‖)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, show -s / ‖V‖ + s / ‖V‖ = 0 by ring] at hmul
  simpa using hmul

private lemma ouDrift_mul_mul_transpose_le_ouConstC1 {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) :
    ouDrift V S * V * (ouDrift V S)ᵀ ≤ ouConstC1 V S • (1 : Matrix ι ι ℝ) := by
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  let H := ouDrift V S * V * (ouDrift V S)ᵀ
  have hH_eq : H = (1 + S) * V⁻¹ * (1 - S) := by
    dsimp only [H]
    rw [transpose_ouDrift hV hS, ouDrift_def, Matrix.mul_assoc (-(1 + S)),
      Matrix.nonsing_inv_mul _ hV.det_pos.ne'.isUnit, Matrix.mul_one, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [H]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hV.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hM1 : ‖P * H * Q‖ = ouConstC1 V S := by
    rw [ouConstC1_def, hH_eq]; congr 1; dsimp only [P, Q]; simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hH_herm.isSymm.eq]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    by_cases hne : Nonempty ι
    · have hmax_le : hH_herm.maxEigenvalue ≤ ouConstC1 V S := by
        obtain ⟨k, hk⟩ := hH_herm.isGreatest_range_eigenvalues_maxEigenvalue.1; rw [← hk]
        let u : ι → ℝ := (hH_herm.eigenvectorBasis k).ofLp
        let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (P *ᵥ u)
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
          have hPu : P *ᵥ u = 0 := by simpa [w] using congrArg WithLp.ofLp h0
          have hu_zero : u = 0 := (posSemidefRpow_posDef hV (-1 / 2)).mulVec_injective
            (by rw [Matrix.mulVec_zero]; exact hPu)
          have hu0 : hH_herm.eigenvectorBasis k = 0 := WithLp.ofLp_injective 2 hu_zero
          have hnorm := hH_herm.eigenvectorBasis.orthonormal.1 k; simp [hu0] at hnorm
        have hM1w : (P * H * Q).toEuclideanLin w = hH_herm.eigenvalues k • w := by
          apply WithLp.ofLp_injective 2
          change (P * H * Q) *ᵥ (P *ᵥ u) = hH_herm.eigenvalues k • (P *ᵥ u)
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, rpow_half_inv_half hV,
            Matrix.mul_one, ← Matrix.mulVec_mulVec, hH_herm.mulVec_eigenvectorBasis k,
            Matrix.mulVec_smul]
        have hnorm_le := Matrix.l2_opNorm_mulVec (P * H * Q) w
        change ‖(P * H * Q).toEuclideanLin w‖ ≤ _ at hnorm_le
        rw [hM1w, norm_smul, Real.norm_eq_abs, hM1] at hnorm_le
        exact (le_abs_self _).trans (le_of_mul_le_mul_right hnorm_le hw_pos)
      calc x ⬝ᵥ (H *ᵥ x) ≤ hH_herm.maxEigenvalue * (x ⬝ᵥ x) :=
            hH_herm.dotProduct_le_maxEigenvalue_mul x
        _ ≤ ouConstC1 V S * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right hmax_le (by rw [dot_eq_norm_sq]; exact sq_nonneg _)
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [dotProduct]

/-- Tight intermediate Loewner upper bound $R \preceq \frac{2 \sigma^2}{2 - h C_1} V$. -/
theorem ouDiscLyapunovSol_le_tight_smul [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) {h σ : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) (hσ : 0 < σ) :
    ouDiscLyapunovSol V S h σ ≤ (2 * σ ^ 2 / (2 - h * ouConstC1 V S)) • V := by
  have hschur := isSchurStable_of_lt_two_div_C2 hV hS hh0 hh
  have hhC2 : h * ouConstC2 V S < 2 := (lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh
  have h2C1_pos : 0 < 2 - h * ouConstC1 V S := by nlinarith [ouConstC1_le_ouConstC2 hV hS]
  let A := 1 + h • ouDrift V S; let c₀ : ℝ := 2 * σ ^ 2 / (2 - h * ouConstC1 V S)
  have hc₀_pos : 0 < c₀ := div_pos (by positivity) h2C1_pos
  have hsteinV : Matrix.steinLinearMap Aᵀ V =
      (2 * h) • (1 : Matrix ι ι ℝ) - h ^ 2 • (ouDrift V S * V * (ouDrift V S)ᵀ) := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    dsimp only [A]
    rw [expand_one_add_smul_conj, ouDrift_mul_add_mul_transpose hV hS, smul_smul, mul_neg,
      neg_smul, mul_comm h 2]; abel
  have hQ_psd : (Matrix.steinLinearMap Aᵀ (c₀ • V - ouDiscLyapunovSol V S h σ)).PosSemidef := by
    have hsteinR : Matrix.steinLinearMap Aᵀ (ouDiscLyapunovSol V S h σ) =
        (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) := hschur.transpose.steinLinearMap_steinSeries _
    rw [map_sub, map_smul, hsteinV, hsteinR]
    have hcoef : c₀ * (2 * h) - 2 * h * σ ^ 2 = c₀ * h ^ 2 * ouConstC1 V S := by
      dsimp only [c₀]; field_simp [h2C1_pos.ne']; ring
    have heq : c₀ • ((2 * h) • (1 : Matrix ι ι ℝ) - h ^ 2 • (ouDrift V S * V * (ouDrift V S)ᵀ)) -
          (2 * h * σ ^ 2) • (1 : Matrix ι ι ℝ) =
        (c₀ * h ^ 2) • (ouConstC1 V S • (1 : Matrix ι ι ℝ) - ouDrift V S * V * (ouDrift V S)ᵀ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hij : c₀ * (2 * h) * (if i = j then (1 : ℝ) else 0) -
          2 * h * σ ^ 2 * (if i = j then (1 : ℝ) else 0) =
          c₀ * h ^ 2 * ouConstC1 V S * (if i = j then (1 : ℝ) else 0) := by
        rw [← sub_mul, hcoef]
      linarith
    rw [heq]
    exact (Matrix.le_iff.mp (ouDrift_mul_mul_transpose_le_ouConstC1 hV hS)).smul
      (mul_nonneg hc₀_pos.le (sq_nonneg h))
  rw [Matrix.le_iff, hschur.transpose.eq_steinSeries_of_steinLinearMap_eq
    (P := c₀ • V - ouDiscLyapunovSol V S h σ) rfl]
  exact hschur.transpose.posSemidef_steinSeries hQ_psd

/-- Upper bound $\|B R B^{\top}\| \le \frac{2 \sigma^2 C_1}{2 - h C_2}$ for $0 < h < 2 / C_2$. -/
theorem l2_opNorm_ouDrift_mul_ouDiscLyapunovSol_mul_transpose_le [Nonempty ι]
    {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) {h σ : ℝ}
    (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) (hσ : 0 < σ) :
    ‖ouDrift V S * ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ‖ ≤
      2 * σ ^ 2 * ouConstC1 V S / (2 - h * ouConstC2 V S) := by
  have hC1_pos := ouConstC1_pos hV hS
  have hschur := isSchurStable_of_lt_two_div_C2 hV hS hh0 hh
  have hhC2 : h * ouConstC2 V S < 2 := (lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh
  have h2C2_pos : 0 < 2 - h * ouConstC2 V S := by linarith
  have h2C1_pos : 0 < 2 - h * ouConstC1 V S := by nlinarith [ouConstC1_le_ouConstC2 hV hS]
  have hBRB_psd : (ouDrift V S * ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_ouDiscLyapunovSol hschur hh0 hσ).posSemidef.mul_mul_conjTranspose_same (ouDrift V S)
  let c₀ : ℝ := 2 * σ ^ 2 / (2 - h * ouConstC1 V S)
  have hc₀_pos : 0 < c₀ := div_pos (by positivity) h2C1_pos
  have hBRB_le_c0 : ouDrift V S * ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ ≤
      (c₀ * ouConstC1 V S) • (1 : Matrix ι ι ℝ) := by
    have h1 : ouDrift V S * ouDiscLyapunovSol V S h σ * (ouDrift V S)ᵀ ≤
        c₀ • (ouDrift V S * V * (ouDrift V S)ᵀ) := by
      have htight := Matrix.le_iff.mp (ouDiscLyapunovSol_le_tight_smul hV hS hh0 hh hσ)
      rw [Matrix.le_iff]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul] using htight.mul_mul_conjTranspose_same (ouDrift V S)
    have h2 : c₀ • (ouDrift V S * V * (ouDrift V S)ᵀ) ≤
        (c₀ * ouConstC1 V S) • (1 : Matrix ι ι ℝ) := by
      rw [Matrix.le_iff, mul_smul, ← smul_sub]
      exact (Matrix.le_iff.mp (ouDrift_mul_mul_transpose_le_ouConstC1 hV hS)).smul hc₀_pos.le
    exact h1.trans h2
  refine (l2_opNorm_le_of_psd_le_smul hBRB_psd
    (mul_nonneg hc₀_pos.le hC1_pos.le) hBRB_le_c0).trans ?_
  dsimp only [c₀]; rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) h2C2_pos
    (by nlinarith [ouConstC1_le_ouConstC2 hV hS])

/-- Loewner upper bound $R \preceq \sigma^2 \frac{2 - h (C_2 - C_1)}{2 - h C_2} V$. -/
theorem ouDiscLyapunovSol_le_upper_smul [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) {h σ : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) (hσ : 0 < σ) :
    ouDiscLyapunovSol V S h σ ≤
      (σ ^ 2 * ((2 - h * (ouConstC2 V S - ouConstC1 V S)) / (2 - h * ouConstC2 V S))) • V := by
  have hC1_pos := ouConstC1_pos hV hS; have hC1_le_C2 := ouConstC1_le_ouConstC2 hV hS
  have hhC2 : h * ouConstC2 V S < 2 := (lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh
  have h2C2_pos : 0 < 2 - h * ouConstC2 V S := by linarith
  have h2C1_pos : 0 < 2 - h * ouConstC1 V S := by nlinarith
  have hscalar : 2 * σ ^ 2 / (2 - h * ouConstC1 V S) ≤
      σ ^ 2 * ((2 - h * (ouConstC2 V S - ouConstC1 V S)) / (2 - h * ouConstC2 V S)) := by
    rw [mul_div_assoc', div_le_div_iff₀ h2C1_pos h2C2_pos]
    have hdiff : σ ^ 2 * (2 - h * (ouConstC2 V S - ouConstC1 V S)) * (2 - h * ouConstC1 V S) -
        2 * σ ^ 2 * (2 - h * ouConstC2 V S) =
        σ ^ 2 * h ^ 2 * ouConstC1 V S * (ouConstC2 V S - ouConstC1 V S) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ σ ^ 2 * h ^ 2 * ouConstC1 V S)
      (sub_nonneg.mpr hC1_le_C2)]
  refine (ouDiscLyapunovSol_le_tight_smul hV hS hh0 hh hσ).trans ?_
  rw [Matrix.le_iff, ← sub_smul]; exact hV.posSemidef.smul (sub_nonneg.mpr hscalar)

/-- When $\sigma^2 \le \frac{2 - h C_2}{2 - h (C_2 - C_1)}$ and $0 < h < 2 / C_2$, the discrete
Lyapunov covariance satisfies $R \preceq V$ and hence $V^{-1} \preceq R^{-1}$. -/
theorem ouDiscLyapunovSol_le_self_and_inv_le [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) {h σ : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) (hσ : 0 < σ)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S))) :
    ouDiscLyapunovSol V S h σ ≤ V ∧ V⁻¹ ≤ (ouDiscLyapunovSol V S h σ)⁻¹ := by
  have hschur := isSchurStable_of_lt_two_div_C2 hV hS hh0 hh
  have hhC2 : h * ouConstC2 V S < 2 := (lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh
  have h2C2_pos : 0 < 2 - h * ouConstC2 V S := by linarith
  have hnum_pos : 0 < 2 - h * (ouConstC2 V S - ouConstC1 V S) := by
    nlinarith [ouConstC1_pos hV hS]
  have hprod_le_one :
      σ ^ 2 * ((2 - h * (ouConstC2 V S - ouConstC1 V S)) / (2 - h * ouConstC2 V S)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hσ_le (div_nonneg hnum_pos.le h2C2_pos.le)
    have hcancel : (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)) *
        ((2 - h * (ouConstC2 V S - ouConstC1 V S)) / (2 - h * ouConstC2 V S)) = 1 := by
      field_simp [h2C2_pos.ne', hnum_pos.ne']
    linarith
  have hR_le_V : ouDiscLyapunovSol V S h σ ≤ V := by
    refine (ouDiscLyapunovSol_le_upper_smul hV hS hh0 hh hσ).trans ?_
    rw [Matrix.le_iff]
    let k := σ ^ 2 * ((2 - h * (ouConstC2 V S - ouConstC1 V S)) / (2 - h * ouConstC2 V S))
    change (V - k • V).PosSemidef
    rw [show V - k • V = (1 - k) • V by rw [sub_smul, one_smul]]
    exact hV.posSemidef.smul (sub_nonneg.mpr hprod_le_one)
  exact ⟨hR_le_V, (posDef_ouDiscLyapunovSol hschur hh0 hσ).inv_le_inv hR_le_V⟩

private lemma vWeightedOpNorm_le_of_quad_le {V K : Matrix ι ι ℝ} (hV : V.PosDef) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, (K *ᵥ x) ⬝ᵥ (V⁻¹ *ᵥ (K *ᵥ x)) ≤ c ^ 2 * (x ⬝ᵥ (V⁻¹ *ᵥ x))) :
    vWeightedOpNorm V K ≤ c := by
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  rw [vWeightedOpNorm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
  have hquad_eq (z : ι → ℝ) : z ⬝ᵥ (V⁻¹ *ᵥ z) = ‖WithLp.toLp 2 (P *ᵥ z)‖ ^ 2 := by
    rw [← dot_eq_norm_sq, dot_mulVec_tr P, (isSymm_posSemidefRpow (-1 / 2) V).eq,
      Matrix.mulVec_mulVec, rpow_inv_half_sq hV, dotProduct_comm]
  have hy := h (Q *ᵥ y.ofLp)
  rw [hquad_eq (K *ᵥ (Q *ᵥ y.ofLp)), hquad_eq (Q *ᵥ y.ofLp),
    Matrix.mulVec_mulVec y.ofLp P Q, rpow_inv_half_half hV, Matrix.one_mulVec] at hy
  have hlhs : Matrix.toEuclideanCLM (𝕜 := ℝ) (P * K * Q) y =
      WithLp.toLp 2 (P *ᵥ (K *ᵥ (Q *ᵥ y.ofLp))) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM]
    change (P * K * Q) *ᵥ y.ofLp = P *ᵥ (K *ᵥ (Q *ᵥ y.ofLp))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (P * K * Q) y‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
    rw [hlhs, mul_pow]; exact hy
  dsimp only [P, Q] at hsq ⊢
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ)
    (posSemidefRpow (-1 / 2) V * K * posSemidefRpow (1 / 2) V) y),
    mul_nonneg hc (norm_nonneg y)]

/-- Non-submultiplicativity witness for $\|B X B^{\top}\|_V \le \|B\|_V^2 \|X\|_V$: for
$V = \mathrm{diag}(1, 4)$, nonzero skew-symmetric $S$, and $X = \mathrm{diag}(1, 1 / 16) \succ 0$,
one has $\|B\|_V^2 \|X\|_V < \|B X B^{\top}\|_V$. -/
theorem exists_posDef_vWeightedOpNorm_ouDrift_conj_gt :
    ∃ (V S X : Matrix (Fin 2) (Fin 2) ℝ),
      V.PosDef ∧ Sᵀ = -S ∧ S ≠ 0 ∧ X.PosDef ∧
      vWeightedOpNorm V (ouDrift V S) ^ 2 * vWeightedOpNorm V X <
        vWeightedOpNorm V (ouDrift V S * X * (ouDrift V S)ᵀ) := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 16]
  have hV : V.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX : X.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hSne : S ≠ 0 := fun h0 ↦ by simpa [S] using congrFun (congrFun h0 0) 1
  have hVinv : V⁻¹ = Vinv := Matrix.inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Vinv])
  have hX_norm : vWeightedOpNorm V X ≤ 1 := by
    refine vWeightedOpNorm_le_of_quad_le hV (by norm_num) fun x ↦ ?_
    rw [hVinv]
    simp only [X, Vinv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hB_norm : vWeightedOpNorm V (ouDrift V S) ≤ 5 / 4 := by
    refine vWeightedOpNorm_le_of_quad_le hV (by norm_num) fun x ↦ ?_
    rw [ouDrift_def, hVinv]
    have hBx0 : ((-(1 + S) * Vinv) *ᵥ x) 0 = -x 0 - x 1 / 4 := by
      simp [S, Vinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hBx1 : ((-(1 + S) * Vinv) *ᵥ x) 1 = x 0 - x 1 / 4 := by
      simp [S, Vinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [Vinv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hBx0, hBx1]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hw_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Matrix.weightedNorm V⁻¹ z ^ 2 = z.ofLp ⬝ᵥ (Vinv *ᵥ z.ofLp) := by
    rw [weightedNorm_inv_eq_norm_posSemidefRpow hV, ← hVinv]
    change ‖WithLp.toLp 2 (posSemidefRpow (-1 / 2) V *ᵥ z.ofLp)‖ ^ 2 = z.ofLp ⬝ᵥ (V⁻¹ *ᵥ z.ofLp)
    rw [← dot_eq_norm_sq, dot_mulVec_tr (posSemidefRpow (-1 / 2) V),
      (isSymm_posSemidefRpow (-1 / 2) V).eq, Matrix.mulVec_mulVec, rpow_inv_half_sq hV,
      dotProduct_comm]
  have hu_norm : Matrix.weightedNorm V⁻¹ u = 1 := by
    have hsq : Matrix.weightedNorm V⁻¹ u ^ 2 = 1 := by
      rw [hw_eq]; simp [u, Vinv, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; norm_num
    have hnn : 0 ≤ Matrix.weightedNorm V⁻¹ u := by
      rw [weightedNorm_inv_eq_norm_posSemidefRpow hV]; exact norm_nonneg _
    nlinarith
  let K := ouDrift V S * X * (ouDrift V S)ᵀ
  have hKu0 : (K *ᵥ u.ofLp) 0 = -255 / 128 := by
    change (((ouDrift V S * X) * (ouDrift V S)ᵀ) *ᵥ u.ofLp) 0 = -255 / 128
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_ouDrift hV hS, ouDrift_def, hVinv]
    simp [u, S, Vinv, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hKu1 : (K *ᵥ u.ofLp) 1 = 257 / 128 := by
    change (((ouDrift V S * X) * (ouDrift V S)ᵀ) *ᵥ u.ofLp) 1 = 257 / 128
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_ouDrift hV hS, ouDrift_def, hVinv]
    simp [u, S, Vinv, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hKu_sq : (255 / 128 : ℝ) ^ 2 < Matrix.weightedNorm V⁻¹ (K.toEuclideanLin u) ^ 2 := by
    rw [hw_eq]
    have hofLp : (K.toEuclideanLin u).ofLp = K *ᵥ u.ofLp := rfl
    rw [hofLp]
    simp only [Vinv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hKu0, hKu1]
    norm_num
  have hKu_gt : (255 / 128 : ℝ) < Matrix.weightedNorm V⁻¹ (K.toEuclideanLin u) := by
    have hnn : 0 ≤ Matrix.weightedNorm V⁻¹ (K.toEuclideanLin u) := by
      rw [weightedNorm_inv_eq_norm_posSemidefRpow hV]; exact norm_nonneg _
    nlinarith
  have hK_lower : (255 / 128 : ℝ) < vWeightedOpNorm V K := by
    have hle := weightedNorm_inv_toEuclideanLin_le hV K u
    rw [hu_norm, mul_one] at hle
    exact hKu_gt.trans_le hle
  have hB_nn : 0 ≤ vWeightedOpNorm V (ouDrift V S) := by
    rw [vWeightedOpNorm_def]; exact norm_nonneg _
  have hX_nn : 0 ≤ vWeightedOpNorm V X := by rw [vWeightedOpNorm_def]; exact norm_nonneg _
  have hprod_le : vWeightedOpNorm V (ouDrift V S) ^ 2 * vWeightedOpNorm V X ≤ 25 / 16 := by
    have hsq : vWeightedOpNorm V (ouDrift V S) ^ 2 ≤ (5 / 4) ^ 2 :=
      pow_le_pow_left₀ hB_nn hB_norm 2
    nlinarith
  exact ⟨V, S, X, hV, hS, hSne, hX, by linarith⟩

end LyapunovEstimates

end Papers.arxiv_1401_8087
