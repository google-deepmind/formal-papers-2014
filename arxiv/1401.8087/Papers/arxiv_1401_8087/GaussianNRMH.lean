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

public import Papers.arxiv_1401_8087.Euclidean
public import Papers.arxiv_1401_8087.LyapunovBounds
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Non-Reversible Metropolis–Hastings for Multivariate Gaussian Targets

This module formalizes Section 4.3, Appendix B (Gaussian compatibility proof), and the Section 5
Gaussian lower-bound dominance corollary of Joris Bierkens,
*Non-reversible Metropolis–Hastings* (`arXiv:1401.8087v4`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1401.8087».ouTailGramian`, `Papers.«arxiv-1401.8087».ouTailGramian_eq`,
  `Papers.«arxiv-1401.8087».tendsto_inv_mul_log_opNorm_exp_smul`,
  `Papers.«arxiv-1401.8087».tendsto_ouTailGramian_log_rate`.
* `Papers.«arxiv-1401.8087».ouTargetDensity`, `Papers.«arxiv-1401.8087».ouProposalDensity`,
  `Papers.«arxiv-1401.8087».ouProposalKernel`, `Papers.«arxiv-1401.8087».ouStationaryDensity`,
  `Papers.«arxiv-1401.8087».ouJointDensity`, `Papers.«arxiv-1401.8087».ouVorticityDensity`,
  `Papers.«arxiv-1401.8087».ouJointDensity_eq`,
  `Papers.«arxiv-1401.8087».invariant_ouProposalKernel_multivariateGaussian`,
  `Papers.«arxiv-1401.8087».setIntegral_ouVorticityDensity_prod_univ`.
* `Papers.«arxiv-1401.8087».ouTargetProposalPrecision`,
  `Papers.«arxiv-1401.8087».ouTargetDensity_mul_ouProposalDensity_eq`,
  `Papers.«arxiv-1401.8087».ouJointCovMatrix_inv_sub_ouTargetProposalPrecision`,
  `Papers.«arxiv-1401.8087».ouScaledVorticity_add_target_proposal_nonneg`,
  `Papers.«arxiv-1401.8087».isCompatibleEuclideanVorticity_ouScaledVorticity`,
  `Papers.«arxiv-1401.8087».ouGaussianNRMHKernel`,
  `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel`,
  `Papers.«arxiv-1401.8087».isReversible_ouGaussianNRMHKernel_iff`,
  `Papers.«arxiv-1401.8087».not_isReversible_ouGaussianNRMHKernel_of_ne_zero`.
* `Papers.«arxiv-1401.8087».invariant_euclideanNRMHKernel_of_gaussian_lower_bound`,
  `Papers.«arxiv-1401.8087».exists_nonreversible_ouGaussianNRMHKernel`.

## Source correspondence

* Section 4.3: tail covariance decay rate (`ouTailGramian`, `ouTailGramian_eq`,
  `tendsto_inv_mul_log_opNorm_exp_smul`, `tendsto_ouTailGramian_log_rate`), discretized OU proposal
  and stationary distribution (`ouProposalDensity`, `ouProposalKernel`, `ouStationaryDensity`,
  `invariant_ouProposalKernel_multivariateGaussian`), vorticity density Eq. (24) (`ouJointDensity`,
  `ouVorticityDensity`, `setIntegral_ouVorticityDensity_prod_univ`), and Theorem 4.2
  (`ouScaledVorticity_add_target_proposal_nonneg`,
  `isCompatibleEuclideanVorticity_ouScaledVorticity`, `ouGaussianNRMHKernel`,
  `invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel`,
  `isReversible_ouGaussianNRMHKernel_iff`, `not_isReversible_ouGaussianNRMHKernel_of_ne_zero`).
* Appendix B: Eq. (41) (`ouJointDensity_eq`), Eq. (43) (`ouTargetProposalPrecision`,
  `ouTargetDensity_mul_ouProposalDensity_eq`, `ouJointCovMatrix_inv_sub_ouTargetProposalPrecision`).
* Section 5: Gaussian lower-bound dominance
  (`invariant_euclideanNRMHKernel_of_gaussian_lower_bound`).
-/

public section

noncomputable section

namespace Papers.arxiv_1401_8087

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped MeasureTheory ProbabilityTheory

/-! ### 1. OU Tail Covariance Identity and Logarithmic Decay Rate -/

section OUTailConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tail Gramian $\int_t^{\infty} e^{s B} e^{s B^{\top}}\,\mathrm{d}s$ of $B = -(I + S) V^{-1}$. -/
def ouTailGramian (V S : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  ∫ s in Ioi t, NormedSpace.exp (s • ouDrift V S) * NormedSpace.exp (s • (ouDrift V S)ᵀ)

theorem ouTailGramian_def (V S : Matrix ι ι ℝ) (t : ℝ) :
    ouTailGramian V S t =
      ∫ s in Ioi t, NormedSpace.exp (s • ouDrift V S) * NormedSpace.exp (s • (ouDrift V S)ᵀ) := by
  rfl

private def mulLeftRightCLM (L R : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (LinearMap.mulLeft ℝ L |>.comp (LinearMap.mulRight ℝ R)).toContinuousLinearMap

private lemma mulLeftRightCLM_apply (L R X : Matrix ι ι ℝ) :
    mulLeftRightCLM L R X = L * X * R := by simp [mulLeftRightCLM, Matrix.mul_assoc]

/-- Exact factorization $\int_t^{\infty} e^{s B} e^{s B^{\top}}\,\mathrm{d}s =
\frac{1}{2} e^{t B} V e^{t B^{\top}}$ for $V \succ 0$ and $S^{\top} = -S$. -/
theorem ouTailGramian_eq {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) (t : ℝ) :
    ouTailGramian V S t = (1 / 2 : ℝ) •
      (NormedSpace.exp (t • ouDrift V S) * V * NormedSpace.exp (t • (ouDrift V S)ᵀ)) := by
  let B := ouDrift V S
  have hint0 : IntegrableOn (fun u : ℝ ↦ NormedSpace.exp (u • B) * NormedSpace.exp (u • Bᵀ))
      (Ici (0 : ℝ)) := by
    simpa [Matrix.mul_one] using
      (isHurwitzStable_ouDrift hV hS).integrableOn_exp_smul_mul_exp_smul_transpose 1
  have hbase : ∫ u in Ici (0 : ℝ), NormedSpace.exp (u • B) * NormedSpace.exp (u • Bᵀ) =
      (1 / 2 : ℝ) • V := by
    have hgram := infiniteControllabilityGramian_ouDrift_eq hV hS
    rw [Matrix.infiniteControllabilityGramian_def] at hgram
    have hsqrt : Real.sqrt 2 • (1 : Matrix ι ι ℝ) * (Real.sqrt 2 • (1 : Matrix ι ι ℝ))ᵀ =
        (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num)]
    have hinner (u : ℝ) : NormedSpace.exp (u • B) *
        (Real.sqrt 2 • (1 : Matrix ι ι ℝ) * (Real.sqrt 2 • (1 : Matrix ι ι ℝ))ᵀ) *
        NormedSpace.exp (u • Bᵀ) = (2 : ℝ) • (NormedSpace.exp (u • B) * NormedSpace.exp (u • Bᵀ)) :=
      by rw [hsqrt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hgram' : (2 : ℝ) • ∫ u in Ici (0 : ℝ),
        NormedSpace.exp (u • B) * NormedSpace.exp (u • Bᵀ) = V := by
      rw [← integral_smul]; simpa only [B, hinner] using hgram
    rw [← hgram', smul_smul]; norm_num
  have hpre : (Homeomorph.addLeft t) ⁻¹' Ici t = Ici (0 : ℝ) := by ext u; simp [mem_Ici]
  have hshift : ∫ s in Ici t, NormedSpace.exp (s • B) * NormedSpace.exp (s • Bᵀ) =
      ∫ u in Ici (0 : ℝ), NormedSpace.exp ((t + u) • B) * NormedSpace.exp ((t + u) • Bᵀ) := by
    have mp := measurePreserving_add_left (μ := (volume : Measure ℝ)) t
    rw [← hpre, ← mp.setIntegral_preimage_emb (Homeomorph.addLeft t).measurableEmbedding]; rfl
  have hsplit (u : ℝ) : NormedSpace.exp ((t + u) • B) * NormedSpace.exp ((t + u) • Bᵀ) =
      mulLeftRightCLM (NormedSpace.exp (t • B)) (NormedSpace.exp (t • Bᵀ))
        (NormedSpace.exp (u • B) * NormedSpace.exp (u • Bᵀ)) := by
    let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    rw [NormedSpace.exp_add_smul B t u, add_comm t u, NormedSpace.exp_add_smul Bᵀ u t,
      mulLeftRightCLM_apply]; simp only [Matrix.mul_assoc]
  rw [ouTailGramian_def, setIntegral_congr_set Ioi_ae_eq_Ici, hshift]
  simp_rw [hsplit]
  rw [(mulLeftRightCLM (NormedSpace.exp (t • B)) (NormedSpace.exp (t • Bᵀ))).integral_comp_comm
    hint0, hbase, map_smul, mulLeftRightCLM_apply]

private lemma map_exp_smul_mulVec_eigenvector (A : Matrix ι ι ℝ) {z : ℂ} {v : ι → ℂ}
    (hmv : (A.map Complex.ofRealHom) *ᵥ v = z • v) (t : ℝ) :
    ((NormedSpace.exp (t • A)).map Complex.ofRealHom) *ᵥ v = Complex.exp ((t : ℂ) * z) • v := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  funext i
  let L : Matrix ι ι ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ((M.map Complex.ofRealHom) *ᵥ v) i
      map_add' := fun M N ↦ by simp [Matrix.map_add, Matrix.add_mulVec]
      map_smul' := fun c M ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
  have hL_mul (M : Matrix ι ι ℝ) : L (M * A) = z * L M := by
    change (((M * A).map Complex.ofRealHom) *ᵥ v) i = z * (((M.map Complex.ofRealHom) *ᵥ v) i)
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) * z) * L (NormedSpace.exp (s • A))
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * z) (-z) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).neg.mul_const z)
    have h3 : HasDerivAt (fun r : ℝ ↦ L (NormedSpace.exp (r • A)))
        (z * L (NormedSpace.exp (s • A))) s := by
      have hc := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)
      rwa [hL_mul] at hc
    exact (h1.cexp.mul h3).congr_deriv (by ring)
  have h0 : g t = v i := (is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0).trans <| by
    dsimp [g, L]; rw [zero_smul, NormedSpace.exp_zero,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.one_mulVec]; simp
  have hmul := congrArg (Complex.exp ((t : ℂ) * z) * ·) h0
  dsimp [g] at hmul
  rwa [← mul_assoc, ← Complex.exp_add, show (t : ℂ) * z + -(t : ℂ) * z = 0 by ring,
    Complex.exp_zero, one_mul] at hmul

private lemma exp_mul_spectralAbscissa_le_opNorm_exp_smul [Nonempty ι] (A : Matrix ι ι ℝ)
    (t : ℝ) : Real.exp (t * spectralAbscissa A) ≤ ‖NormedSpace.exp (t • A)‖ := by
  obtain ⟨z, hz, hzr⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  obtain ⟨v, hv, hmv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  let E := NormedSpace.exp (t • A)
  have hEv := map_exp_smul_mulVec_eigenvector A hmv t
  let u₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).re)
  let u₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).im)
  let w : ι → ℂ := Complex.exp ((t : ℂ) * z) • v
  have hre : (E.toEuclideanLin u₁).ofLp = fun i ↦ (w i).re := by
    ext i; simpa [E, u₁, w, Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun hEv i)
  have him : (E.toEuclideanLin u₂).ofLp = fun i ↦ (w i).im := by
    ext i; simpa [E, u₂, w, Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun hEv i)
  have hsum_Eu : ‖E.toEuclideanLin u₁‖ ^ 2 + ‖E.toEuclideanLin u₂‖ ^ 2 =
      Real.exp (t * spectralAbscissa A) ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hre, him,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm_sq (c : ℂ) : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm_sq (w i), show u₁.ofLp i ^ 2 + u₂.ofLp i ^ 2 = ‖v i‖ ^ 2 from hnorm_sq (v i)]
    simp [w, Complex.norm_exp, hzr, mul_pow]
  have hpos : 0 < ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hu1 : u₁ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖])
    have hu2 : u₂ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖])
    exact hv (funext fun i ↦ Complex.ext (congrFun (congrArg WithLp.ofLp hu1) i)
      (congrFun (congrArg WithLp.ofLp hu2) i))
  have hle (u : EuclideanSpace ℝ ι) : ‖E.toEuclideanLin u‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec E u) 2).trans_eq (mul_pow _ _ 2)
  have hsq : Real.exp (t * spectralAbscissa A) ^ 2 ≤ ‖E‖ ^ 2 := by nlinarith [hle u₁, hle u₂]
  nlinarith [Real.exp_pos (t * spectralAbscissa A), norm_nonneg E]

/-- Asymptotic logarithmic growth rate $\lim_{t \to \infty} \frac{1}{t} \log \|e^{t A}\| =
\mathfrak{s}(A)$ in spectral norm. -/
theorem tendsto_inv_mul_log_opNorm_exp_smul [Nonempty ι] (A : Matrix ι ι ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / t) * Real.log ‖NormedSpace.exp (t • A)‖)
      atTop (𝓝 (spectralAbscissa A)) := by
  let s := spectralAbscissa A
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hlog := (Real.log_exp (t * s)).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) (exp_mul_spectralAbscissa_le_opNorm_exp_smul A t))
    have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr ht.le)
    rw [← mul_assoc, one_div_mul_cancel ht.ne', one_mul] at hmul; exact ha.trans_le hmul
  · let ε := (b - s) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let A' : Matrix ι ι ℝ := A - (s + ε) • (1 : Matrix ι ι ℝ)
    have hA' : A'.IsHurwitzStable := by
      rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro μ v hv hmv
      change (A'.map Complex.ofRealHom) *ᵥ v = μ • v at hmv
      have hAv : (A.map Complex.ofRealHom) *ᵥ v = (μ + ((s + ε : ℝ) : ℂ)) • v := by
        dsimp only [A'] at hmv; ext i; have hi := congrFun hmv i
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_mul,
          Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply] at hi ⊢
        rw [sub_eq_iff_eq_add] at hi; rw [hi, add_mul]; congr 1; simp [apply_ite Complex.ofReal]
      have hre := re_le_spectralAbscissa
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hAv⟩)
      simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith
    obtain ⟨K, _, hK, _, hbound⟩ := hA'.exists_l2_opNorm_exp_smul_le
    filter_upwards [eventually_gt_atTop (max (0 : ℝ) (|Real.log K| / ε))] with t ht
    have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
    have htK : |Real.log K| / ε < t := (le_max_right _ _).trans_lt ht
    have hexp_eq : NormedSpace.exp (t • A) =
        Real.exp (t * (s + ε)) • NormedSpace.exp (t • A') := by
      let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      rw [show t • A = t • A' + (t * (s + ε)) • (1 : Matrix ι ι ℝ) by
        dsimp [A']; rw [smul_sub, smul_smul, sub_add_cancel],
        NormedSpace.exp_add_of_commute (((Commute.one_right A').smul_left t).smul_right _),
        NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one]
    have hnorm_pos := (Real.exp_pos _).trans_le (exp_mul_spectralAbscissa_le_opNorm_exp_smul A t)
    have hnorm_le : ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * (s + ε)) * K := by
      rw [hexp_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((hbound t ht0.le).trans
        (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.mpr (by nlinarith)))) (Real.exp_pos _).le
    have hlog_le : Real.log ‖NormedSpace.exp (t • A)‖ ≤ t * (s + ε) + Real.log K :=
      (Real.log_le_log hnorm_pos hnorm_le).trans_eq
        (by rw [Real.log_mul (Real.exp_pos _).ne' hK.ne', Real.log_exp])
    have hK_div : (1 / t) * Real.log K < ε :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_nonneg.mpr ht0.le)).trans_lt
        (by rw [one_div_mul_eq_div, div_lt_iff₀ ht0]
            exact ((div_lt_iff₀ hε).mp htK).trans_eq (mul_comm t ε))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr ht0.le)
    rw [mul_add, ← mul_assoc, one_div_mul_cancel ht0.ne', one_mul] at hmul
    dsimp [ε] at hmul hK_div; linarith

/-- Logarithmic decay rate $\lim_{t \to \infty} \frac{1}{t} \log \|\int_t^{\infty} e^{s B}
e^{s B^{\top}}\,\mathrm{d}s\| = 2 \mathfrak{s}(B)$ of the OU tail covariance. -/
theorem tendsto_ouTailGramian_log_rate [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef)
    (hS : Sᵀ = -S) :
    Tendsto (fun t : ℝ ↦ (1 / t) * Real.log ‖ouTailGramian V S t‖)
      atTop (𝓝 (2 * spectralAbscissa (ouDrift V S))) := by
  let B := ouDrift V S
  let P := posSemidefRpow (-1 / 2) V; let Q := posSemidefRpow (1 / 2) V
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]; rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef,
      show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, posSemidefRpow_zero_of_posDef hV]
  have hQQ : Q * Q = V := by
    dsimp only [Q]; rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, posSemidefRpow_one hV.isHermitian]
  have h1_pos : 0 < ‖(1 : Matrix ι ι ℝ)‖ := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hQP_pos : 0 < ‖Q‖ * ‖P‖ := h1_pos.trans_le (hQP ▸ Matrix.l2_opNorm_mul Q P)
  have hP_pos : 0 < ‖P‖ := by nlinarith [norm_nonneg Q, norm_nonneg P]
  have hQ_pos : 0 < ‖Q‖ := by nlinarith [norm_nonneg Q, norm_nonneg P]
  have hnorm_tail (t : ℝ) :
      ‖ouTailGramian V S t‖ = (1 / 2 : ℝ) * ‖NormedSpace.exp (t • B) * Q‖ ^ 2 := by
    have hQT : Qᵀ = Q := (isSymm_posSemidefRpow (1 / 2) V).eq
    have hfact : NormedSpace.exp (t • B) * V * NormedSpace.exp (t • Bᵀ) =
        (NormedSpace.exp (t • B) * Q) * (NormedSpace.exp (t • B) * Q)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hQT,
        ← Matrix.transpose_smul, Matrix.exp_transpose, ← hQQ]
      simp only [Matrix.mul_assoc]
    rw [ouTailGramian_eq hV hS t, hfact, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← Matrix.star_eq_conjTranspose, CStarRing.norm_self_mul_star, sq]
  have hbd (t : ℝ) : 0 < ‖NormedSpace.exp (t • B)‖ ∧ 0 < ‖NormedSpace.exp (t • B) * Q‖ ∧
      ‖NormedSpace.exp (t • B)‖ ≤ ‖NormedSpace.exp (t • B) * Q‖ * ‖P‖ := by
    have hexp := (Real.exp_pos _).trans_le (exp_mul_spectralAbscissa_le_opNorm_exp_smul B t)
    have hle : ‖NormedSpace.exp (t • B)‖ ≤ ‖NormedSpace.exp (t • B) * Q‖ * ‖P‖ := by
      simpa only [Matrix.mul_assoc, hQP, Matrix.mul_one] using
        Matrix.l2_opNorm_mul (NormedSpace.exp (t • B) * Q) P
    exact ⟨hexp, by nlinarith [norm_nonneg (NormedSpace.exp (t • B) * Q)], hle⟩
  have hfn (C : ℝ) : Tendsto (fun t : ℝ ↦ (1 / t) * C +
      2 * ((1 / t) * Real.log ‖NormedSpace.exp (t • B)‖)) atTop (𝓝 (2 * spectralAbscissa B)) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 / t) * C) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.mul_const C
    simpa [zero_add] using h0.add ((tendsto_inv_mul_log_opNorm_exp_smul B).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hfn (Real.log (1 / 2) - 2 * Real.log ‖P‖)) (hfn (Real.log (1 / 2) + 2 * Real.log ‖Q‖)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨hexp, hEQ, hle⟩ := hbd t
    have h1 := (Real.log_le_log hexp hle).trans_eq (Real.log_mul hEQ.ne' hP_pos.ne')
    have h2 : Real.log (1 / 2) - 2 * Real.log ‖P‖ + 2 * Real.log ‖NormedSpace.exp (t • B)‖ ≤
        Real.log ‖ouTailGramian V S t‖ := by
      rw [hnorm_tail t, Real.log_mul (by norm_num) (pow_pos hEQ 2).ne', Real.log_pow,
        Nat.cast_ofNat]; linarith
    linarith [mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr ht.le)]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨hexp, hEQ, _⟩ := hbd t
    have h1 := (Real.log_le_log hEQ (Matrix.l2_opNorm_mul (NormedSpace.exp (t • B)) Q)).trans_eq
      (Real.log_mul hexp.ne' hQ_pos.ne')
    have h2 : Real.log ‖ouTailGramian V S t‖ ≤
        Real.log (1 / 2) + 2 * Real.log ‖Q‖ + 2 * Real.log ‖NormedSpace.exp (t • B)‖ := by
      rw [hnorm_tail t, Real.log_mul (by norm_num) (pow_pos hEQ 2).ne', Real.log_pow,
        Nat.cast_ofNat]; linarith
    linarith [mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr ht.le)]

end OUTailConvergence

/-! ### 2. Canonical Gaussian Densities, Proposal Kernel, and Stationarity of $\mathcal{N}(0, R)$ -/

section GaussianProposalAndStationarity

variable {n : ℕ}

private lemma dot_mulVec_tr (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma pdfReal_apply_eq (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2) := by
  simpa [Fintype.card_fin] using
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) x

private lemma continuous_multivariateGaussianPDFReal_comp {α : Type*} [TopologicalSpace α]
    {m : α → EuclideanSpace ℝ (Fin n)} (hm : Continuous m) (S : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : α × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.Probability.multivariateGaussianPDFReal (m p.1) S p.2) := by
  have heq : (fun p : α × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.Probability.multivariateGaussianPDFReal (m p.1) S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - m p.1, S⁻¹.toEuclideanLin (p.2 - m p.1)⟫_ℝ / 2) :=
    funext fun p ↦ pdfReal_apply_eq (m p.1) S p.2
  rw [heq]
  have hdiff : Continuous (fun p : α × EuclideanSpace ℝ (Fin n) ↦ p.2 - m p.1) :=
    continuous_snd.sub (hm.comp continuous_fst)
  exact continuous_const.mul (Real.continuous_exp.comp
    ((hdiff.inner (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hdiff)).neg.div_const 2))

private lemma integrable_and_integral_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume ∧
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal m S y = 1 := by
  let f := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hf_meas : Measurable f := TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hf_nn : ∀ y, 0 ≤ f y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
  have hlint : ∫⁻ y, ENNReal.ofReal (f y) ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussianPDF_def,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, measure_univ]
  have hint : Integrable f volume := ⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (hlint ▸ ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] using
    congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)).trans
      hlint)

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ⟪u, M.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; exact dotProduct_comm (M *ᵥ u.ofLp) u.ofLp

private lemma blockPrecision_quad (P A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    Sum.elim x y ⬝ᵥ (Matrix.fromBlocks (P + c • (Aᵀ * A)) ((-c) • Aᵀ) ((-c) • A)
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Sum.elim x y) =
      x ⬝ᵥ (P *ᵥ x) + c * ((y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x)) := by
  have hdot (a b c' d : Fin n → ℝ) : Sum.elim a b ⬝ᵥ Sum.elim c' d = a ⬝ᵥ c' + b ⬝ᵥ d := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hdot]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, sub_dotProduct]
  have h1 : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_tr, Matrix.transpose_transpose]
  have h2 : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by rw [dot_mulVec_tr, Matrix.transpose_transpose]
  rw [h1, h2, dotProduct_comm y (A *ᵥ x)]; ring

private lemma reverseBlockPrecision_quad (P Q L : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (x y : Fin n → ℝ) :
    Sum.elim y x ⬝ᵥ (Matrix.fromBlocks Q (-(Q * L)) (-(Lᵀ * Q)) (P + Lᵀ * Q * L) *ᵥ
        Sum.elim y x) = x ⬝ᵥ (P *ᵥ x) + (y - L *ᵥ x) ⬝ᵥ (Q *ᵥ (y - L *ᵥ x)) := by
  have hdot (a b c' d : Fin n → ℝ) : Sum.elim a b ⬝ᵥ Sum.elim c' d = a ⬝ᵥ c' + b ⬝ᵥ d := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hdot]
  simp only [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_neg]
  have h1 : x ⬝ᵥ ((Lᵀ * Q) *ᵥ y) = (L *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_tr, Matrix.transpose_transpose]
  have h2 : x ⬝ᵥ ((Lᵀ * Q * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (Q *ᵥ (L *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_tr, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec]
  have h3 : y ⬝ᵥ ((Q * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_tr Q, hQ, dotProduct_comm]
  have h3' : y ⬝ᵥ (Q *ᵥ (L *ᵥ x)) = (L *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by rw [Matrix.mulVec_mulVec, h3]
  rw [h1, h2, h3]; simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, h3']; ring

/-- Centered Gaussian target Lebesgue density $\pi(x) = \mathcal{N}(0, V)(x)$. -/
def ouTargetDensity (V : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 V

theorem ouTargetDensity_def (V : Matrix (Fin n) (Fin n) ℝ) :
    ouTargetDensity V = TauCeti.Probability.multivariateGaussianPDFReal 0 V := by rfl

@[simp, grind =]
theorem ouTargetDensity_apply (V : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ouTargetDensity V x = TauCeti.Probability.multivariateGaussianPDFReal 0 V x := by rfl

/-- Explicit exponential formula for `ouTargetDensity`. -/
theorem ouTargetDensity_eq_exp (V : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ouTargetDensity V x = (2 * Real.pi) ^ (-(n : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x, V⁻¹.toEuclideanLin x⟫_ℝ / 2) := by
  rw [ouTargetDensity_apply, pdfReal_apply_eq, sub_zero]

/-- Strict positivity of `ouTargetDensity` when $V \succ 0$. -/
theorem ouTargetDensity_pos {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < ouTargetDensity V x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hV.det_pos 0 x

/-- Nonnegativity of `ouTargetDensity`. -/
theorem ouTargetDensity_nonneg (V : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ouTargetDensity V x :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 V x

/-- Measurability of `ouTargetDensity`. -/
theorem measurable_ouTargetDensity (V : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (ouTargetDensity V) :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 V

/-- Lebesgue integrability of `ouTargetDensity` when $V \succ 0$. -/
theorem integrable_ouTargetDensity {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) :
    Integrable (ouTargetDensity V) volume :=
  (integrable_and_integral_multivariateGaussianPDFReal 0 hV).1

/-- Normalization $\int \pi(x)\,\mathrm{d}x = 1$ of `ouTargetDensity` when $V \succ 0$. -/
theorem integral_ouTargetDensity {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) :
    ∫ x, ouTargetDensity V x = 1 :=
  (integrable_and_integral_multivariateGaussianPDFReal 0 hV).2

/-- `withDensity` of `ouTargetDensity` recovers `multivariateGaussian 0 V`. -/
theorem withDensity_ouTargetDensity {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ouTargetDensity V x)) =
      ProbabilityTheory.multivariateGaussian 0 V := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV 0,
    TauCeti.Probability.multivariateGaussianPDF_def]; rfl

/-- Euler–Maruyama Gaussian proposal Lebesgue density
$q(x, y) = \mathcal{N}((I + h B) x, 2 h \sigma^2 I)(y)$. -/
def ouProposalDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ((1 + h • ouDrift V S).toEuclideanLin x)
    ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y

theorem ouProposalDensity_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouProposalDensity V S h σ = fun x y ↦ TauCeti.Probability.multivariateGaussianPDFReal
      ((1 + h • ouDrift V S).toEuclideanLin x)
      ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by rfl

@[simp, grind =]
theorem ouProposalDensity_apply (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ouProposalDensity V S h σ x y = TauCeti.Probability.multivariateGaussianPDFReal
      ((1 + h • ouDrift V S).toEuclideanLin x)
      ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by rfl

/-- Explicit isotropic Gaussian exponential formula for `ouProposalDensity` when $h, \sigma > 0$. -/
theorem ouProposalDensity_eq_exp (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ} (hh : 0 < h)
    (hσ : 0 < σ) (x y : EuclideanSpace ℝ (Fin n)) :
    ouProposalDensity V S h σ x y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * h * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖y - (1 + h • ouDrift V S).toEuclideanLin x‖ ^ 2 / (4 * h * σ ^ 2)) := by
  let d : ℝ := 2 * h * σ ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdet : ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) =
      (2 * h * σ ^ 2) ^ (-(n : ℝ) / 2) := by
    change (d • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) = d ^ (-(n : ℝ) / 2)
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Real.rpow_natCast d n,
      ← Real.rpow_mul hd.le]; congr 1; ring
  have hinv : ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      d⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.inv_eq_left_inv (by
    change d⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) * (d • 1) = 1
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hd.ne', one_mul, one_smul])
  let u := y - (1 + h • ouDrift V S).toEuclideanLin x
  have h1u : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec u.ofLp)
  rw [ouProposalDensity_apply, pdfReal_apply_eq, hdet, hinv, map_smul, LinearMap.smul_apply, h1u,
    inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2; dsimp [d, u]; field_simp [hh.ne', hσ.ne']; ring

private lemma mul_ouProposalDensity_eq (W V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 W x * ouProposalDensity V S h σ x y =
      (2 * Real.pi) ^ (-(n : ℝ)) * W.det ^ (-(1 : ℝ) / 2) * (2 * h * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (Sum.elim x.ofLp y.ofLp ⬝ᵥ
          (Matrix.fromBlocks (W⁻¹ + (2 * h * σ ^ 2)⁻¹ • ((1 + h • ouDrift V S)ᵀ *
              (1 + h • ouDrift V S))) ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S)ᵀ)
            ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S))
            ((2 * h * σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Sum.elim x.ofLp y.ofLp))) := by
  let A := 1 + h • ouDrift V S; let d : ℝ := 2 * h * σ ^ 2
  have hpi : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) =
      (2 * Real.pi) ^ (-(n : ℝ)) := by rw [← Real.rpow_add Real.two_pi_pos]; congr 1; ring
  have hquad : -⟪x, W⁻¹.toEuclideanLin x⟫_ℝ / 2 +
      (-‖y - A.toEuclideanLin x‖ ^ 2 / (4 * h * σ ^ 2)) =
      -(1 / 2 : ℝ) * (Sum.elim x.ofLp y.ofLp ⬝ᵥ
        (Matrix.fromBlocks (W⁻¹ + d⁻¹ • (Aᵀ * A)) ((-d⁻¹) • Aᵀ) ((-d⁻¹) • A) (d⁻¹ • 1) *ᵥ
          Sum.elim x.ofLp y.ofLp)) := by
    rw [blockPrecision_quad W⁻¹ A d⁻¹ x.ofLp y.ofLp, inner_toEuclideanLin_eq_dotProduct,
      EuclideanSpace.norm_sq_eq]
    have hnorm : (∑ i, ‖(y - A.toEuclideanLin x).ofLp i‖ ^ 2) =
        (y.ofLp - A *ᵥ x.ofLp) ⬝ᵥ (y.ofLp - A *ᵥ x.ofLp) := by simp [dotProduct, sq]
    rw [hnorm]; dsimp [d]; field_simp [hh.ne', hσ.ne']; ring
  rw [pdfReal_apply_eq, sub_zero, ouProposalDensity_eq_exp V S hh hσ x y]
  change (2 * Real.pi) ^ (-(n : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x, W⁻¹.toEuclideanLin x⟫_ℝ / 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (2 * h * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - A.toEuclideanLin x‖ ^ 2 /
          (4 * h * σ ^ 2))) = _
  rw [← hpi, ← hquad, Real.exp_add]; ring

private lemma continuous_uncurry_ouProposalDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Continuous (Function.uncurry (ouProposalDensity V S h σ)) :=
  continuous_multivariateGaussianPDFReal_comp
    (1 + h • ouDrift V S).toEuclideanLin.continuous_of_finiteDimensional _

/-- Joint measurability of `ouProposalDensity`. -/
theorem measurable_uncurry_ouProposalDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Measurable (Function.uncurry (ouProposalDensity V S h σ)) :=
  (continuous_uncurry_ouProposalDensity V S h σ).measurable

/-- Nonnegativity of `ouProposalDensity`. -/
theorem ouProposalDensity_nonneg (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ouProposalDensity V S h σ x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ y

/-- Strict positivity of `ouProposalDensity` when $h > 0$ and $\sigma > 0$. -/
theorem ouProposalDensity_pos (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) : 0 < ouProposalDensity V S h σ x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by positivity) :
      ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef).det_pos _ y

/-- Conditional normalization $\int q(x, y)\,\mathrm{d}y = 1$ for $h, \sigma > 0$. -/
theorem integral_ouProposalDensity (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ} (hh : 0 < h)
    (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) : ∫ y, ouProposalDensity V S h σ x y = 1 :=
  (integrable_and_integral_multivariateGaussianPDFReal ((1 + h • ouDrift V S).toEuclideanLin x)
    (Matrix.PosDef.one.smul (by positivity))).2

/-- Transition kernel $Q(x, \mathrm{d}y) = q(x, y)\,\mathrm{d}y$ of the discretized OU proposal. -/
def ouProposalKernel (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Kernel.withDensity (Kernel.const (EuclideanSpace ℝ (Fin n)) volume)
    (fun x y ↦ ENNReal.ofReal (ouProposalDensity V S h σ x y))

theorem ouProposalKernel_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouProposalKernel V S h σ = Kernel.withDensity (Kernel.const (EuclideanSpace ℝ (Fin n)) volume)
      (fun x y ↦ ENNReal.ofReal (ouProposalDensity V S h σ x y)) := by rfl

/-- Identification of `ouProposalKernel` with `proposalDensityKernel`. -/
theorem ouProposalKernel_eq_proposalDensityKernel (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouProposalKernel V S h σ =
      proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (ouProposalDensity V S h σ x y)) := by
  rw [ouProposalKernel_def, proposalDensityKernel_def]

/-- For $h, \sigma > 0$, `ouProposalKernel V S h σ x` equals
$\mathcal{N}((I + h B) x, 2 h \sigma^2 I)$. -/
theorem ouProposalKernel_apply_eq_multivariateGaussian (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    ouProposalKernel V S h σ x = ProbabilityTheory.multivariateGaussian
      ((1 + h • ouDrift V S).toEuclideanLin x)
      ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [ouProposalKernel_eq_proposalDensityKernel, proposalDensityKernel_apply volume
      (measurable_uncurry_ouProposalDensity V S h σ).ennreal_ofReal x,
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (by positivity)),
    TauCeti.Probability.multivariateGaussianPDF_def]; rfl

/-- `ouProposalKernel V S h σ` is a Markov kernel whenever $h, \sigma > 0$. -/
theorem isMarkovKernel_ouProposalKernel (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ} (hh : 0 < h)
    (hσ : 0 < σ) : IsMarkovKernel (ouProposalKernel V S h σ) := by
  rw [ouProposalKernel_eq_proposalDensityKernel]
  refine isMarkovKernel_proposalDensityKernel volume
    (measurable_uncurry_ouProposalDensity V S h σ).ennreal_ofReal fun x ↦ ?_
  have hint := integrable_and_integral_multivariateGaussianPDFReal
    ((1 + h • ouDrift V S).toEuclideanLin x)
    (Matrix.PosDef.one.smul (by positivity) :
      ((2 * h * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
  change ∫⁻ y, ENNReal.ofReal (ouProposalDensity V S h σ x y) ∂volume = 1
  rw [ouProposalDensity_def, ← ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _)), hint.2,
    ENNReal.ofReal_one]

/-- Stationary Lebesgue density $\rho(x) = \mathcal{N}(0, R)(x)$ of the discretized OU proposal. -/
def ouStationaryDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (ouDiscLyapunovSol V S h σ)

theorem ouStationaryDensity_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouStationaryDensity V S h σ =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (ouDiscLyapunovSol V S h σ) := by rfl

@[simp, grind =]
theorem ouStationaryDensity_apply (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ouStationaryDensity V S h σ x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (ouDiscLyapunovSol V S h σ) x := by rfl

private lemma continuous_ouStationaryDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Continuous (ouStationaryDensity V S h σ) :=
  (continuous_multivariateGaussianPDFReal_comp (α := Unit)
    (m := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) continuous_const
    (ouDiscLyapunovSol V S h σ)).comp ((continuous_const (y := ())).prodMk continuous_id)

/-- Joint proposal flux density $f(x, y) = \rho(x)\,q(x, y)$. -/
def ouJointDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ℝ := ouStationaryDensity V S h σ x * ouProposalDensity V S h σ x y

theorem ouJointDensity_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouJointDensity V S h σ =
      fun x y ↦ ouStationaryDensity V S h σ x * ouProposalDensity V S h σ x y := by rfl

@[simp, grind =]
theorem ouJointDensity_apply (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ouJointDensity V S h σ x y =
      ouStationaryDensity V S h σ x * ouProposalDensity V S h σ x y := by rfl

/-- Proposal vorticity density $\gamma(x, y) = f(x, y) - f(y, x)$. -/
def ouVorticityDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ouJointDensity V S h σ x y - ouJointDensity V S h σ y x

theorem ouVorticityDensity_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    ouVorticityDensity V S h σ =
      fun x y ↦ ouJointDensity V S h σ x y - ouJointDensity V S h σ y x := by rfl

@[simp, grind =]
theorem ouVorticityDensity_apply (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ouVorticityDensity V S h σ x y =
      ouJointDensity V S h σ x y - ouJointDensity V S h σ y x := by rfl

private lemma continuous_uncurry_ouJointDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Continuous (Function.uncurry (ouJointDensity V S h σ)) :=
  ((continuous_ouStationaryDensity V S h σ).comp continuous_fst).mul
    (continuous_uncurry_ouProposalDensity V S h σ)

private lemma continuous_uncurry_ouVorticityDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Continuous (Function.uncurry (ouVorticityDensity V S h σ)) :=
  (continuous_uncurry_ouJointDensity V S h σ).sub
    ((continuous_uncurry_ouJointDensity V S h σ).comp continuous_swap)

/-- Joint measurability of `ouVorticityDensity`. -/
theorem measurable_uncurry_ouVorticityDensity (V S : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) :
    Measurable (Function.uncurry (ouVorticityDensity V S h σ)) :=
  (continuous_uncurry_ouVorticityDensity V S h σ).measurable

/-- Joint $2n$-dimensional Gaussian formula
$f(x, y) = (2\pi)^{-n} (\det M)^{-1/2} \exp\bigl(-\frac{1}{2} (x, y)^{\top} M^{-1} (x, y)\bigr)$. -/
theorem ouJointDensity_eq {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ouJointDensity V S h σ x y =
      (2 * Real.pi) ^ (-(n : ℝ)) * (ouJointCovMatrix V S h σ).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (Sum.elim x.ofLp y.ofLp ⬝ᵥ
          ((ouJointCovMatrix V S h σ)⁻¹ *ᵥ Sum.elim x.ofLp y.ofLp))) := by
  let R := ouDiscLyapunovSol V S h σ; let d : ℝ := 2 * h * σ ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  have hdet : R.det ^ (-(1 : ℝ) / 2) * d ^ (-(n : ℝ) / 2) =
      (ouJointCovMatrix V S h σ).det ^ (-(1 : ℝ) / 2) := by
    rw [det_ouJointCovMatrix hschur hh hσ, Fintype.card_fin,
      Real.mul_rpow (pow_pos hd n).le hR.det_pos.le, ← Real.rpow_natCast d n, ← Real.rpow_mul hd.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring, mul_comm]
  rw [ouJointDensity_apply, ouStationaryDensity_apply, mul_ouProposalDensity_eq R V S hh hσ x y,
    ouJointCovMatrix_inv_eq hschur hh hσ, ouJointCovMatrixInv_def, mul_assoc ((2 * Real.pi) ^ _),
    hdet]

private lemma reverse_conditional_ouJointDensity {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    let R := ouDiscLyapunovSol V S h σ; let A := 1 + h • ouDrift V S
    let L := R * Aᵀ * R⁻¹; let S₂ := R - R * Aᵀ * R⁻¹ * A * R
    S₂.PosDef ∧ ∀ x y : EuclideanSpace ℝ (Fin n), ouJointDensity V S h σ y x =
      ouStationaryDensity V S h σ x *
        TauCeti.Probability.multivariateGaussianPDFReal (L.toEuclideanLin x) S₂ y := by
  intro R A L S₂
  have hR : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  have hRT : Rᵀ = R := hR.isHermitian.isSymm.eq
  have hRinvT : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.isSymm.eq
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR.det_pos.ne'.isUnit
  have hinv_mul_R : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR.det_pos.ne'.isUnit
  have hS₂_pos : S₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; dsimp only [S₂]
      rw [Matrix.transpose_sub, hRT]; congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRT, hRinvT, Matrix.mul_assoc]
    · let w : Fin n ⊕ Fin n → ℝ := Sum.elim z (-(R⁻¹ *ᵥ (A *ᵥ (R *ᵥ z))))
      have hw_ne : w ≠ 0 := fun hw0 ↦ hz (funext fun i ↦ congrFun hw0 (Sum.inl i))
      have hw_pos := (posDef_ouJointCovMatrix hschur hh hσ).dotProduct_mulVec_pos hw_ne
      rw [star_trivial, ouJointCovMatrix_def] at hw_pos
      change 0 < w ⬝ᵥ (Matrix.fromBlocks R (R * Aᵀ) (A * R) R *ᵥ w) at hw_pos
      dsimp only [w] at hw_pos
      have hdot (a b c' d : Fin n → ℝ) : Sum.elim a b ⬝ᵥ Sum.elim c' d = a ⬝ᵥ c' + b ⬝ᵥ d := by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hdot] at hw_pos
      have hbot : (A * R) *ᵥ z + R *ᵥ -(R⁻¹ *ᵥ (A *ᵥ (R *ᵥ z))) = 0 := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hR_mul_inv, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec, add_neg_cancel]
      have htop : R *ᵥ z + (R * Aᵀ) *ᵥ -(R⁻¹ *ᵥ (A *ᵥ (R *ᵥ z))) = S₂ *ᵥ z := by
        dsimp only [S₂]; rw [Matrix.sub_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]; congr 2
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hbot, dotProduct_zero, add_zero, htop] at hw_pos; exact hw_pos
  refine ⟨hS₂_pos, fun x y ↦ ?_⟩
  have hS₂_inv : S₂⁻¹ * S₂ = 1 := Matrix.nonsing_inv_mul _ hS₂_pos.det_pos.ne'.isUnit
  have hLR : L * R = R * Aᵀ := by dsimp only [L]; rw [Matrix.mul_assoc, hinv_mul_R, Matrix.mul_one]
  have hLT : Lᵀ = R⁻¹ * A * R := by
    dsimp only [L]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hRT, hRinvT, Matrix.mul_assoc]
  have hRLT : R * Lᵀ = A * R := by
    rw [hLT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR_mul_inv, Matrix.one_mul]
  have hLRLT : R - L * R * Lᵀ = S₂ := by
    rw [hLR, hLT]; dsimp only [S₂]; simp only [Matrix.mul_assoc]
  let Minv₂ := Matrix.fromBlocks S₂⁻¹ (-(S₂⁻¹ * L)) (-(Lᵀ * S₂⁻¹)) (R⁻¹ + Lᵀ * S₂⁻¹ * L)
  have hMinv_eq : (ouJointCovMatrix V S h σ)⁻¹ = Minv₂ := Matrix.inv_eq_left_inv <| by
    rw [ouJointCovMatrix_def]; change Minv₂ * Matrix.fromBlocks R (R * Aᵀ) (A * R) R = 1
    rw [← hLR, ← hRLT]; dsimp only [Minv₂]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · rw [show S₂⁻¹ * R + -(S₂⁻¹ * L) * (R * Lᵀ) = S₂⁻¹ * (R - L * R * Lᵀ) by
        rw [Matrix.mul_sub, Matrix.neg_mul, sub_eq_add_neg]; simp only [Matrix.mul_assoc],
        hLRLT, hS₂_inv]
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
    · rw [show -(Lᵀ * S₂⁻¹) * R + (R⁻¹ + Lᵀ * S₂⁻¹ * L) * (R * Lᵀ) =
          R⁻¹ * R * Lᵀ - Lᵀ * S₂⁻¹ * (R - L * R * Lᵀ) by
        simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
        hinv_mul_R, Matrix.one_mul, hLRLT, Matrix.mul_assoc, hS₂_inv, Matrix.mul_one, sub_self]
    · rw [show -(Lᵀ * S₂⁻¹) * (L * R) + (R⁻¹ + Lᵀ * S₂⁻¹ * L) * R = R⁻¹ * R by
        simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]; abel, hinv_mul_R]
  have hM_det : (ouJointCovMatrix V S h σ).det = R.det * S₂.det := by
    let _ : Invertible R := Matrix.invertibleOfIsUnitDet R hR.det_pos.ne'.isUnit
    rw [ouJointCovMatrix_def]; change (Matrix.fromBlocks R (R * Aᵀ) (A * R) R).det = R.det * S₂.det
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]; congr 2
    dsimp only [S₂]; simp only [Matrix.mul_assoc]
  have hquad := reverseBlockPrecision_quad R⁻¹ S₂⁻¹ L hS₂_pos.inv.isHermitian.isSymm.eq
    x.ofLp y.ofLp
  rw [ouJointDensity_eq hschur hh hσ y x, hMinv_eq, hquad, hM_det,
    Real.mul_rpow hR.det_pos.le hS₂_pos.det_pos.le, ouStationaryDensity_apply, pdfReal_apply_eq,
    pdfReal_apply_eq, sub_zero, inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct]
  have hpi : (2 * Real.pi) ^ (-(n : ℝ)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_add Real.two_pi_pos]; congr 1; ring
  have hexp : Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (R⁻¹ *ᵥ x.ofLp) +
        (y - L.toEuclideanLin x).ofLp ⬝ᵥ (S₂⁻¹ *ᵥ (y - L.toEuclideanLin x).ofLp))) =
      Real.exp (-(x.ofLp ⬝ᵥ (R⁻¹ *ᵥ x.ofLp)) / 2) * Real.exp (-((y - L.toEuclideanLin x).ofLp ⬝ᵥ
        (S₂⁻¹ *ᵥ (y - L.toEuclideanLin x).ofLp)) / 2) := by rw [← Real.exp_add]; congr 1; ring
  change (2 * Real.pi) ^ (-(n : ℝ)) * (R.det ^ (-(1 : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2)) *
    Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (R⁻¹ *ᵥ x.ofLp) +
      (y - L.toEuclideanLin x).ofLp ⬝ᵥ (S₂⁻¹ *ᵥ (y - L.toEuclideanLin x).ofLp))) = _
  rw [hpi, hexp]; ring

/-- Reverse-marginal identity $\int f(y, x)\,\mathrm{d}y = \rho(x)$ for `ouJointDensity`. -/
theorem integral_ouJointDensity_left {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ouJointDensity V S h σ y x = ouStationaryDensity V S h σ x := by
  obtain ⟨hS₂, hfact⟩ := reverse_conditional_ouJointDensity hschur hh hσ
  simp_rw [hfact x, integral_const_mul,
    (integrable_and_integral_multivariateGaussianPDFReal _ hS₂).2, mul_one]

/-- Forward-marginal identity $\int f(x, y)\,\mathrm{d}y = \rho(x)$ for `ouJointDensity`. -/
theorem integral_ouJointDensity_right (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ} (hh : 0 < h)
    (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ouJointDensity V S h σ x y = ouStationaryDensity V S h σ x := by
  simp_rw [ouJointDensity_apply, integral_const_mul, integral_ouProposalDensity V S hh hσ x,
    mul_one]

/-- Stationarity of $\mathcal{N}(0, R)$ under `ouProposalKernel V S h σ` when $I + h B$ is Schur
stable and $h, \sigma > 0$. -/
theorem invariant_ouProposalKernel_multivariateGaussian {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    (ouProposalKernel V S h σ).Invariant
      (ProbabilityTheory.multivariateGaussian 0 (ouDiscLyapunovSol V S h σ)) := by
  let R := ouDiscLyapunovSol V S h σ; let ρ := ouStationaryDensity V S h σ
  let q := ouProposalDensity V S h σ
  have hR : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  have hρ_meas : Measurable ρ := (continuous_ouStationaryDensity V S h σ).measurable
  have hρ_nn : ∀ x, 0 ≤ ρ x := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 R
  have hq_meas : Measurable (Function.uncurry q) := measurable_uncurry_ouProposalDensity V S h σ
  have _ : IsMarkovKernel (ouProposalKernel V S h σ) := isMarkovKernel_ouProposalKernel V S hh hσ
  have hμ : ProbabilityTheory.multivariateGaussian 0 R =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hR 0,
      TauCeti.Probability.multivariateGaussianPDF_def]; rfl
  rw [Kernel.Invariant, hμ]; ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul volume hρ_meas.ennreal_ofReal
      (Kernel.measurable_coe _ hB)]
  have hlhs : (∫⁻ x, ((fun z ↦ ENNReal.ofReal (ρ z)) *
        fun z ↦ ouProposalKernel V S h σ z B) x ∂volume) =
      ∫⁻ x, ∫⁻ y in B, ENNReal.ofReal (ouJointDensity V S h σ x y) ∂volume ∂volume :=
    lintegral_congr fun x ↦ by
      rw [Pi.mul_apply, ouProposalKernel_eq_proposalDensityKernel,
        proposalDensityKernel_apply' volume hq_meas.ennreal_ofReal x B,
        ← lintegral_const_mul _ (hq_meas.of_uncurry_left.ennreal_ofReal)]
      exact setLIntegral_congr_fun hB fun y _ ↦ by
        rw [← ENNReal.ofReal_mul (hρ_nn x), ouJointDensity_apply]
  rw [hlhs, lintegral_lintegral_swap
    (continuous_uncurry_ouJointDensity V S h σ).measurable.ennreal_ofReal.aemeasurable,
    withDensity_apply _ hB]
  obtain ⟨hS₂, hfact⟩ := reverse_conditional_ouJointDensity hschur hh hσ
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  have hint_y : Integrable (fun x ↦ ouJointDensity V S h σ x y) volume := by
    simp_rw [hfact y]
    exact (integrable_and_integral_multivariateGaussianPDFReal _ hS₂).1.const_mul (ρ y)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y
    (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (ouProposalDensity_nonneg V S h σ x y)),
    integral_ouJointDensity_left hschur hh hσ y]

private lemma integrable_uncurry_ouJointDensity {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ) :
    Integrable (Function.uncurry (ouJointDensity V S h σ)) (volume.prod volume) := by
  let R := ouDiscLyapunovSol V S h σ
  have hR : R.PosDef := posDef_ouDiscLyapunovSol hschur hh hσ
  have hf_meas := (continuous_uncurry_ouJointDensity V S h σ).measurable
  have hf_nn (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      0 ≤ Function.uncurry (ouJointDensity V S h σ) p :=
    mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 R p.1)
      (ouProposalDensity_nonneg V S h σ p.1 p.2)
  have hlint : ∫⁻ p, ENNReal.ofReal (Function.uncurry (ouJointDensity V S h σ) p)
      ∂(volume.prod volume) = 1 := by
    rw [lintegral_prod _ hf_meas.ennreal_ofReal.aemeasurable]
    have hinner (x : EuclideanSpace ℝ (Fin n)) :
        ∫⁻ y, ENNReal.ofReal (ouJointDensity V S h σ x y) ∂volume =
          ENNReal.ofReal (ouStationaryDensity V S h σ x) := by
      have hint_x : Integrable (ouJointDensity V S h σ x) volume :=
        (integrable_and_integral_multivariateGaussianPDFReal
          ((1 + h • ouDrift V S).toEuclideanLin x)
          (Matrix.PosDef.one.smul (by positivity))).1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun y ↦ hf_nn (x, y)),
        integral_ouJointDensity_right V S hh hσ x]
    simp_rw [Function.uncurry, hinner]
    have hρ := integrable_and_integral_multivariateGaussianPDFReal 0 hR
    rw [ouStationaryDensity_def, ← ofReal_integral_eq_lintegral_ofReal hρ.1
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 R)), hρ.2,
      ENNReal.ofReal_one]
  exact ⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (hlint ▸ ENNReal.one_lt_top)⟩

/-- Vanishing first-marginal set integral
$\int_{B \times \mathbb{R}^n} \gamma(x, y)\,\mathrm{d}x\,\mathrm{d}y = 0$ of `ouVorticityDensity`
on every subset $B \subseteq \mathbb{R}^n$. -/
theorem setIntegral_ouVorticityDensity_prod_univ {V S : Matrix (Fin n) (Fin n) ℝ} {h σ : ℝ}
    (hschur : (1 + h • ouDrift V S).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ p in B ×ˢ univ, ouVorticityDensity V S h σ p.1 p.2 ∂(volume.prod volume) = 0 := by
  have hf_int := integrable_uncurry_ouJointDensity hschur hh hσ
  have hswap : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ouJointDensity V S h σ p.2 p.1) (volume.prod volume) := hf_int.swap
  have heq (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      ouVorticityDensity V S h σ p.1 p.2 =
        Function.uncurry (ouJointDensity V S h σ) p - ouJointDensity V S h σ p.2 p.1 :=
    ouVorticityDensity_apply V S h σ p.1 p.2
  simp_rw [heq]
  rw [integral_sub hf_int.integrableOn hswap.integrableOn,
    setIntegral_prod _ hf_int.integrableOn, setIntegral_prod _ hswap.integrableOn]
  simp_rw [Function.uncurry, setIntegral_univ, integral_ouJointDensity_right V S hh hσ,
    integral_ouJointDensity_left hschur hh hσ, sub_self]

end GaussianProposalAndStationarity

/-! ### 3. Gaussian NRMH Compatibility and Exact Non-Reversibility Criterion -/

section GaussianNRMHAndReversibility

/-- Target-proposal block precision matrix $N^{-1}$ associated with $\pi(x)\,q(x, y)$. -/
def ouTargetProposalPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S : Matrix ι ι ℝ) (h σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  let A := 1 + h • ouDrift V S; let c := (2 * h * σ ^ 2)⁻¹
  Matrix.fromBlocks (V⁻¹ + c • (Aᵀ * A)) ((-c) • Aᵀ) ((-c) • A) (c • (1 : Matrix ι ι ℝ))

theorem ouTargetProposalPrecision_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S : Matrix ι ι ℝ) (h σ : ℝ) :
    ouTargetProposalPrecision V S h σ = Matrix.fromBlocks
      (V⁻¹ + (2 * h * σ ^ 2)⁻¹ • ((1 + h • ouDrift V S)ᵀ * (1 + h • ouDrift V S)))
      ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S)ᵀ)
      ((-(2 * h * σ ^ 2)⁻¹) • (1 + h • ouDrift V S))
      ((2 * h * σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) := by rfl

/-- Block precision difference $M^{-1} - N^{-1} = \mathrm{diag}(R^{-1} - V^{-1}, 0)$. -/
theorem ouJointCovMatrix_inv_sub_ouTargetProposalPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V S : Matrix ι ι ℝ} {h σ : ℝ} (hschur : (1 + h • ouDrift V S).IsSchurStable)
    (hh : 0 < h) (hσ : 0 < σ) :
    (ouJointCovMatrix V S h σ)⁻¹ - ouTargetProposalPrecision V S h σ =
      Matrix.fromBlocks ((ouDiscLyapunovSol V S h σ)⁻¹ - V⁻¹) 0 0 0 := by
  rw [ouJointCovMatrix_inv_eq hschur hh hσ, ouJointCovMatrixInv_def, ouTargetProposalPrecision_def]
  ext (i | i) (j | j) <;> simp [add_sub_add_right_eq_sub]

variable {n : ℕ}

/-- Product formula $\pi(x)\,q(x, y) = (2\pi)^{-n} (\det V)^{-1/2} (2 h \sigma^2)^{-n/2}
\exp\bigl(-\frac{1}{2} (x, y)^{\top} N^{-1} (x, y)\bigr)$. -/
theorem ouTargetDensity_mul_ouProposalDensity_eq (V S : Matrix (Fin n) (Fin n) ℝ) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) (x y : EuclideanSpace ℝ (Fin n)) :
    ouTargetDensity V x * ouProposalDensity V S h σ x y =
      (2 * Real.pi) ^ (-(n : ℝ)) * V.det ^ (-(1 : ℝ) / 2) * (2 * h * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (Sum.elim x.ofLp y.ofLp ⬝ᵥ
          (ouTargetProposalPrecision V S h σ *ᵥ Sum.elim x.ofLp y.ofLp))) := by
  rw [ouTargetDensity_apply, mul_ouProposalDensity_eq V V S hh hσ x y,
    ouTargetProposalPrecision_def]

private lemma isSchurStable_of_lt_two_div_ouConstC2 [NeZero n] {V S : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S) :
    (1 + h • ouDrift V S).IsSchurStable :=
  isSchurStable_one_add_smul_ouDrift hV hS hh0
    ((mul_le_mul_of_nonneg_left (stepsizeBoundDenom_le_ouConstC2 hV hS) hh0.le).trans_lt
      ((lt_div_iff₀ (ouConstC2_pos hV hS)).mp hh))

private lemma measurable_uncurry_const_mul_ouVorticityDensity (V S : Matrix (Fin n) (Fin n) ℝ)
    (h σ c : ℝ) : Measurable (Function.uncurry fun x y ↦ c * ouVorticityDensity V S h σ x y) :=
  measurable_const.mul (measurable_uncurry_ouVorticityDensity V S h σ)

/-- Flux nonnegativity $0 \le c\,\gamma(x, y) + \pi(y)\,q(y, x)$ for $0 < h < 2 / C_2$,
$0 < \sigma$, $\sigma^2 \le \frac{2 - h C_2}{2 - h (C_2 - C_1)}$, and $0 \le c \le \sigma^n$. -/
theorem ouScaledVorticity_add_target_proposal_nonneg [NeZero n] {V S : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c : ℝ} (hh0 : 0 < h) (hh : h < 2 / ouConstC2 V S)
    (hσ : 0 < σ)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc0 : 0 ≤ c) (hc : c ≤ σ ^ n) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ c * ouVorticityDensity V S h σ x y +
      ouTargetDensity V y * ouProposalDensity V S h σ y x := by
  have hschur := isSchurStable_of_lt_two_div_ouConstC2 hV hS hh0 hh
  let R := ouDiscLyapunovSol V S h σ
  have hR : R.PosDef := posDef_ouDiscLyapunovSol hschur hh0 hσ
  have hfxy_nn : 0 ≤ c * ouJointDensity V S h σ x y :=
    mul_nonneg hc0 (mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 R x)
      (ouProposalDensity_nonneg V S h σ x y))
  suffices hdom : c * ouJointDensity V S h σ y x ≤
      ouTargetDensity V y * ouProposalDensity V S h σ y x by
    rw [ouVorticityDensity_apply]; linarith
  let d : ℝ := 2 * h * σ ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdet_R : (σ ^ 2) ^ n * V.det ≤ R.det := by
    simpa [Fintype.card_fin] using det_smul_le_det_ouDiscLyapunovSol hV hS hschur hh0 hσ
  have hσ2n : ((σ ^ 2) ^ n : ℝ) ^ (-(1 : ℝ) / 2) = (σ ^ n)⁻¹ := by
    rw [show ((σ ^ 2) ^ n : ℝ) = (σ ^ n) ^ (2 : ℝ) by
      rw [← pow_mul, mul_comm 2 n, pow_mul, ← Real.rpow_natCast (σ ^ n) 2]; norm_num,
      ← Real.rpow_mul (pow_nonneg hσ.le n), show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by ring,
      Real.rpow_neg_one]
  have hR_rpow : R.det ^ (-(1 : ℝ) / 2) ≤ (σ ^ n)⁻¹ * V.det ^ (-(1 : ℝ) / 2) :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos (sq_pos_of_pos hσ) n) hV.det_pos) hdet_R
      (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (pow_pos (sq_pos_of_pos hσ) n).le hV.det_pos.le, hσ2n])
  have hc_det : c * (ouJointCovMatrix V S h σ).det ^ (-(1 : ℝ) / 2) ≤
      V.det ^ (-(1 : ℝ) / 2) * d ^ (-(n : ℝ) / 2) := by
    rw [det_ouJointCovMatrix hschur hh0 hσ, Fintype.card_fin,
      Real.mul_rpow (pow_pos hd n).le hR.det_pos.le, ← Real.rpow_natCast d n, ← Real.rpow_mul hd.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring]
    have h1 : c * R.det ^ (-(1 : ℝ) / 2) ≤ V.det ^ (-(1 : ℝ) / 2) :=
      (mul_le_mul hc hR_rpow (Real.rpow_nonneg hR.det_pos.le _) (pow_nonneg hσ.le n)).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hσ n).ne', one_mul])
    nlinarith [Real.rpow_pos_of_pos hd (-(n : ℝ) / 2)]
  let ξ : Fin n ⊕ Fin n → ℝ := Sum.elim y.ofLp x.ofLp
  have hquad_diff : 0 ≤ ξ ⬝ᵥ (((ouJointCovMatrix V S h σ)⁻¹ -
      ouTargetProposalPrecision V S h σ) *ᵥ ξ) := by
    rw [ouJointCovMatrix_inv_sub_ouTargetProposalPrecision hschur hh0 hσ]; dsimp only [ξ]
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hdot0 (a : Fin n → ℝ) : Sum.elim y.ofLp x.ofLp ⬝ᵥ Sum.elim a 0 = y.ofLp ⬝ᵥ a := by
      simp [dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.zero_mulVec, add_zero, hdot0]
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (ouDiscLyapunovSol_le_self_and_inv_le hV hS hh0 hh hσ hσ_le).2
        ).dotProduct_mulVec_nonneg y.ofLp
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * (ξ ⬝ᵥ ((ouJointCovMatrix V S h σ)⁻¹ *ᵥ ξ))) ≤
      Real.exp (-(1 / 2 : ℝ) * (ξ ⬝ᵥ (ouTargetProposalPrecision V S h σ *ᵥ ξ))) := by
    rw [Matrix.sub_mulVec, dotProduct_sub] at hquad_diff; exact Real.exp_le_exp.mpr (by linarith)
  rw [ouJointDensity_eq hschur hh0 hσ y x, ouTargetDensity_mul_ouProposalDensity_eq V S hh0 hσ y x]
  have hpi := Real.rpow_pos_of_pos Real.two_pi_pos (-(n : ℝ))
  have hpre_nn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ)) * V.det ^ (-(1 : ℝ) / 2) * d ^ (-(n : ℝ) / 2) :=
    mul_nonneg (mul_nonneg hpi.le (Real.rpow_nonneg hV.det_pos.le _)) (Real.rpow_nonneg hd.le _)
  have hpre_le : c * ((2 * Real.pi) ^ (-(n : ℝ)) *
      (ouJointCovMatrix V S h σ).det ^ (-(1 : ℝ) / 2)) ≤
      (2 * Real.pi) ^ (-(n : ℝ)) * V.det ^ (-(1 : ℝ) / 2) * d ^ (-(n : ℝ) / 2) := by nlinarith
  rw [← mul_assoc]
  exact mul_le_mul hpre_le hexp_le (Real.exp_pos _).le hpre_nn

/-- Compatibility of the scaled proposal vorticity $\widetilde{\gamma}(x, y) = c\,\gamma(x, y)$
with proposal $\mathcal{N}((I + h B) x, 2 h \sigma^2 I)$ and target $\mathcal{N}(0, V)$ for
$c, h, \sigma > 0$, $h < 2 / C_2$, $\sigma^2 \le \frac{2 - h C_2}{2 - h (C_2 - C_1)}$, and
$c \le \sigma^n$. -/
theorem isCompatibleEuclideanVorticity_ouScaledVorticity [NeZero n] {V S : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c : ℝ} (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ)
    (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) :
    IsCompatibleEuclideanVorticity (ouTargetDensity V) (ouProposalDensity V S h σ)
      (fun x y ↦ c * ouVorticityDensity V S h σ x y) := by
  have hschur := isSchurStable_of_lt_two_div_ouConstC2 hV hS hh0 hh
  have hne0 (u v : EuclideanSpace ℝ (Fin n)) :
      ouTargetDensity V u * ouProposalDensity V S h σ u v ≠ 0 :=
    (mul_pos (ouTargetDensity_pos hV u) (ouProposalDensity_pos V S hh0 hσ u v)).ne'
  rw [isCompatibleEuclideanVorticity_iff]
  refine ⟨fun x y ↦ by rw [ouVorticityDensity_apply, ouVorticityDensity_apply]; ring,
    fun A _ ↦ by
      simp_rw [integral_const_mul, setIntegral_ouVorticityDensity_prod_univ hschur hh0 hσ A,
        mul_zero],
    fun x y h0 ↦ absurd h0 (hne0 x y),
    fun x y ↦ ⟨fun h0 ↦ absurd h0 (hne0 x y), fun h0 ↦ absurd h0 (hne0 y x)⟩,
    fun x y _ ↦ ouScaledVorticity_add_target_proposal_nonneg hV hS hh0 hh hσ hσ_le hc0.le hc x y⟩

/-- Non-reversible Metropolis–Hastings kernel targeting $\mathcal{N}(0, V)$ with discretized
non-reversible OU proposal and vorticity $c\,\gamma$. -/
def ouGaussianNRMHKernel (V S : Matrix (Fin n) (Fin n) ℝ) (h σ c : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  euclideanNRMHKernel (ouTargetDensity V) (ouProposalDensity V S h σ)
    (fun x y ↦ c * ouVorticityDensity V S h σ x y)

theorem ouGaussianNRMHKernel_def (V S : Matrix (Fin n) (Fin n) ℝ) (h σ c : ℝ) :
    ouGaussianNRMHKernel V S h σ c = euclideanNRMHKernel (ouTargetDensity V)
      (ouProposalDensity V S h σ) (fun x y ↦ c * ouVorticityDensity V S h σ x y) := by rfl

/-- `ouGaussianNRMHKernel V S h σ c` is a Markov kernel whenever $h, \sigma > 0$. -/
theorem isMarkovKernel_ouGaussianNRMHKernel (V S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) : IsMarkovKernel (ouGaussianNRMHKernel V S h σ c) :=
  isMarkovKernel_euclideanNRMHKernel (measurable_ouTargetDensity V)
    (measurable_uncurry_ouProposalDensity V S h σ) (ouProposalDensity_nonneg V S h σ)
    (integral_ouProposalDensity V S hh hσ)
    (measurable_uncurry_const_mul_ouVorticityDensity V S h σ c)

/-- Stationarity of $\mathcal{N}(0, V)$ and exact vorticity realization for
`ouGaussianNRMHKernel`. -/
theorem invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c : ℝ}
    (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ) (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) :
    have : IsMarkovKernel (ouGaussianNRMHKernel V S h σ c) :=
      isMarkovKernel_ouGaussianNRMHKernel V S c hh0 hσ
    IsMarkovKernel (ouGaussianNRMHKernel V S h σ c) ∧
      (ouGaussianNRMHKernel V S h σ c).Invariant (ProbabilityTheory.multivariateGaussian 0 V) ∧
      vorticityMeasureOf (ProbabilityTheory.multivariateGaussian 0 V)
        (ouGaussianNRMHKernel V S h σ c) =
        (volume.prod volume).withDensityᵥ (fun p ↦ c * ouVorticityDensity V S h σ p.1 p.2) := by
  intro hmk
  have hmain := invariant_and_vorticityMeasureOf_euclideanNRMHKernel
    (measurable_ouTargetDensity V) (ouTargetDensity_nonneg V) (integrable_ouTargetDensity hV)
    (measurable_uncurry_ouProposalDensity V S h σ) (ouProposalDensity_nonneg V S h σ)
    (integral_ouProposalDensity V S hh0 hσ)
    (measurable_uncurry_const_mul_ouVorticityDensity V S h σ c)
    (isCompatibleEuclideanVorticity_ouScaledVorticity hV hS hc0 hh0 hσ hh hσ_le hc)
  refine ⟨hmk, ?_, ?_⟩
  · rw [ouGaussianNRMHKernel_def, ← withDensity_ouTargetDensity hV]; exact hmain.2.1
  · have hv := hmain.2.2
    simp only [withDensity_ouTargetDensity hV, ← ouGaussianNRMHKernel_def] at hv; exact hv

/-- Stationarity of $\mathcal{N}(0, V)$ under `ouGaussianNRMHKernel`. -/
theorem invariant_ouGaussianNRMHKernel [NeZero n] {V S : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c : ℝ} (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ)
    (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) :
    (ouGaussianNRMHKernel V S h σ c).Invariant (ProbabilityTheory.multivariateGaussian 0 V) :=
  (invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel hV hS hc0 hh0 hσ hh hσ_le hc).2.1

private lemma eq_zero_of_posDef_mul_add_mul {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hVS : V * S + S * V = 0) : S = 0 := by
  have htr : (Sᵀ * V * S).trace + (S * V * Sᵀ).trace = 0 := by
    calc (Sᵀ * V * S).trace + (S * V * Sᵀ).trace
        = (Sᵀ * V * S).trace + (Sᵀ * (S * V)).trace := by
          rw [Matrix.trace_mul_comm (S * V) Sᵀ]
      _ = (Sᵀ * (V * S + S * V)).trace := by
          rw [← Matrix.trace_add, Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [hVS, Matrix.mul_zero, Matrix.trace_zero]
  have hdiag (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (Kᵀ * V * K) i i = (fun k ↦ K k i) ⬝ᵥ (V *ᵥ fun l ↦ K l i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  have hnn (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : 0 ≤ (Kᵀ * V * K) i i := by
    rw [hdiag]; simpa only [star_trivial] using hV.posSemidef.dotProduct_mulVec_nonneg _
  have htr2 : 0 ≤ (S * V * Sᵀ).trace := by
    rw [show S * V * Sᵀ = (Sᵀ)ᵀ * V * Sᵀ by rw [Matrix.transpose_transpose], Matrix.trace]
    exact Finset.sum_nonneg fun i _ ↦ hnn Sᵀ i
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn S i).mp <|
    le_antisymm (by change (Sᵀ * V * S).trace ≤ 0; linarith) (Finset.sum_nonneg fun i _ ↦ hnn S i)
  ext j i
  have hcol0 : (fun k ↦ S k i) = 0 := by
    by_contra hne
    have hpos : 0 < (fun k ↦ S k i) ⬝ᵥ (V *ᵥ fun l ↦ S l i) := by
      simpa only [star_trivial] using hV.dotProduct_mulVec_pos hne
    have hi0 := hall0 i (Finset.mem_univ i); rw [hdiag] at hi0; linarith
  exact congrFun hcol0 j

private lemma ouVorticityDensity_zero_skew_eq_zero {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {h σ : ℝ} (hschur : (1 + h • ouDrift V 0).IsSchurStable) (hh : 0 < h) (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) : ouVorticityDensity V 0 h σ x y = 0 := by
  let A := 1 + h • ouDrift V 0; let R := ouDiscLyapunovSol V 0 h σ
  have hAT : Aᵀ = A := by
    dsimp only [A]; rw [ouDrift_def, add_zero, Matrix.neg_mul, Matrix.one_mul,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_neg,
      hV.inv.isHermitian.isSymm.eq]
  have hcomm : A * R = R * A := by
    have hlyap := ouDiscLyapunovSol_eq (σ := σ) hschur
    change R = (2 * h * σ ^ 2) • 1 + A * R * Aᵀ at hlyap; rw [hAT] at hlyap
    have hstein : Matrix.steinLinearMap Aᵀ (A * R - R * A) = 0 := by
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, hAT]
      have h1 : A * R = (2 * h * σ ^ 2) • A + A * (A * R) * A := by
        conv_lhs => rw [hlyap]
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      have h2 : R * A = (2 * h * σ ^ 2) • A + A * (R * A) * A := by
        conv_lhs => rw [hlyap]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul]; conv_lhs => enter [1, 1]; rw [h1]
      conv_lhs => enter [1, 2]; rw [h2]
      abel
    have h0 : Matrix.steinLinearMap Aᵀ 0 = 0 := map_zero _
    exact sub_eq_zero.mp ((hschur.transpose.eq_steinSeries_of_steinLinearMap_eq hstein).trans
      (hschur.transpose.eq_steinSeries_of_steinLinearMap_eq h0).symm)
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 1 0
  let M := ouJointCovMatrix V 0 h σ
  have hJMJ : J * M * J = M := by
    dsimp only [J, M]; rw [ouJointCovMatrix_def]
    change Matrix.fromBlocks 0 1 1 0 * Matrix.fromBlocks R (R * Aᵀ) (A * R) R *
      Matrix.fromBlocks 0 1 1 0 = Matrix.fromBlocks R (R * Aᵀ) (A * R) R
    rw [hAT, hcomm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hJJ : J * J = 1 := by
    dsimp only [J]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
  have hMinv_conj : J * M⁻¹ * J = M⁻¹ := (Matrix.inv_eq_left_inv <| by
    calc J * M⁻¹ * J * M = J * M⁻¹ * (J * M * J) * J := by
          simp only [Matrix.mul_assoc]; rw [hJJ, Matrix.mul_one]
      _ = 1 := by
          rw [hJMJ, Matrix.mul_assoc J M⁻¹ M,
            Matrix.nonsing_inv_mul _ (posDef_ouJointCovMatrix hschur hh hσ).det_pos.ne'.isUnit,
            Matrix.mul_one, hJJ]).symm
  have hJT : Jᵀ = J := by dsimp only [J]; rw [Matrix.fromBlocks_transpose]; simp
  have hJvec : J *ᵥ Sum.elim x.ofLp y.ofLp = Sum.elim y.ofLp x.ofLp := by
    dsimp only [J]; rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]; simp
  have hquad_eq : Sum.elim y.ofLp x.ofLp ⬝ᵥ (M⁻¹ *ᵥ Sum.elim y.ofLp x.ofLp) =
      Sum.elim x.ofLp y.ofLp ⬝ᵥ (M⁻¹ *ᵥ Sum.elim x.ofLp y.ofLp) := by
    let ξ := Sum.elim x.ofLp y.ofLp
    change Sum.elim y.ofLp x.ofLp ⬝ᵥ (M⁻¹ *ᵥ Sum.elim y.ofLp x.ofLp) = ξ ⬝ᵥ (M⁻¹ *ᵥ ξ)
    rw [← hJvec]
    calc (J *ᵥ ξ) ⬝ᵥ (M⁻¹ *ᵥ (J *ᵥ ξ))
        = (Jᵀ *ᵥ (M⁻¹ *ᵥ (J *ᵥ ξ))) ⬝ᵥ ξ := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) := by
          rw [hJT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMinv_conj, dotProduct_comm]
  rw [ouVorticityDensity_apply, ouJointDensity_eq hschur hh hσ x y,
    ouJointDensity_eq hschur hh hσ y x, hquad_eq, sub_self]

/-- Exact reversibility characterization: under the parameter conditions of
`isCompatibleEuclideanVorticity_ouScaledVorticity` with $c > 0$, `ouGaussianNRMHKernel V S h σ c`
is reversible with respect to $\mathcal{N}(0, V)$ if and only if $S = 0$. -/
theorem isReversible_ouGaussianNRMHKernel_iff [NeZero n] {V S : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c : ℝ} (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ)
    (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) :
    (ouGaussianNRMHKernel V S h σ c).IsReversible (ProbabilityTheory.multivariateGaussian 0 V) ↔
      S = 0 := by
  have hschur := isSchurStable_of_lt_two_div_ouConstC2 hV hS hh0 hh
  have _ : IsMarkovKernel (ouGaussianNRMHKernel V S h σ c) :=
    isMarkovKernel_ouGaussianNRMHKernel V S c hh0 hσ
  have hvort := (invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel
    hV hS hc0 hh0 hσ hh hσ_le hc).2.2
  refine ⟨fun hrev ↦ ?_, fun hS0 ↦ ?_⟩
  · have hae :
        Function.uncurry (fun x y ↦ c * ouVorticityDensity V S h σ x y) =ᵐ[volume.prod volume]
          0 := by
      by_contra hne
      have hnot := not_isReversible_euclideanNRMHKernel (measurable_ouTargetDensity V)
        (ouTargetDensity_nonneg V) (integrable_ouTargetDensity hV)
        (measurable_uncurry_ouProposalDensity V S h σ) (ouProposalDensity_nonneg V S h σ)
        (integral_ouProposalDensity V S hh0 hσ)
        (measurable_uncurry_const_mul_ouVorticityDensity V S h σ c)
        (isCompatibleEuclideanVorticity_ouScaledVorticity hV hS hc0 hh0 hσ hh hσ_le hc) hne
      rw [withDensity_ouTargetDensity hV, ← ouGaussianNRMHKernel_def] at hnot; exact hnot hrev
    have hpt := congrFun (((continuous_const.mul
      (continuous_uncurry_ouVorticityDensity V S h σ)).ae_eq_iff_eq (volume.prod volume)
      continuous_const).mp hae)
    let R := ouDiscLyapunovSol V S h σ; let A := 1 + h • ouDrift V S; let d := 2 * h * σ ^ 2
    have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr (by dsimp [d]; positivity)
    have hpre_pos : 0 < (2 * Real.pi) ^ (-(n : ℝ)) *
        (ouJointCovMatrix V S h σ).det ^ (-(1 : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)
        (Real.rpow_pos_of_pos (posDef_ouJointCovMatrix hschur hh0 hσ).det_pos _)
    have hquad_symm (u v : Fin n → ℝ) :
        u ⬝ᵥ (R⁻¹ *ᵥ u) + d⁻¹ * ((v - A *ᵥ u) ⬝ᵥ (v - A *ᵥ u)) =
          v ⬝ᵥ (R⁻¹ *ᵥ v) + d⁻¹ * ((u - A *ᵥ v) ⬝ᵥ (u - A *ᵥ v)) := by
      have h0 := hpt (WithLp.toLp 2 u, WithLp.toLp 2 v)
      change c * ouVorticityDensity V S h σ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = 0 at h0
      have hf' : ouJointDensity V S h σ (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
          ouJointDensity V S h σ (WithLp.toLp 2 v) (WithLp.toLp 2 u) :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by rwa [ouVorticityDensity_apply] at h0)).resolve_left
          hc0.ne')
      rw [ouJointDensity_eq hschur hh0 hσ, ouJointDensity_eq hschur hh0 hσ] at hf'
      have harg := Real.exp_injective (mul_left_cancel₀ hpre_pos.ne' hf')
      have hq : Sum.elim u v ⬝ᵥ ((ouJointCovMatrix V S h σ)⁻¹ *ᵥ Sum.elim u v) =
          Sum.elim v u ⬝ᵥ ((ouJointCovMatrix V S h σ)⁻¹ *ᵥ Sum.elim v u) := by linarith
      rw [ouJointCovMatrix_inv_eq hschur hh0 hσ, ouJointCovMatrixInv_def] at hq
      exact (blockPrecision_quad R⁻¹ A d⁻¹ u v).symm.trans (hq.trans
        (blockPrecision_quad R⁻¹ A d⁻¹ v u))
    have hAT : A = Aᵀ := by
      have huv (u v : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
        have h1 := hquad_symm u v; have h2 := hquad_symm u (-v)
        simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, sub_neg_eq_add,
          dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct] at h1 h2
        rw [dotProduct_comm u (A *ᵥ v), dotProduct_comm (A *ᵥ u) v,
          dotProduct_comm (A *ᵥ v) u] at h1 h2
        nlinarith
      ext i j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using huv (Pi.single j 1) (Pi.single i 1)
    have hBT : ouDrift V S = (ouDrift V S)ᵀ := by
      dsimp only [A] at hAT
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul] at hAT
      exact smul_right_injective _ hh0.ne' (add_left_cancel hAT)
    rw [transpose_ouDrift hV hS, ouDrift_def] at hBT
    have hVS : V * S + S * V = 0 := by
      have hmul : V * (-(1 + S) * V⁻¹) * V = V * (-V⁻¹ * (1 - S)) * V :=
        congrArg (fun M ↦ V * M * V) hBT
      have hVinv := Matrix.mul_nonsing_inv _ hV.det_pos.ne'.isUnit
      have hinvV := Matrix.nonsing_inv_mul _ hV.det_pos.ne'.isUnit
      have hlhs : V * (-(1 + S) * V⁻¹) * V = -(V + V * S) := by
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hinvV, Matrix.mul_one,
          Matrix.mul_add]
      have hrhs : V * (-V⁻¹ * (1 - S)) * V = -(V - S * V) := by
        simp only [← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hVinv, Matrix.one_mul,
          Matrix.sub_mul]
      rw [hlhs, hrhs] at hmul; ext i j
      have hij := congrFun (congrFun hmul i) j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
      linarith
    exact eq_zero_of_posDef_mul_add_mul hV hVS
  · subst hS0; rw [isReversible_iff_vorticityMeasureOf_eq_zero, hvort]
    have h0 : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        c * ouVorticityDensity V 0 h σ p.1 p.2) = 0 := by
      ext p; rw [ouVorticityDensity_zero_skew_eq_zero hV hschur hh0 hσ p.1 p.2, mul_zero]; rfl
    rw [h0, withDensityᵥ_zero]

/-- Whenever $S \neq 0$ and $c > 0$, `ouGaussianNRMHKernel V S h σ c` is strictly non-reversible
with respect to $\mathcal{N}(0, V)$. -/
theorem not_isReversible_ouGaussianNRMHKernel_of_ne_zero [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) (hSne : S ≠ 0) {h σ c : ℝ}
    (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ) (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) :
    ¬ (ouGaussianNRMHKernel V S h σ c).IsReversible (ProbabilityTheory.multivariateGaussian 0 V) :=
  fun hrev ↦ hSne ((isReversible_ouGaussianNRMHKernel_iff hV hS hc0 hh0 hσ hh hσ_le hc).mp hrev)

end GaussianNRMHAndReversibility

/-! ### 4. Gaussian Lower-Bound Dominance and Non-Vacuity Witness -/

section GaussianDominanceAndWitness

/-- Gaussian lower-bound dominance corollary: if an integrable density $\pi$ on
`EuclideanSpace ℝ (Fin n)` satisfies $\pi(x) \ge k\,\mathcal{N}(0, V)(x)$ everywhere for $k > 0$,
then under the Gaussian NRMH parameter conditions the rescaled vorticity $k c\,\gamma$ is
compatible with $(\pi, q)$ and yields a Markov kernel leaving
`volume.withDensity (ENNReal.ofReal ∘ π)` invariant. -/
theorem invariant_euclideanNRMHKernel_of_gaussian_lower_bound {n : ℕ} [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) {h σ c k : ℝ}
    (hc0 : 0 < c) (hh0 : 0 < h) (hσ : 0 < σ) (hh : h < 2 / ouConstC2 V S)
    (hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)))
    (hc : c ≤ σ ^ n) (hk : 0 < k)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ_meas : Measurable π) (hπ_int : Integrable π volume)
    (hle : ∀ x, k * ouTargetDensity V x ≤ π x) :
    let γ' := fun x y ↦ k * (c * ouVorticityDensity V S h σ x y)
    let πμ := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
    IsCompatibleEuclideanVorticity π (ouProposalDensity V S h σ) γ' ∧
      IsMarkovKernel (euclideanNRMHKernel π (ouProposalDensity V S h σ) γ') ∧
      (euclideanNRMHKernel π (ouProposalDensity V S h σ) γ').Invariant πμ := by
  have hcomp0 := isCompatibleEuclideanVorticity_ouScaledVorticity hV hS hc0 hh0 hσ hh hσ_le hc
  have hinv := invariant_euclideanNRMHKernel_const_mul_of_le hk (ouTargetDensity_pos hV)
    hπ_meas hπ_int (measurable_uncurry_ouProposalDensity V S h σ)
    (ouProposalDensity_pos V S hh0 hσ) (integral_ouProposalDensity V S hh0 hσ)
    (measurable_uncurry_const_mul_ouVorticityDensity V S h σ c) hle hcomp0
  exact ⟨isCompatibleEuclideanVorticity_const_mul_of_le hk (ouTargetDensity_pos hV)
    (ouProposalDensity_pos V S hh0 hσ) hle hcomp0, hinv.1, hinv.2⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist $V \succ 0$, nonzero
skew-symmetric $S$, and $h, \sigma, c > 0$ jointly satisfying all Gaussian NRMH compatibility
hypotheses such that `ouGaussianNRMHKernel V S h σ c` is a Markov kernel leaving $\mathcal{N}(0, V)$
invariant and is strictly non-reversible. -/
theorem exists_nonreversible_ouGaussianNRMHKernel :
    ∃ (V S : Matrix (Fin 2) (Fin 2) ℝ) (h σ c : ℝ),
      V.PosDef ∧ Sᵀ = -S ∧ S ≠ 0 ∧ 0 < c ∧ 0 < h ∧ 0 < σ ∧
      h < 2 / ouConstC2 V S ∧
      σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)) ∧
      c ≤ σ ^ 2 ∧
      IsMarkovKernel (ouGaussianNRMHKernel V S h σ c) ∧
      (ouGaussianNRMHKernel V S h σ c).Invariant (ProbabilityTheory.multivariateGaussian 0 V) ∧
      ¬ (ouGaussianNRMHKernel V S h σ c).IsReversible
          (ProbabilityTheory.multivariateGaussian 0 V) := by
  obtain ⟨V, S, hV, hS, hSne, hCeq⟩ := exists_nonreversible_ouConstC1_eq_ouConstC2
  have hC2_pos : 0 < ouConstC2 V S := ouConstC2_pos hV hS
  let h : ℝ := 1 / ouConstC2 V S; let σ : ℝ := 1 / 2; let c : ℝ := 1 / 4
  have hh0 : 0 < h := one_div_pos.mpr hC2_pos
  have hh : h < 2 / ouConstC2 V S := div_lt_div_of_pos_right one_lt_two hC2_pos
  have hσ : 0 < σ := by norm_num [σ]
  have hc0 : 0 < c := by norm_num [c]
  have hc : c ≤ σ ^ 2 := by norm_num [c, σ]
  have hσ_le : σ ^ 2 ≤ (2 - h * ouConstC2 V S) / (2 - h * (ouConstC2 V S - ouConstC1 V S)) := by
    rw [hCeq, sub_self, mul_zero, sub_zero, show h * ouConstC2 V S = 1 from
      one_div_mul_cancel hC2_pos.ne']; norm_num [σ]
  exact ⟨V, S, h, σ, c, hV, hS, hSne, hc0, hh0, hσ, hh, hσ_le, hc,
    isMarkovKernel_ouGaussianNRMHKernel V S c hh0 hσ,
    invariant_ouGaussianNRMHKernel hV hS hc0 hh0 hσ hh hσ_le hc,
    not_isReversible_ouGaussianNRMHKernel_of_ne_zero hV hS hSne hc0 hh0 hσ hh hσ_le hc⟩

end GaussianDominanceAndWitness

end Papers.arxiv_1401_8087
