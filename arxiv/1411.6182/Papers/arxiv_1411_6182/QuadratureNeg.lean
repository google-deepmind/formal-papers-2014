module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyun Ma, Hongliang Gao, Tianlan Chen,
   "Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean
   and Minkowski spaces", arXiv:1411.6182 (v1), https://arxiv.org/abs/1411.6182. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_6182.EigenvalueBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Monotone.Defs

import all Papers.arxiv_1411_6182.Equations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minkowski Quadrature, Solution Construction, and Theorem 5.1 (`arXiv:1411.6182v1`)

This module develops the smooth trigonometric-substituted Minkowski quadrature `minkIntegral`
($\tilde{J}(\beta)$), proves Proposition 5.2 for `quadratureJ`, constructs the unique positive
$S^+_1$-solutions `minkSol` for `κ < 0` and `λ > π²`, establishes the tent-limit convergence to
`minkTentLimit`, and packages **Theorem 5.1**.

## Main declarations

* `minkKernel`, `minkIntegral`, `minkLam`, `quadratureJ_eq_minkIntegral`: smooth representation
  of the Minkowski quadrature `J(λ, ξ)`.
* `proposition_5_2`: monotonicity and limits of `quadratureJ` (Proposition 5.2).
* `minkBeta`, `minkAmp`, `minkSol`, `minkSol_isNodalCurvatureSol`,
  `eq_minkSol_of_isNodalCurvatureSol`: inverse parameterization, explicit $S^+_1$-solution, and
  uniqueness on `(π², ∞)`.
* `minkTentLimit`, `tendsto_minkSol_atTop`, `theorem_5_1`: bifurcation curve `S^+_1`,
  initial-slope monotonicity, tent limit `u_∞`, and Theorem 5.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 5 (`main.tex:650-817`): Proposition 5.2 and Theorem 5.1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### 1. Smooth Trig-Substituted Minkowski Quadrature -/

/-- Smooth trig-substituted Minkowski integrand
`(1 + β cos² t) / √(1 + (β / 2) cos² t)`. -/
noncomputable def minkKernel (β t : ℝ) : ℝ :=
  (1 + β * (Real.cos t) ^ 2) / Real.sqrt (1 + (β / 2) * (Real.cos t) ^ 2)

theorem minkKernel_def (β t : ℝ) : minkKernel β t =
    (1 + β * (Real.cos t) ^ 2) / Real.sqrt (1 + (β / 2) * (Real.cos t) ^ 2) := by rfl

/-- Reduced Minkowski quadrature integral `∫₀^{π/2} minkKernel β t dt`. -/
noncomputable def minkIntegral (β : ℝ) : ℝ := ∫ t in (0 : ℝ)..(π / 2), minkKernel β t

theorem minkIntegral_def (β : ℝ) :
    minkIntegral β = ∫ t in (0 : ℝ)..(π / 2), minkKernel β t := by rfl

/-- Spectral parameter `λ(β) = 4 (minkIntegral β)²`. -/
noncomputable def minkLam (β : ℝ) : ℝ := 4 * (minkIntegral β) ^ 2

theorem minkLam_def (β : ℝ) : minkLam β = 4 * (minkIntegral β) ^ 2 := by rfl

/-- Derivative kernel `∂_β minkKernel β t`. -/
noncomputable def minkDerivKernel (β t : ℝ) : ℝ :=
  (Real.cos t) ^ 2 * (3 + β * (Real.cos t) ^ 2) /
    (4 * (1 + (β / 2) * (Real.cos t) ^ 2) ^ (3 / 2 : ℝ))

theorem minkDerivKernel_def (β t : ℝ) : minkDerivKernel β t =
    (Real.cos t) ^ 2 * (3 + β * (Real.cos t) ^ 2) /
      (4 * (1 + (β / 2) * (Real.cos t) ^ 2) ^ (3 / 2 : ℝ)) := by rfl

/-- Derivative integral `∫₀^{π/2} ∂_β minkKernel β t dt`. -/
noncomputable def minkDerivIntegral (β : ℝ) : ℝ := ∫ t in (0 : ℝ)..(π / 2), minkDerivKernel β t

theorem minkDerivIntegral_def (β : ℝ) :
    minkDerivIntegral β = ∫ t in (0 : ℝ)..(π / 2), minkDerivKernel β t := by rfl

private lemma minkRad_ge_half {β : ℝ} (hβ : -1 < β) (t : ℝ) :
    1 / 2 ≤ 1 + (β / 2) * (Real.cos t) ^ 2 := by
  nlinarith [sq_nonneg (Real.cos t), Real.cos_sq_le_one t]

private lemma minkRad_pos {β : ℝ} (hβ : -1 < β) (t : ℝ) :
    0 < 1 + (β / 2) * (Real.cos t) ^ 2 := by linarith [minkRad_ge_half hβ t]

private lemma minkParam_pos {κ lam ξ : ℝ} (hκ : κ < 0) (hlam : 0 < lam) (hξ : 0 < ξ) :
    0 < -lam * (κ / 2) * ξ ^ 2 :=
  mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (sq_pos_of_pos hξ)

private lemma minkKernel_continuous {β : ℝ} (hβ : -1 < β) : Continuous (minkKernel β) :=
  (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))).div
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))).sqrt
    fun t ↦ (Real.sqrt_pos.mpr (minkRad_pos hβ t)).ne'

private lemma minkDerivKernel_continuous {β : ℝ} (hβ : -1 < β) :
    Continuous (minkDerivKernel β) :=
  ((Real.continuous_cos.pow 2).mul
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))).div
    (continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_cos.pow 2))).rpow_const fun t ↦ Or.inl (minkRad_pos hβ t).ne'))
    fun t ↦ mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (minkRad_pos hβ t) _).ne'

theorem one_le_minkKernel {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) : 1 ≤ minkKernel β t := by
  have hden := minkRad_pos (by linarith) t
  rw [minkKernel, one_le_div (Real.sqrt_pos.mpr hden), Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (Real.cos t), sq_nonneg (β * (Real.cos t) ^ 2)]

private lemma sqrt_two_mul_abs_cos_lt_minkKernel {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Real.sqrt (2 * β) * |Real.cos t| < minkKernel β t := by
  have hden := minkRad_pos (by linarith) t; rw [minkKernel, lt_div_iff₀ (Real.sqrt_pos.mpr hden)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, Real.sq_sqrt hden.le]; nlinarith

theorem minkIntegral_zero : minkIntegral 0 = π / 2 := by simp [minkIntegral, minkKernel]

theorem minkIntegral_ge_pi_div_two {β : ℝ} (hβ : 0 ≤ β) : π / 2 ≤ minkIntegral β := by
  have hconst : (∫ _ in (0 : ℝ)..(π / 2), (1 : ℝ)) = π / 2 := by simp
  rw [minkIntegral]; conv_lhs => rw [← hconst]
  exact intervalIntegral.integral_mono_on Real.pi_div_two_pos.le intervalIntegrable_const
    ((minkKernel_continuous (β := β) (by linarith)).intervalIntegrable 0 (π / 2))
    fun t _ ↦ one_le_minkKernel hβ t

theorem sqrt_two_mul_lt_minkIntegral {β : ℝ} (hβ : 0 ≤ β) :
    Real.sqrt (2 * β) < minkIntegral β := by
  have hpos : 0 < ∫ t in (0 : ℝ)..(π / 2), (minkKernel β t - Real.sqrt (2 * β) * Real.cos t) :=
    intervalIntegral.integral_pos Real.pi_div_two_pos
      ((minkKernel_continuous (β := β) (by linarith)).sub
        (continuous_const.mul Real.continuous_cos)).continuousOn
      (fun t ht ↦ by
        have h := sqrt_two_mul_abs_cos_lt_minkKernel hβ t
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [ht.1, Real.pi_div_two_pos], ht.2⟩)] at h; linarith)
      ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩,
        by simpa using sub_pos.mpr (sqrt_two_mul_abs_cos_lt_minkKernel hβ 0)⟩
  rw [intervalIntegral.integral_sub
    ((minkKernel_continuous (β := β) (by linarith)).intervalIntegrable 0 (π / 2))
    ((Real.continuous_cos.const_mul _).intervalIntegrable 0 (π / 2)),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
    sub_zero, mul_one] at hpos
  change 0 < minkIntegral β - Real.sqrt (2 * β) at hpos; linarith

theorem sqrt_le_minkIntegral {β : ℝ} (hβ : 0 ≤ β) : Real.sqrt β ≤ minkIntegral β :=
  (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_two_mul_lt_minkIntegral hβ).le

theorem minkLam_zero : minkLam 0 = π ^ 2 := by rw [minkLam, minkIntegral_zero]; ring

theorem minkLam_gt_eight_mul {β : ℝ} (hβ : 0 ≤ β) : 8 * β < minkLam β := by
  have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * β),
    minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]) (sqrt_two_mul_lt_minkIntegral hβ)
  rw [Real.sq_sqrt (by positivity)] at hsq; rw [minkLam]; linarith

theorem minkIntegral_hasDerivAt {β : ℝ} (hβ : -1 < β) :
    HasDerivAt minkIntegral (minkDerivIntegral β) β := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  let δ := (β + 1) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs_gt : ∀ x ∈ Metric.ball β δ, -1 < x := fun x hx ↦ by
    have hd : |x - β| < δ := by simpa [Real.dist_eq] using hx
    dsimp [δ] at hd; linarith [(abs_lt.mp hd).1]
  let M := |β| + δ; let C := (3 + M) / (4 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ))
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball β δ, ‖minkDerivKernel x t‖ ≤ C :=
    Filter.Eventually.of_forall fun t x hx ↦ by
      have hc_nn : 0 ≤ (Real.cos t) ^ 2 := sq_nonneg _
      have hc_le : (Real.cos t) ^ 2 ≤ 1 := Real.cos_sq_le_one t
      have hx_abs : |x| ≤ M := by
        have hd : |x - β| < δ := by simpa [Real.dist_eq] using hx
        have htri := abs_add_le (x - β) β; rw [sub_add_cancel] at htri; dsimp [M]; linarith
      have hden_ge := Real.rpow_le_rpow (by norm_num) (minkRad_ge_half (hs_gt x hx) t)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hnum_nn : 0 ≤ 3 + x * (Real.cos t) ^ 2 := by have := hs_gt x hx; nlinarith
      have hxm : x * (Real.cos t) ^ 2 ≤ M :=
        (mul_le_mul_of_nonneg_right (le_abs_self x) hc_nn).trans
          ((mul_le_mul hx_abs hc_le hc_nn (by dsimp [M]; positivity)).trans_eq (mul_one M))
      have hnum_le : (Real.cos t) ^ 2 * (3 + x * (Real.cos t) ^ 2) ≤ 3 + M :=
        (mul_le_mul hc_le (by linarith) hnum_nn zero_le_one).trans_eq (one_mul _)
      rw [Real.norm_eq_abs, minkDerivKernel, abs_of_nonneg (div_nonneg (mul_nonneg hc_nn hnum_nn)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (minkRad_pos (hs_gt x hx) t).le _)))]
      exact div_le_div₀ (by dsimp [M]; positivity) hnum_le (by positivity) (by linarith)
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball β δ,
      HasDerivAt (fun y ↦ minkKernel y t) (minkDerivKernel x t) x :=
    Filter.Eventually.of_forall fun t x hx ↦ by
      let c := (Real.cos t) ^ 2; let d := 1 + (x / 2) * c
      have hrad : 0 < d := minkRad_pos (hs_gt x hx) t
      refine ((((hasDerivAt_id' x).mul_const c).const_add 1).div (HasDerivAt.sqrt
        ((((hasDerivAt_id' x).div_const 2).mul_const c).const_add 1) hrad.ne')
        (Real.sqrt_pos.mpr hrad).ne').congr_deriv ?_
      set r := Real.sqrt d; have hr_sq : r ^ 2 = d := Real.sq_sqrt hrad.le
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      rw [minkDerivKernel, show d ^ (3 / 2 : ℝ) = d * r by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hrad, Real.rpow_one,
          ← Real.sqrt_eq_rpow]]; field_simp [hr, hrad.ne']; rw [hr_sq]; dsimp [c, d]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β hδ)
    (Filter.Eventually.mono (Metric.ball_mem_nhds β hδ) fun x hx ↦
      (minkKernel_continuous (hs_gt x hx)).aestronglyMeasurable)
    ((minkKernel_continuous hβ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (minkDerivKernel_continuous hβ).aestronglyMeasurable h_bound
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_diff).2
  rwa [show (fun y ↦ ∫ t, minkKernel y t ∂μ) = minkIntegral from
      funext fun _ ↦ (intervalIntegral.integral_of_le Real.pi_div_two_pos.le).symm,
    show ∫ t, minkDerivKernel β t ∂μ = minkDerivIntegral β from
      (intervalIntegral.integral_of_le Real.pi_div_two_pos.le).symm] at hmain

theorem minkDerivIntegral_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < minkDerivIntegral β :=
  intervalIntegral.integral_pos Real.pi_div_two_pos
    (minkDerivKernel_continuous (β := β) (by linarith)).continuousOn
    (fun t _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (minkRad_pos (by linarith) t).le _)))
    ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩,
      by rw [minkDerivKernel, Real.cos_zero]; positivity⟩

theorem minkIntegral_differentiableOn : DifferentiableOn ℝ minkIntegral (Set.Ici 0) :=
  fun _ hβ ↦ (minkIntegral_hasDerivAt (by linarith [Set.mem_Ici.mp hβ])).differentiableAt
    |>.differentiableWithinAt

theorem minkIntegral_continuousOn : ContinuousOn minkIntegral (Set.Ici 0) :=
  minkIntegral_differentiableOn.continuousOn

theorem minkIntegral_strictMonoOn : StrictMonoOn minkIntegral (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) minkIntegral_continuousOn
    (fun _ hβ ↦ (minkIntegral_hasDerivAt (by
      rw [interior_Ici] at hβ; linarith [Set.mem_Ioi.mp hβ])).hasDerivWithinAt)
    fun _ hβ ↦ by rw [interior_Ici] at hβ; exact minkDerivIntegral_pos (Set.mem_Ioi.mp hβ).le

theorem minkLam_hasDerivAt {β : ℝ} (hβ : -1 < β) :
    HasDerivAt minkLam (8 * minkIntegral β * minkDerivIntegral β) β :=
  ((minkIntegral_hasDerivAt hβ).pow 2 |>.const_mul 4).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

theorem minkLam_differentiableOn : DifferentiableOn ℝ minkLam (Set.Ici 0) :=
  fun _ hβ ↦ (minkLam_hasDerivAt (by linarith [Set.mem_Ici.mp hβ])).differentiableAt
    |>.differentiableWithinAt

theorem minkLam_continuousOn : ContinuousOn minkLam (Set.Ici 0) :=
  minkLam_differentiableOn.continuousOn

theorem minkLam_strictMonoOn : StrictMonoOn minkLam (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) minkLam_continuousOn
    (fun _ hβ ↦ (minkLam_hasDerivAt (by
      rw [interior_Ici] at hβ; linarith [Set.mem_Ioi.mp hβ])).hasDerivWithinAt)
    fun β hβ ↦
      let hβ' : 0 < β := Set.mem_Ioi.mp (by rw [interior_Ici] at hβ; exact hβ)
      mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le Real.pi_div_two_pos
        (minkIntegral_ge_pi_div_two hβ'.le))) (minkDerivIntegral_pos hβ'.le)

theorem tendsto_minkLam_atTop : Tendsto minkLam atTop atTop :=
  tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop 0 |>.mono fun _ hβ ↦
    (minkLam_gt_eight_mul hβ).le) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8))

/-- Dominated-convergence limit `minkIntegral β / √(2β) → 1` as `β → ∞`. -/
theorem tendsto_minkIntegral_div_sqrt_atTop :
    Tendsto (fun β ↦ minkIntegral β / Real.sqrt (2 * β)) atTop (𝓝 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2)); let F : ℝ → ℝ → ℝ := fun β t ↦
    (β⁻¹ + (Real.cos t) ^ 2) / Real.sqrt (2 * β⁻¹ + (Real.cos t) ^ 2)
  have hF_meas : ∀ᶠ β in atTop, AEStronglyMeasurable (F β) μ :=
    Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun β hβ ↦
      (Continuous.div (continuous_const.add (Real.continuous_cos.pow 2))
        (continuous_const.add (Real.continuous_cos.pow 2)).sqrt fun t ↦ (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (mul_pos two_pos (inv_pos.mpr (by linarith)))
            (sq_nonneg _))).ne').aestronglyMeasurable
  have h_bound : ∀ᶠ β in atTop, ∀ᵐ t ∂μ, ‖F β t‖ ≤ (2 : ℝ) :=
    Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun β hβ ↦ Filter.Eventually.of_forall fun t ↦ by
      have hrad_pos : 0 < 2 * β⁻¹ + (Real.cos t) ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos two_pos (inv_pos.mpr (by linarith))) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)),
        div_le_iff₀ (Real.sqrt_pos.mpr hrad_pos)]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
      nlinarith [sq_nonneg (Real.cos t), inv_nonneg.mpr (by linarith : 0 ≤ β),
        inv_le_one_of_one_le₀ hβ, Real.cos_sq_le_one t]
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun β ↦ F β t) atTop (𝓝 (Real.cos t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, show ∀ᵐ t ∂μ, t ≠ π / 2 by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null (fun _ ht ↦ by simpa using ht.1)
        (measure_singleton _)] with t ht hne
    have hcos_pos := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_div_two_pos], lt_of_le_of_ne ht.2 hne⟩
    have hden : Tendsto (fun β : ℝ ↦ Real.sqrt (2 * β⁻¹ + (Real.cos t) ^ 2)) atTop
        (𝓝 (Real.cos t)) := by
      have h := (((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero).add
        (tendsto_const_nhds (x := (Real.cos t) ^ 2))).sqrt
      rwa [mul_zero, zero_add, Real.sqrt_sq hcos_pos.le] at h
    exact ((tendsto_inv_atTop_zero.add tendsto_const_nhds).div hden hcos_pos.ne').trans_eq
      (by simp [sq, mul_div_cancel_right₀ _ hcos_pos.ne'])
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ))
    hF_meas h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_lim
  rw [show ∫ t in Set.Ioc (0 : ℝ) (π / 2), Real.cos t = 1 by
    rw [← intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_cos]; simp] at hdct
  refine hdct.congr' (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun β hβ ↦ ?_)
  dsimp only; rw [minkIntegral, ← intervalIntegral.integral_div,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  dsimp [F]; rw [minkKernel, div_div, show Real.sqrt (1 + (β / 2) * (Real.cos t) ^ 2) *
      Real.sqrt (2 * β) = β * Real.sqrt (2 * β⁻¹ + (Real.cos t) ^ 2) by
    rw [← Real.sqrt_mul (minkRad_pos (by linarith) t).le (2 * β),
      show (1 + (β / 2) * (Real.cos t) ^ 2) * (2 * β) =
        β ^ 2 * (2 * β⁻¹ + (Real.cos t) ^ 2) by field_simp [hβ.ne'],
      Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]]; field_simp [hβ.ne']

private lemma integrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.sqrt (1 - θ ^ 2))⁻¹) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    simpa [sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := 1) (r := (-1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1).symm
  have hcont : ContinuousOn (fun θ : ℝ ↦ (Real.sqrt (1 + θ))⁻¹) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop))
      fun θ hθ ↦ (Real.sqrt_pos.mpr (by linarith [hθ.1])).ne'
  have hmul := hrpow.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul ⊢
  refine hmul.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have h1m : 0 ≤ 1 - θ := by linarith [hθ.2]
  rw [show 1 - θ ^ 2 = (1 - θ) * (1 + θ) by ring, Real.sqrt_mul h1m, mul_inv,
    show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num]; dsimp only
  rw [Real.rpow_neg h1m, ← Real.sqrt_eq_rpow]

private lemma quadratureJ_integrand_eq_of_mem {κ lam ξ θ : ℝ} (hκ : κ < 0) (hlam : 0 < lam)
    (hξ : 0 < ξ) (hθ1 : 0 ≤ θ) (hθ2 : θ < 1) :
    let β := -lam * (κ / 2) * ξ ^ 2
    ξ / Real.sqrt (1 - (1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2)) ^ (-2 : ℝ)) =
      (ξ / Real.sqrt (2 * β)) * ((1 + β * (1 - θ ^ 2)) / Real.sqrt (1 + (β / 2) * (1 - θ ^ 2))) *
        (Real.sqrt (1 - θ ^ 2))⁻¹ := by
  intro β; have hβ : 0 < β := minkParam_pos hκ hlam hξ; have h1m : 0 < 1 - θ ^ 2 := by nlinarith
  let A := 1 + β * (1 - θ ^ 2); have hA : 1 < A := by dsimp [A]; linarith [mul_pos hβ h1m]
  have hrad_eq : 1 - A ^ (-2 : ℝ) =
      (2 * β * (1 - θ ^ 2) * (1 + (β / 2) * (1 - θ ^ 2))) / A ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast]; field_simp [(by linarith : A ≠ 0)]; dsimp [A]; ring
  have hsqrt_eq : Real.sqrt (1 - A ^ (-2 : ℝ)) = Real.sqrt (2 * β) *
      Real.sqrt (1 - θ ^ 2) * Real.sqrt (1 + (β / 2) * (1 - θ ^ 2)) / A := by
    rw [hrad_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [show 1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2) = A by dsimp [A, β]; ring, hsqrt_eq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * β)).ne', (Real.sqrt_pos.mpr h1m).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (β / 2) * (1 - θ ^ 2))).ne',
    (by linarith : A ≠ 0)]; dsimp [A]

private lemma intervalIntegrable_quadratureJ_integrand {κ lam ξ : ℝ} (hκ : κ < 0)
    (hlam : 0 < lam) (hξ : 0 < ξ) :
    IntervalIntegrable (fun θ : ℝ ↦
      ξ / Real.sqrt (1 - (1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2)) ^ (-2 : ℝ))) volume 0 1 := by
  let β := -lam * (κ / 2) * ξ ^ 2; have hβ : 0 < β := minkParam_pos hκ hlam hξ
  have hw_cont : ContinuousOn (fun θ ↦ (ξ / Real.sqrt (2 * β)) *
      ((1 + β * (1 - θ ^ 2)) / Real.sqrt (1 + (β / 2) * (1 - θ ^ 2)))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul ((ContinuousOn.div (by fun_prop)
      (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ (Real.sqrt_pos.mpr (by
        have h1 : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
        nlinarith [mul_nonneg (by positivity : 0 ≤ β / 2) h1])).ne'))
  have hmul := integrable_inv_sqrt_one_sub_sq.mul_continuousOn hw_cont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hmul ⊢
  refine hmul.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  rw [quadratureJ_integrand_eq_of_mem hκ hlam hξ hθ.1.le hθ.2]; ring

/-- Smooth trigonometric substitution formula for `quadratureJ` (`κ < 0`, `λ > 0`, `ξ > 0`):
`quadratureJ κ lam ξ = (√lam)⁻¹ * minkIntegral (-lam * (κ / 2) * ξ ^ 2)`. -/
theorem quadratureJ_eq_minkIntegral {κ lam ξ : ℝ} (hκ : κ < 0) (hlam : 0 < lam) (hξ : 0 < ξ) :
    quadratureJ κ lam ξ = (Real.sqrt lam)⁻¹ * minkIntegral (-lam * (κ / 2) * ξ ^ 2) := by
  let β := -lam * (κ / 2) * ξ ^ 2; have hβ : 0 < β := minkParam_pos hκ hlam hξ
  let f : ℝ → ℝ := fun θ ↦
    ξ / Real.sqrt (1 - (1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2)) ^ (-2 : ℝ))
  have hsub_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt (-κ) * ∫ θ in (0 : ℝ)..r, f θ =
        (Real.sqrt lam)⁻¹ * ∫ t in (0 : ℝ)..(Real.arcsin r), minkKernel β t := fun r hr ↦ by
    have harc_nn := Real.arcsin_nonneg.mpr hr.1.le
    have harc_lt := Real.arcsin_lt_pi_div_two.mpr hr.2
    have himg : ∀ θ ∈ Real.sin '' Set.uIcc 0 (Real.arcsin r), θ ∈ Set.Ico (0 : ℝ) 1 := by
      rintro θ ⟨t, ht, rfl⟩; rw [Set.uIcc_of_le harc_nn] at ht
      have hsub1 : t ∈ Set.Icc (-(π / 2)) (π / 2) :=
        ⟨by linarith [ht.1, Real.pi_div_two_pos], ht.2.trans harc_lt.le⟩
      have hsin_le := Real.strictMonoOn_sin.monotoneOn hsub1
        ⟨by linarith [harc_nn, Real.pi_div_two_pos], harc_lt.le⟩ ht.2
      rw [Real.sin_arcsin (by linarith [hr.1]) hr.2.le] at hsin_le
      have hsin_nn : 0 ≤ Real.sin t := by
        simpa using Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_div_two_pos], Real.pi_div_two_pos.le⟩ hsub1 ht.1
      exact ⟨hsin_nn, hsin_le.trans_lt hr.2⟩
    have hf_cont : ContinuousOn f (Real.sin '' Set.uIcc 0 (Real.arcsin r)) := by
      refine ContinuousOn.mono (fun θ hθ ↦ ?_) himg
      let U : ℝ := 1 - lam * (κ / 2) * ξ ^ 2 * (1 - θ ^ 2); have hgt : 1 < U := by
        rw [show U = 1 + β * (1 - θ ^ 2) by dsimp [U, β]; ring]
        linarith [mul_pos hβ (by nlinarith [hθ.1, hθ.2] : 0 < 1 - θ ^ 2)]
      have hrad_pos : 0 < 1 - U ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast]; linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgt two_ne_zero)]
      exact (ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (continuousAt_const.sub
        ((continuous_const.sub (continuous_const.mul
          (continuous_const.sub (continuous_id.pow 2)))).continuousAt.rpow_const
          (Or.inl (by change U ≠ 0; linarith)))))
        (Real.sqrt_pos.mpr hrad_pos).ne').continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.arcsin r)
      (f := Real.sin) (f' := Real.cos) (g := f)
      (fun t _ ↦ Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn hf_cont
    rw [Real.sin_zero, Real.sin_arcsin (by linarith [hr.1]) hr.2.le] at hcomp
    have hint_eq : ∫ t in (0 : ℝ)..(Real.arcsin r), (f ∘ Real.sin) t * Real.cos t =
        (ξ / Real.sqrt (2 * β)) * ∫ t in (0 : ℝ)..(Real.arcsin r), minkKernel β t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le harc_nn] at ht
      have ht_mem := himg (Real.sin t) ⟨t, by rwa [Set.uIcc_of_le harc_nn], rfl⟩
      have hcos_pos := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ht.1, Real.pi_div_two_pos], ht.2.trans_lt harc_lt⟩
      dsimp only [Function.comp_apply, f]
      rw [quadratureJ_integrand_eq_of_mem hκ hlam hξ ht_mem.1 ht_mem.2, ← Real.cos_sq' t,
        Real.sqrt_sq hcos_pos.le, minkKernel]; dsimp only [β]; field_simp [hcos_pos.ne']
    rw [← hcomp, hint_eq, ← mul_assoc, show Real.sqrt (-κ) * (ξ / Real.sqrt (2 * β)) =
        (Real.sqrt lam)⁻¹ by
      rw [show 2 * β = lam * ((-κ) * ξ ^ 2) by dsimp [β]; ring,
        Real.sqrt_mul hlam.le, Real.sqrt_mul (by linarith), Real.sqrt_sq hξ.le]
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < -κ)).ne',
        (Real.sqrt_pos.mpr hlam).ne', hξ.ne']]
  have hL : Tendsto (fun r : ℝ ↦ Real.sqrt (-κ) * ∫ θ in (0 : ℝ)..r, f θ) (𝓝[<] 1)
      (𝓝 (quadratureJ κ lam ξ)) := by
    have hf_on : IntegrableOn f (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegrable_quadratureJ_integrand hκ hlam hξ
    simpa [quadratureJ_def, f] using (((intervalIntegral.continuousOn_primitive_interval
      hf_on).const_mul (Real.sqrt (-κ))).continuousWithinAt (right_mem_uIcc (a := (0 : ℝ))
      (b := 1))).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        rw [Set.uIcc_of_le zero_le_one]
        exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have hR : Tendsto
      (fun r : ℝ ↦ (Real.sqrt lam)⁻¹ * ∫ t in (0 : ℝ)..(Real.arcsin r), minkKernel β t)
      (𝓝[<] 1) (𝓝 ((Real.sqrt lam)⁻¹ * minkIntegral β)) := by
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (minkKernel_continuous (β := β) (by linarith)).intervalIntegrable a b) 0
    simpa [minkIntegral, Real.arcsin_one] using
      ((((hprim.comp Real.continuous_arcsin).const_mul (Real.sqrt lam)⁻¹).continuousAt
        (x := 1)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq hL hR
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hsub_eq)

/-! ### 2. Proposition 5.2: Monotonicity and Limits of `quadratureJ` -/

theorem quadratureJ_hasDerivAt_lam {κ ξ lam : ℝ} (hκ : κ < 0) (hξ : 0 < ξ) (hlam : 0 < lam) :
    let β := -lam * (κ / 2) * ξ ^ 2
    HasDerivAt (fun t ↦ quadratureJ κ t ξ)
      (-(lam * Real.sqrt lam)⁻¹ * (1 / 2) *
        ∫ t in (0 : ℝ)..(π / 2), (1 + (β / 2) * (Real.cos t) ^ 2) ^ (-3 / 2 : ℝ)) lam := by
  intro β; let c := -(κ / 2) * ξ ^ 2; have hβ_pos : 0 < β := minkParam_pos hκ hlam hξ
  have hβ_eq : β = c * lam := by dsimp [β, c]; ring
  have h1 : HasDerivAt (fun t ↦ (Real.sqrt t)⁻¹) (-(2 * lam * Real.sqrt lam)⁻¹) lam := by
    refine ((HasDerivAt.sqrt (hasDerivAt_id' lam) hlam.ne').inv
      (Real.sqrt_pos.mpr hlam).ne').congr_deriv ?_
    set r := Real.sqrt lam; change -(1 / (2 * r)) / r ^ 2 = -(2 * lam * r)⁻¹
    rw [Real.sq_sqrt hlam.le]; field_simp [(Real.sqrt_pos.mpr hlam).ne', hlam.ne']
  have h2 : HasDerivAt (fun t ↦ minkIntegral (c * t)) (minkDerivIntegral β * c) lam :=
    ((minkIntegral_hasDerivAt (by rw [← hβ_eq]; linarith)).scomp lam
      (by simpa using (hasDerivAt_id' lam).const_mul c)).congr_deriv (by rw [hβ_eq]; ring)
  have hev : (fun t ↦ quadratureJ κ t ξ) =ᶠ[𝓝 lam]
      (fun t ↦ (Real.sqrt t)⁻¹ * minkIntegral (c * t)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hlam) fun t ht ↦ by
      dsimp only; rw [quadratureJ_eq_minkIntegral hκ ht hξ]; congr 2; dsimp [c]; ring
  refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsub_int : β * minkDerivIntegral β - (1 / 2 : ℝ) * minkIntegral β =
      -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(π / 2),
        (1 + (β / 2) * (Real.cos t) ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [minkDerivIntegral, minkIntegral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (((minkDerivKernel_continuous (β := β) (by linarith)).const_mul β).intervalIntegrable
        0 (π / 2))
      (((minkKernel_continuous (β := β) (by linarith)).const_mul (1 / 2 : ℝ)).intervalIntegrable
        0 (π / 2)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    set d := 1 + (β / 2) * (Real.cos t) ^ 2; have hrad : 0 < d := minkRad_pos (by linarith) t
    set r := Real.sqrt d; have h32 : d ^ (3 / 2 : ℝ) = d * r := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hrad, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    change β * ((Real.cos t) ^ 2 * (3 + β * (Real.cos t) ^ 2) / (4 * d ^ (3 / 2 : ℝ))) -
        (1 / 2 : ℝ) * ((1 + β * (Real.cos t) ^ 2) / r) = -(1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ)
    rw [show d ^ (-3 / 2 : ℝ) = (d ^ (3 / 2 : ℝ))⁻¹ by
      rw [show (-3 / 2 : ℝ) = -((3 / 2 : ℝ)) by norm_num, Real.rpow_neg hrad.le], h32]
    field_simp [(Real.sqrt_pos.mpr hrad).ne', hrad.ne']; dsimp [d]; ring
  rw [show -(2 * lam * Real.sqrt lam)⁻¹ * minkIntegral (c * lam) +
      (Real.sqrt lam)⁻¹ * (minkDerivIntegral β * c) =
      (lam * Real.sqrt lam)⁻¹ * (β * minkDerivIntegral β - (1 / 2 : ℝ) * minkIntegral β) by
      rw [hβ_eq]; field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne']; ring, hsub_int]; ring

theorem quadratureJ_strictAntiOn_lam {κ ξ : ℝ} (hκ : κ < 0) (hξ : 0 < ξ) :
    StrictAntiOn (fun lam ↦ quadratureJ κ lam ξ) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (fun lam ↦ quadratureJ κ lam ξ) (Set.Ioi 0) :=
    fun _ hlam ↦ (quadratureJ_hasDerivAt_lam hκ hξ hlam).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hdiff.continuousOn fun lam hlam ↦ ?_
  rw [interior_Ioi] at hlam; have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
  rw [(quadratureJ_hasDerivAt_lam hκ hξ hlam_pos).deriv]
  let β := -lam * (κ / 2) * ξ ^ 2; have hβ : 0 < β := minkParam_pos hκ hlam_pos hξ
  have hint_pos : 0 < ∫ t in (0 : ℝ)..(π / 2), (1 + (β / 2) * (Real.cos t) ^ 2) ^ (-3 / 2 : ℝ) :=
    intervalIntegral.integral_pos Real.pi_div_two_pos
      ((continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))).rpow_const
        fun t ↦ Or.inl (minkRad_pos (by linarith) t).ne').continuousOn
      (fun t _ ↦ Real.rpow_nonneg (minkRad_pos (by linarith) t).le _)
      ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, Real.rpow_pos_of_pos (minkRad_pos (by linarith) 0) _⟩
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)) hint_pos

theorem tendsto_quadratureJ_nhdsWithin_zero {κ ξ : ℝ} (hκ : κ < 0) (hξ : 0 < ξ) :
    Tendsto (fun lam ↦ quadratureJ κ lam ξ) (𝓝[>] 0) atTop := by
  have hbound : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (π / 2) * (Real.sqrt lam)⁻¹ ≤ quadratureJ κ lam ξ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦ by
      have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
      rw [quadratureJ_eq_minkIntegral hκ hlam_pos hξ, mul_comm]; exact mul_le_mul_of_nonneg_left
        (minkIntegral_ge_pi_div_two (minkParam_pos hκ hlam_pos hξ).le)
        (inv_pos.mpr (Real.sqrt_pos.mpr hlam_pos)).le
  have hten_sq : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt
      ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ Real.sqrt_pos.mpr hx)
  exact tendsto_atTop_mono' (𝓝[>] 0) hbound
    ((tendsto_inv_nhdsGT_zero.comp hten_sq).const_mul_atTop Real.pi_div_two_pos)

theorem tendsto_quadratureJ_atTop_lam {κ ξ : ℝ} (hκ : κ < 0) (hξ : 0 < ξ) :
    Tendsto (fun lam ↦ quadratureJ κ lam ξ) atTop (𝓝 (Real.sqrt (-κ) * ξ)) := by
  let c := -(κ / 2) * ξ ^ 2; have hc : 0 < c := mul_pos (by linarith) (sq_pos_of_pos hξ)
  refine (show Tendsto (fun lam : ℝ ↦ (Real.sqrt (-κ) * ξ) *
      (minkIntegral (c * lam) / Real.sqrt (2 * (c * lam)))) atTop (𝓝 (Real.sqrt (-κ) * ξ)) by
    simpa using (tendsto_const_nhds.mul
      (tendsto_minkIntegral_div_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc)))).congr'
    (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
  dsimp only; rw [quadratureJ_eq_minkIntegral hκ hlam hξ,
    show -lam * (κ / 2) * ξ ^ 2 = c * lam by dsimp [c]; ring,
    show 2 * (c * lam) = lam * ((-κ) * ξ ^ 2) by dsimp [c]; ring,
    Real.sqrt_mul hlam.le, Real.sqrt_mul (by linarith), Real.sqrt_sq hξ.le]
  field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < -κ)).ne',
    (Real.sqrt_pos.mpr hlam).ne', hξ.ne']

theorem quadratureJ_hasDerivAt_xi {κ lam ξ : ℝ} (hκ : κ < 0) (hlam : 0 < lam) (hξ : 0 < ξ) :
    let β := -lam * (κ / 2) * ξ ^ 2
    HasDerivAt (fun x ↦ quadratureJ κ lam x)
      ((Real.sqrt lam)⁻¹ * (minkDerivIntegral β * (-lam * κ * ξ))) ξ := by
  intro β; have hβ_pos : 0 < β := minkParam_pos hκ hlam hξ
  have hg : HasDerivAt (fun x ↦ -lam * (κ / 2) * x ^ 2) (-lam * κ * ξ) ξ :=
    (((hasDerivAt_id' ξ).pow 2).const_mul (-lam * (κ / 2))).congr_deriv (by simp; ring)
  exact ((((minkIntegral_hasDerivAt (by change -1 < β; linarith)).scomp ξ hg).const_mul
    (Real.sqrt lam)⁻¹).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hξ) fun _ hx ↦ quadratureJ_eq_minkIntegral hκ hlam hx)

theorem quadratureJ_strictMonoOn_xi {κ lam : ℝ} (hκ : κ < 0) (hlam : 0 < lam) :
    StrictMonoOn (fun ξ ↦ quadratureJ κ lam ξ) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (fun ξ ↦ quadratureJ κ lam ξ) (Set.Ioi 0) :=
    fun _ hξ ↦ (quadratureJ_hasDerivAt_xi hκ hlam hξ).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn fun ξ hξ ↦ ?_
  rw [interior_Ioi] at hξ; have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
  rw [(quadratureJ_hasDerivAt_xi hκ hlam hξ_pos).deriv]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hlam))
    (mul_pos (minkDerivIntegral_pos (minkParam_pos hκ hlam hξ_pos).le)
      (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hξ_pos))

/-- **Proposition 5.2** (`main.tex:729-763`): Monotonicity and limits of `quadratureJ κ lam ξ`
for `κ < 0`. -/
theorem proposition_5_2 {κ : ℝ} (hκ : κ < 0) :
    (∀ ξ : ℝ, 0 < ξ →
      StrictAntiOn (fun lam ↦ quadratureJ κ lam ξ) (Set.Ioi 0) ∧
        Tendsto (fun lam ↦ quadratureJ κ lam ξ) (𝓝[>] 0) atTop ∧
        Tendsto (fun lam ↦ quadratureJ κ lam ξ) atTop (𝓝 (Real.sqrt (-κ) * ξ))) ∧
    (∀ lam : ℝ, 0 < lam →
      (∀ ξ : ℝ, 0 < ξ → ∃ d > 0, HasDerivAt (fun x ↦ quadratureJ κ lam x) d ξ) ∧
        StrictMonoOn (fun ξ ↦ quadratureJ κ lam ξ) (Set.Ioi 0)) :=
  ⟨fun _ hξ ↦ ⟨quadratureJ_strictAntiOn_lam hκ hξ,
      tendsto_quadratureJ_nhdsWithin_zero hκ hξ, tendsto_quadratureJ_atTop_lam hκ hξ⟩,
    fun _ hlam ↦ ⟨fun _ hξ ↦ ⟨_, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hlam))
        (mul_pos (minkDerivIntegral_pos (minkParam_pos hκ hlam hξ).le)
          (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hξ)),
        quadratureJ_hasDerivAt_xi hκ hlam hξ⟩, quadratureJ_strictMonoOn_xi hκ hlam⟩⟩

/-! ### 3. Inverse Parameterization, Solution Construction & Uniqueness (`minkSol`) -/

/-- Inverse parameter map `λ ↦ β(λ)` on `[π², ∞)` satisfying `minkLam (minkBeta λ) = λ`. -/
noncomputable def minkBeta (lam : ℝ) : ℝ := sSup {β ∈ Set.Ici (0 : ℝ) | minkLam β ≤ lam}

theorem minkBeta_def (lam : ℝ) :
    minkBeta lam = sSup {β ∈ Set.Ici (0 : ℝ) | minkLam β ≤ lam} := by rfl

theorem minkLam_image_Ici : minkLam '' Set.Ici (0 : ℝ) = Set.Ici (π ^ 2) := by
  ext lam; refine ⟨?_, fun hlam ↦ ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    rw [Set.mem_Ici, ← minkLam_zero]; exact minkLam_strictMonoOn.monotoneOn le_rfl hβ hβ
  · obtain ⟨B, hB_lam, hB_nn⟩ := ((tendsto_minkLam_atTop.eventually
      (eventually_ge_atTop lam)).and (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨β, hβ, hβ_eq⟩ := intermediate_value_Icc hB_nn
      (minkLam_continuousOn.mono Set.Icc_subset_Ici_self) ⟨minkLam_zero.symm ▸ hlam, hB_lam⟩
    exact ⟨β, hβ.1, hβ_eq⟩

theorem minkLam_image_Ioi : minkLam '' Set.Ioi (0 : ℝ) = Set.Ioi (π ^ 2) := by
  ext lam; refine ⟨?_, fun hlam ↦ ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    rw [Set.mem_Ioi, ← minkLam_zero]; exact minkLam_strictMonoOn le_rfl (Set.mem_Ioi.mp hβ).le hβ
  · obtain ⟨β, hβ_nn, rfl⟩ := minkLam_image_Ici.symm.subset (Set.mem_Ioi.mp hlam).le
    exact ⟨β, lt_of_le_of_ne hβ_nn fun h0 ↦
      (Set.mem_Ioi.mp hlam).ne (by rw [← h0, minkLam_zero]), rfl⟩

theorem minkBeta_minkLam {β : ℝ} (hβ : 0 ≤ β) : minkBeta (minkLam β) = β := by
  have heq : {b ∈ Set.Ici (0 : ℝ) | minkLam b ≤ minkLam β} = Set.Icc 0 β := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨hb, hle⟩ ↦ ⟨hb, by_contra fun hgt ↦
        absurd hle (not_le.mpr (minkLam_strictMonoOn hβ hb (not_le.mp hgt)))⟩,
      fun ⟨h0, hb⟩ ↦ ⟨h0, minkLam_strictMonoOn.monotoneOn h0 hβ hb⟩⟩
  rw [minkBeta, heq]; exact csSup_Icc hβ

theorem minkLam_minkBeta {lam : ℝ} (hlam : π ^ 2 ≤ lam) : minkLam (minkBeta lam) = lam := by
  obtain ⟨β, hβ, rfl⟩ := minkLam_image_Ici.symm.subset hlam; rw [minkBeta_minkLam hβ]

theorem minkBeta_nonneg {lam : ℝ} (hlam : π ^ 2 ≤ lam) : 0 ≤ minkBeta lam := by
  obtain ⟨β, hβ, rfl⟩ := minkLam_image_Ici.symm.subset hlam; rwa [minkBeta_minkLam hβ]

theorem minkBeta_pos {lam : ℝ} (hlam : π ^ 2 < lam) : 0 < minkBeta lam := by
  obtain ⟨β, hβ, rfl⟩ := minkLam_image_Ioi.symm.subset hlam
  rwa [minkBeta_minkLam (Set.mem_Ioi.mp hβ).le]

theorem minkBeta_pi_sq : minkBeta (π ^ 2) = 0 := by rw [← minkLam_zero, minkBeta_minkLam le_rfl]

theorem minkBeta_strictMonoOn : StrictMonoOn minkBeta (Set.Ici (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; by_contra hle
  have h1 := minkLam_strictMonoOn.monotoneOn (minkBeta_nonneg hlam₂) (minkBeta_nonneg hlam₁)
    (not_lt.mp hle); rw [minkLam_minkBeta hlam₁, minkLam_minkBeta hlam₂] at h1; linarith

theorem minkBeta_continuousOn : ContinuousOn minkBeta (Set.Ici (π ^ 2)) := by
  intro lam hlam; let B := lam + 1
  have hB_pos : 0 < B := by have := lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) hlam; positivity
  have hlamB_le : π ^ 2 ≤ minkLam B :=
    minkLam_zero ▸ minkLam_strictMonoOn.monotoneOn le_rfl hB_pos.le hB_pos.le
  have hlt_lamB : lam < minkLam B := by
    have := minkLam_gt_eight_mul hB_pos.le; dsimp [B] at this ⊢; linarith
  let e : Set.Icc (0 : ℝ) B ≃ Set.Icc (π ^ 2) (minkLam B) :=
    { toFun := fun β ↦ ⟨minkLam β.1,
        ⟨minkLam_zero ▸ minkLam_strictMonoOn.monotoneOn le_rfl β.2.1 β.2.1,
          minkLam_strictMonoOn.monotoneOn β.2.1 hB_pos.le β.2.2⟩⟩
      invFun := fun y ↦ ⟨minkBeta y.1, minkBeta_nonneg y.2.1,
        (minkBeta_strictMonoOn.monotoneOn y.2.1 hlamB_le y.2.2).trans_eq
          (minkBeta_minkLam hB_pos.le)⟩
      left_inv := fun β ↦ Subtype.ext (minkBeta_minkLam β.2.1)
      right_inv := fun y ↦ Subtype.ext (minkLam_minkBeta y.2.1) }
  have : CompactSpace (Set.Icc (0 : ℝ) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h := Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuousOn_iff_continuous_domRestrict.mp
      (minkLam_continuousOn.mono Set.Icc_subset_Ici_self)).subtype_mk _)
  have hcont : ContinuousOn minkBeta (Set.Icc (π ^ 2) (minkLam B)) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp h.continuous_symm)
  exact (hcont lam ⟨hlam, hlt_lamB.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (minkLam B), isOpen_Iio, hlt_lamB, fun _ h ↦ ⟨h.2, h.1.le⟩⟩)

theorem minkBeta_hasDerivAt {lam : ℝ} (hlam : π ^ 2 < lam) :
    ∃ d > 0, HasDerivAt minkBeta d lam := by
  have hb_pos : 0 < minkBeta lam := minkBeta_pos hlam
  have hd_pos : 0 < 8 * minkIntegral (minkBeta lam) * minkDerivIntegral (minkBeta lam) :=
    mul_pos (mul_pos (by norm_num) (by linarith [minkIntegral_ge_pi_div_two hb_pos.le,
      Real.pi_div_two_pos])) (minkDerivIntegral_pos hb_pos.le)
  exact ⟨_, inv_pos.mpr hd_pos,
    (minkLam_hasDerivAt (by linarith : -1 < minkBeta lam)).of_local_left_inverse
      (minkBeta_continuousOn.continuousAt (Ici_mem_nhds hlam)) hd_pos.ne'
      (Filter.eventually_of_mem (Ioi_mem_nhds hlam) fun _ hy ↦
        minkLam_minkBeta (Set.mem_Ioi.mp hy).le)⟩

theorem tendsto_minkBeta_nhdsWithin_pi_sq : Tendsto minkBeta (𝓝[>] (π ^ 2)) (𝓝 0) := by
  simpa [minkBeta_pi_sq] using (minkBeta_continuousOn (π ^ 2) le_rfl).tendsto.mono_left
    (nhdsWithin_mono (π ^ 2) Set.Ioi_subset_Ici_self)

theorem tendsto_minkBeta_atTop : Tendsto minkBeta atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨max (π ^ 2) (minkLam (max b 0)), fun lam hlam ↦ ?_⟩
  have hge : π ^ 2 ≤ minkLam (max b 0) :=
    minkLam_zero ▸ minkLam_strictMonoOn.monotoneOn le_rfl (le_max_right b 0) (le_max_right b 0)
  exact (le_max_left b 0).trans ((minkBeta_minkLam (le_max_right b 0)).symm.trans_le
    (minkBeta_strictMonoOn.monotoneOn hge ((le_max_left _ _).trans hlam)
      ((le_max_right _ _).trans hlam)))

private lemma two_mul_minkIntegral_minkBeta {lam : ℝ} (hlam : π ^ 2 < lam) :
    2 * minkIntegral (minkBeta lam) = Real.sqrt lam := by
  have hI : 0 ≤ 2 * minkIntegral (minkBeta lam) := by
    linarith [minkIntegral_ge_pi_div_two (minkBeta_pos hlam).le, Real.pi_div_two_pos]
  have hsq : (2 * minkIntegral (minkBeta lam)) ^ 2 = lam := (by rw [minkLam]; ring :
    (2 * minkIntegral (minkBeta lam)) ^ 2 = minkLam (minkBeta lam)).trans
    (minkLam_minkBeta hlam.le); rw [← Real.sqrt_sq hI, hsq]

/-- Amplitude `‖u_λ‖_∞ = √(2 β(λ) / (-κ λ))` of the unique `S⁺₁`-solution for `κ < 0`. -/
noncomputable def minkAmp (κ lam : ℝ) : ℝ := Real.sqrt (2 * minkBeta lam / (-κ * lam))

theorem minkAmp_def (κ lam : ℝ) :
    minkAmp κ lam = Real.sqrt (2 * minkBeta lam / (-κ * lam)) := by rfl

theorem minkAmp_pi_sq (κ : ℝ) : minkAmp κ (π ^ 2) = 0 := by simp [minkAmp, minkBeta_pi_sq]

theorem minkAmp_pos {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) : 0 < minkAmp κ lam := by
  have hβ := minkBeta_pos hlam; have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos (by linarith) hlam_pos))

theorem quadratureJ_minkAmp {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    quadratureJ κ lam (minkAmp κ lam) = 1 / 2 := by
  have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam; have hβ_pos := minkBeta_pos hlam
  have hI_pos : 0 < minkIntegral (minkBeta lam) := by
    linarith [minkIntegral_ge_pi_div_two hβ_pos.le, Real.pi_div_two_pos]
  rw [quadratureJ_eq_minkIntegral hκ hlam_pos (minkAmp_pos hκ hlam),
    show -lam * (κ / 2) * (minkAmp κ lam) ^ 2 = minkBeta lam by
      rw [minkAmp, Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hlam_pos.le))]
      field_simp [hκ.ne, hlam_pos.ne'], ← two_mul_minkIntegral_minkBeta hlam]
  field_simp [hI_pos.ne']

theorem minkAmp_lt {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    minkAmp κ lam < 1 / (2 * Real.sqrt (-κ)) := by
  have hβ := minkBeta_pos hlam; have hκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam
  have h8 : 8 * minkBeta lam < lam := by
    simpa [minkLam_minkBeta hlam.le] using minkLam_gt_eight_mul hβ.le
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (-κ)))]
  refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) (mul_nonneg hκ_pos.le hlam_pos.le)) ?_
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hκ_pos.le,
    div_lt_div_iff₀ (mul_pos hκ_pos hlam_pos) (by positivity)]; nlinarith

theorem minkAmp_strictMonoOn {κ : ℝ} (hκ : κ < 0) :
    StrictMonoOn (minkAmp κ) (Set.Ici (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam₁) with rfl | h1_gt
  · rw [minkAmp_pi_sq]; exact minkAmp_pos hκ hlt
  · have h2_gt := h1_gt.trans hlt; have h1_pos := lt_trans (sq_pos_of_pos Real.pi_pos) h1_gt
    by_contra hle; have hJ1 := (quadratureJ_strictMonoOn_xi hκ (h1_pos.trans hlt)).monotoneOn
      (minkAmp_pos hκ h2_gt) (minkAmp_pos hκ h1_gt) (not_lt.mp hle)
    have hJ2 := quadratureJ_strictAntiOn_lam hκ (minkAmp_pos hκ h1_gt) h1_pos
      (h1_pos.trans hlt) hlt
    dsimp only at hJ2; rw [quadratureJ_minkAmp hκ h2_gt] at hJ1
    rw [quadratureJ_minkAmp hκ h1_gt] at hJ2; linarith

theorem minkAmp_differentiableOn {κ : ℝ} (hκ : κ < 0) :
    DifferentiableOn ℝ (minkAmp κ) (Set.Ioi (π ^ 2)) := fun lam hlam ↦ by
  obtain ⟨_, _, hβ_d⟩ := minkBeta_hasDerivAt hlam; have hβ_pos := minkBeta_pos hlam
  have hκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam
  have hden_d : HasDerivAt (fun t : ℝ ↦ -κ * t) (-κ) lam := by
    simpa using (hasDerivAt_id' lam).const_mul (-κ)
  exact (HasDerivAt.sqrt ((hβ_d.const_mul 2).div hden_d (mul_pos hκ_pos hlam_pos).ne')
    (div_pos (by linarith) (mul_pos hκ_pos hlam_pos)).ne').differentiableAt
    |>.differentiableWithinAt

theorem minkAmp_continuousOn {κ : ℝ} (hκ : κ < 0) :
    ContinuousOn (minkAmp κ) (Set.Ici (π ^ 2)) :=
  ((continuousOn_const.mul minkBeta_continuousOn).div (continuousOn_const.mul continuousOn_id)
    fun _ hlam ↦ (mul_pos (by linarith)
      (lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) hlam)).ne').sqrt

theorem tendsto_minkAmp_nhdsWithin_pi_sq {κ : ℝ} (hκ : κ < 0) :
    Tendsto (minkAmp κ) (𝓝[>] (π ^ 2)) (𝓝 0) := by
  simpa [minkAmp_pi_sq] using (minkAmp_continuousOn hκ (π ^ 2) le_rfl).tendsto.mono_left
    (nhdsWithin_mono (π ^ 2) Set.Ioi_subset_Ici_self)

theorem tendsto_minkAmp_atTop {κ : ℝ} (hκ : κ < 0) :
    Tendsto (minkAmp κ) atTop (𝓝 (1 / (2 * Real.sqrt (-κ)))) := by
  have hκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hinv : Tendsto (fun lam ↦ Real.sqrt (2 * minkBeta lam) / minkIntegral (minkBeta lam))
      atTop (𝓝 1) := by
    simpa [inv_div] using
      ((tendsto_minkIntegral_div_sqrt_atTop.comp tendsto_minkBeta_atTop).inv₀ one_ne_zero)
  have heq : Real.sqrt (1 / (4 * (-κ)) * (1 : ℝ) ^ 2) = 1 / (2 * Real.sqrt (-κ)) := by
    rw [one_pow, mul_one, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (-κ)))]
    congr 1; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hκ_pos.le]; ring
  have hsqrt : Tendsto (fun lam ↦ Real.sqrt (1 / (4 * (-κ)) *
      (Real.sqrt (2 * minkBeta lam) / minkIntegral (minkBeta lam)) ^ 2))
      atTop (𝓝 (1 / (2 * Real.sqrt (-κ)))) :=
    heq ▸ Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hinv.pow 2))
  refine hsqrt.congr' (Filter.eventually_gt_atTop (π ^ 2) |>.mono fun lam hlam ↦ ?_)
  have hI_pos : 0 < minkIntegral (minkBeta lam) := by
    linarith [minkIntegral_ge_pi_div_two (minkBeta_pos hlam).le, Real.pi_div_two_pos]
  rw [minkAmp]; congr 1; rw [div_pow, Real.sq_sqrt (by linarith [minkBeta_pos hlam]),
    show 1 / (4 * (-κ)) * (2 * minkBeta lam / (minkIntegral (minkBeta lam)) ^ 2) =
        2 * minkBeta lam / (-κ * (4 * (minkIntegral (minkBeta lam)) ^ 2)) by
      field_simp [hκ_pos.ne', hI_pos.ne'], ← minkLam_def, minkLam_minkBeta hlam.le]

theorem minkAmp_image_Ioi {κ : ℝ} (hκ : κ < 0) :
    minkAmp κ '' Set.Ioi (π ^ 2) = Set.Ioo 0 (1 / (2 * Real.sqrt (-κ))) := by
  ext y; refine ⟨fun ⟨_, hl, he⟩ ↦ he ▸ ⟨minkAmp_pos hκ hl, minkAmp_lt hκ hl⟩, fun hy ↦ ?_⟩
  obtain ⟨a, ha_mem, ha_lt⟩ := ((Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h).and
    ((tendsto_minkAmp_nhdsWithin_pi_sq hκ).eventually (gt_mem_nhds hy.1))).exists
  obtain ⟨b, hb_ge, hb_gt⟩ := ((eventually_ge_atTop a).and
    ((tendsto_minkAmp_atTop hκ).eventually (lt_mem_nhds hy.2))).exists
  obtain ⟨lam, hlam, rfl⟩ := intermediate_value_Icc hb_ge
    ((minkAmp_continuousOn hκ).mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (Set.mem_Ioi.mp ha_mem).le))) ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨lam, lt_of_lt_of_le (Set.mem_Ioi.mp ha_mem) hlam.1, rfl⟩

/-! #### Normalized Phase Diffeomorphism `minkPhi` / `minkPhase` and Solution `minkSol` -/

private noncomputable def minkPhi (β φ : ℝ) : ℝ :=
  (2 * minkIntegral β)⁻¹ * ∫ t in (0 : ℝ)..φ, minkKernel β t

/-- Inverse phase diffeomorphism `x ↦ ψ(β, x)` solving `minkPhi β (minkPhase β x) = x`. -/
noncomputable def minkPhase (β x : ℝ) : ℝ := sSup {φ : ℝ | minkPhi β φ ≤ x}

private lemma minkPhi_zero (β : ℝ) : minkPhi β 0 = 0 := by simp [minkPhi]

private lemma minkPhi_half_pi {β : ℝ} (hβ : 0 ≤ β) : minkPhi β (π / 2) = 1 / 2 := by
  have hI : 0 < minkIntegral β := by linarith [minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]
  rw [minkPhi]; change (2 * minkIntegral β)⁻¹ * minkIntegral β = 1 / 2; field_simp [hI.ne']

private lemma minkPhi_pi {β : ℝ} (hβ : 0 ≤ β) : minkPhi β π = 1 := by
  have hI : 0 < minkIntegral β := by linarith [minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]
  have hcont := minkKernel_continuous (β := β) (by linarith)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (π / 2))
    (hcont.intervalIntegrable (μ := volume) (π / 2) π)
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (f := minkKernel β) (a := π / 2) (b := π) π
  simp only [show ∀ t, minkKernel β (π - t) = minkKernel β t from fun t ↦ by
    simp [minkKernel, Real.cos_pi_sub], sub_self, show π - π / 2 = π / 2 by ring] at hcomp
  rw [minkPhi, ← hadd, hcomp, ← minkIntegral_def]; field_simp [hI.ne']; ring

private lemma minkPhi_neg (β φ : ℝ) : minkPhi β (-φ) = -minkPhi β φ := by
  have h := intervalIntegral.integral_comp_neg (fun t ↦ minkKernel β t) (a := (0 : ℝ)) (b := φ)
  simp only [show ∀ t, minkKernel β (-t) = minkKernel β t from fun t ↦ by
    simp [minkKernel, Real.cos_neg], neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-φ)] at h; rw [minkPhi, minkPhi, h]; ring

private lemma minkPhi_hasDerivAt {β : ℝ} (hβ : 0 ≤ β) (φ : ℝ) :
    HasDerivAt (minkPhi β) ((2 * minkIntegral β)⁻¹ * minkKernel β φ) φ :=
  have hcont := minkKernel_continuous (β := β) (by linarith)
  (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 φ)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_mul (2 * minkIntegral β)⁻¹

private lemma minkPhi_strictMono {β : ℝ} (hβ : 0 ≤ β) : StrictMono (minkPhi β) := by
  have hI : 0 < minkIntegral β := by linarith [minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]
  exact strictMono_of_deriv_pos fun φ ↦ by
    rw [(minkPhi_hasDerivAt hβ φ).deriv]
    exact mul_pos (inv_pos.mpr (by linarith)) (by linarith [one_le_minkKernel hβ φ])

private lemma minkPhi_surjective {β : ℝ} (hβ : 0 ≤ β) : Function.Surjective (minkPhi β) :=
  fun x ↦ by
  have hI : 0 < minkIntegral β := by linarith [minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]
  let M := (|x| + 1) * (2 * minkIntegral β); have hM_nn : 0 ≤ M := by positivity
  have hconst : (∫ _ in (0 : ℝ)..M, (1 : ℝ)) = M := by simp
  have hm : M ≤ ∫ t in (0 : ℝ)..M, minkKernel β t := by
    conv_lhs => rw [← hconst]
    exact intervalIntegral.integral_mono_on hM_nn intervalIntegrable_const
      ((minkKernel_continuous (β := β) (by linarith)).intervalIntegrable 0 M)
      fun t _ ↦ one_le_minkKernel hβ t
  have hM_ge : |x| + 1 ≤ minkPhi β M :=
    (show (2 * minkIntegral β)⁻¹ * M = |x| + 1 by dsimp [M]; field_simp [hI.ne']) ▸
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (by linarith))
  have hiv : x ∈ Set.Icc (minkPhi β (-M)) (minkPhi β M) :=
    ⟨by rw [minkPhi_neg]; linarith [neg_abs_le x, hM_ge], by linarith [le_abs_self x, hM_ge]⟩
  obtain ⟨φ, _, hφ⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
    (continuous_iff_continuousAt.mpr fun φ ↦
      (minkPhi_hasDerivAt hβ φ).continuousAt).continuousOn hiv; exact ⟨φ, hφ⟩

private lemma minkPhase_minkPhi {β : ℝ} (hβ : 0 ≤ β) (φ : ℝ) : minkPhase β (minkPhi β φ) = φ := by
  rw [minkPhase, show {ψ : ℝ | minkPhi β ψ ≤ minkPhi β φ} = Set.Iic φ from
    Set.ext fun _ ↦ (minkPhi_strictMono hβ).le_iff_le]; exact csSup_Iic

private lemma minkPhi_minkPhase {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : minkPhi β (minkPhase β x) = x := by
  obtain ⟨φ, rfl⟩ := minkPhi_surjective hβ x; rw [minkPhase_minkPhi hβ]

theorem minkPhase_strictMono {β : ℝ} (hβ : 0 ≤ β) : StrictMono (minkPhase β) := by
  intro x₁ x₂ hlt; by_contra hle; have h1 := (minkPhi_strictMono hβ).monotone (not_lt.mp hle)
  rw [minkPhi_minkPhase hβ x₁, minkPhi_minkPhase hβ x₂] at h1; linarith

theorem minkPhase_continuous {β : ℝ} (hβ : 0 ≤ β) : Continuous (minkPhase β) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_order.2
    ⟨fun a ha ↦ Filter.eventually_of_mem (Ioi_mem_nhds (by
       simpa [minkPhi_minkPhase hβ] using minkPhi_strictMono hβ ha))
       fun _ hy ↦ (minkPhi_strictMono hβ).lt_iff_lt.mp (by rwa [minkPhi_minkPhase hβ]),
     fun b hb ↦ Filter.eventually_of_mem (Iio_mem_nhds (by
       simpa [minkPhi_minkPhase hβ] using minkPhi_strictMono hβ hb))
       fun _ hy ↦ (minkPhi_strictMono hβ).lt_iff_lt.mp (by rwa [minkPhi_minkPhase hβ])⟩

theorem minkPhase_zero {β : ℝ} (hβ : 0 ≤ β) : minkPhase β 0 = 0 := by
  conv_lhs => rw [← minkPhi_zero β]; exact minkPhase_minkPhi hβ 0

theorem minkPhase_half {β : ℝ} (hβ : 0 ≤ β) : minkPhase β (1 / 2) = π / 2 := by
  rw [← minkPhi_half_pi hβ, minkPhase_minkPhi hβ]

theorem minkPhase_one {β : ℝ} (hβ : 0 ≤ β) : minkPhase β 1 = π := by
  rw [← minkPhi_pi hβ, minkPhase_minkPhi hβ]

theorem minkPhase_mem_Ioo {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    minkPhase β x ∈ Set.Ioo 0 π := by
  rw [← minkPhase_zero hβ, ← minkPhase_one hβ]
  exact ⟨minkPhase_strictMono hβ hx.1, minkPhase_strictMono hβ hx.2⟩

private lemma minkPhase_hasDerivAt {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    HasDerivAt (minkPhase β) (2 * minkIntegral β / minkKernel β (minkPhase β x)) x := by
  have hI : 0 < minkIntegral β := by linarith [minkIntegral_ge_pi_div_two hβ, Real.pi_div_two_pos]
  have hk_ne : minkKernel β (minkPhase β x) ≠ 0 := by
    linarith [one_le_minkKernel hβ (minkPhase β x)]
  exact ((minkPhi_hasDerivAt hβ (minkPhase β x)).of_local_left_inverse
    (minkPhase_continuous hβ).continuousAt (mul_ne_zero (inv_ne_zero (by linarith)) hk_ne)
    (Eventually.of_forall (minkPhi_minkPhase hβ))).congr_deriv
    (by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm])

private noncomputable def minkJet (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, x => Real.sqrt (2 * β / (-κ * minkLam β)) * Real.sin (minkPhase β x)
  | 1, x =>
      Real.sqrt (2 * β / (-κ * minkLam β)) * (2 * minkIntegral β) * Real.cos (minkPhase β x) *
        Real.sqrt (1 + (β / 2) * (Real.cos (minkPhase β x)) ^ 2) /
        (1 + β * (Real.cos (minkPhase β x)) ^ 2)
  | 2, x => -(minkLam β * Real.sqrt (2 * β / (-κ * minkLam β)) * Real.sin (minkPhase β x)) /
      (1 + β * (Real.cos (minkPhase β x)) ^ 2) ^ 3
  | _ + 3, _ => 0

private lemma minkJet_continuousAt {κ β : ℝ} (hβ : 0 ≤ β) (j : ℕ) (x : ℝ) :
    ContinuousAt (minkJet κ β j) x := by
  have hψ := minkPhase_continuous hβ
  have hden : ∀ t : ℝ, 1 + β * (Real.cos (minkPhase β t)) ^ 2 ≠ 0 := fun _ ↦ by positivity
  rcases j with _ | _ | _ | j
  · exact (continuous_const.mul (Real.continuous_sin.comp hψ)).continuousAt
  · exact ((Continuous.mul (continuous_const.mul (Real.continuous_cos.comp hψ))
      (continuous_const.add (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).sqrt).continuousAt).div
      (continuous_const.add (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).continuousAt (hden x)
  · exact (continuous_const.mul (Real.continuous_sin.comp hψ)).neg.continuousAt.div
      ((continuous_const.add (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).pow 3).continuousAt (pow_ne_zero 3 (hden x))
  · exact continuousAt_const

private lemma minkJet_hasDerivAt {κ β x : ℝ} (hκ : κ < 0) (hβ : 0 < β) :
    HasDerivAt (minkJet κ β 0) (minkJet κ β 1 x) x ∧
      HasDerivAt (minkJet κ β 1) (minkJet κ β 2 x) x ∧
      0 < 1 + κ * (minkJet κ β 1 x) ^ 2 ∧
      -(minkJet κ β 2 x) =
        minkLam β * minkJet κ β 0 x * (1 + κ * (minkJet κ β 1 x) ^ 2) ^ (3 / 2 : ℝ) := by
  let lam := minkLam β; let u₀ := Real.sqrt (2 * β / (-κ * lam)); let ψ := minkPhase β
  have hI_pos : 0 < minkIntegral β := by
    linarith [minkIntegral_ge_pi_div_two hβ.le, Real.pi_div_two_pos]
  have hlam_pos : 0 < lam := by dsimp [lam, minkLam]; positivity
  have hu₀_sq : u₀ ^ 2 = 2 * β / (-κ * lam) :=
    Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hlam_pos.le))
  have hrad_pos := minkRad_pos (β := β) (by linarith) (ψ x)
  have hden_pos : 0 < 1 + β * (Real.cos (ψ x)) ^ 2 := by
    have : 0 ≤ β * (Real.cos (ψ x)) ^ 2 := mul_nonneg hβ.le (sq_nonneg _); linarith
  have hψ_deriv := minkPhase_hasDerivAt hβ.le x
  set sr := Real.sqrt (1 + (β / 2) * (Real.cos (ψ x)) ^ 2)
  have hsr : sr ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hsr_sq : sr ^ 2 = 1 + (β / 2) * (Real.cos (ψ x)) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hd0 : HasDerivAt (minkJet κ β 0) (minkJet κ β 1 x) x := by
    refine (((Real.hasDerivAt_sin (ψ x)).comp x hψ_deriv).const_mul u₀).congr_deriv ?_
    dsimp [minkJet, ψ, u₀, lam, minkKernel]; rw [show Real.sqrt _ = sr from rfl]
    field_simp [hden_pos.ne', hsr]
  have hd1 : HasDerivAt (minkJet κ β 1) (minkJet κ β 2 x) x := by
    let F : ℝ → ℝ := fun φ ↦
      Real.cos φ * Real.sqrt (1 + (β / 2) * (Real.cos φ) ^ 2) / (1 + β * (Real.cos φ) ^ 2)
    have hF_eq : minkJet κ β 1 = fun t ↦ u₀ * (2 * minkIntegral β) * (F ∘ ψ) t := by
      ext t; dsimp [minkJet, F, ψ, u₀, lam]; ring
    have hcos := Real.hasDerivAt_cos (ψ x)
    have hrad_d : HasDerivAt (fun φ : ℝ ↦ Real.sqrt (1 + (β / 2) * (Real.cos φ) ^ 2))
        ((2 * Real.cos (ψ x) * (-Real.sin (ψ x)) * (β / 2)) / (2 * sr)) (ψ x) := by
      refine (HasDerivAt.sqrt (((hcos.pow 2).const_mul (β / 2)).const_add 1)
        hrad_pos.ne').congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [show Real.sqrt (1 + (β / 2) * (Real.cos ^ 2) (ψ x)) = sr from rfl]; ring
    have hnum_d : HasDerivAt (fun φ ↦ Real.cos φ * Real.sqrt (1 + (β / 2) * (Real.cos φ) ^ 2))
        ((-Real.sin (ψ x)) * sr + Real.cos (ψ x) *
          ((2 * Real.cos (ψ x) * (-Real.sin (ψ x)) * (β / 2)) / (2 * sr))) (ψ x) :=
      hcos.mul hrad_d
    have hden_d : HasDerivAt (fun φ : ℝ ↦ 1 + β * (Real.cos φ) ^ 2)
        (2 * Real.cos (ψ x) * (-Real.sin (ψ x)) * β) (ψ x) := by
      refine (((hcos.pow 2).const_mul β).const_add 1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hF_d : HasDerivAt F _ (ψ x) := hnum_d.div hden_d hden_pos.ne'
    have hcomp := (hF_d.comp x hψ_deriv).const_mul (u₀ * (2 * minkIntegral β))
    rw [← hF_eq] at hcomp; refine hcomp.congr_deriv ?_
    simp only [minkJet, ψ, u₀, lam, minkLam, minkKernel]
    rw [show Real.sqrt (1 + β / 2 * Real.cos (ψ x) ^ 2) = sr from rfl]
    field_simp [hden_pos.ne', hsr]; rw [hsr_sq]; ring
  have hsp_eq : 1 + κ * (minkJet κ β 1 x) ^ 2 = ((1 + β * (Real.cos (ψ x)) ^ 2)⁻¹) ^ 2 := by
    dsimp only [minkJet, ψ, u₀]
    rw [div_pow, mul_pow, mul_pow, mul_pow, hu₀_sq, Real.sq_sqrt hrad_pos.le,
      show (2 * minkIntegral β) ^ 2 = lam by dsimp [lam, minkLam]; ring]
    dsimp only [lam] at *; field_simp [hκ.ne, hlam_pos.ne', hden_pos.ne']; ring
  refine ⟨hd0, hd1, by rw [hsp_eq]; positivity, ?_⟩
  rw [hsp_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_nonneg.mpr hden_pos.le)]
  norm_num; dsimp only [minkJet, ψ, u₀, lam]; field_simp [hden_pos.ne']

private noncomputable def minkSolCore {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    ContDiffIcc 2 0 1 ℝ :=
  let β := minkBeta lam; let hβ := minkBeta_pos hlam
  ContDiffIcc.ofJet (J := minkJet κ β) zero_lt_one
    (fun j _ ↦ Continuous.continuousOn (continuous_iff_continuousAt.mpr
      fun t ↦ minkJet_continuousAt hβ.le j t))
    (fun | 0, _, _, _ => (minkJet_hasDerivAt hκ hβ).1
         | 1, _, _, _ => (minkJet_hasDerivAt hκ hβ).2.1
         | _ + 2, hj, _, _ => False.elim (by omega))

/-- Explicit $C^2([0, 1])$ positive `S⁺₁`-solution `u_λ(x) = u₀ sin(ψ(β(λ), x))` for `κ < 0` and
`λ > π²` (zero outside this range). -/
noncomputable def minkSol (κ lam : ℝ) : ContDiffIcc 2 0 1 ℝ :=
  if h : κ < 0 ∧ π ^ 2 < lam then minkSolCore h.1 h.2 else 0

theorem minkSol_apply {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) (x : Set.Icc (0 : ℝ) 1) :
    minkSol κ lam x = minkAmp κ lam * Real.sin (minkPhase (minkBeta lam) x.1) := by
  simp only [minkSol, hκ, hlam, and_self, ↓reduceDIte, minkSolCore, ContDiffIcc.ofJet_apply,
    minkJet, minkLam_minkBeta hlam.le, minkAmp]

theorem minkSol_derivMap_one {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam)
    (x : Set.Icc (0 : ℝ) 1) :
    (minkSol κ lam).derivMap 1 x =
      minkAmp κ lam * Real.sqrt lam * Real.cos (minkPhase (minkBeta lam) x.1) *
        Real.sqrt (1 + (minkBeta lam / 2) * (Real.cos (minkPhase (minkBeta lam) x.1)) ^ 2) /
        (1 + minkBeta lam * (Real.cos (minkPhase (minkBeta lam) x.1)) ^ 2) := by
  simp only [minkSol, hκ, hlam, and_self, ↓reduceDIte, minkSolCore,
    ContDiffIcc.ofJet_derivMap_apply, minkJet, minkLam_minkBeta hlam.le, minkAmp,
    two_mul_minkIntegral_minkBeta hlam]

theorem minkSol_isNodalCurvatureSol {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    IsNodalCurvatureSol κ .pos 1 lam (minkSol κ lam) := by
  have hβ := minkBeta_pos hlam; have hamp_pos := minkAmp_pos hκ hlam
  have h0 : minkSol κ lam ⟨0, by norm_num⟩ = 0 := by
    rw [minkSol_apply hκ hlam, minkPhase_zero hβ.le, Real.sin_zero, mul_zero]
  have h1 : minkSol κ lam ⟨1, by norm_num⟩ = 0 := by
    rw [minkSol_apply hκ hlam, minkPhase_one hβ.le, Real.sin_pi, mul_zero]
  have hsol : IsCurvatureSol κ lam (minkSol κ lam) := by
    rw [isCurvatureSol_iff, isCurvatureSolOn_def]
    refine ⟨zero_lt_one, fun x ↦ ?_, fun x ↦ ?_, h0, h1⟩
    · simpa only [minkSol, hκ, hlam, and_self, ↓reduceDIte, minkSolCore,
        ContDiffIcc.ofJet_derivMap_apply, Fin.val_one] using
        (minkJet_hasDerivAt hκ hβ (x := x.1)).2.2.1.le
    · have hode := (minkJet_hasDerivAt hκ hβ (x := x.1)).2.2.2
      rw [minkLam_minkBeta hlam.le] at hode
      simpa only [minkSol, hκ, hlam, and_self, ↓reduceDIte, minkSolCore, ContDiffIcc.ofJet_apply,
        ContDiffIcc.ofJet_derivMap_apply, Fin.val_one, Fin.val_two] using hode
  have hpos_ioo : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1),
      0 < minkSol κ lam ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
    rw [minkSol_apply hκ hlam]; exact mul_pos hamp_pos (Real.sin_pos_of_pos_of_lt_pi
      (minkPhase_mem_Ioo hβ.le hx).1 (minkPhase_mem_Ioo hβ.le hx).2)
  refine IsNodalCurvatureSol.of_sol_mem hsol
    (mem_nodalClass_iff_deriv_pos.mpr ⟨one_pos, fun x hzx ↦ ?_, ?_, ?_⟩)
  · rw [toC1Zero_derivMap_one]
    exact simple_zeros_of_isCurvatureSol hsol (fun hu0 ↦ lt_irrefl (0 : ℝ)
      (by simpa [hu0] using hpos_ioo (1 / 2) ⟨by norm_num, by norm_num⟩)) x
      (by simpa [toC1Zero_apply] using hzx)
  · rw [show {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
        (toC1Zero (minkSol κ lam) h0 h1).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} = ∅ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        toC1Zero_apply]; exact fun hx ↦ (hpos_ioo x hx).ne', Set.ncard_empty]
  · rw [toC1Zero_derivMap_one, Set.Icc.mk_zero, Sign.toReal_pos, one_mul,
      minkSol_derivMap_one hκ hlam]
    simp only [Set.Icc.coe_zero, minkPhase_zero hβ.le, Real.cos_zero]
    have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam; positivity

theorem minkSol_norm_eq {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    ‖(minkSol κ lam).derivMap 0‖ = minkSol κ lam ⟨1 / 2, by norm_num⟩ ∧
      minkSol κ lam ⟨1 / 2, by norm_num⟩ = minkAmp κ lam ∧
      minkAmp κ lam < 1 / (2 * Real.sqrt (-κ)) := by
  have hu := minkSol_isNodalCurvatureSol hκ hlam; refine ⟨?_, ?_, minkAmp_lt hκ hlam⟩
  · simpa [zero_add] using positive_bump_norm_eq_midpoint (isCurvatureSol_iff.mp hu.to_sol)
      hκ.ne (fun _ hx ↦ by simpa using nodal_bump_first_hump_sign hκ.ne hu (by simpa using hx))
  · rw [minkSol_apply hκ hlam, minkPhase_half (minkBeta_nonneg hlam.le),
      Real.sin_pi_div_two, mul_one]

theorem minkSol_deriv_zero {κ lam : ℝ} (hκ : κ < 0) (hlam : π ^ 2 < lam) :
    (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩ =
      Real.sqrt ((1 - (1 + minkBeta lam)⁻¹ ^ 2) / (-κ)) := by
  have hβ := minkBeta_pos hlam; have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam
  have hamp_pos := minkAmp_pos hκ hlam
  rw [minkSol_derivMap_one hκ hlam]; dsimp only; rw [minkPhase_zero hβ.le, Real.cos_zero]
  have hnn : 0 ≤ minkAmp κ lam * Real.sqrt lam * 1 *
      Real.sqrt (1 + minkBeta lam / 2 * 1 ^ 2) / (1 + minkBeta lam * 1 ^ 2) := by positivity
  rw [← Real.sqrt_sq hnn, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith : 0 ≤ 1 + minkBeta lam / 2 * 1 ^ 2), Real.sq_sqrt hlam_pos.le,
    show (minkAmp κ lam) ^ 2 = 2 * minkBeta lam / (-κ * lam) from
      Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hlam_pos.le))]
  congr 1; field_simp [hκ.ne, hlam_pos.ne', (by linarith : 1 + minkBeta lam ≠ 0)]; ring

theorem eq_minkSol_of_isNodalCurvatureSol {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ < 0) (hu : IsNodalCurvatureSol κ .pos 1 lam u) :
    π ^ 2 < lam ∧ u = minkSol κ lam := by
  have hlam_gt : π ^ 2 < lam := by simpa using sq_pi_lt_lam_of_neg hκ hu
  have hlam_pos := lt_trans (sq_pos_of_pos Real.pi_pos) hlam_gt
  have hsol : IsCurvatureSolOn κ lam u := isCurvatureSol_iff.mp hu.to_sol
  have hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
    fun _ hx ↦ by simpa using nodal_bump_first_hump_sign hκ.ne hu (by simpa using hx)
  let u₀ := u ⟨1 / 2, by norm_num⟩
  have hu₀_pos : 0 < u₀ := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
  have hm_deriv : u.derivMap 1 ⟨1 / 2, by norm_num⟩ = 0 := by
    simpa using positive_bump_deriv_midpoint hsol hκ.ne hpos
  let β := -lam * (κ / 2) * u₀ ^ 2; have hβ_pos : 0 < β := minkParam_pos hκ hlam_pos hu₀_pos
  have hsp := spacelike_pos_of_isCurvatureSolOn hsol; have hfi : ∀ x : Set.Icc (0 : ℝ) 1,
      (Real.sqrt (1 + κ * (u.derivMap 1 x) ^ 2))⁻¹ = 1 + β * (1 - (u x / u₀) ^ 2) := fun x ↦ by
    have h := first_integral_curvature_on hsol x ⟨1 / 2, by norm_num⟩
    rw [hm_deriv, show u ⟨1 / 2, by norm_num⟩ = u₀ from rfl] at h
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_one, inv_one] at h
    rw [show (Real.sqrt (1 + κ * (u.derivMap 1 x) ^ 2))⁻¹ =
      1 + lam * (κ / 2) * (u x ^ 2 - u₀ ^ 2) by linarith]
    dsimp only [β]; field_simp [hu₀_pos.ne']; ring
  let g : ℝ → ℝ := fun x ↦ Real.arcsin (u.extend x / u₀)
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..(g x), minkKernel β t
  have hH_cont : Continuous H := (intervalIntegral.continuous_primitive (fun a b ↦
    (minkKernel_continuous (β := β) (by linarith)).intervalIntegrable a b) 0).comp
    (Real.continuous_arcsin.comp (u.continuous_extend.div_const u₀))
  have hH_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt H (Real.sqrt lam) x := fun x hx ↦ by
    let px : Set.Icc (0 : ℝ) 1 := ⟨x, ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩⟩
    have hup : 0 < u px := hpos x ⟨hx.1, hx.2.trans (by norm_num)⟩; have hult : u px < u₀ := by
      have h1 := positive_bump_strictMono_left hsol hκ.ne hpos
        ⟨hx.1.le, by linarith [hx.2]⟩ ⟨by norm_num, le_rfl⟩ (by linarith [hx.2])
      rw [show ((0 + 1) / 2 : ℝ) = 1 / 2 by norm_num] at h1
      rwa [u.extend_of_mem px.2, u.extend_of_mem (by norm_num)] at h1
    have hg_deriv : HasDerivAt g
        ((u.derivMap 1 px / u₀) / Real.sqrt (1 - (u px / u₀) ^ 2)) x := by
      refine ((Real.hasDerivAt_arcsin
        (by rw [u.extend_of_mem px.2]; linarith [div_pos hup hu₀_pos])
        (by rw [u.extend_of_mem px.2]; exact ((div_lt_one hu₀_pos).mpr hult).ne)).comp x
        ((hasDerivAt_extend_Ioo zero_lt_one u ⟨hx.1, hx.2.trans (by norm_num)⟩).div_const
          u₀)).congr_deriv ?_; rw [u.extend_of_mem px.2]; ring
    have hcos_eq : Real.cos (g x) = Real.sqrt (1 - (u px / u₀) ^ 2) := by
      dsimp only [g]; rw [Real.cos_arcsin, u.extend_of_mem px.2]
    have h1m_pos : 0 < 1 - (u px / u₀) ^ 2 := by
      nlinarith [div_pos hup hu₀_pos, (div_lt_one hu₀_pos).mpr hult]
    have hd_pos : 0 < 1 + β * (Real.cos (g x)) ^ 2 := by positivity
    have hrad_pos := minkRad_pos (β := β) (by linarith) (g x)
    set sr := Real.sqrt (1 + (β / 2) * (Real.cos (g x)) ^ 2)
    have hup_sq : (u.derivMap 1 px) ^ 2 =
        (u₀ * Real.sqrt lam * Real.cos (g x) * sr / (1 + β * (Real.cos (g x)) ^ 2)) ^ 2 := by
      have hsq_rad := congr_arg (fun z : ℝ ↦ z⁻¹ ^ 2)
        (by rw [hfi px, hcos_eq, Real.sq_sqrt h1m_pos.le] :
          (Real.sqrt (1 + κ * (u.derivMap 1 px) ^ 2))⁻¹ = 1 + β * (Real.cos (g x)) ^ 2)
      rw [inv_inv, Real.sq_sqrt (hsp px).le] at hsq_rad
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam_pos.le, Real.sq_sqrt hrad_pos.le]
      apply mul_left_cancel₀ hκ.ne
      rw [show κ * (u.derivMap 1 px) ^ 2 = (1 + β * (Real.cos (g x)) ^ 2)⁻¹ ^ 2 - 1 by linarith]
      field_simp [hd_pos.ne']; rw [show (1 - (1 + β * Real.cos (g x) ^ 2) ^ 2) * 2 =
        Real.cos (g x) ^ 2 * κ * u₀ ^ 2 * lam * (2 + β * Real.cos (g x) ^ 2) by dsimp [β]; ring]
    have hup_eq : u.derivMap 1 px =
        u₀ * Real.sqrt lam * Real.cos (g x) * sr / (1 + β * (Real.cos (g x)) ^ 2) := by
      have hrhs_nn : 0 ≤ u₀ * Real.sqrt lam * Real.cos (g x) * sr /
          (1 + β * (Real.cos (g x)) ^ 2) := by rw [hcos_eq]; positivity
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hup_sq with h | h
      · exact h
      · linarith [positive_bump_deriv_pos_of_lt hsol hκ.ne hpos (x := px) (by simpa using hx.2)]
    have hcont := minkKernel_continuous (β := β) (by linarith)
    refine ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (g x))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).comp x hg_deriv).congr_deriv ?_
    dsimp only [minkKernel]; rw [show Real.sqrt (1 + β / 2 * Real.cos (g x) ^ 2) = sr from rfl,
      hup_eq, ← hcos_eq]; field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hrad_pos).ne', hu₀_pos.ne',
      (show 0 < Real.cos (g x) by rw [hcos_eq]; exact Real.sqrt_pos.mpr h1m_pos).ne']
    exact div_self (Real.sqrt_pos.mpr hrad_pos).ne'
  have hev : H =ᶠ[𝓝[<] (1 / 2 : ℝ)] fun c ↦ Real.sqrt lam * c := by
    have hH0 : H 0 = 0 := by
      dsimp only [H, g]; rw [u.extend_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
        hu.to_sol.bc_left, zero_div, Real.arcsin_zero, intervalIntegral.integral_same]
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
    obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ Real.sqrt lam) hc.1
      hH_cont.continuousOn (fun t ht ↦ hH_deriv t ⟨ht.1, ht.2.trans hc.2⟩)
    rw [hH0, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at hξ; linarith
  have hI_eq : minkIntegral β = Real.sqrt lam * (1 / 2) := tendsto_nhds_unique
    ((show H (1 / 2) = minkIntegral β by
        dsimp only [H, g]; rw [u.extend_of_mem (by norm_num), show u ⟨1 / 2, by norm_num⟩ = u₀
          from rfl, div_self hu₀_pos.ne', Real.arcsin_one, minkIntegral]) ▸
      (hH_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev))
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlam_eq : minkLam β = lam := by
    rw [minkLam, hI_eq, show 4 * (Real.sqrt lam * (1 / 2)) ^ 2 = Real.sqrt lam ^ 2 by ring,
      Real.sq_sqrt hlam_pos.le]
  have hmsol := minkSol_isNodalCurvatureSol hκ hlam_gt
  refine ⟨hlam_gt, curvature_ivp_unique hsol.to_ode (isCurvatureSol_iff.mp hmsol.to_sol).to_ode
    ⟨1 / 2, by norm_num⟩ ?_ ?_⟩
  · have hβ_eq : minkBeta lam = β := by rw [← hlam_eq, minkBeta_minkLam hβ_pos.le]
    rw [(minkSol_norm_eq hκ hlam_gt).2.1, minkAmp, hβ_eq,
      show 2 * β / (-κ * lam) = u₀ ^ 2 by dsimp only [β]; field_simp [hκ.ne, hlam_pos.ne'],
      Real.sqrt_sq hu₀_pos.le]
  · rw [hm_deriv, minkSol_derivMap_one hκ hlam_gt,
      minkPhase_half (minkBeta_nonneg hlam_gt.le), Real.cos_pi_div_two]; ring

/-! ### 4. Bifurcation Curve, Slope Monotonicity, Tent Limit `u_∞`, and Theorem 5.1 -/

theorem spectrumCurve_pos_one_neg_eq {κ : ℝ} (hκ : κ < 0) :
    spectrumCurve κ .pos 1 = (fun lam ↦ (lam, minkAmp κ lam)) '' Set.Ioi (π ^ 2) := by
  ext ⟨lam, y⟩
  change (0 < lam ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
      IsNodalCurvatureSol κ .pos 1 lam u ∧ y = ‖u.derivMap 0‖) ↔
    (lam, y) ∈ (fun lam ↦ (lam, minkAmp κ lam)) '' Set.Ioi (π ^ 2)
  simp only [Set.mem_image]; constructor
  · rintro ⟨_, u, hu, rfl⟩; obtain ⟨hgt, rfl⟩ := eq_minkSol_of_isNodalCurvatureSol hκ hu
    exact ⟨lam, hgt, Prod.ext rfl
      (by rw [(minkSol_norm_eq hκ hgt).1, (minkSol_norm_eq hκ hgt).2.1])⟩
  · rintro ⟨l, hl, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨lt_trans (sq_pos_of_pos Real.pi_pos) hl, minkSol κ l,
      minkSol_isNodalCurvatureSol hκ hl,
      (by rw [(minkSol_norm_eq hκ hl).1, (minkSol_norm_eq hκ hl).2.1])⟩

theorem spectrumCurvePos_neg_eq {κ : ℝ} (hκ : κ < 0) :
    spectrumCurvePos κ = (fun lam ↦ (lam, minkAmp κ lam)) '' Set.Ioi (π ^ 2) :=
  spectrumCurve_pos_one_neg_eq hκ

theorem minkSol_deriv_zero_strictMonoOn {κ : ℝ} (hκ : κ < 0) :
    StrictMonoOn (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩) (Set.Ioi (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; dsimp only
  rw [minkSol_deriv_zero hκ hlam₁, minkSol_deriv_zero hκ hlam₂]; have hβ₁ := minkBeta_pos hlam₁
  have hβ_lt := minkBeta_strictMonoOn (Set.mem_Ioi.mp hlam₁).le (Set.mem_Ioi.mp hlam₂).le hlt
  have h1 := (inv_lt_inv₀ (by linarith : 0 < 1 + minkBeta lam₂)
    (by linarith : 0 < 1 + minkBeta lam₁)).mpr (by linarith)
  have h2 : 0 < (1 + minkBeta lam₂)⁻¹ := inv_pos.mpr (by linarith)
  have h3 : (1 + minkBeta lam₁)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  exact Real.sqrt_lt_sqrt (div_nonneg (by nlinarith) (by linarith))
    (div_lt_div_of_pos_right (by nlinarith) (by linarith))

theorem minkSol_deriv_zero_differentiableOn {κ : ℝ} (hκ : κ < 0) :
    DifferentiableOn ℝ (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioi (π ^ 2)) := fun lam hlam ↦ by
  obtain ⟨_, _, hβ_d⟩ := minkBeta_hasDerivAt hlam; have hβ_pos := minkBeta_pos hlam
  have hinv_lt := (inv_lt_one₀ (by linarith : 0 < 1 + minkBeta lam)).mpr (by linarith)
  have hrad_pos : 0 < (1 - (1 + minkBeta lam)⁻¹ ^ 2) / (-κ) :=
    div_pos (by nlinarith [inv_pos.mpr (by linarith : 0 < 1 + minkBeta lam)]) (by linarith)
  have hd := HasDerivAt.sqrt ((((hβ_d.const_add 1).inv
    (by linarith : 1 + minkBeta lam ≠ 0)).pow 2).const_sub 1 |>.div_const (-κ)) hrad_pos.ne'
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam)
    fun y hy ↦ minkSol_deriv_zero hκ hy)).differentiableAt.differentiableWithinAt

theorem tendsto_minkSol_deriv_zero_nhdsWithin_pi_sq {κ : ℝ} (hκ : κ < 0) :
    Tendsto (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩) (𝓝[>] (π ^ 2)) (𝓝 0) := by
  have hrad : Tendsto (fun lam ↦ (1 - (1 + minkBeta lam)⁻¹ ^ 2) / (-κ)) (𝓝[>] (π ^ 2)) (𝓝 0) :=
    by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ((((tendsto_const_nhds
      (x := (1 : ℝ))).add tendsto_minkBeta_nhdsWithin_pi_sq).inv₀ (by norm_num)).pow 2)).div_const
      (-κ))
  exact (Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp hrad).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ (minkSol_deriv_zero hκ h).symm)

theorem tendsto_minkSol_deriv_zero_atTop {κ : ℝ} (hκ : κ < 0) :
    Tendsto (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
      atTop (𝓝 (1 / Real.sqrt (-κ))) := by
  have hinv0 := tendsto_inv_atTop_zero.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_minkBeta_atTop)
  have hrad : Tendsto (fun lam ↦ (1 - (1 + minkBeta lam)⁻¹ ^ 2) / (-κ))
      atTop (𝓝 (1 / (-κ))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv0.pow 2)).div_const (-κ))
  have hval : Real.sqrt (1 / (-κ)) = 1 / Real.sqrt (-κ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact (hval ▸ Real.continuous_sqrt.continuousAt.tendsto.comp hrad).congr'
    (Filter.eventually_gt_atTop (π ^ 2) |>.mono fun lam hlam ↦ (minkSol_deriv_zero hκ hlam).symm)

/-- Asymptotic tent limit `u_∞(x) = min x (1 - x) / √(-κ)` as `λ → ∞` on `[0, 1]`. -/
noncomputable def minkTentLimit (κ x : ℝ) : ℝ := min x (1 - x) / Real.sqrt (-κ)

theorem minkTentLimit_def (κ x : ℝ) :
    minkTentLimit κ x = min x (1 - x) / Real.sqrt (-κ) := by rfl

private lemma tendsto_sin_minkPhase_atTop {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Tendsto (fun β ↦ Real.sin (minkPhase β x)) atTop (𝓝 (2 * x)) := by
  let r : ℝ → ℝ := fun β ↦ minkIntegral β / Real.sqrt (2 * β)
  have hr : Tendsto r atTop (𝓝 1) := tendsto_minkIntegral_div_sqrt_atTop
  have hbd : ∀ᶠ β in atTop,
      0 ≤ 2 * x * r β - Real.sin (minkPhase β x) ∧
        2 * x * r β - Real.sin (minkPhase β x) ≤ r β - 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ; let φ := minkPhase β x
    have hφ_nn : 0 ≤ φ := minkPhase_zero hβ.le ▸ (minkPhase_strictMono hβ.le).monotone hx.1
    have hφ_le : φ ≤ π / 2 := minkPhase_half hβ.le ▸ (minkPhase_strictMono hβ.le).monotone hx.2
    have hI_pos : 0 < minkIntegral β := by
      linarith [minkIntegral_ge_pi_div_two hβ.le, Real.pi_div_two_pos]
    have hs_pos : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
    have hint_φ : ∫ t in (0 : ℝ)..φ, minkKernel β t / Real.sqrt (2 * β) = 2 * x * r β := by
      have h1 : ∫ t in (0 : ℝ)..φ, minkKernel β t = 2 * minkIntegral β * x := by
        have hmx := minkPhi_minkPhase hβ.le x; rw [minkPhi] at hmx
        (conv_rhs => rw [← hmx]); dsimp only [φ]; field_simp [hI_pos.ne']
      rw [intervalIntegral.integral_div, h1]; dsimp [r]; field_simp [hs_pos.ne']
    have hkc := (minkKernel_continuous (β := β) (by linarith)).div_const (Real.sqrt (2 * β))
    have hdiff_nn : ∀ t ∈ Set.Icc (0 : ℝ) (π / 2),
        0 ≤ minkKernel β t / Real.sqrt (2 * β) - Real.cos t := fun t ht ↦ by
      have hlt := sqrt_two_mul_abs_cos_lt_minkKernel hβ.le t
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1, Real.pi_div_two_pos], ht.2⟩)] at hlt
      have hlt' : Real.cos t < minkKernel β t / Real.sqrt (2 * β) := by
        rw [lt_div_iff₀ hs_pos]; linarith
      linarith
    have hsub_φ : ∫ t in (0 : ℝ)..φ, (minkKernel β t / Real.sqrt (2 * β) - Real.cos t) =
        2 * x * r β - Real.sin φ := by
      rw [intervalIntegral.integral_sub (hkc.intervalIntegrable 0 φ)
        (Real.continuous_cos.intervalIntegrable 0 φ), hint_φ, integral_cos,
        Real.sin_zero, sub_zero]
    have hsub_half : ∫ t in (0 : ℝ)..(π / 2),
        (minkKernel β t / Real.sqrt (2 * β) - Real.cos t) = r β - 1 := by
      rw [intervalIntegral.integral_sub (hkc.intervalIntegrable 0 (π / 2))
        (Real.continuous_cos.intervalIntegrable 0 (π / 2)), intervalIntegral.integral_div,
        ← minkIntegral_def, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    have h0φ := intervalIntegral.integral_nonneg (μ := volume) hφ_nn
      fun t ht ↦ hdiff_nn t ⟨ht.1, ht.2.trans hφ_le⟩
    have hφ_half := intervalIntegral.integral_nonneg (μ := volume) hφ_le
      fun t ht ↦ hdiff_nn t ⟨hφ_nn.trans ht.1, ht.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hkc.sub Real.continuous_cos).intervalIntegrable (μ := volume) 0 φ)
      ((hkc.sub Real.continuous_cos).intervalIntegrable (μ := volume) φ (π / 2))
    dsimp only [Pi.sub_apply] at hadd; rw [hsub_φ, hsub_half] at hadd; rw [hsub_φ] at h0φ
    exact ⟨h0φ, by linarith⟩
  have hdiff0 : Tendsto (fun β ↦ 2 * x * r β - Real.sin (minkPhase β x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hr.sub (tendsto_const_nhds (x := (1 : ℝ))))
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  simpa using ((tendsto_const_nhds (x := 2 * x)).mul hr).sub hdiff0

theorem tendsto_minkSol_atTop {κ : ℝ} (hκ : κ < 0) :
    ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
      Tendsto (fun lam ↦ minkSol κ lam ⟨x, hx⟩) atTop (𝓝 (minkTentLimit κ x)) := by
  have hhalf : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)),
      Tendsto (fun lam ↦ minkSol κ lam ⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩⟩)
        atTop (𝓝 (x / Real.sqrt (-κ))) := fun x hx ↦ by
    have hprod := (tendsto_minkAmp_atTop hκ).mul
      ((tendsto_sin_minkPhase_atTop hx).comp tendsto_minkBeta_atTop)
    rw [show (1 / (2 * Real.sqrt (-κ))) * (2 * x) = x / Real.sqrt (-κ) by
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < -κ)).ne']] at hprod
    exact hprod.congr' (Filter.eventually_gt_atTop (π ^ 2) |>.mono fun lam hlam ↦
      (minkSol_apply hκ hlam ⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩⟩).symm)
  intro x hx; rcases le_total x (1 / 2) with hx_le | hx_ge
  · rw [minkTentLimit, min_eq_left (by linarith)]; exact hhalf x ⟨hx.1, hx_le⟩
  · rw [minkTentLimit, min_eq_right (by linarith)]
    refine (hhalf (1 - x) ⟨by linarith [hx.2], by linarith⟩).congr'
      (Filter.eventually_gt_atTop (π ^ 2) |>.mono fun lam hlam ↦ ?_)
    have hnu := minkSol_isNodalCurvatureSol hκ hlam
    simpa [zero_add] using positive_bump_symm (isCurvatureSol_iff.mp hnu.to_sol) hκ.ne
      (fun y hy ↦ by simpa using nodal_bump_first_hump_sign hκ.ne hnu (by simpa using hy)) ⟨x, hx⟩

theorem hasDerivWithinAt_minkTentLimit_zero (κ : ℝ) :
    HasDerivWithinAt (minkTentLimit κ) (1 / Real.sqrt (-κ)) (Set.Icc 0 1) 0 := by
  have hd : HasDerivWithinAt (fun x : ℝ ↦ (1 / Real.sqrt (-κ)) * x) (1 / Real.sqrt (-κ))
      (Set.Icc 0 (1 / 2)) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 (1 / 2))).const_mul (1 / Real.sqrt (-κ)))
  refine (hd.congr (fun x hx ↦ ?_) (by simp [minkTentLimit])).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (1 / 2), isOpen_Iio, by norm_num, fun _ h ↦ ⟨h.2.1, h.1.le⟩⟩)
  rw [minkTentLimit, min_eq_left (by linarith [hx.2]), div_eq_inv_mul, one_div]

theorem derivWithin_minkTentLimit_zero (κ : ℝ) :
    derivWithin (minkTentLimit κ) (Set.Icc 0 1) 0 = 1 / Real.sqrt (-κ) :=
  (hasDerivWithinAt_minkTentLimit_zero κ).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ (Set.left_mem_Icc.mpr zero_le_one))

theorem hasDerivWithinAt_minkTentLimit_one (κ : ℝ) :
    HasDerivWithinAt (minkTentLimit κ) (-(1 / Real.sqrt (-κ))) (Set.Icc 0 1) 1 := by
  have hd : HasDerivWithinAt (fun x : ℝ ↦ (1 - x) / Real.sqrt (-κ)) (-(1 / Real.sqrt (-κ)))
      (Set.Icc (1 / 2) 1) 1 := (((hasDerivAt_id (1 : ℝ)).const_sub 1).div_const
    (Real.sqrt (-κ))).hasDerivWithinAt.congr_deriv (by ring)
  refine (hd.congr (fun x hx ↦ ?_) (by simp [minkTentLimit])).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Ioi (1 / 2), isOpen_Ioi, by norm_num, fun _ h ↦ ⟨h.1.le, h.2.2⟩⟩)
  rw [minkTentLimit, min_eq_right (by linarith [hx.1])]

theorem derivWithin_minkTentLimit_one (κ : ℝ) :
    derivWithin (minkTentLimit κ) (Set.Icc 0 1) 1 = -(1 / Real.sqrt (-κ)) :=
  (hasDerivWithinAt_minkTentLimit_one κ).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ (Set.right_mem_Icc.mpr zero_le_one))

/-- **Theorem 5.1** (`main.tex:650-663, 767-817`): Complete characterization of the positive
`S⁺₁`-solution curve for `(1.4)` with `κ < 0`, including parametrization of `S⁺₁` in
`[π², ∞) × [0, 1 / (2 √(-κ)))`, existence and uniqueness on `(π², ∞)`, strict monotonicity and
differentiability of `u'_λ(0)`, and pointwise tent convergence `u_λ → u_∞` as `λ → ∞`. -/
theorem theorem_5_1 {κ : ℝ} (hκ : κ < 0) :
    (spectrumCurve κ .pos 1 = (fun lam ↦ (lam, minkAmp κ lam)) '' Set.Ioi (π ^ 2)) ∧
      StrictMonoOn (minkAmp κ) (Set.Ici (π ^ 2)) ∧
      DifferentiableOn ℝ (minkAmp κ) (Set.Ioi (π ^ 2)) ∧
      ContinuousOn (minkAmp κ) (Set.Ici (π ^ 2)) ∧
      minkAmp κ '' Set.Ioi (π ^ 2) = Set.Ioo 0 (1 / (2 * Real.sqrt (-κ))) ∧
      Tendsto (fun lam ↦ ‖(minkSol κ lam).derivMap 0‖) (𝓝[>] (π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ ‖(minkSol κ lam).derivMap 0‖) atTop (𝓝 (1 / (2 * Real.sqrt (-κ)))) ∧
      (∀ lam ∈ Set.Ioi (π ^ 2),
        IsNodalCurvatureSol κ .pos 1 lam (minkSol κ lam) ∧
          (∀ x : Set.Icc (0 : ℝ) 1,
            minkSol κ lam ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ =
              minkSol κ lam x)) ∧
      (∀ (lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ),
        IsNodalCurvatureSol κ .pos 1 lam u → π ^ 2 < lam ∧ u = minkSol κ lam) ∧
      StrictMonoOn (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩) (Set.Ioi (π ^ 2)) ∧
      DifferentiableOn ℝ (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioi (π ^ 2)) ∧
      Tendsto (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩) (𝓝[>] (π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ (minkSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
        atTop (𝓝 (1 / Real.sqrt (-κ))) ∧
      (∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
        Tendsto (fun lam ↦ minkSol κ lam ⟨x, hx⟩) atTop (𝓝 (minkTentLimit κ x))) ∧
      HasDerivWithinAt (minkTentLimit κ) (1 / Real.sqrt (-κ)) (Set.Icc 0 1) 0 ∧
      derivWithin (minkTentLimit κ) (Set.Icc 0 1) 0 = 1 / Real.sqrt (-κ) ∧
      HasDerivWithinAt (minkTentLimit κ) (-(1 / Real.sqrt (-κ))) (Set.Icc 0 1) 1 ∧
      derivWithin (minkTentLimit κ) (Set.Icc 0 1) 1 = -(1 / Real.sqrt (-κ)) := by
  refine ⟨spectrumCurve_pos_one_neg_eq hκ, minkAmp_strictMonoOn hκ, minkAmp_differentiableOn hκ,
    minkAmp_continuousOn hκ, minkAmp_image_Ioi hκ, ?_, ?_, fun lam hlam ↦ ?_,
    fun _ _ hu ↦ eq_minkSol_of_isNodalCurvatureSol hκ hu,
    minkSol_deriv_zero_strictMonoOn hκ, minkSol_deriv_zero_differentiableOn hκ,
    tendsto_minkSol_deriv_zero_nhdsWithin_pi_sq hκ, tendsto_minkSol_deriv_zero_atTop hκ,
    tendsto_minkSol_atTop hκ,
    hasDerivWithinAt_minkTentLimit_zero κ, derivWithin_minkTentLimit_zero κ,
    hasDerivWithinAt_minkTentLimit_one κ, derivWithin_minkTentLimit_one κ⟩
  · exact (tendsto_minkAmp_nhdsWithin_pi_sq hκ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦
        ((minkSol_norm_eq hκ hlam).1.trans (minkSol_norm_eq hκ hlam).2.1).symm)
  · exact (tendsto_minkAmp_atTop hκ).congr'
      (Filter.eventually_gt_atTop (π ^ 2) |>.mono fun lam hlam ↦
        ((minkSol_norm_eq hκ hlam).1.trans (minkSol_norm_eq hκ hlam).2.1).symm)
  · have hu := minkSol_isNodalCurvatureSol hκ hlam
    exact ⟨hu, fun x ↦ by
      simpa [zero_add] using positive_bump_symm (isCurvatureSol_iff.mp hu.to_sol) hκ.ne
        (fun y hy ↦ by simpa using nodal_bump_first_hump_sign hκ.ne hu (by simpa using hy)) x⟩

end Papers.arxiv_1411_6182
