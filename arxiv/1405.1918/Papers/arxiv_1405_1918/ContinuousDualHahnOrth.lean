module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Baeder, Howard S. Cohl, Hans
   Volkmer, "Generalizations of generating functions for higher continuous hypergeometric
   orthogonal polynomials in the Askey scheme", arXiv:1405.1918,
   https://arxiv.org/abs/1405.1918. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1405_1918.ContinuousDualHahnGenFun

import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Defs
import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Moments
import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.TotalMass
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Continuous Dual Hahn Orthogonality and $L^2$ Summability (`arXiv:1405.1918`)

Formalizes the parametric holomorphic integral lemma, uniform Gamma-product strip dominance on
$(0, \infty)$, $S_3$ parameter symmetry and real-axis conjugation invariance, the conjugate-pair
continuous dual Hahn orthogonality relation `(9.3.2)`, weighted $L^2$ factorial-power growth, and
$L^2$ coefficient summability for all three generalized generating functions of Section 3 of
Baeder–Cohl–Volkmer (`arXiv:1405.1918`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».analyticOnNhd_setIntegral_Ioi_of_dominated`,
  `Papers.«arxiv-1405.1918».integrableOn_Ioi_one_add_pow_mul_exp_neg`,
  `Papers.«arxiv-1405.1918».exists_gamma_pair_weight_bound`,
  `Papers.«arxiv-1405.1918».exists_holomorphic_gamma_weight_bound`: parametric holomorphicity
  over `(0, ∞)` and uniform `k ≥ 3` Gamma-pair strip dominance.
* `Papers.«arxiv-1405.1918».cdhPoly_of_multiset_eq`,
  `Papers.«arxiv-1405.1918».conj_eval_cdhPoly_ofReal`,
  `Papers.«arxiv-1405.1918».cdhRawWeight_of_multiset_eq`,
  `Papers.«arxiv-1405.1918».cdhRawWeight_eq_holomorphic_of_conj`,
  `Papers.«arxiv-1405.1918».integrableOn_Ioi_pow_mul_cdhRawWeight`,
  `Papers.«arxiv-1405.1918».integrableOn_Ioi_cdhRawWeight`,
  `Papers.«arxiv-1405.1918».memLp_cdhPoly_cdhRawWeight`: symmetry, reality, and $L^2$ membership.
* `Papers.«arxiv-1405.1918».integral_Ioi_cdhPoly_mul_of_ne`,
  `Papers.«arxiv-1405.1918».integral_Ioi_cdhPoly_sq`,
  `Papers.«arxiv-1405.1918».integral_Ioi_norm_cdhPoly_sq`,
  `Papers.«arxiv-1405.1918».integral_withDensity_cdhPoly_mul`,
  `Papers.«arxiv-1405.1918».integral_withDensity_norm_cdhPoly_sq`: conjugate-pair orthogonality.
* `Papers.«arxiv-1405.1918».exists_cdh_l2_bound`,
  `Papers.«arxiv-1405.1918».summable_cdh_genFun_one_l2`,
  `Papers.«arxiv-1405.1918».summable_cdh_genFun_two_l2`,
  `Papers.«arxiv-1405.1918».summable_cdh_genFun_three_l2`: weighted $L^2$ growth and
  generating-function coefficient summability.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v2`), Section 6 (L1318–1383):
  continuous dual Hahn orthogonality `(9.3.2)` and $L^2$ prerequisites for Corollaries 6.3,
  6.4, and 6.5.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Parametric Holomorphic Integrals and Gamma-Pair Strip Dominance -/

/-- Holomorphicity of a parametric Bochner integral `z ↦ ∫ x in Set.Ioi 0, F z x` on an open
complex set `U` when `F · x` is holomorphic on `U` for each `x > 0`, `F z` is a.e. strongly
measurable on `(0, ∞)`, and `‖F z x‖` is locally uniformly dominated by an integrable bound. -/
theorem analyticOnNhd_setIntegral_Ioi_of_dominated {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → ℝ → ℂ}
    (hF_ana : ∀ x : ℝ, 0 < x → AnalyticOnNhd ℂ (fun z ↦ F z x) U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)))
    (hF_bound : ∀ z₀ ∈ U, ∃ r > 0, ∃ bound : ℝ → ℝ,
      Metric.closedBall z₀ r ⊆ U ∧ IntegrableOn bound (Set.Ioi 0) volume ∧
      ∀ z ∈ Metric.closedBall z₀ r, ∀ x : ℝ, 0 < x → ‖F z x‖ ≤ bound x) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x in Set.Ioi (0 : ℝ), F z x) U := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU
  obtain ⟨r, hr, bound, hcl, hbound_int, hle⟩ := hF_bound z₀ hz₀
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F' : ℂ → ℝ → ℂ := fun z x ↦ deriv (fun w ↦ F w x) z
  have hmeas_nhds : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    eventually_of_mem (IsOpen.mem_nhds hU hz₀) hF_meas
  have hint_z₀ : Integrable (F z₀) μ := hbound_int.mono' (hF_meas z₀ hz₀) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hle z₀ (Metric.mem_closedBall_self hr.le) x hx
  let N₀ : ℕ := ⌈r⁻¹⌉₊ + 1
  let rseq : ℕ → ℝ := fun n ↦ ((n + N₀ + 1 : ℕ) : ℝ)⁻¹
  let seq : ℕ → ℂ := fun n ↦ z₀ + (rseq n : ℂ)
  have hseq_lt (n : ℕ) : rseq n < r := inv_lt_of_inv_lt₀ hr <| by
    have h1 : r⁻¹ ≤ (⌈r⁻¹⌉₊ : ℝ) := Nat.le_ceil r⁻¹
    have h2 : (⌈r⁻¹⌉₊ : ℝ) + 1 ≤ ((n + N₀ + 1 : ℕ) : ℝ) := by
      dsimp only [N₀]; exact_mod_cast (by omega : ⌈r⁻¹⌉₊ + 1 ≤ n + (⌈r⁻¹⌉₊ + 1) + 1)
    linarith
  have hseq_U (n : ℕ) : seq n ∈ U := hcl <| by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show seq n - z₀ = (rseq n : ℂ) by dsimp only [seq]; ring,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact (hseq_lt n).le
  have hseq_ne (n : ℕ) : seq n ≠ z₀ := fun h0 ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Complex.ofReal_eq_zero.mp (by linear_combination h0 : (rseq n : ℂ) = 0))
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_
      (Eventually.of_forall hseq_ne)
    have hinv_r : Tendsto rseq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1)))
    have hinv_c : Tendsto (fun n ↦ (rseq n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hinv_r
    simpa [seq] using tendsto_const_nhds.add hinv_c
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    let g : ℕ → ℝ → ℂ := fun n x ↦ ((rseq n : ℂ))⁻¹ * (F (seq n) x - F z₀ x)
    have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) μ :=
      ((hF_meas (seq n) (hseq_U n)).sub (hF_meas z₀ hz₀)).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hslope :=
      hasDerivAt_iff_tendsto_slope.mp (hF_ana x hx z₀ hz₀).differentiableAt.hasDerivAt
    refine (hslope.comp hseq_tendsto).congr' (Eventually.of_forall fun n ↦ ?_)
    simp [Function.comp_apply, slope_def_field, g, seq, div_eq_inv_mul]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ (r / 2), ‖F' z x‖ ≤ bound x / (r / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
    have hz_ball : dist z z₀ < r / 2 := Metric.mem_ball.mp hz
    have hsub_cl : Metric.closedBall z (r / 2) ⊆ Metric.closedBall z₀ r := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw ⊢; linarith [dist_triangle w z z₀]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      ⟨(hF_ana x hx).differentiableOn.mono
        (Metric.ball_subset_closedBall.trans (hsub_cl.trans hcl)),
        (hF_ana x hx).continuousOn.mono
          (Metric.closure_ball_subset_closedBall.trans (hsub_cl.trans hcl))⟩
      fun w hw ↦ hle w (hsub_cl (Metric.sphere_subset_closedBall hw)) x hx
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ (r / 2), HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
    exact (hF_ana x hx z (hcl (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hz)))).differentiableAt.hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ (half_pos hr))
    hmeas_nhds hint_z₀ hF'_meas h_bound (hbound_int.div_const (r / 2))
    h_diff).2.differentiableAt.differentiableWithinAt

private lemma integrableOn_Ioi_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (Set.Ioi 0) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- For any `α > 0` and `N : ℕ`, `(1 + x) ^ N * exp (-α * x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_add_pow_mul_exp_neg {α : ℝ} (hα : 0 < α) (N : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ N * Real.exp (-α * x)) (Set.Ioi 0) volume := by
  have hexp (k : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-α * x)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := α)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hα).congr_fun
      (fun x _ ↦ by simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]) measurableSet_Ioi
  have heq : (fun x : ℝ ↦ (1 + x) ^ N * Real.exp (-α * x)) =
      fun x ↦ ∑ k ∈ range (N + 1), (N.choose k : ℝ) * (x ^ k * Real.exp (-α * x)) := by
    ext x; rw [add_comm 1 x, add_pow, sum_mul]; exact sum_congr rfl fun k _ ↦ by simp; ring
  rw [heq]; exact integrableOn_Ioi_sum _ _ fun k _ ↦ (hexp k).const_mul _

private lemma gamma_two_I_mul_neg (x : ℝ) :
    Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)) =
      ((‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  have hc : -2 * Complex.I * (x : ℂ) = starRingEnd ℂ (2 * Complex.I * (x : ℂ)) := by
    apply Complex.ext <;> simp
  rw [hc, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_gamma_shift_large {δ M Cst : ℝ} (hCst : 0 ≤ Cst)
    (hSt : ∀ a ∈ Set.Icc δ M, ∀ b : ℝ, 1 ≤ |b| →
      ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        Cst * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2))
    {w : ℂ} (hw_re : δ ≤ w.re) (hw_norm : ‖w‖ ≤ M) {s x : ℝ} (hs : |s| = 1) (hx : M + 1 ≤ x) :
    ‖Complex.Gamma (w + (s : ℂ) * (x : ℂ) * Complex.I)‖ ≤
      (Cst * (M + 1) ^ ⌈M⌉₊ * Real.exp (Real.pi * M / 2)) * (1 + x) ^ ⌈M⌉₊ *
        Real.exp (-Real.pi * x / 2) := by
  let b : ℝ := w.im + s * x
  have hM : 0 ≤ M := (norm_nonneg w).trans hw_norm
  have hw_im : |w.im| ≤ M := (Complex.abs_im_le_norm w).trans hw_norm
  have hsx : |s * x| = x := by rw [abs_mul, hs, one_mul, abs_of_nonneg (by linarith)]
  have hb_ge : x - M ≤ |b| := by
    have htri := abs_sub_abs_le_abs_add (s * x) w.im; rw [add_comm] at htri; linarith [hsx, hw_im]
  have hb1 : 1 ≤ |b| := by linarith
  have hb_le : |b| ≤ (M + 1) * (1 + x) := by nlinarith [abs_add_le w.im (s * x), hsx, hw_im]
  have hx0 : 0 ≤ 1 + x := by linarith
  rw [show w + (s : ℂ) * (x : ℂ) * Complex.I = (w.re : ℂ) + (b : ℂ) * Complex.I by
    apply Complex.ext <;> simp [b]]
  have h1 := hSt w.re ⟨hw_re, (Complex.re_le_norm w).trans hw_norm⟩ b hb1
  have hrpow : |b| ^ (w.re - 1 / 2) ≤ (M + 1) ^ ⌈M⌉₊ * (1 + x) ^ ⌈M⌉₊ := by
    calc |b| ^ (w.re - 1 / 2)
        ≤ |b| ^ (⌈M⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1
            (by linarith [(Complex.re_le_norm w).trans hw_norm, Nat.le_ceil M])
      _ = |b| ^ ⌈M⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((M + 1) * (1 + x)) ^ ⌈M⌉₊ := pow_le_pow_left₀ (abs_nonneg b) hb_le _
      _ = (M + 1) ^ ⌈M⌉₊ * (1 + x) ^ ⌈M⌉₊ := mul_pow _ _ _
  have hexp : Real.exp (-Real.pi * |b| / 2) ≤
      Real.exp (Real.pi * M / 2) * Real.exp (-Real.pi * x / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hb_ge])
  calc ‖Complex.Gamma ((w.re : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ Cst * |b| ^ (w.re - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := h1
    _ ≤ Cst * ((M + 1) ^ ⌈M⌉₊ * (1 + x) ^ ⌈M⌉₊) *
          (Real.exp (Real.pi * M / 2) * Real.exp (-Real.pi * x / 2)) := by gcongr
    _ = _ := by ring

/-- Uniform strip dominance for `k ≥ 3` Gamma pairs `(w₁ i + ix, w₂ i - ix)` divided by
`Γ(2ix) Γ(-2ix)` on `x > 0` when `δ ≤ (w₁ i).re, (w₂ i).re` and `‖w₁ i‖, ‖w₂ i‖ ≤ M`. -/
theorem exists_gamma_pair_weight_bound {k : ℕ} (hk : 3 ≤ k) {δ M : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ P : ℕ, ∀ w₁ w₂ : Fin k → ℂ,
      (∀ i, δ ≤ (w₁ i).re ∧ ‖w₁ i‖ ≤ M) →
      (∀ i, δ ≤ (w₂ i).re ∧ ‖w₂ i‖ ≤ M) →
      ∀ x : ℝ, 0 < x →
        ‖(∏ i : Fin k, Complex.Gamma (w₁ i + Complex.I * (x : ℂ)) *
            Complex.Gamma (w₂ i - Complex.I * (x : ℂ))) /
          (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
            Complex.Gamma (-2 * Complex.I * (x : ℂ)))‖ ≤
          C * (1 + x) ^ P * Real.exp (-Real.pi * x) := by
  by_cases hδM : δ ≤ M
  · obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.differentiableOn_Gamma_Ioi.continuousOn.mono
        (fun r hr ↦ Set.mem_Ioi.mpr (hδ.trans_le hr.1)))
    obtain ⟨_, Cst, _, hCst, hSt⟩ := Complex.exists_vertical_strip_Gamma_bounds δ M
    have hM : 0 ≤ M := hδ.le.trans hδM
    let C₀ : ℝ := max M₀ 1
    let m : ℕ := ⌈M⌉₊
    let P : ℕ := 2 * k * m + 1
    let K₁ : ℝ := Cst * (M + 1) ^ m * Real.exp (Real.pi * M / 2)
    let Csmall : ℝ := C₀ ^ (2 * k) * ((M + 1) / Real.pi) * Real.exp (3 * Real.pi * (M + 1))
    let Clarge : ℝ := K₁ ^ (2 * k) / Real.pi
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCsm : 0 < Csmall := by positivity
    have hClg : 0 < Clarge := by positivity
    refine ⟨Csmall + Clarge, add_pos hCsm hClg, P, fun w₁ w₂ hw₁ hw₂ x hx ↦ ?_⟩
    have hdiv_eq : ‖(∏ i : Fin k, Complex.Gamma (w₁ i + Complex.I * (x : ℂ)) *
          Complex.Gamma (w₂ i - Complex.I * (x : ℂ))) /
          (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
            Complex.Gamma (-2 * Complex.I * (x : ℂ)))‖ =
        (∏ i : Fin k, ‖Complex.Gamma (w₁ i + Complex.I * (x : ℂ))‖ *
          ‖Complex.Gamma (w₂ i - Complex.I * (x : ℂ))‖) *
          (‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2)⁻¹ := by
      rw [norm_div, gamma_two_I_mul_neg, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), norm_prod, div_eq_mul_inv]
      congr 1; exact prod_congr rfl fun i _ ↦ norm_mul _ _
    have hinv := ContinuousDualHahn.inv_norm_Gamma_two_I_mul_sq_le hx
    rw [hdiv_eq]
    by_cases hx_le : x ≤ M + 1
    · have hγ_small (w : ℂ) (hwr : δ ≤ w.re) (hwn : ‖w‖ ≤ M) (s : ℂ) (hsre : s.re = 0) :
          ‖Complex.Gamma (w + s)‖ ≤ C₀ := by
        have hre_pos : 0 < (w + s).re := by simp [hsre]; linarith
        have hb := hM₀ (w + s).re (by simp only [Set.mem_Icc, Complex.add_re, hsre, add_zero]
                                      exact ⟨hwr, (Complex.re_le_norm w).trans hwn⟩)
        rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos hre_pos).le] at hb
        exact (Complex.norm_Gamma_le_Gamma_re hre_pos).trans (hb.trans (le_max_left M₀ 1))
      have hprod_small : (∏ i : Fin k, ‖Complex.Gamma (w₁ i + Complex.I * (x : ℂ))‖ *
            ‖Complex.Gamma (w₂ i - Complex.I * (x : ℂ))‖) ≤ C₀ ^ (2 * k) := by
        calc _ ≤ ∏ _i : Fin k, (C₀ * C₀) :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun i _ ↦ mul_le_mul
                (hγ_small (w₁ i) (hw₁ i).1 (hw₁ i).2 (Complex.I * (x : ℂ)) (by simp))
                (hγ_small (w₂ i) (hw₂ i).1 (hw₂ i).2 (-(Complex.I * (x : ℂ))) (by simp))
                (norm_nonneg _) hC₀.le
          _ = C₀ ^ (2 * k) := by
              rw [prod_const, card_univ, Fintype.card_fin, ← sq, ← pow_mul, mul_comm 2 k]
      have hden_small : (‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2)⁻¹ ≤
          ((M + 1) / Real.pi) * Real.exp (2 * Real.pi * (M + 1)) :=
        hinv.trans (mul_le_mul (div_le_div_of_nonneg_right hx_le Real.pi_pos.le)
          (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_pos _).le (by positivity))
      calc _ ≤ C₀ ^ (2 * k) * (((M + 1) / Real.pi) * Real.exp (2 * Real.pi * (M + 1))) :=
            mul_le_mul hprod_small hden_small (by positivity) (by positivity)
        _ = Csmall * Real.exp (-(Real.pi * (M + 1))) := by
            dsimp only [Csmall]
            rw [mul_assoc _ (Real.exp (3 * Real.pi * (M + 1))), ← Real.exp_add,
              show 3 * Real.pi * (M + 1) + -(Real.pi * (M + 1)) = 2 * Real.pi * (M + 1) by ring]
            ring
        _ ≤ Csmall * ((1 + x) ^ P * Real.exp (-Real.pi * x)) :=
            mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans
              (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith)))) hCsm.le
        _ ≤ (Csmall + Clarge) * (1 + x) ^ P * Real.exp (-Real.pi * x) := by
            rw [← mul_assoc]; gcongr; linarith
    · push Not at hx_le
      have hpair (i : Fin k) : ‖Complex.Gamma (w₁ i + Complex.I * (x : ℂ))‖ *
            ‖Complex.Gamma (w₂ i - Complex.I * (x : ℂ))‖ ≤
          (K₁ * (1 + x) ^ m * Real.exp (-Real.pi * x / 2)) ^ 2 := by
        have h1 := norm_gamma_shift_large hCst.le (fun a ha b hb ↦ (hSt a ha b hb).2)
          (hw₁ i).1 (hw₁ i).2 (s := 1) (by simp) hx_le.le
        have h2 := norm_gamma_shift_large hCst.le (fun a ha b hb ↦ (hSt a ha b hb).2)
          (hw₂ i).1 (hw₂ i).2 (s := -1) (by simp) hx_le.le
        rw [show w₁ i + ((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I =
            w₁ i + Complex.I * (x : ℂ) by push_cast; ring] at h1
        rw [show w₂ i + ((-1 : ℝ) : ℂ) * (x : ℂ) * Complex.I =
            w₂ i - Complex.I * (x : ℂ) by push_cast; ring] at h2
        rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hprod_large : (∏ i : Fin k, ‖Complex.Gamma (w₁ i + Complex.I * (x : ℂ))‖ *
            ‖Complex.Gamma (w₂ i - Complex.I * (x : ℂ))‖) ≤
          K₁ ^ (2 * k) * (1 + x) ^ (2 * k * m) * Real.exp (-(k : ℝ) * Real.pi * x) := by
        calc _ ≤ ∏ _i : Fin k, (K₁ * (1 + x) ^ m * Real.exp (-Real.pi * x / 2)) ^ 2 :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun i _ ↦ hpair i
          _ = (K₁ * (1 + x) ^ m * Real.exp (-Real.pi * x / 2)) ^ (2 * k) := by
              rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 k]
          _ = K₁ ^ (2 * k) * (1 + x) ^ (2 * k * m) * Real.exp (-(k : ℝ) * Real.pi * x) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
      have hden_large : (‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2)⁻¹ ≤
          (1 / Real.pi) * (1 + x) * Real.exp (2 * Real.pi * x) := by
        refine hinv.trans ?_
        have hle_x : x / Real.pi ≤ (1 / Real.pi) * (1 + x) := by
          rw [div_eq_mul_inv, one_div, mul_comm]; gcongr; linarith
        gcongr
      have hexp_k : Real.exp (-(k : ℝ) * Real.pi * x) * Real.exp (2 * Real.pi * x) ≤
          Real.exp (-Real.pi * x) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpi_x : 0 ≤ Real.pi * x := (mul_pos Real.pi_pos hx).le
        rw [show -(k : ℝ) * Real.pi * x + 2 * Real.pi * x = (2 - (k : ℝ)) * (Real.pi * x) by ring,
          show -Real.pi * x = (-1) * (Real.pi * x) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hpi_x
      calc _ ≤ (K₁ ^ (2 * k) * (1 + x) ^ (2 * k * m) * Real.exp (-(k : ℝ) * Real.pi * x)) *
            ((1 / Real.pi) * (1 + x) * Real.exp (2 * Real.pi * x)) :=
            mul_le_mul hprod_large hden_large (by positivity) (by positivity)
        _ = Clarge * (1 + x) ^ P *
              (Real.exp (-(k : ℝ) * Real.pi * x) * Real.exp (2 * Real.pi * x)) := by
            dsimp only [Clarge, P]; rw [pow_succ]; ring
        _ ≤ Clarge * (1 + x) ^ P * Real.exp (-Real.pi * x) := by gcongr
        _ ≤ (Csmall + Clarge) * (1 + x) ^ P * Real.exp (-Real.pi * x) := by gcongr; linarith
  · refine ⟨1, one_pos, 0, fun w₁ _ hw₁ _ _ _ ↦ absurd ?_ hδM⟩
    have hi := hw₁ ⟨0, by omega⟩
    exact hi.1.trans ((Complex.re_le_norm _).trans hi.2)

/-- Specialization of `exists_gamma_pair_weight_bound` for holomorphic families
`g : Fin k → ℂ → ℂ` (`3 ≤ k`) on a set `K : Set ℂ`. -/
theorem exists_holomorphic_gamma_weight_bound {k : ℕ} (hk : 3 ≤ k) {K : Set ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (g : Fin k → ℂ → ℂ)
    (hg : ∀ i, ∀ z ∈ K, δ ≤ (g i z).re ∧ ‖g i z‖ ≤ M) :
    ∃ C > 0, ∃ P : ℕ, ∀ z ∈ K, ∀ x : ℝ, 0 < x →
      ‖(∏ i : Fin k, Complex.Gamma (g i z + Complex.I * (x : ℂ)) *
          Complex.Gamma (g i z - Complex.I * (x : ℂ))) /
        (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
          Complex.Gamma (-2 * Complex.I * (x : ℂ)))‖ ≤
        C * (1 + x) ^ P * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, P, hbound⟩ := exists_gamma_pair_weight_bound hk hδ (M := M)
  exact ⟨C, hC, P, fun z hz x hx ↦
    hbound (fun i ↦ g i z) (fun i ↦ g i z) (fun i ↦ hg i z hz) (fun i ↦ hg i z hz) x hx⟩

/-! ### 2. Symmetry, Reality, and Weighted $L^2$ Membership for CDH Polynomials -/

private lemma cdhRawWeight_nonneg (a b c : ℂ) (x : ℝ) : 0 ≤ cdhRawWeight a b c x := by
  rw [cdhRawWeight_apply]; positivity

private lemma eq_of_symm_triple {α : Type*} (f : ℂ → ℂ → ℂ → α)
    (hbc : ∀ a b c : ℂ, f a c b = f a b c) (hac : ∀ a b c : ℂ, f c b a = f a b c)
    {a b c a' b' c' : ℂ} (h : ({a, b, c} : Multiset ℂ) = {a', b', c'}) :
    f a b c = f a' b' c' := by
  have hab (x y z : ℂ) : f y x z = f x y z := by rw [← hbc y x z, ← hac y z x, hbc x z y]
  have hpair (x a₁ b₁ a₂ b₂ : ℂ) (hp : ({a₁, b₁} : Multiset ℂ) = {a₂, b₂}) :
      f x a₁ b₁ = f x a₂ b₂ := by
    rcases Multiset.mem_cons.mp (hp ▸ by simp : a₁ ∈ ({a₂, b₂} : Multiset ℂ)) with rfl | hm'
    · rw [Multiset.singleton_inj.mp ((Multiset.cons_inj_right a₁).mp hp)]
    · obtain rfl := Multiset.mem_singleton.mp hm'
      rw [Multiset.pair_comm a₂ a₁] at hp
      rw [Multiset.singleton_inj.mp ((Multiset.cons_inj_right a₁).mp hp), hbc]
  rcases Multiset.mem_cons.mp (h ▸ by simp : a ∈ ({a', b', c'} : Multiset ℂ)) with rfl | ha'
  · exact hpair a b c b' c' ((Multiset.cons_inj_right a).mp h)
  · rcases Multiset.mem_cons.mp ha' with rfl | ha''
    · have hswap : ({a', a, c'} : Multiset ℂ) = {a, a', c'} :=
        (Multiset.cons_swap a a' {c'}).symm
      rw [hswap] at h
      exact (hpair a b c a' c' ((Multiset.cons_inj_right a).mp h)).trans (hab a' a c')
    · obtain rfl := Multiset.mem_singleton.mp ha''
      have hswap : ({a', b', a} : Multiset ℂ) = {a, b', a'} := by
        rw [show ({a', b', a} : Multiset ℂ) = a' ::ₘ b' ::ₘ a ::ₘ 0 from rfl,
          show ({a, b', a'} : Multiset ℂ) = a ::ₘ b' ::ₘ a' ::ₘ 0 from rfl,
          Multiset.cons_swap b' a 0, Multiset.cons_swap a' a (b' ::ₘ 0),
          Multiset.cons_swap a' b' 0]
      rw [hswap] at h
      exact (hpair a b c b' a' ((Multiset.cons_inj_right a).mp h)).trans (hac a' b' a)

/-- Full `S₃` parameter invariance of `continuousDualHahnPoly` under multiset equality. -/
theorem cdhPoly_of_multiset_eq {a b c a' b' c' : ℂ}
    (h : ({a, b, c} : Multiset ℂ) = {a', b', c'}) (n : ℕ) :
    continuousDualHahnPoly a b c n = continuousDualHahnPoly a' b' c' n :=
  eq_of_symm_triple (fun x y z ↦ continuousDualHahnPoly x y z n)
    (fun x y z ↦ continuousDualHahnPoly_swap_bc x y z n)
    (fun x y z ↦ continuousDualHahnPoly_swap_ac x y z n) h

private lemma conj_eval_ascPochhammer (m : ℕ) (z : ℂ) :
    starRingEnd ℂ ((ascPochhammer ℂ m).eval z) = (ascPochhammer ℂ m).eval (starRingEnd ℂ z) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, map_mul, ih]; simp

/-- Reality on `ℝ` for conjugate-pair parameters: `(S_n(y; a, b, c))^* = S_n(y; a, b, c)`
for every `y : ℝ` whenever `IsConjPairMultiset {a, b, c}`. -/
theorem conj_eval_cdhPoly_ofReal {a b c : ℂ} (hconj : IsConjPairMultiset {a, b, c})
    (n : ℕ) (y : ℝ) :
    starRingEnd ℂ ((continuousDualHahnPoly a b c n).eval (y : ℂ)) =
      (continuousDualHahnPoly a b c n).eval (y : ℂ) := by
  have hstar : starRingEnd ℂ ((continuousDualHahnPoly a b c n).eval (y : ℂ)) =
      (continuousDualHahnPoly (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) n).eval
        (y : ℂ) := by
    simp only [eval_continuousDualHahnPoly, map_sum, map_mul, map_natCast, map_pow, map_neg,
      map_one, map_prod, map_add, Complex.conj_ofReal, conj_eval_ascPochhammer]
  have hms : ({starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c} : Multiset ℂ) = {a, b, c} := by
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
      ((isConjPairMultiset_iff _).mp hconj).2
  rw [hstar, cdhPoly_of_multiset_eq hms n]

/-- Full `S₃` parameter invariance of `cdhRawWeight` under multiset equality. -/
theorem cdhRawWeight_of_multiset_eq {a b c a' b' c' : ℂ}
    (h : ({a, b, c} : Multiset ℂ) = {a', b', c'}) (x : ℝ) :
    cdhRawWeight a b c x = cdhRawWeight a' b' c' x :=
  eq_of_symm_triple (fun u v w ↦ cdhRawWeight u v w x)
    (fun u v w ↦ by simp only [cdhRawWeight_apply]; congr 2; ring)
    (fun u v w ↦ by simp only [cdhRawWeight_apply]; congr 2; ring) h

/-- Holomorphic Gamma-pair expression for `cdhRawWeight` when `IsConjPairMultiset {a, b, c}`. -/
theorem cdhRawWeight_eq_holomorphic_of_conj {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (x : ℝ) :
    (cdhRawWeight a b c x : ℂ) =
      (Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (a - Complex.I * (x : ℂ)) *
        Complex.Gamma (b + Complex.I * (x : ℂ)) * Complex.Gamma (b - Complex.I * (x : ℂ)) *
        Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (c - Complex.I * (x : ℂ))) /
        (Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ))) := by
  have hms := ((isConjPairMultiset_iff _).mp hconj).2
  have hnum := Hypergeometric.normSq_prod_Gamma_add_mul_I_eq_of_conj hms x
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hnum
  rw [cdhRawWeight_apply, norm_div, div_pow, Complex.ofReal_div,
    mul_assoc (Complex.Gamma (a + _)), hnum, ← gamma_two_I_mul_neg x]
  ring

private lemma cdhRawWeight_le_gamma_pair_norm (a b c : ℂ) (x : ℝ) :
    cdhRawWeight a b c x =
      ‖(∏ i : Fin 3, Complex.Gamma (![a, b, c] i + Complex.I * (x : ℂ)) *
          Complex.Gamma (![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c] i -
            Complex.I * (x : ℂ))) /
        (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
          Complex.Gamma (-2 * Complex.I * (x : ℂ)))‖ := by
  have hconj (u : ℂ) : ‖Complex.Gamma (u + Complex.I * (x : ℂ))‖ ^ 2 =
      ‖Complex.Gamma (u + Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ u - Complex.I * (x : ℂ))‖ := by
    have hc : starRingEnd ℂ u - Complex.I * (x : ℂ) =
        starRingEnd ℂ (u + Complex.I * (x : ℂ)) := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [norm_mul, hc, Complex.Gamma_conj, Complex.norm_conj, sq]
  have h2 : ‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 =
      ‖Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ))‖ := by
    rw [gamma_two_I_mul_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [cdhRawWeight_apply, norm_div, div_pow, norm_mul, norm_mul, mul_pow, mul_pow,
    hconj a, hconj b, hconj c, h2, ← norm_mul, ← norm_mul, ← norm_div]
  simp [Fin.prod_univ_three]

private lemma continuousAt_gamma_add_mul_I {w : ℂ} (hw : 0 < w.re) (s x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + (s : ℂ) * Complex.I * (t : ℂ))) x := by
  refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuousAt_gamma_two_I_mul {s x : ℝ} (hs : s ≠ 0) (hx : x ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma ((s : ℂ) * Complex.I * (t : ℂ))) x := by
  refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have him : s * x = 0 := by simpa using congrArg Complex.im hm
  rcases mul_eq_zero.mp him with rfl | rfl <;> contradiction

private lemma measurable_cdhRawWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    Measurable (cdhRawWeight a b c) := by
  refine ContinuousOn.measurable_of_countable_compl (s := ({(0 : ℝ)}ᶜ)) (fun x hx ↦ ?_)
    (by simp)
  have hx0 : x ≠ 0 := by simpa using hx
  have hγ (u : ℂ) (hu : 0 < u.re) :
      ContinuousAt (fun t : ℝ ↦ Complex.Gamma (u + Complex.I * (t : ℂ))) x := by
    simpa using continuousAt_gamma_add_mul_I hu 1 x
  have hγ2 : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) x := by
    simpa using continuousAt_gamma_two_I_mul two_ne_zero hx0
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = (0 : ℂ) + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  rw [cdhRawWeight_def]
  exact ((((hγ a ha).mul (hγ b hb)).mul (hγ c hc)).div hγ2 h2ne).norm.pow 2 |>.continuousWithinAt

/-- Polynomial-moment integrability of `cdhRawWeight a b c` on `(0, ∞)` when
`0 < a.re, b.re, c.re`. -/
theorem integrableOn_Ioi_pow_mul_cdhRawWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (N : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ N * cdhRawWeight a b c x) (Set.Ioi 0) volume := by
  let δ : ℝ := min a.re (min b.re c.re)
  let M : ℝ := max ‖a‖ (max ‖b‖ ‖c‖)
  obtain ⟨C, _, P, hbd⟩ := exists_gamma_pair_weight_bound (k := 3) (le_refl 3)
    (lt_min ha (lt_min hb hc) : 0 < δ) (M := M)
  refine ((integrableOn_Ioi_one_add_pow_mul_exp_neg Real.pi_pos (N + P)).const_mul C).mono'
    (((continuous_id.pow N).measurable.mul
      (measurable_cdhRawWeight ha hb hc)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hw₁ : ∀ i : Fin 3, δ ≤ (![a, b, c] i).re ∧ ‖![a, b, c] i‖ ≤ M := fun i ↦ by
    fin_cases i
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  have hw₂ : ∀ i : Fin 3,
      δ ≤ (![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c] i).re ∧
        ‖![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c] i‖ ≤ M := fun i ↦ by
    fin_cases i <;> [simpa using hw₁ 0; simpa using hw₁ 1; simpa using hw₁ 2]
  have hwt := hbd ![a, b, c] ![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c] hw₁ hw₂ x hx
  rw [← cdhRawWeight_le_gamma_pair_norm a b c x] at hwt
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le N) (cdhRawWeight_nonneg _ _ _ _))]
  calc x ^ N * cdhRawWeight a b c x
      ≤ (1 + x) ^ N * (C * (1 + x) ^ P * Real.exp (-Real.pi * x)) :=
        mul_le_mul (pow_le_pow_left₀ hx.le (by linarith) N) hwt
          (cdhRawWeight_nonneg _ _ _ _) (by positivity)
    _ = C * ((1 + x) ^ (N + P) * Real.exp (-Real.pi * x)) := by rw [pow_add]; ring

/-- Integrability of `cdhRawWeight a b c` on `(0, ∞)` when `0 < a.re, b.re, c.re`. -/
theorem integrableOn_Ioi_cdhRawWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    IntegrableOn (cdhRawWeight a b c) (Set.Ioi 0) volume := by
  simpa only [pow_zero, one_mul] using integrableOn_Ioi_pow_mul_cdhRawWeight ha hb hc 0

private lemma exists_cdhPoly_uniform_bound {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C > 0, ∀ a b c : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ∀ x : ℝ, 0 ≤ x →
      ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ≤ C * (1 + x) ^ (2 * n) := by
  let B : ℝ := 2 ^ n * ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) ^ 2 * ((1 + M + n) ^ 2) ^ n
  refine ⟨(n + 1 : ℝ) * B, by positivity, fun a b c ha hb hc x hx ↦ ?_⟩
  rw [eval_continuousDualHahnPoly]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ range (n + 1),
      ‖(n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
          (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          ∏ j ∈ range k, ((x : ℂ) ^ 2 + (a + (j : ℂ)) ^ 2)‖ ≤ B * (1 + x) ^ (2 * n) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpoch (u v : ℂ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
        ‖(ascPochhammer ℂ (n - k)).eval (u + v + (k : ℂ))‖ ≤
          (n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n) := by
      have hnrm : ‖u + v + (k : ℂ)‖ ≤ 2 * M + n :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le u v).trans (by linarith [hu, hv]))
          (by rw [Complex.norm_natCast]; exact Nat.cast_le.mpr hkn))
      have h1n : (1 + ((n - k : ℕ) : ℝ)) ^ ‖u + v + (k : ℂ)‖ ≤
          (1 + (n : ℝ)) ^ (2 * M + n) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])
          hnrm).trans (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le n k) 1) (by positivity))
      exact (Hypergeometric.norm_ascPochhammer_le (u + v + (k : ℂ)) (n - k)).trans
        (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le n k))) h1n
          (by positivity) (by positivity))
    have hprod : ‖∏ j ∈ range k, ((x : ℂ) ^ 2 + (a + (j : ℂ)) ^ 2)‖ ≤
        ((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n) := by
      rw [norm_prod]
      have hfac : ∀ j ∈ range k,
          ‖(x : ℂ) ^ 2 + (a + (j : ℂ)) ^ 2‖ ≤ (1 + M + n) ^ 2 * (1 + x) ^ 2 := fun j hj ↦ by
        have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr ((mem_range.mp hj).trans_le hkn).le
        have ha_j : ‖a + (j : ℂ)‖ ≤ M + n :=
          (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
        have htri : ‖(x : ℂ) ^ 2 + (a + (j : ℂ)) ^ 2‖ ≤ x ^ 2 + (M + n) ^ 2 :=
          (norm_add_le _ _).trans (by
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]; gcongr)
        nlinarith [sq_nonneg x, sq_nonneg (M + n)]
      have hge1 : 1 ≤ (1 + M + n) ^ 2 * (1 + x) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (one_le_pow₀ (by linarith))
      calc ∏ j ∈ range k, ‖(x : ℂ) ^ 2 + (a + (j : ℂ)) ^ 2‖
          ≤ ((1 + M + n) ^ 2 * (1 + x) ^ 2) ^ k :=
            (prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) hfac).trans_eq
              (by rw [prod_const, card_range])
        _ ≤ ((1 + M + n) ^ 2 * (1 + x) ^ 2) ^ n := pow_le_pow_right₀ hge1 hkn
        _ = ((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have hch : (n.choose k : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (Nat.choose_le_two_pow n k : n.choose k ≤ 2 ^ n)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
    calc _ ≤ 2 ^ n * ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) *
            ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) *
            (((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n)) := by
          gcongr
          · exact hpoch a b ha hb
          · exact hpoch a c ha hc
      _ = B * (1 + x) ^ (2 * n) := by dsimp only [B]; ring
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

private lemma continuous_eval_sq_ofReal (P : ℂ[X]) :
    Continuous (fun x : ℝ ↦ P.eval ((x : ℂ) ^ 2)) :=
  P.continuous.comp (Complex.continuous_ofReal.pow 2)

/-- Weighted $L^2$ membership of `x ↦ S_n(x^2; a, b, c)` for `0 < a.re, b.re, c.re`. -/
theorem memLp_cdhPoly_cdhRawWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)) 2
      ((volume.restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) := by
  have hcont_p := continuous_eval_sq_ofReal (continuousDualHahnPoly a b c n)
  refine (memLp_two_iff_integrable_sq_norm hcont_p.aestronglyMeasurable).2 ?_
  have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (cdhRawWeight a b c x)) :=
    ENNReal.measurable_ofReal.comp (measurable_cdhRawWeight ha hb hc)
  rw [MeasureTheory.integrable_withDensity_iff hw_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨C, _, hpoly⟩ := exists_cdhPoly_uniform_bound
    ((norm_nonneg a).trans (le_max_left _ _)) n (M := max ‖a‖ (max ‖b‖ ‖c‖))
  have hpoly' := hpoly a b c (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have hint1 : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ (4 * n) * cdhRawWeight a b c x)
      (Set.Ioi 0) := by
    have heq : (fun x : ℝ ↦ (1 + x) ^ (4 * n) * cdhRawWeight a b c x) =
        fun x ↦ ∑ k ∈ range (4 * n + 1),
          ((4 * n).choose k : ℝ) * (x ^ k * cdhRawWeight a b c x) := by
      ext x; rw [add_comm 1 x, add_pow, sum_mul]; exact sum_congr rfl fun k _ ↦ by simp; ring
    rw [heq]; exact integrableOn_Ioi_sum _ _ fun k _ ↦
      (integrableOn_Ioi_pow_mul_cdhRawWeight ha hb hc k).const_mul _
  refine (hint1.const_mul (C ^ 2)).mono' ((hcont_p.norm.pow 2).measurable.mul
    (ENNReal.measurable_toReal.comp hw_meas) |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [ENNReal.toReal_ofReal (cdhRawWeight_nonneg _ _ _ _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cdhRawWeight_nonneg _ _ _ _))]
  have hp2 := (pow_le_pow_left₀ (norm_nonneg _) (hpoly' x hx.le) 2).trans_eq
    (by rw [mul_pow, ← pow_mul, show 2 * n * 2 = 4 * n by ring])
  calc ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 * cdhRawWeight a b c x
      ≤ (C ^ 2 * (1 + x) ^ (4 * n)) * cdhRawWeight a b c x :=
        mul_le_mul_of_nonneg_right hp2 (cdhRawWeight_nonneg _ _ _ _)
    _ = C ^ 2 * ((1 + x) ^ (4 * n) * cdhRawWeight a b c x) := by ring

/-! ### 3. Real CDH Orthogonality and Conjugate-Pair Analytic Continuation -/

private lemma continuous_poch_pair (u : ℂ) (k : ℕ) :
    Continuous (fun y : ℝ ↦ (ascPochhammer ℂ k).eval (u + Complex.I * (y : ℂ)) *
      (ascPochhammer ℂ k).eval (u - Complex.I * (y : ℂ))) :=
  ((ascPochhammer ℂ k).continuous.comp
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).mul
    ((ascPochhammer ℂ k).continuous.comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))

private lemma ascPochhammer_poly_growth (u : ℂ) (k : ℕ) (y : ℝ) :
    ‖(ascPochhammer ℂ k).eval (u + Complex.I * (y : ℂ))‖ ≤
      (‖u‖ + (k : ℝ) + 1) ^ k * (1 + |y|) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, norm_mul, pow_succ, pow_succ]
    have hih : ‖(ascPochhammer ℂ m).eval (u + Complex.I * (y : ℂ))‖ ≤
        (‖u‖ + ((m + 1 : ℕ) : ℝ) + 1) ^ m * (1 + |y|) ^ m :=
      ih.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m) (by positivity))
    have h1 : ‖u + Complex.I * (y : ℂ) + (m : ℂ)‖ ≤ ‖u‖ + |y| + (m : ℝ) :=
      (norm_add_le _ _).trans <| by
        have hi : ‖Complex.I * (y : ℂ)‖ = |y| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [Complex.norm_natCast]; exact add_le_add ((norm_add_le _ _).trans (by rw [hi])) le_rfl
    have hfac : ‖u + Complex.I * (y : ℂ) + (m : ℂ)‖ ≤
        (‖u‖ + ((m + 1 : ℕ) : ℝ) + 1) * (1 + |y|) := by
      push_cast; nlinarith [norm_nonneg u, abs_nonneg y, Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul hih hfac (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma poch_pair_growth {u : ℝ} (hu : 0 ≤ u) (k : ℕ) (y : ℝ) :
    ‖(ascPochhammer ℂ k).eval ((u : ℂ) + Complex.I * (y : ℂ)) *
        (ascPochhammer ℂ k).eval ((u : ℂ) - Complex.I * (y : ℂ))‖ ≤
      ((u + (k : ℝ) + 1) ^ k) ^ 2 * (1 + |y|) ^ (2 * k) := by
  have h1 := ascPochhammer_poly_growth (u : ℂ) k y
  have h2 := ascPochhammer_poly_growth (u : ℂ) k (-y)
  rw [show (u : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = (u : ℂ) - Complex.I * (y : ℂ) by
    push_cast; ring, abs_neg] at h2
  have hun : ‖(u : ℂ)‖ + (k : ℝ) + 1 = u + (k : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu]
  rw [hun] at h1 h2; rw [norm_mul, two_mul, pow_add]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrableOn_poly_mul_real_weight {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bd : ∃ C ≥ 0, ∀ y : ℝ, ‖f y‖ ≤ C * (1 + |y|) ^ N) :
    IntegrableOn (fun y : ℝ ↦ f y * (ContinuousDualHahn.weight a b c y : ℂ)) (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := hf_bd
  refine ((ContinuousDualHahn.integrableOn_poly_mul_weight ha hb c N).const_mul C).mono'
    ((hf_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousDualHahn.continuousOn_weight_Ioi a b c))).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ContinuousDualHahn.weight_nonneg a b c y)]
  exact (mul_le_mul_of_nonneg_right (hbd y)
    (ContinuousDualHahn.weight_nonneg a b c y)).trans_eq (by ring)

private lemma functional_cdhPoly_mul_pochhammer_b {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (n r : ℕ) :
    ContinuousDualHahn.functional a b c (fun y ↦
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) *
          ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
           (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y))) =
      (ascPochhammer ℂ n).eval (-((r : ℕ) : ℂ)) * Complex.Gamma ((a : ℂ) + (b : ℂ) + (r : ℂ)) *
        Complex.Gamma ((a : ℂ) + (c : ℂ) + (n : ℂ)) *
        Complex.Gamma ((b : ℂ) + (c : ℂ) + (r : ℂ)) := by
  have hsh : ContinuousDualHahn.functional a b c (fun y ↦
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) *
          ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
           (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y))) =
      ContinuousDualHahn.functional a (b + r) c (fun y ↦
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2)) := by
    rw [show (fun y : ℂ ↦
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) *
            ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
             (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y))) =
        fun y ↦ (ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
          (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y) *
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) by ext y; ring]
    exact ContinuousDualHahn.functional_pochhammer_shift_b hb r
      (fun m _ _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) _
  have hexp : (fun y : ℂ ↦ (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2)) =
      fun y ↦ ∑ j ∈ range (n + 1),
        ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
          (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (b : ℂ) + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (c : ℂ) + (j : ℂ))) *
        ((ascPochhammer ℂ j).eval ((a : ℂ) + Complex.I * y) *
          (ascPochhammer ℂ j).eval ((a : ℂ) - Complex.I * y)) := by
    ext y; rw [eval_continuousDualHahnPoly_sq]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hsh, hexp, ContinuousDualHahn.functional_sum]
  · have hterm (j : ℕ) (hj : j ∈ range (n + 1)) :
        ContinuousDualHahn.functional a (b + r) c (fun y ↦
            ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
              (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (b : ℂ) + (j : ℂ)) *
              (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (c : ℂ) + (j : ℂ))) *
            ((ascPochhammer ℂ j).eval ((a : ℂ) + Complex.I * y) *
              (ascPochhammer ℂ j).eval ((a : ℂ) - Complex.I * y))) =
          (Complex.Gamma ((a : ℂ) + (b : ℂ) + (r : ℂ)) *
            Complex.Gamma ((a : ℂ) + (c : ℂ) + (n : ℂ)) *
            Complex.Gamma ((b : ℂ) + (c : ℂ) + (r : ℂ))) *
          ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
            (ascPochhammer ℂ j).eval (((a : ℂ) + (b : ℂ)) - (-((r : ℕ) : ℂ))) *
            (ascPochhammer ℂ (n - j)).eval (((a : ℂ) + (b : ℂ)) + (j : ℂ))) := by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [ContinuousDualHahn.functional_smul, ContinuousDualHahn.functional_pochhammer_a ha
        (by positivity : 0 < b + r) j
        (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
        (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
      have hGac : Complex.Gamma ((a : ℂ) + (c : ℂ) + (n : ℂ)) =
          Complex.Gamma ((a : ℂ) + (c : ℂ) + (j : ℂ)) *
            (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (c : ℂ) + (j : ℂ)) := by
        have h := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer
          (u := (a : ℂ) + (c : ℂ) + (j : ℂ)) (n := n - j) fun m _ h0 ↦ by
            have hre := congrArg Complex.re h0; simp at hre
            linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]
        rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hjn] at h
      have hGab : Complex.Gamma ((a : ℂ) + (b : ℂ) + (r : ℂ) + (j : ℂ)) =
          Complex.Gamma ((a : ℂ) + (b : ℂ) + (r : ℂ)) *
            (ascPochhammer ℂ j).eval ((a : ℂ) + (b : ℂ) + (r : ℂ)) :=
        Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer fun m _ h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
      push_cast
      rw [show (a : ℂ) + ((b : ℂ) + (r : ℂ)) + (j : ℂ) =
          (a : ℂ) + (b : ℂ) + (r : ℂ) + (j : ℂ) by ring, hGab,
        show ((b : ℂ) + (r : ℂ)) + (c : ℂ) = (b : ℂ) + (c : ℂ) + (r : ℂ) by ring,
        show ((a : ℂ) + (b : ℂ)) - (-((r : ℕ) : ℂ)) = (a : ℂ) + (b : ℂ) + (r : ℂ) by ring,
        show ((a : ℂ) + (b : ℂ)) + (j : ℂ) = (a : ℂ) + (b : ℂ) + (j : ℂ) by ring, hGac]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_choose_neg_one_pow_ascPochhammer]; ring
  · intro j _
    let Cj : ℂ := (n.choose j : ℂ) * (-1 : ℂ) ^ j *
      (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (b : ℂ) + (j : ℂ)) *
      (ascPochhammer ℂ (n - j)).eval ((a : ℂ) + (c : ℂ) + (j : ℂ))
    refine integrableOn_poly_mul_real_weight ha (by positivity : 0 < b + r) (N := 2 * j)
      (continuous_const.mul (continuous_poch_pair (a : ℂ) j))
      ⟨‖Cj‖ * ((a + (j : ℝ) + 1) ^ j) ^ 2, by positivity, fun y ↦ ?_⟩
    rw [norm_mul Cj]
    exact (mul_le_mul_of_nonneg_left (poch_pair_growth ha.le j y) (norm_nonneg Cj)).trans_eq
      (by ring)

private lemma integral_Ioi_cdhPoly_mul_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight (a : ℂ) (b : ℂ) (c : ℂ) x : ℂ) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma ((n : ℂ) + (a : ℂ) + (b : ℂ)) *
          Complex.Gamma ((n : ℂ) + (a : ℂ) + (c : ℂ)) *
          Complex.Gamma ((n : ℂ) + (b : ℂ) + (c : ℂ))
      else 0 := by
  have hle {m n : ℕ} (hmn : m ≤ n) :
      ∫ x in Set.Ioi (0 : ℝ),
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval ((x : ℂ) ^ 2) *
            (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval ((x : ℂ) ^ 2) *
            (cdhRawWeight (a : ℂ) (b : ℂ) (c : ℂ) x : ℂ) =
        if m = n then
          (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma ((n : ℂ) + (a : ℂ) + (b : ℂ)) *
            Complex.Gamma ((n : ℂ) + (a : ℂ) + (c : ℂ)) *
            Complex.Gamma ((n : ℂ) + (b : ℂ) + (c : ℂ))
        else 0 := by
    have hexp : (fun y : ℂ ↦
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval (y ^ 2) *
            (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2)) =
        fun y ↦ ∑ r ∈ range (m + 1),
          ((m.choose r : ℂ) * (-1 : ℂ) ^ r *
            (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (a : ℂ) + (r : ℂ)) *
            (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (c : ℂ) + (r : ℂ))) *
          ((continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) *
            ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
             (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y))) := by
      ext y; rw [← continuousDualHahnPoly_swap_ab (a : ℂ) (b : ℂ) (c : ℂ) m,
        eval_continuousDualHahnPoly_sq, sum_mul]; exact sum_congr rfl fun r _ ↦ by ring
    have hfunc : ContinuousDualHahn.functional a b c (fun y ↦
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval (y ^ 2) *
            (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2)) =
        if m = n then
          (n ! : ℂ) * Complex.Gamma ((n : ℂ) + (a : ℂ) + (b : ℂ)) *
            Complex.Gamma ((n : ℂ) + (a : ℂ) + (c : ℂ)) *
            Complex.Gamma ((n : ℂ) + (b : ℂ) + (c : ℂ))
        else 0 := by
      rw [hexp, ContinuousDualHahn.functional_sum]
      · have hterm (r : ℕ) (_ : r ∈ range (m + 1)) :
            ContinuousDualHahn.functional a b c (fun y ↦
                ((m.choose r : ℂ) * (-1 : ℂ) ^ r *
                  (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (a : ℂ) + (r : ℂ)) *
                  (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (c : ℂ) + (r : ℂ))) *
                ((continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval (y ^ 2) *
                  ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
                   (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y)))) =
              ((m.choose r : ℂ) * (-1 : ℂ) ^ r *
                (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (a : ℂ) + (r : ℂ)) *
                (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (c : ℂ) + (r : ℂ))) *
              ((ascPochhammer ℂ n).eval (-((r : ℕ) : ℂ)) *
                Complex.Gamma ((a : ℂ) + (b : ℂ) + (r : ℂ)) *
                Complex.Gamma ((a : ℂ) + (c : ℂ) + (n : ℂ)) *
                Complex.Gamma ((b : ℂ) + (c : ℂ) + (r : ℂ))) := by
          rw [ContinuousDualHahn.functional_smul,
            functional_cdhPoly_mul_pochhammer_b ha hb hc n r]
        rw [sum_congr rfl hterm]
        split_ifs with heq
        · subst heq; rw [sum_eq_single m]
          · have hm1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
            simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ascPochhammer_zero,
              eval_one, mul_one, ascPochhammer_eval_neg_eq_descPochhammer,
              descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self,
              show (a : ℂ) + (b : ℂ) + (m : ℂ) = (m : ℂ) + (a : ℂ) + (b : ℂ) by ring,
              show (a : ℂ) + (c : ℂ) + (m : ℂ) = (m : ℂ) + (a : ℂ) + (c : ℂ) by ring,
              show (b : ℂ) + (c : ℂ) + (m : ℂ) = (m : ℂ) + (b : ℂ) + (c : ℂ) by ring]
            calc _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m ! : ℂ) *
                  Complex.Gamma ((m : ℂ) + (a : ℂ) + (b : ℂ)) *
                  Complex.Gamma ((m : ℂ) + (a : ℂ) + (c : ℂ)) *
                  Complex.Gamma ((m : ℂ) + (b : ℂ) + (c : ℂ))) := by ring
              _ = _ := by rw [hm1, one_mul]
          · intro r hr hrm; simp [ascPochhammer_eval_neg_natCast_of_lt
              (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hr)) hrm)]
          · simp
        · refine sum_eq_zero fun r hr ↦ ?_
          simp [ascPochhammer_eval_neg_natCast_of_lt
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hr)) (lt_of_le_of_ne hmn heq))]
      · intro r _
        let Cr : ℂ := (m.choose r : ℂ) * (-1 : ℂ) ^ r *
          (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (a : ℂ) + (r : ℂ)) *
          (ascPochhammer ℂ (m - r)).eval ((b : ℂ) + (c : ℂ) + (r : ℂ))
        let M := max a (max b c)
        obtain ⟨Cn, _, hSn⟩ := exists_cdhPoly_uniform_bound (by positivity : 0 ≤ M) n (M := M)
        refine integrableOn_poly_mul_real_weight ha hb (N := 2 * n + 2 * r)
          (continuous_const.mul
            ((continuous_eval_sq_ofReal _).mul (continuous_poch_pair (b : ℂ) r)))
          ⟨‖Cr‖ * Cn * ((b + (r : ℝ) + 1) ^ r) ^ 2, by positivity, fun y ↦ ?_⟩
        have hSn_y : ‖(continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval ((y : ℂ) ^ 2)‖ ≤
            Cn * (1 + |y|) ^ (2 * n) := by
          rw [show ((y : ℂ) ^ 2) = (((|y| : ℝ) : ℂ) ^ 2) by exact_mod_cast (sq_abs y).symm]
          exact hSn (a : ℂ) (b : ℂ) (c : ℂ)
            (by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; exact le_max_left _ _)
            (by rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
                exact (le_max_left _ _).trans (le_max_right _ _))
            (by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
                exact (le_max_right _ _).trans (le_max_right _ _)) |y| (abs_nonneg y)
        rw [norm_mul Cr, norm_mul _ (_ * _), pow_add]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hSn_y (poch_pair_growth hb.le r y)
          (norm_nonneg _) (by positivity)) (norm_nonneg Cr)).trans_eq (by ring)
    rw [ContinuousDualHahn.functional_eq_contIntegral_of_nonneg hc.le,
      ContinuousDualHahn.contIntegral_def] at hfunc
    have hwt_eq (y : ℝ) : (ContinuousDualHahn.weight a b c y : ℂ) =
        (cdhRawWeight (a : ℂ) (b : ℂ) (c : ℂ) y : ℂ) := by
      rw [ContinuousDualHahn.weight_def, cdhRawWeight_apply]
    simp_rw [hwt_eq] at hfunc
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
    have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hfunc
    rw [← mul_assoc, mul_one_div_cancel h2pi, one_mul] at hmul; rw [hmul]; split_ifs <;> ring
  rcases le_total m n with hmn | hnm
  · exact hle hmn
  · have hswap : ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight (a : ℂ) (b : ℂ) (c : ℂ) x : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) n).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly (a : ℂ) (b : ℂ) (c : ℂ) m).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight (a : ℂ) (b : ℂ) (c : ℂ) x : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hswap, hle hnm]; by_cases heq : m = n <;> simp [heq, Ne.symm]

private lemma analyticOnNhd_gamma_comp {U : Set ℂ} (s : ℂ → ℂ)
    (hsre : ∀ z ∈ U, 0 < (s z).re) (hs_ana : AnalyticOnNhd ℂ s U) :
    AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (s z)) U := fun z hz ↦
  (Complex.analyticAt_Gamma fun k h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
    linarith [hsre z hz, Nat.cast_nonneg (α := ℝ) k]).comp (hs_ana z hz)

private lemma cdh_orth_pair_analytic {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (z₀ : ℂ)
    (hz₀ : |z₀.re| < u) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) n).eval ((x : ℂ) ^ 2) *
          ((Complex.Gamma ((p : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((p : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) - Complex.I * (x : ℂ))) /
            (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
              Complex.Gamma (-2 * Complex.I * (x : ℂ)))) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) *
          Complex.Gamma ((n : ℂ) + (p : ℂ) + ((u : ℂ) + z₀)) *
          Complex.Gamma ((n : ℂ) + (p : ℂ) + ((u : ℂ) - z₀)) *
          Complex.Gamma ((n : ℂ) + ((u : ℂ) + z₀) + ((u : ℂ) - z₀))
      else 0 := by
  let U : Set ℂ := {z : ℂ | |z.re| < u}
  have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_re)
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12 ↦ by
    change |z₁.re| < u at hz₁; change |z₂.re| < u at hz₂
    change |(t₁ • z₁ + t₂ • z₂).re| < u
    have hre : |(t₁ • z₁ + t₂ • z₂).re| ≤ t₁ * |z₁.re| + t₂ * |z₂.re| := by
      simpa [abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂] using
        abs_add_le (t₁ * z₁.re) (t₂ * z₂.re)
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁' <;> nlinarith
  let g : Fin 3 → ℂ → ℂ := fun i z ↦
    match i with | 0 => (p : ℂ) | 1 => (u : ℂ) + z | 2 => (u : ℂ) - z
  let W : ℂ → ℝ → ℂ := fun z x ↦
    (∏ i : Fin 3, Complex.Gamma (g i z + Complex.I * (x : ℂ)) *
        Complex.Gamma (g i z - Complex.I * (x : ℂ))) /
      (Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)))
  let F : ℂ → ℝ → ℂ := fun z x ↦
    (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z) ((u : ℂ) - z) m).eval ((x : ℂ) ^ 2) *
      (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z) ((u : ℂ) - z) n).eval ((x : ℂ) ^ 2) * W z x
  let G : ℂ → ℂ := fun z ↦ if m = n then
    (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma ((n : ℂ) + (p : ℂ) + ((u : ℂ) + z)) *
      Complex.Gamma ((n : ℂ) + (p : ℂ) + ((u : ℂ) - z)) *
      Complex.Gamma ((n : ℂ) + ((u : ℂ) + z) + ((u : ℂ) - z)) else 0
  have haP (d : ℕ) : AnalyticOnNhd ℂ (fun w : ℂ ↦ (ascPochhammer ℂ d).eval w) Set.univ := by
    induction d with
    | zero => simp [analyticOnNhd_const]
    | succ d ih =>
      simp_rw [ascPochhammer_succ_eval]; exact ih.mul (analyticOnNhd_id.add analyticOnNhd_const)
  have hpoly_ana (k : ℕ) (x : ℝ) : AnalyticOnNhd ℂ
      (fun z ↦ (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z) ((u : ℂ) - z) k).eval
        ((x : ℂ) ^ 2)) U := by
    simp_rw [eval_continuousDualHahnPoly]
    refine Finset.analyticOnNhd_fun_sum _ fun j _ ↦ ?_
    have h1 : AnalyticOnNhd ℂ
        (fun z ↦ (ascPochhammer ℂ (k - j)).eval ((p : ℂ) + ((u : ℂ) + z) + (j : ℂ))) U :=
      (haP (k - j)).comp ((analyticOnNhd_const.add
        (analyticOnNhd_const.add analyticOnNhd_id)).add analyticOnNhd_const)
        (fun _ _ ↦ Set.mem_univ _)
    have h2 : AnalyticOnNhd ℂ
        (fun z ↦ (ascPochhammer ℂ (k - j)).eval ((p : ℂ) + ((u : ℂ) - z) + (j : ℂ))) U :=
      (haP (k - j)).comp ((analyticOnNhd_const.add
        (analyticOnNhd_const.sub analyticOnNhd_id)).add analyticOnNhd_const)
        (fun _ _ ↦ Set.mem_univ _)
    exact ((analyticOnNhd_const.mul h1).mul h2).mul analyticOnNhd_const
  have hu_pos (z : ℂ) (hz : z ∈ U) : 0 < u + z.re ∧ 0 < u - z.re := by
    have h := abs_lt.mp (show |z.re| < u from hz); exact ⟨by linarith, by linarith⟩
  have hden_ne (x : ℝ) (hx : 0 < x) :
      Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)) ≠ 0 :=
    mul_ne_zero (by rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.Gamma_add_mul_I_ne_zero (by linarith))
      (by rw [show -2 * Complex.I * (x : ℂ) = 0 + ((-2 * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.Gamma_add_mul_I_ne_zero (by linarith))
  have hW_ana (x : ℝ) (hx : 0 < x) : AnalyticOnNhd ℂ (fun z ↦ W z x) U := by
    have h1 := analyticOnNhd_gamma_comp (fun z ↦ ((u : ℂ) + z) + Complex.I * (x : ℂ))
      (fun z hz ↦ by simpa using (hu_pos z hz).1)
      ((analyticOnNhd_const.add analyticOnNhd_id).add analyticOnNhd_const)
    have h2 := analyticOnNhd_gamma_comp (fun z ↦ ((u : ℂ) + z) - Complex.I * (x : ℂ))
      (fun z hz ↦ by simpa using (hu_pos z hz).1)
      ((analyticOnNhd_const.add analyticOnNhd_id).sub analyticOnNhd_const)
    have h3 := analyticOnNhd_gamma_comp (fun z ↦ ((u : ℂ) - z) + Complex.I * (x : ℂ))
      (fun z hz ↦ by simpa using (hu_pos z hz).2)
      ((analyticOnNhd_const.sub analyticOnNhd_id).add analyticOnNhd_const)
    have h4 := analyticOnNhd_gamma_comp (fun z ↦ ((u : ℂ) - z) - Complex.I * (x : ℂ))
      (fun z hz ↦ by simpa using (hu_pos z hz).2)
      ((analyticOnNhd_const.sub analyticOnNhd_id).sub analyticOnNhd_const)
    simp only [W, Fin.prod_univ_three, g]
    exact (((analyticOnNhd_const.mul (h1.mul h2)).mul (h3.mul h4)).div
      analyticOnNhd_const fun _ _ ↦ hden_ne x hx)
  have hF_ana (x : ℝ) (hx : 0 < x) : AnalyticOnNhd ℂ (fun z ↦ F z x) U :=
    ((hpoly_ana m x).mul (hpoly_ana n x)).mul (hW_ana x hx)
  have hF_meas (z : ℂ) (hz : z ∈ U) :
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := by
    have hp1 : 0 < ((u : ℂ) + z).re := by simpa using (hu_pos z hz).1
    have hp2 : 0 < ((u : ℂ) - z).re := by simpa using (hu_pos z hz).2
    have hcont_W : ContinuousOn (W z) (Set.Ioi (0 : ℝ)) := fun x (hx : 0 < x) ↦ by
      have hγp (w : ℂ) (hw : 0 < w.re) :
          ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_add_mul_I hw 1 x
      have hγm (w : ℂ) (hw : 0 < w.re) :
          ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w - Complex.I * (t : ℂ))) x := by
        simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul_I hw (-1) x
      have h2p : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_two_I_mul two_ne_zero hx.ne'
      have h2m : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (-2 * Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_two_I_mul (s := -2) (by norm_num) hx.ne'
      simp only [W, Fin.prod_univ_three, g]
      exact (((((hγp _ (by simpa using hp)).mul (hγm _ (by simpa using hp))).mul
        ((hγp _ hp1).mul (hγm _ hp1))).mul ((hγp _ hp2).mul (hγm _ hp2))).div
        (h2p.mul h2m) (hden_ne x hx)).continuousWithinAt
    exact ((((continuous_eval_sq_ofReal _).continuousOn.mul
      (continuous_eval_sq_ofReal _).continuousOn).mul hcont_W).aestronglyMeasurable
      measurableSet_Ioi)
  have hF_bound (w : ℂ) (hw : w ∈ U) : ∃ r > 0, ∃ bound : ℝ → ℝ,
      Metric.closedBall w r ⊆ U ∧ IntegrableOn bound (Set.Ioi 0) volume ∧
      ∀ z ∈ Metric.closedBall w r, ∀ x : ℝ, 0 < x → ‖F z x‖ ≤ bound x := by
    change |w.re| < u at hw
    let r : ℝ := (u - |w.re|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hw)
    have hre_cb (z : ℂ) (hz : z ∈ Metric.closedBall w r) : |z.re| ≤ |w.re| + r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - w.re| ≤ r := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - w)).trans hz
      have htri := abs_add_le (z.re - w.re) w.re
      rw [show (z.re - w.re) + w.re = z.re by ring] at htri; linarith
    have hcl : Metric.closedBall w r ⊆ U := fun z hz ↦ by
      change |z.re| < u; have := hre_cb z hz; dsimp only [r] at *; linarith
    let δ : ℝ := min p r; let M : ℝ := max p (u + ‖w‖ + r)
    have hδ : 0 < δ := lt_min hp hr
    have hM : 0 ≤ M := le_max_of_le_left hp.le
    obtain ⟨Cm, _, hPm⟩ := exists_cdhPoly_uniform_bound hM m
    obtain ⟨Cn, _, hPn⟩ := exists_cdhPoly_uniform_bound hM n
    have hg : ∀ i, ∀ z ∈ Metric.closedBall w r, δ ≤ (g i z).re ∧ ‖g i z‖ ≤ M := fun i z hz ↦ by
      have hre_ge : r ≤ u - |z.re| := by have := hre_cb z hz; dsimp only [r] at *; linarith
      have hre_b := abs_le.mp (le_refl |z.re|)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖w‖ + r := by
        have htri := norm_add_le (z - w) w
        rw [show (z - w) + w = z by ring] at htri; linarith
      have hM_ge : u + (‖w‖ + r) ≤ M := by dsimp only [M]; linarith [le_max_right p (u + ‖w‖ + r)]
      fin_cases i
      · exact ⟨(min_le_left p r).trans (by simp [g]),
          (by simp [abs_of_pos hp] : ‖(p : ℂ)‖ = p).symm ▸ le_max_left p _⟩
      · exact ⟨(min_le_right p r).trans (by simp [g]; linarith [hre_b.1]),
          ((norm_add_le (u : ℂ) z).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg hu.le]; linarith)).trans hM_ge⟩
      · exact ⟨(min_le_right p r).trans (by simp [g]; linarith [hre_b.2]),
          ((norm_sub_le (u : ℂ) z).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg hu.le]; linarith)).trans hM_ge⟩
    obtain ⟨Cw, _, P, hWbd⟩ := exists_holomorphic_gamma_weight_bound (k := 3) (le_refl 3) hδ g hg
    refine ⟨r, hr, fun x ↦ (Cm * Cn * Cw) * ((1 + x) ^ (2 * m + 2 * n + P) *
        Real.exp (-Real.pi * x)), hcl,
      (integrableOn_Ioi_one_add_pow_mul_exp_neg Real.pi_pos _).const_mul _, fun z hz x hx ↦ ?_⟩
    have hmz := hPm (p : ℂ) ((u : ℂ) + z) ((u : ℂ) - z) (hg 0 z hz).2 (hg 1 z hz).2
      (hg 2 z hz).2 x hx.le
    have hnz := hPn (p : ℂ) ((u : ℂ) + z) ((u : ℂ) - z) (hg 0 z hz).2 (hg 1 z hz).2
      (hg 2 z hz).2 x hx.le
    have hwz := hWbd z hz x hx
    rw [norm_mul, norm_mul]
    calc _ ≤ (Cm * (1 + x) ^ (2 * m)) * (Cn * (1 + x) ^ (2 * n)) *
            (Cw * (1 + x) ^ P * Real.exp (-Real.pi * x)) := by gcongr
      _ = _ := by dsimp only; rw [pow_add, pow_add]; ring
  have hLHS_ana := analyticOnNhd_setIntegral_Ioi_of_dominated hU_open hF_ana hF_meas hF_bound
  have hG_ana : AnalyticOnNhd ℂ G U := by
    by_cases heq : m = n
    · simp only [G, heq, ↓reduceIte]
      have h1 := analyticOnNhd_gamma_comp (fun z ↦ (n : ℂ) + (p : ℂ) + ((u : ℂ) + z))
        (fun z hz ↦ by
          simpa using by linarith [(hu_pos z hz).1, hp, Nat.cast_nonneg (α := ℝ) n])
        (analyticOnNhd_const.add (analyticOnNhd_const.add analyticOnNhd_id))
      have h2 := analyticOnNhd_gamma_comp (fun z ↦ (n : ℂ) + (p : ℂ) + ((u : ℂ) - z))
        (fun z hz ↦ by
          simpa using by linarith [(hu_pos z hz).2, hp, Nat.cast_nonneg (α := ℝ) n])
        (analyticOnNhd_const.add (analyticOnNhd_const.sub analyticOnNhd_id))
      have h3 := analyticOnNhd_gamma_comp (fun z ↦ (n : ℂ) + ((u : ℂ) + z) + ((u : ℂ) - z))
        (fun z hz ↦ by
          simpa using by
            linarith [(hu_pos z hz).1, (hu_pos z hz).2, Nat.cast_nonneg (α := ℝ) n])
        ((analyticOnNhd_const.add (analyticOnNhd_const.add analyticOnNhd_id)).add
          (analyticOnNhd_const.sub analyticOnNhd_id))
      exact ((analyticOnNhd_const.mul h1).mul h2).mul h3
    · simp only [G, heq, ↓reduceIte]; exact analyticOnNhd_const
  have hreal_eq (t : ℝ) (ht : |t| < u) : (∫ x in Set.Ioi (0 : ℝ), F (t : ℂ) x) = G (t : ℂ) := by
    have hut1 : 0 < u + t := by linarith [(abs_lt.mp ht).1]
    have hut2 : 0 < u - t := by linarith [(abs_lt.mp ht).2]
    have hconj_t : IsConjPairMultiset ({(p : ℂ), ((u + t : ℝ) : ℂ), ((u - t : ℝ) : ℂ)} :
        Multiset ℂ) := by
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
        isConjPairMultiset_of_real_pos (s := {p, u + t, u - t}) fun r hr ↦ by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> assumption
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), F (t : ℂ) x =
        ∫ x in Set.Ioi (0 : ℝ),
          (continuousDualHahnPoly (p : ℂ) ((u + t : ℝ) : ℂ) ((u - t : ℝ) : ℂ) m).eval
              ((x : ℂ) ^ 2) *
            (continuousDualHahnPoly (p : ℂ) ((u + t : ℝ) : ℂ) ((u - t : ℝ) : ℂ) n).eval
              ((x : ℂ) ^ 2) *
            (cdhRawWeight (p : ℂ) ((u + t : ℝ) : ℂ) ((u - t : ℝ) : ℂ) x : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [F, W, Fin.prod_univ_three, g]
      rw [cdhRawWeight_eq_holomorphic_of_conj hconj_t x]; push_cast; ring
    rw [hcongr, integral_Ioi_cdhPoly_mul_ofReal hp hut1 hut2 m n]
    dsimp only [G]; split_ifs <;> push_cast <;> rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (∫ x in Set.Ioi (0 : ℝ), F z x) = G z := by
    rw [Filter.Frequently]; intro hs
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let t : ℝ := min (u / 2) (δ / 2)
    have ht : 0 < t := lt_min (half_pos hu) (half_pos hδ)
    refine hmem ⟨?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩ (hreal_eq t ?_)
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [abs_of_pos ht]; exact (min_le_left _ _).trans_lt (half_lt_self hu)
  have hmain := (hLHS_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conv.isPreconnected
    (show (0 : ℂ) ∈ U by simpa [U] using hu) hfreq) (show z₀ ∈ U from hz₀)
  simp only [F, W, Fin.prod_univ_three, g] at hmain
  dsimp only [G] at hmain; simpa only [mul_assoc] using hmain

private lemma integral_Ioi_cdhPoly_mul_conj {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight a b c x : ℂ) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma ((n : ℂ) + a + b) *
          Complex.Gamma ((n : ℂ) + a + c) * Complex.Gamma ((n : ℂ) + b + c)
      else 0 := by
  obtain ⟨hre, hmap⟩ := (isConjPairMultiset_iff _).mp hconj
  obtain ⟨p, u, z₀, hp, hu, hz₀, _, htriple⟩ := Hypergeometric.exists_conj_pair_triple
    (hre a (by simp)) (hre b (by simp)) (hre c (by simp)) hmap
  have hconj' : IsConjPairMultiset ({(p : ℂ), (u : ℂ) + z₀, (u : ℂ) - z₀} : Multiset ℂ) := by
    rwa [← htriple]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight a b c x : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly (p : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) n).eval ((x : ℂ) ^ 2) *
          ((Complex.Gamma ((p : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((p : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) - Complex.I * (x : ℂ))) /
            (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
              Complex.Gamma (-2 * Complex.I * (x : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [cdhPoly_of_multiset_eq htriple m, cdhPoly_of_multiset_eq htriple n,
      cdhRawWeight_of_multiset_eq htriple x, cdhRawWeight_eq_holomorphic_of_conj hconj' x]
  have hsymm := eq_of_symm_triple
    (fun x y z ↦ Complex.Gamma ((n : ℂ) + x + y) * Complex.Gamma ((n : ℂ) + x + z) *
      Complex.Gamma ((n : ℂ) + y + z))
    (fun x y z ↦ by rw [show (n : ℂ) + z + y = (n : ℂ) + y + z by ring]; ring)
    (fun x y z ↦ by
      rw [show (n : ℂ) + z + y = (n : ℂ) + y + z by ring,
        show (n : ℂ) + z + x = (n : ℂ) + x + z by ring,
        show (n : ℂ) + y + x = (n : ℂ) + x + y by ring]; ring) htriple
  rw [hcongr, cdh_orth_pair_analytic hp hu z₀ hz₀ m n]
  split_ifs
  · linear_combination ((2 * Real.pi : ℂ) * (n ! : ℂ)) * hsymm.symm
  · rfl

/-- Orthogonality of continuous dual Hahn polynomials for distinct degrees under conjugate-pair
parameters (`Koekoek–Lesky–Swarttouw (9.3.2)`). -/
theorem integral_Ioi_cdhPoly_mul_of_ne {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight a b c x : ℂ) = 0 := by
  simp only [integral_Ioi_cdhPoly_mul_conj hconj m n, hmn, ↓reduceIte]

/-- Diagonal $L^2$ orthogonality norm of continuous dual Hahn polynomials under conjugate-pair
parameters (`Koekoek–Lesky–Swarttouw (9.3.2)`). -/
theorem integral_Ioi_cdhPoly_sq {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (cdhRawWeight a b c x : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
        Complex.Gamma ((n : ℂ) + a + b) *
        Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + b + c) := by
  simp only [integral_Ioi_cdhPoly_mul_conj hconj n n, ↓reduceIte]

/-- Norm-squared integral of `S_n(x^2; a, b, c)` against `cdhRawWeight a b c x` on `(0, ∞)`. -/
theorem integral_Ioi_norm_cdhPoly_sq {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (n : ℕ) :
    ((∫ x in Set.Ioi (0 : ℝ),
        ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
          cdhRawWeight a b c x : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
        Complex.Gamma ((n : ℂ) + a + b) *
        Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + b + c) := by
  have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ ↦ ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
      cdhRawWeight a b c x)).symm
  simp only [RCLike.ofReal_eq_complex_ofReal] at hof
  have heq : (fun x : ℝ ↦ ((‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
        cdhRawWeight a b c x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
        (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) * (cdhRawWeight a b c x : ℂ) := by
    ext x
    have hconj_s := conj_eval_cdhPoly_ofReal hconj n (x ^ 2)
    have hsq : ((‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 : ℝ) : ℂ) =
        (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      push_cast at hconj_s ⊢; rw [hconj_s]
    rw [Complex.ofReal_mul, hsq]
  rw [hof, heq, integral_Ioi_cdhPoly_sq hconj n]

private lemma measurable_ofReal_cdhRawWeight {a b c : ℂ} (hconj : IsConjPairMultiset {a, b, c}) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (cdhRawWeight a b c x)) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  exact ENNReal.measurable_ofReal.comp
    (measurable_cdhRawWeight (hre a (by simp)) (hre b (by simp)) (hre c (by simp)))

/-- Orthogonality of `S_m(x^2; a, b, c)` and `S_n(x^2; a, b, c)` with respect to the weighted
measure on `(0, ∞)` with density `cdhRawWeight a b c`. -/
theorem integral_withDensity_cdhPoly_mul {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (m n : ℕ) :
    ∫ x : ℝ,
        (continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) *
          Complex.Gamma ((n : ℂ) + a + b) *
          Complex.Gamma ((n : ℂ) + a + c) *
          Complex.Gamma ((n : ℂ) + b + c)
      else 0 := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_cdhRawWeight hconj)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (cdhRawWeight a b c x)).toReal •
        ((continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
          (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2))) =
      fun x : ℝ ↦ (continuousDualHahnPoly a b c m).eval ((x : ℂ) ^ 2) *
        (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2) * (cdhRawWeight a b c x : ℂ) := by
    ext x; rw [ENNReal.toReal_ofReal (cdhRawWeight_nonneg _ _ _ _), Complex.real_smul]; ring
  rw [heq]
  split_ifs with hmn
  · subst hmn; exact integral_Ioi_cdhPoly_sq hconj m
  · exact integral_Ioi_cdhPoly_mul_of_ne hconj hmn

/-- Norm-squared integral of `S_n(x^2; a, b, c)` with respect to the weighted measure
`(volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))`. -/
theorem integral_withDensity_norm_cdhPoly_sq {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) (n : ℕ) :
    ∫ x : ℝ, ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) =
      2 * Real.pi * (n ! : ℝ) *
        ‖Complex.Gamma ((n : ℂ) + a + b) *
          Complex.Gamma ((n : ℂ) + a + c) *
          Complex.Gamma ((n : ℂ) + b + c)‖ := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_cdhRawWeight hconj)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (cdhRawWeight a b c x)).toReal •
        ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2) =
      fun x : ℝ ↦ ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
        cdhRawWeight a b c x := by
    ext x; rw [ENNReal.toReal_ofReal (cdhRawWeight_nonneg _ _ _ _), smul_eq_mul, mul_comm]
  rw [heq]
  have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2 * cdhRawWeight a b c x :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (cdhRawWeight_nonneg _ _ _ _)
  have hnorm := congrArg norm (integral_Ioi_norm_cdhPoly_sq hconj n)
  rw [Complex.norm_real, Real.norm_of_nonneg hnn] at hnorm
  rw [hnorm]
  simp only [mul_assoc, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]

/-! ### 4. Weighted $L^2$ Growth Bound and Generating-Function $L^2$ Summability -/

/-- Weighted $L^2$ factorial-power bound for `S_n(x^2; a, b, c)`: for conjugate-pair parameters,
there exist `K > 0` and `σ > 0` independent of `n` such that
`∫ ‖S_n(x^2; a, b, c)‖^2 dμ ≤ (K * (n!)^2 * (1 + n)^σ)^2`. -/
theorem exists_cdh_l2_bound {a b c : ℂ} (hconj : IsConjPairMultiset {a, b, c}) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ n : ℕ,
      ∫ x : ℝ, ‖(continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) ≤
        (K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ) ^ 2 := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have hab : 0 < (a + b).re := by simp; linarith [hre a (by simp), hre b (by simp)]
  have hac : 0 < (a + c).re := by simp; linarith [hre a (by simp), hre c (by simp)]
  have hbc : 0 < (b + c).re := by simp; linarith [hre b (by simp), hre c (by simp)]
  let C₀ : ℝ := 2 * Real.pi * (‖Complex.Gamma (a + b)‖ * ‖Complex.Gamma (a + c)‖ *
    ‖Complex.Gamma (b + c)‖)
  let K : ℝ := Real.sqrt (max C₀ 1)
  let σ : ℝ := (‖a + b‖ + ‖a + c‖ + ‖b + c‖ + 1) / 2
  refine ⟨K, σ, Real.sqrt_pos.mpr (by positivity), by positivity, fun n ↦ ?_⟩
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hγ_le (u : ℂ) (hu : 0 < u.re) :
      ‖Complex.Gamma ((n : ℂ) + u)‖ ≤ ‖Complex.Gamma u‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖u‖ := by
    rw [add_comm (n : ℂ) u, Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer
      (fun m _ h0 ↦ by have h := congrArg Complex.re h0; simp at h
                       linarith [Nat.cast_nonneg (α := ℝ) m]), norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Hypergeometric.norm_ascPochhammer_le u n) (norm_nonneg _)
  rw [integral_withDensity_norm_cdhPoly_sq hconj n, norm_mul, norm_mul]
  have hK2 : C₀ ≤ K ^ 2 := (le_max_left C₀ 1).trans_eq (Real.sq_sqrt (by positivity)).symm
  have hσ2 : ‖a + b‖ + ‖a + c‖ + ‖b + c‖ ≤ 2 * σ := by dsimp only [σ]; linarith
  calc 2 * Real.pi * (n ! : ℝ) *
        (‖Complex.Gamma ((n : ℂ) + a + b)‖ * ‖Complex.Gamma ((n : ℂ) + a + c)‖ *
          ‖Complex.Gamma ((n : ℂ) + b + c)‖)
      ≤ 2 * Real.pi * (n ! : ℝ) *
          ((‖Complex.Gamma (a + b)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + b‖) *
           (‖Complex.Gamma (a + c)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + c‖) *
           (‖Complex.Gamma (b + c)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖b + c‖)) := by
          gcongr
          · simpa only [add_assoc] using hγ_le (a + b) hab
          · simpa only [add_assoc] using hγ_le (a + c) hac
          · simpa only [add_assoc] using hγ_le (b + c) hbc
    _ = C₀ * (n ! : ℝ) ^ 4 * (1 + (n : ℝ)) ^ (‖a + b‖ + ‖a + c‖ + ‖b + c‖) := by
          rw [Real.rpow_add h1n, Real.rpow_add h1n]; dsimp only [C₀]; ring
    _ ≤ K ^ 2 * (n ! : ℝ) ^ 4 * (1 + (n : ℝ)) ^ (2 * σ) := by
          have hrp : (1 + (n : ℝ)) ^ (‖a + b‖ + ‖a + c‖ + ‖b + c‖) ≤
              (1 + (n : ℝ)) ^ (2 * σ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hσ2
          gcongr
    _ = (K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((1 + (n : ℝ)) ^ σ) 2,
            ← Real.rpow_mul h1n.le, mul_comm σ]; norm_num

private lemma exists_ordinaryHypergeometric_add_nat_bound {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    {v : ℂ} (hv : 0 < v.re) (u γ : ℂ) :
    ∃ M ≥ 0, ∀ k : ℕ, ‖ordinaryHypergeometric u (γ + (k : ℂ)) ((k : ℂ) + v) ρ‖ ≤ M := by
  let Kv := max (v.re⁻¹) 1
  have hmaj : Summable (fun m : ℕ ↦ Kv * ((1 + (m : ℝ)) ^ (1 + ‖γ‖ + ‖u‖) * ‖ρ‖ ^ m)) :=
    (Hypergeometric.summable_one_add_nat_rpow_mul_pow (1 + ‖γ‖ + ‖u‖) hρ).mul_left Kv
  refine ⟨∑' m : ℕ, Kv * ((1 + (m : ℝ)) ^ (1 + ‖γ‖ + ‖u‖) * ‖ρ‖ ^ m),
    tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
  refine (hasSum_ordinaryHypergeometric u (γ + (k : ℂ)) ((k : ℂ) + v) hρ).norm_le_of_bounded
    hmaj.hasSum fun m ↦ ?_
  have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hu := Hypergeometric.norm_ascPochhammer_div_factorial_le u m
  have hdiv := Hypergeometric.norm_ascPochhammer_add_div_le hv γ k m
  rw [show ordinaryHypergeometricCoefficient u (γ + (k : ℂ)) ((k : ℂ) + v) m * ρ ^ m =
      ((ascPochhammer ℂ m).eval u / (m ! : ℂ)) *
        ((ascPochhammer ℂ m).eval ((k : ℂ) + γ) /
          (ascPochhammer ℂ m).eval ((k : ℂ) + v)) * ρ ^ m by
      simp only [ordinaryHypergeometricCoefficient, show (k : ℂ) + γ = γ + (k : ℂ) by ring]; ring,
    norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  calc _ ≤ (1 + (m : ℝ)) ^ ‖u‖ * (Kv * (1 + (m : ℝ)) ^ (1 + ‖γ‖)) * ‖ρ‖ ^ m := by gcongr
    _ = Kv * (((1 + (m : ℝ)) ^ (1 + ‖γ‖) * (1 + (m : ℝ)) ^ ‖u‖) * ‖ρ‖ ^ m) := by ring
    _ = _ := by rw [← Real.rpow_add h1m]

/-- Weighted $\ell^1$-$L^2$ summability for the first generalized CDH generating function. -/
theorem summable_cdh_genFun_one_l2 {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b d f : ℂ}
    (hab : 0 < (a + b).re) (hadf : IsConjPairMultiset {a, d, f}) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ, ‖(continuousDualHahnPoly a d f k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (cdhRawWeight a d f x))) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖ρ ^ k / ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ)) *
          ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) ρ‖ * s k) := by
  obtain ⟨K, σ, hK, _, hbd⟩ := exists_cdh_l2_bound hadf
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ
  obtain ⟨M_hg, hM_hg, hhg_bd⟩ :=
    exists_ordinaryHypergeometric_add_nat_bound hρ hab (b - f) (a + d)
  let K₁ := max 1 ((a + b).re⁻¹)
  refine ⟨s, fun k ↦ by positivity, hbd, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (σ + 1) hρ).mul_left
      (K * K₁ * M_hg))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hinv := Hypergeometric.inv_norm_ascPochhammer_le hab k
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hhg_k : ‖ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) ρ‖ ≤ M_hg := by
    simpa only [add_assoc, add_comm (k : ℂ) (a + d)] using hhg_bd k
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_eq_mul_inv, mul_inv]
  calc _ ≤ ‖ρ‖ ^ k * ((K₁ * (1 + (k : ℝ)) / (k ! : ℝ)) * (k ! : ℝ)⁻¹) * M_hg *
          (K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ) := by gcongr
    _ = (K * K₁ * M_hg) * (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 : ℝ)) * ‖ρ‖ ^ k) := by
          rw [Real.rpow_one]; field_simp [hk_ne]
    _ = _ := by rw [← Real.rpow_add h1k]

/-- Weighted $\ell^1$-$L^2$ summability for the second generalized CDH generating function. -/
theorem summable_cdh_genFun_two_l2 (ρ : ℂ) {a b c d : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (habd : IsConjPairMultiset {a, b, d}) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ, ‖(continuousDualHahnPoly a b d k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (cdhRawWeight a b d x))) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖ρ ^ k / ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) *
            (k ! : ℂ)) * Complex.kummerM (c - d) ((k : ℂ) + a + c) ρ‖ * s k) := by
  obtain ⟨K, σ, hK, _, hbd⟩ := exists_cdh_l2_bound habd
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ
  let Kb := max 1 ((a + b).re⁻¹); let Kc := max 1 ((a + c).re⁻¹)
  have hkm_maj : Summable (fun m : ℕ ↦
      Kc * ((1 + (m : ℝ)) ^ (1 + ‖c - d‖) * ‖ρ‖ ^ m / (m ! : ℝ))) :=
    (Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (1 + ‖c - d‖)
      (norm_nonneg ρ)).mul_left Kc
  let M_km := ∑' m : ℕ, Kc * ((1 + (m : ℝ)) ^ (1 + ‖c - d‖) * ‖ρ‖ ^ m / (m ! : ℝ))
  have hM_km : 0 ≤ M_km := tsum_nonneg fun _ ↦ by positivity
  have hkm_bd (k : ℕ) : ‖Complex.kummerM (c - d) ((k : ℂ) + a + c) ρ‖ ≤ M_km := by
    have hkac_ge : (a + c).re ≤ ((k : ℂ) + a + c).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkac : 0 < ((k : ℂ) + a + c).re := hac.trans_le hkac_ge
    have hnr : ∀ m : ℕ, (k : ℂ) + a + c + (m : ℂ) ≠ 0 := fun m h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    refine (Complex.hasSum_kummerM (c - d) hnr ρ).norm_le_of_bounded hkm_maj.hasSum fun m ↦ ?_
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have hnum := Hypergeometric.norm_ascPochhammer_le (c - d) m
    have hden := Hypergeometric.inv_norm_ascPochhammer_le hkac m
    have hmax : max 1 (((k : ℂ) + a + c).re⁻¹) ≤ Kc :=
      max_le (le_max_left 1 _) ((inv_anti₀ hac hkac_ge).trans (le_max_right 1 _))
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, div_eq_mul_inv, mul_inv]
    calc _ ≤ ((m ! : ℝ) * (1 + (m : ℝ)) ^ ‖c - d‖) *
            ((Kc * (1 + (m : ℝ)) / (m ! : ℝ)) * (m ! : ℝ)⁻¹) * ‖ρ‖ ^ m := by
          gcongr; exact hden.trans (by gcongr)
      _ = Kc * (((1 + (m : ℝ)) ^ (1 : ℝ) * (1 + (m : ℝ)) ^ ‖c - d‖) * ‖ρ‖ ^ m / (m ! : ℝ)) := by
          rw [Real.rpow_one]; field_simp [hm_ne]
      _ = _ := by rw [← Real.rpow_add h1m]
  refine ⟨s, fun k ↦ by positivity, hbd, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (σ + 2)
      (norm_nonneg ρ)).mul_left (K * Kb * Kc * M_km))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hb_inv := Hypergeometric.inv_norm_ascPochhammer_le hab k
  have hc_inv := Hypergeometric.inv_norm_ascPochhammer_le hac k
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, div_eq_mul_inv,
    mul_inv, mul_inv]
  calc _ ≤ ‖ρ‖ ^ k * ((Kb * (1 + (k : ℝ)) / (k ! : ℝ)) *
          (Kc * (1 + (k : ℝ)) / (k ! : ℝ)) * (k ! : ℝ)⁻¹) * M_km *
          (K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ) := by gcongr; exact hkm_bd k
    _ = (K * Kb * Kc * M_km) *
          (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (2 : ℝ)) * ‖ρ‖ ^ k / (k ! : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hk_ne]
    _ = _ := by rw [← Real.rpow_add h1k]

/-- Weighted $\ell^1$-$L^2$ summability for the third generalized CDH generating function. -/
theorem summable_cdh_genFun_three_l2 {ρ : ℂ} (hρ : ‖ρ‖ < 1) (γ : ℂ) {a b c d : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (habd : IsConjPairMultiset {a, b, d}) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ, ‖(continuousDualHahnPoly a b d k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (cdhRawWeight a b d x))) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(ascPochhammer ℂ k).eval γ * ρ ^ k /
            ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) ρ‖ * s k) := by
  obtain ⟨K, σ, hK, _, hbd⟩ := exists_cdh_l2_bound habd
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ
  obtain ⟨M_hg, hM_hg, hhg_bd⟩ := exists_ordinaryHypergeometric_add_nat_bound hρ hac (c - d) γ
  let Kb := max 1 ((a + b).re⁻¹); let Kc := max 1 ((a + c).re⁻¹)
  refine ⟨s, fun k ↦ by positivity, hbd, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (σ + 2 + ‖γ‖) hρ).mul_left
      (K * Kb * Kc * M_hg))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hγ_le := Hypergeometric.norm_ascPochhammer_le γ k
  have hb_inv := Hypergeometric.inv_norm_ascPochhammer_le hab k
  have hc_inv := Hypergeometric.inv_norm_ascPochhammer_le hac k
  have hhg_k : ‖ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) ρ‖ ≤ M_hg := by
    simpa only [add_assoc] using hhg_bd k
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    div_eq_mul_inv, mul_inv, mul_inv]
  calc _ ≤ ((k ! : ℝ) * (1 + (k : ℝ)) ^ ‖γ‖) * ‖ρ‖ ^ k *
          ((Kb * (1 + (k : ℝ)) / (k ! : ℝ)) *
            (Kc * (1 + (k : ℝ)) / (k ! : ℝ)) * (k ! : ℝ)⁻¹) * M_hg *
          (K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ) := by gcongr
    _ = (K * Kb * Kc * M_hg) *
          (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (2 : ℝ) * (1 + (k : ℝ)) ^ ‖γ‖) * ‖ρ‖ ^ k) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hk_ne]
    _ = _ := by rw [← Real.rpow_add h1k, ← Real.rpow_add h1k]

end Papers.arxiv_1405_1918

end
