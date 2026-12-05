module

/- Source paper attribution (adapted work):
   Adapted from: José A. Carrillo, Alina Chertock, Yanghong Huang,
   "A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure",
   arXiv:1402.4252v2, https://arxiv.org/abs/1402.4252, DOI 10.4208/cicp.160214.010814a.
   Copyright (c) 2014 José A. Carrillo, Alina Chertock, Yanghong Huang (retained under CC BY 3.0),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Sections 5-6 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Two-Dimensional Gradient-Flow Examples and Annular Potential Formulas

This module formalizes the two-dimensional kernels, initial densities, and exact stationary
states from Subsection 3.4 of Carrillo, Chertock, and Huang (`arXiv:1402.4252v2`), together with
the underlying 2D logarithmic angular (Jensen) integral and radial-polar convolution formulas on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Elementary Jensen angular integral:
  - `Papers.arxiv_1402_4252.jensenLogIntegral_doubling`
  - `Papers.arxiv_1402_4252.jensenLogIntegral_eq_zero`
  - `Papers.arxiv_1402_4252.jensenLogIntegral_neg_pi_pi`
  - `Papers.arxiv_1402_4252.intervalIntegral_log_norm_sub_circle_axis`
  - `Papers.arxiv_1402_4252.intervalIntegral_log_norm_sub_circle`
* Kernels, annular densities, and exact convolutions:
  - `Papers.arxiv_1402_4252.quadLogKernel2D`
  - `Papers.arxiv_1402_4252.annularDensity2D`
  - `Papers.arxiv_1402_4252.integrable_annularDensity2D`
  - `Papers.arxiv_1402_4252.integrable_quadLogKernel2D_mul_annularDensity2D`
  - `Papers.arxiv_1402_4252.integral_annularDensity2D`
  - `Papers.arxiv_1402_4252.quadConvolution_annularDensity2D`
  - `Papers.arxiv_1402_4252.negLogConvolution_annularDensity2D`
  - `Papers.arxiv_1402_4252.quadLogConvolution_annularDensity2D`
  - `Papers.arxiv_1402_4252.annularMillPotential_eq`
* Two-dimensional simulation examples:
  - `Papers.arxiv_1402_4252.negGaussianKernel2D`,
    `Papers.arxiv_1402_4252.negGaussianKernel2D_neg`,
    `Papers.arxiv_1402_4252.integral_abs_negGaussianKernel2D`,
    `Papers.arxiv_1402_4252.squareInitialDensity2D`,
    `Papers.arxiv_1402_4252.integral_squareInitialDensity2D`
  - `Papers.arxiv_1402_4252.unitDiskSteadyState2D`,
    `Papers.arxiv_1402_4252.integral_unitDiskSteadyState2D`,
    `Papers.arxiv_1402_4252.quadLogConvolution_unitDiskSteadyState2D`
  - `Papers.arxiv_1402_4252.repairedMillDensity`,
    `Papers.arxiv_1402_4252.integral_repairedMillDensity`,
    `Papers.arxiv_1402_4252.repairedMill_stationary`

## Source correspondence

* `arxiv_preprint.tex`, Subsection 3.4:
  - Example 8: `negGaussianKernel2D`, `squareInitialDensity2D`,
    `integral_abs_negGaussianKernel2D`, `integral_squareInitialDensity2D`.
  - Example 9: `quadLogKernel2D`, `unitDiskSteadyState2D`,
    `integral_unitDiskSteadyState2D`, `quadLogConvolution_unitDiskSteadyState2D`.
  - Example 10: `annularDensity2D`, `annularMillPotential_eq`,
    `repairedMillDensity`, `integral_repairedMillDensity`, `repairedMill_stationary`.

## Formalization notes

* In Example 10 of `arXiv:1402.4252v2`, the steady-state parameters for the quadratic-logarithmic
  kernel with logarithmic confinement `-(\alpha / \beta) \log |x|` are stated as density
  `\rho_\infty = 2`, inner radius `R_0 = \sqrt{\alpha / \beta}`, and outer radius
  `R_1 = \sqrt{\alpha / \beta + M / (2\pi)}`. Evaluating the exact annular chemical potential via
  `annularMillPotential_eq` shows that stationarity for general mass `M > 0` instead requires
  density `M / \pi`, `R_0 = \sqrt{\alpha / (M \beta)}`, and `R_1 = \sqrt{\alpha / (M \beta) + 1}`
  (`repairedMillDensity`, `repairedMill_stationary`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1402_4252

open Complex MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

/-! ### 1. Elementary Jensen Angular Integral -/

section JensenIntegral

private lemma one_sub_two_mul_cos_add_sq_pos {a : ℝ} (ha : |a| < 1) (φ : ℝ) :
    0 < 1 - 2 * a * Real.cos φ + a ^ 2 := by
  have hcos : a * Real.cos φ ≤ |a| := by
    have h1 : |a * Real.cos φ| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one φ)
    exact (le_abs_self _).trans h1
  have hsq : 0 < (1 - |a|) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha)
  nlinarith [sq_abs a]

private lemma jensenIntegrand_continuous {a : ℝ} (ha : |a| < 1) :
    Continuous (fun φ : ℝ ↦ Real.log (1 - 2 * a * Real.cos φ + a ^ 2)) :=
  (by fun_prop : Continuous fun φ : ℝ ↦ 1 - 2 * a * Real.cos φ + a ^ 2).log
    fun φ ↦ (one_sub_two_mul_cos_add_sq_pos ha φ).ne'

private lemma jensenIntegrand_periodic (a : ℝ) :
    Function.Periodic (fun φ : ℝ ↦ Real.log (1 - 2 * a * Real.cos φ + a ^ 2)) (2 * π) := by
  intro φ
  simp [Real.cos_add_two_pi]

private lemma jensenLogIntegral_neg_param {a : ℝ} :
    ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * (-a) * Real.cos φ + (-a) ^ 2) =
      ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2) := by
  let f : ℝ → ℝ := fun φ ↦ Real.log (1 - 2 * a * Real.cos φ + a ^ 2)
  have hshift :
      (fun φ : ℝ ↦ Real.log (1 - 2 * (-a) * Real.cos φ + (-a) ^ 2)) = fun φ ↦ f (φ + π) := by
    ext φ
    simp only [f, Real.cos_add_pi, neg_sq]
    ring_nf
  rw [hshift, intervalIntegral.integral_comp_add_right f π, zero_add]
  have hper := (jensenIntegrand_periodic a).intervalIntegral_add_eq π 0
  rw [zero_add] at hper
  have hpi : π + 2 * π = 2 * π + π := by ring
  rw [← hpi]
  exact hper

/-- **Doubling identity for the Jensen angular integral**: for `|a| < 1`,
`I(a) = (1 / 2) * I(a ^ 2)`, where
`I(a) = ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2)`. -/
theorem jensenLogIntegral_doubling {a : ℝ} (ha : |a| < 1) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2) =
      (1 / 2 : ℝ) *
        ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a ^ 2 * Real.cos φ + (a ^ 2) ^ 2) := by
  have ha_neg : |-a| < 1 := by simpa [abs_neg] using ha
  have hint_pos : IntervalIntegrable
      (fun φ : ℝ ↦ Real.log (1 - 2 * a * Real.cos φ + a ^ 2)) volume 0 (2 * π) :=
    (jensenIntegrand_continuous ha).intervalIntegrable 0 (2 * π)
  have hint_neg : IntervalIntegrable
      (fun φ : ℝ ↦ Real.log (1 - 2 * (-a) * Real.cos φ + (-a) ^ 2)) volume 0 (2 * π) :=
    (jensenIntegrand_continuous ha_neg).intervalIntegrable 0 (2 * π)
  have hsum :
      (∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2)) +
          ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * (-a) * Real.cos φ + (-a) ^ 2) =
        ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a ^ 2 * Real.cos (2 * φ) + (a ^ 2) ^ 2) := by
    rw [← intervalIntegral.integral_add hint_pos hint_neg]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hp := one_sub_two_mul_cos_add_sq_pos ha φ
    have hq := one_sub_two_mul_cos_add_sq_pos ha_neg φ
    rw [← Real.log_mul hp.ne' hq.ne']
    congr 1
    rw [Real.cos_two_mul]
    ring
  have hdouble :
      ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a ^ 2 * Real.cos (2 * φ) + (a ^ 2) ^ 2) =
        ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a ^ 2 * Real.cos φ + (a ^ 2) ^ 2) := by
    let g : ℝ → ℝ := fun u ↦ Real.log (1 - 2 * a ^ 2 * Real.cos u + (a ^ 2) ^ 2)
    have ha2 : |a ^ 2| < 1 := by
      rw [abs_pow]
      nlinarith [sq_abs a, abs_nonneg a]
    have hg_cont := jensenIntegrand_continuous ha2
    have hcomp := intervalIntegral.integral_comp_mul_left g (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := 0) (b := 2 * π)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have h4pi : (2 : ℝ) * (2 * π) = 4 * π := by ring
    have hsplit : ∫ u in (0 : ℝ)..(4 * π), g u =
        (∫ u in (0 : ℝ)..(2 * π), g u) + ∫ u in (2 * π)..(4 * π), g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (2 * π))
        (hg_cont.intervalIntegrable (2 * π) (4 * π))).symm
    have hper : ∫ u in (2 * π)..(4 * π), g u = ∫ u in (0 : ℝ)..(2 * π), g u := by
      have h := (jensenIntegrand_periodic (a ^ 2)).intervalIntegral_add_eq (2 * π) 0
      rw [zero_add, show (2 * π + 2 * π : ℝ) = 4 * π by ring] at h
      exact h
    change ∫ φ in (0 : ℝ)..(2 * π), g (2 * φ) = ∫ φ in (0 : ℝ)..(2 * π), g φ
    rw [hcomp, h4pi, hsplit, hper]
    ring
  rw [jensenLogIntegral_neg_param] at hsum
  linarith

/-- **Elementary Jensen angular integral**: for every `a : ℝ` with `|a| < 1`,
`∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2) = 0`. -/
theorem jensenLogIntegral_eq_zero {a : ℝ} (ha : |a| < 1) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * a * Real.cos φ + a ^ 2) = 0 := by
  let I : ℝ → ℝ := fun b ↦ ∫ φ in (0 : ℝ)..(2 * π), Real.log (1 - 2 * b * Real.cos φ + b ^ 2)
  have hpow_lt : ∀ n : ℕ, |a ^ 2 ^ n| < 1 := fun n ↦ by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg a) ha (pow_ne_zero n two_ne_zero)
  have hiter : ∀ n : ℕ, I a = (1 / 2 : ℝ) ^ n * I (a ^ 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [I]
    | succ n ih =>
      rw [ih, pow_succ]
      have h2 : a ^ 2 ^ (n + 1) = (a ^ 2 ^ n) ^ 2 := by
        rw [Nat.pow_succ, pow_mul]
      dsimp only [I]
      rw [h2, jensenLogIntegral_doubling (hpow_lt n)]
      ring
  let lo : ℝ := (1 - |a|) ^ 2
  let hi : ℝ := (1 + |a|) ^ 2
  let C : ℝ := max |Real.log lo| |Real.log hi|
  have hlo_pos : 0 < lo := sq_pos_of_pos (sub_pos.mpr ha)
  have hhi_pos : 0 < hi := sq_pos_of_pos (by linarith [abs_nonneg a])
  have hbound : ∀ n : ℕ, |I (a ^ 2 ^ n)| ≤ 2 * π * C := fun n ↦ by
    have hpow_le : |a ^ 2 ^ n| ≤ |a| := by
      rw [abs_pow]
      simpa only [pow_one] using
        pow_le_pow_of_le_one (abs_nonneg a) ha.le (Nat.one_le_pow n 2 two_pos)
    have hpt : ∀ φ ∈ Icc (0 : ℝ) (2 * π),
        |Real.log (1 - 2 * a ^ 2 ^ n * Real.cos φ + (a ^ 2 ^ n) ^ 2)| ≤ C := fun φ _ ↦ by
      set b := a ^ 2 ^ n
      have hcos_abs : |b * Real.cos φ| ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)
      have h1_le : 1 - |a| ≤ 1 - |b| := by linarith
      have hmin_b : (1 - |b|) ^ 2 ≤ 1 - 2 * b * Real.cos φ + b ^ 2 := by
        have h1 : b * Real.cos φ ≤ |b| := (le_abs_self _).trans hcos_abs
        nlinarith [sq_abs b]
      have hmin : lo ≤ 1 - 2 * b * Real.cos φ + b ^ 2 := by
        have hsq : (1 - |a|) ^ 2 ≤ (1 - |b|) ^ 2 := by
          have h0 : 0 ≤ 1 - |a| := sub_nonneg.mpr ha.le
          nlinarith
        exact hsq.trans hmin_b
      have hmax_b : 1 - 2 * b * Real.cos φ + b ^ 2 ≤ (1 + |b|) ^ 2 := by
        have h1 : -|b| ≤ b * Real.cos φ := neg_le_of_abs_le hcos_abs
        nlinarith [sq_abs b]
      have hmax : 1 - 2 * b * Real.cos φ + b ^ 2 ≤ hi := by
        have hsq : (1 + |b|) ^ 2 ≤ (1 + |a|) ^ 2 := by
          have h0 : 0 ≤ 1 + |b| := by positivity
          nlinarith
        exact hmax_b.trans hsq
      have hlog_lo : Real.log lo ≤ Real.log (1 - 2 * b * Real.cos φ + b ^ 2) :=
        Real.log_le_log hlo_pos hmin
      have hlog_hi : Real.log (1 - 2 * b * Real.cos φ + b ^ 2) ≤ Real.log hi :=
        Real.log_le_log (hlo_pos.trans_le hmin) hmax
      rw [abs_le]
      constructor
      · linarith [neg_le_abs (Real.log lo), le_max_left |Real.log lo| |Real.log hi|]
      · linarith [le_abs_self (Real.log hi), le_max_right |Real.log lo| |Real.log hi|]
    have hab : (0 : ℝ) ≤ 2 * π := by positivity
    dsimp only [I]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
      (f := fun φ ↦ Real.log (1 - 2 * a ^ 2 ^ n * Real.cos φ + (a ^ 2 ^ n) ^ 2))
      fun φ hφ ↦ by
        rw [Real.norm_eq_abs]
        exact hpt φ (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hφ))
    simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hab, mul_comm C (2 * π)] using hnorm
  have hI_le : ∀ n : ℕ, |I a| ≤ (1 / 2 : ℝ) ^ n * (2 * π * C) := fun n ↦ by
    rw [hiter n, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbound n) (by positivity)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * π * C))
      Filter.atTop (nhds (0 * (2 * π * C))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at htend
  have hle0 : |I a| ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hI_le)
  exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))

/-- Shifted Jensen angular integral on `(-π)..π`: for `|a| < 1`,
`∫ φ in (-π)..π, Real.log (1 - 2 * a * Real.cos φ + a ^ 2) = 0`. -/
theorem jensenLogIntegral_neg_pi_pi {a : ℝ} (ha : |a| < 1) :
    ∫ φ in (-π)..π, Real.log (1 - 2 * a * Real.cos φ + a ^ 2) = 0 := by
  have h := (jensenIntegrand_periodic a).intervalIntegral_add_eq (-π) 0
  rw [show (-π + 2 * π : ℝ) = π by ring, zero_add] at h
  exact h.trans (jensenLogIntegral_eq_zero ha)

private lemma norm_sub_circle_axis {r s φ : ℝ} :
    ‖(!₂[r, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[s * Real.cos φ, s * Real.sin φ]‖ =
      √(r ^ 2 - 2 * r * s * Real.cos φ + s ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  congr 1
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have htrig := Real.cos_sq_add_sin_sq φ
  linear_combination s ^ 2 * htrig

private lemma intervalIntegral_log_sqrt_quad {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q < p) :
    ∫ φ in (-π)..π, Real.log √(p ^ 2 - 2 * p * q * Real.cos φ + q ^ 2) =
      2 * π * Real.log p := by
  have ha : |q / p| < 1 := by
    rw [abs_of_nonneg (div_nonneg hq hp.le), div_lt_one hp]
    exact hqp
  have heq : ∀ φ : ℝ,
      Real.log √(p ^ 2 - 2 * p * q * Real.cos φ + q ^ 2) =
        Real.log p + (1 / 2 : ℝ) * Real.log (1 - 2 * (q / p) * Real.cos φ + (q / p) ^ 2) := by
    intro φ
    have hpos : 0 < 1 - 2 * (q / p) * Real.cos φ + (q / p) ^ 2 :=
      one_sub_two_mul_cos_add_sq_pos ha φ
    have hfac : p ^ 2 - 2 * p * q * Real.cos φ + q ^ 2 =
        p ^ 2 * (1 - 2 * (q / p) * Real.cos φ + (q / p) ^ 2) := by
      field_simp [hp.ne']
    have hnn : 0 ≤ p ^ 2 - 2 * p * q * Real.cos φ + q ^ 2 := by
      rw [hfac]
      exact mul_nonneg (sq_nonneg p) hpos.le
    rw [Real.log_sqrt hnn, hfac, Real.log_mul (pow_pos hp 2).ne' hpos.ne', Real.log_pow]
    push_cast
    ring
  simp_rw [heq]
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ Real.log p) volume (-π) π :=
    continuous_const.intervalIntegrable _ _
  have hjens : IntervalIntegrable
      (fun φ : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * (q / p) * Real.cos φ + (q / p) ^ 2))
      volume (-π) π :=
    ((jensenIntegrand_continuous ha).const_mul (1 / 2 : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hconst hjens, intervalIntegral.integral_const_mul,
    jensenLogIntegral_neg_pi_pi ha, mul_zero, add_zero, intervalIntegral.integral_const,
    sub_neg_eq_add, smul_eq_mul]
  ring

/-- Logarithmic angular integral along the horizontal axis in `EuclideanSpace ℝ (Fin 2)`:
for `0 < s`, `0 ≤ r`, and `r ≠ s`,
`∫ φ in (-π)..π, Real.log ‖!₂[r, 0] - !₂[s * Real.cos φ, s * Real.sin φ]‖ =`
`2 * π * Real.log (max r s)`. -/
theorem intervalIntegral_log_norm_sub_circle_axis {r s : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hrs : r ≠ s) :
    ∫ φ in (-π)..π,
      Real.log ‖(!₂[r, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[s * Real.cos φ, s * Real.sin φ]‖ =
      2 * π * Real.log (max r s) := by
  simp_rw [norm_sub_circle_axis]
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · rw [max_eq_right hlt.le]
    have hsym : ∀ φ : ℝ,
        r ^ 2 - 2 * r * s * Real.cos φ + s ^ 2 = s ^ 2 - 2 * s * r * Real.cos φ + r ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hsym]
    exact intervalIntegral_log_sqrt_quad hs hr hlt
  · rw [max_eq_left hgt.le]
    exact intervalIntegral_log_sqrt_quad (hs.trans hgt) hs.le hgt

private lemma repr_circleMap (s φ : ℝ) :
    Complex.orthonormalBasisOneI.repr (circleMap 0 s φ) =
      (!₂[s * Real.cos φ, s * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply, circleMap, zero_add, Complex.exp_ofReal_mul_I]
  fin_cases i <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- General logarithmic angular integral in `EuclideanSpace ℝ (Fin 2)`:
for any `x : EuclideanSpace ℝ (Fin 2)` and `0 < s` with `‖x‖ ≠ s`,
`∫ φ in (-π)..π, Real.log ‖x - !₂[s * Real.cos φ, s * Real.sin φ]‖ =
  2 * π * Real.log (max ‖x‖ s)`. -/
theorem intervalIntegral_log_norm_sub_circle {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    ∫ φ in (-π)..π,
      Real.log ‖x - !₂[s * Real.cos φ, s * Real.sin φ]‖ =
      2 * π * Real.log (max ‖x‖ s) := by
  let z : ℂ := Complex.orthonormalBasisOneI.repr.symm x
  let θ₀ : ℝ := Complex.arg z
  have hz_norm : ‖z‖ = ‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map x
  have hrot : ∀ φ : ℝ,
      ‖x - !₂[s * Real.cos φ, s * Real.sin φ]‖ =
        ‖(!₂[‖x‖, 0] : EuclideanSpace ℝ (Fin 2)) -
          !₂[s * Real.cos (φ - θ₀), s * Real.sin (φ - θ₀)]‖ := by
    intro φ
    have h1 : x - !₂[s * Real.cos φ, s * Real.sin φ] =
        Complex.orthonormalBasisOneI.repr (z - circleMap 0 s φ) := by
      rw [map_sub, Complex.orthonormalBasisOneI.repr.apply_symm_apply, repr_circleMap]
    have h2 : (!₂[‖x‖, 0] : EuclideanSpace ℝ (Fin 2)) -
          !₂[s * Real.cos (φ - θ₀), s * Real.sin (φ - θ₀)] =
        Complex.orthonormalBasisOneI.repr ((‖z‖ : ℂ) - circleMap 0 s (φ - θ₀)) := by
      rw [map_sub, repr_circleMap]
      congr 1
      ext i
      fin_cases i <;> simp [hz_norm, Complex.orthonormalBasisOneI_repr_apply]
    rw [h1, h2, Complex.orthonormalBasisOneI.repr.norm_map,
      Complex.orthonormalBasisOneI.repr.norm_map]
    have hexp :
        Complex.exp (↑θ₀ * Complex.I) * Complex.exp ((↑(φ - θ₀) : ℂ) * Complex.I) =
          Complex.exp (↑φ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfac : z - circleMap 0 s φ =
        Complex.exp (↑θ₀ * Complex.I) * ((‖z‖ : ℂ) - circleMap 0 s (φ - θ₀)) := by
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp (↑θ₀ * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      conv_lhs => rw [hz_polar]
      simp only [circleMap, zero_add]
      rw [mul_sub, mul_left_comm (Complex.exp (↑θ₀ * Complex.I)) ↑s, hexp]
      ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hrot]
  let f : ℝ → ℝ := fun ψ ↦
    Real.log ‖(!₂[‖x‖, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[s * Real.cos ψ, s * Real.sin ψ]‖
  have hper : Function.Periodic f (2 * π) := fun ψ ↦ by
    simp [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
  change ∫ φ in (-π)..π, f (φ - θ₀) = 2 * π * Real.log (max ‖x‖ s)
  rw [intervalIntegral.integral_comp_sub_right f θ₀]
  have hper_eq := hper.intervalIntegral_add_eq (-π - θ₀) (-π)
  have ha1 : -π - θ₀ + 2 * π = π - θ₀ := by ring
  have ha2 : -π + 2 * π = π := by ring
  rw [ha1, ha2] at hper_eq
  rw [hper_eq]
  exact intervalIntegral_log_norm_sub_circle_axis hs (norm_nonneg x) hxs

end JensenIntegral

/-! ### 2. Quadratic-Logarithmic Kernel, Uniform Annular Density, and Polar Convolutions -/

section AnnularKernel

/-- The 2D quadratic-attractive and logarithmic-repulsive interaction kernel
`W(x) = ‖x‖ ^ 2 / 2 - Real.log ‖x‖`. -/
def quadLogKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 / 2 - Real.log ‖x‖

/-- Defining formula for `quadLogKernel2D`. -/
theorem quadLogKernel2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadLogKernel2D x = ‖x‖ ^ 2 / 2 - Real.log ‖x‖ := rfl

@[simp, grind =]
theorem quadLogKernel2D_zero : quadLogKernel2D 0 = 0 := by
  simp [quadLogKernel2D_def]

@[simp, grind =]
theorem quadLogKernel2D_neg (x : EuclideanSpace ℝ (Fin 2)) :
    quadLogKernel2D (-x) = quadLogKernel2D x := by
  simp [quadLogKernel2D_def]

/-- Uniform density supported on the closed annulus `{x : R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁}` in
`EuclideanSpace ℝ (Fin 2)` with constant value `c`. -/
def annularDensity2D (c R₀ R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁ then c else 0

/-- Defining formula for `annularDensity2D`. -/
theorem annularDensity2D_def (c R₀ R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    annularDensity2D c R₀ R₁ x = if R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁ then c else 0 := rfl

@[simp, grind =]
theorem annularDensity2D_neg (c R₀ R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    annularDensity2D c R₀ R₁ (-x) = annularDensity2D c R₀ R₁ x := by
  simp [annularDensity2D_def]

/-- Evaluation of `annularDensity2D` inside the closed annulus. -/
theorem annularDensity2D_of_mem {c R₀ R₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₀ : R₀ ≤ ‖x‖) (h₁ : ‖x‖ ≤ R₁) :
    annularDensity2D c R₀ R₁ x = c := by
  simp [annularDensity2D_def, h₀, h₁]

/-- Evaluation of `annularDensity2D` outside the closed annulus. -/
theorem annularDensity2D_of_notMem {c R₀ R₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁)) :
    annularDensity2D c R₀ R₁ x = 0 := by
  simp [annularDensity2D_def, hx]

private lemma measurableSet_annulus (R₀ R₁ : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | R₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R₁} :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma integrable_annularDensity2D_mul {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R₁ : ℝ} (hg : IntegrableOn g (closedBall 0 R₁)) (c R₀ : ℝ) :
    Integrable (fun y ↦ g y * annularDensity2D c R₀ R₁ y) := by
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | R₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R₁} ⊆ closedBall 0 R₁ :=
    fun y hy ↦ by simpa [mem_closedBall_zero_iff] using hy.2
  have hind : (fun y ↦ g y * annularDensity2D c R₀ R₁ y) =
      Set.indicator {y : EuclideanSpace ℝ (Fin 2) | R₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R₁} (fun y ↦ g y * c) := by
    ext y
    simp [annularDensity2D_def, Set.indicator_apply]
  rw [hind, integrable_indicator_iff (measurableSet_annulus R₀ R₁)]
  exact (hg.mono_set hsub).mul_const c

/-- Any uniform annular density `annularDensity2D c R₀ R₁` is integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_annularDensity2D (c R₀ R₁ : ℝ) :
    Integrable (annularDensity2D c R₀ R₁) := by
  have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (closedBall 0 R₁) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R₁)
  simpa using integrable_annularDensity2D_mul h1 c R₀

private lemma integral_euclideanSpace_finTwo_eq_polar {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Integrable g) :
    ∫ x : EuclideanSpace ℝ (Fin 2), g x =
      ∫ r in Ioi (0 : ℝ), r * ∫ φ in (-π)..π, g !₂[r * Real.cos φ, r * Real.sin φ] := by
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  have hgc : Integrable (fun z : ℂ ↦ g (e z)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg
  rw [← hmp.integral_comp' g, hgc.integral_eq_integral_circleMap 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  simp_rw [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have he : e (circleMap 0 r φ) = !₂[r * Real.cos φ, r * Real.sin φ] := repr_circleMap r φ
  rw [he]

private lemma Ioi_inter_Icc_ae_eq_Ioc {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) :
    (Ioi (0 : ℝ) ∩ Icc R₀ R₁ : Set ℝ) =ᵐ[volume] Ioc R₀ R₁ := by
  rcases hR₀.eq_or_lt with rfl | hR₀_pos
  · have h1 : Ioi (0 : ℝ) ∩ Icc 0 R₁ = Ioc 0 R₁ := by
      ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨hr, _, h1⟩ ↦ ⟨hr, h1⟩, fun ⟨hr, h1⟩ ↦ ⟨hr, hr.le, h1⟩⟩
    rw [h1]
  · have h1 : Ioi (0 : ℝ) ∩ Icc R₀ R₁ = Icc R₀ R₁ :=
      inter_eq_right.mpr fun r hr ↦ hR₀_pos.trans_le hr.1
    rw [h1]
    exact Ioc_ae_eq_Icc.symm

private lemma norm_circleVec {r φ : ℝ} (hr : 0 ≤ r) :
    ‖(!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have h := Complex.orthonormalBasisOneI.repr.norm_map (circleMap 0 r φ)
  rw [repr_circleMap] at h
  have hcm : ‖circleMap (0 : ℂ) r φ‖ = r := by
    simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  rwa [hcm] at h

private lemma integral_radial_mul_annularDensity2D {f : ℝ → ℝ}
    (hf : Continuous f) {c R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀₁ : R₀ ≤ R₁) :
    ∫ y : EuclideanSpace ℝ (Fin 2), f ‖y‖ * annularDensity2D c R₀ R₁ y =
      2 * π * c * ∫ r in R₀..R₁, r * f r := by
  have hf_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ f ‖y‖) (closedBall 0 R₁) :=
    (hf.comp continuous_norm).continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)
  rw [integral_euclideanSpace_finTwo_eq_polar (integrable_annularDensity2D_mul hf_int c R₀)]
  have hIoi : EqOn
      (fun r : ℝ ↦ r * ∫ φ in (-π)..π,
        f ‖(!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ *
          annularDensity2D c R₀ R₁ !₂[r * Real.cos φ, r * Real.sin φ])
      ((Icc R₀ R₁).indicator fun r : ℝ ↦ 2 * π * c * (r * f r)) (Ioi 0) := by
    intro r hr
    have hr_nonneg : 0 ≤ r := (mem_Ioi.mp hr).le
    have hnorm_all : ∀ φ : ℝ,
        ‖(!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = r :=
      fun φ ↦ norm_circleVec hr_nonneg
    simp_rw [annularDensity2D_def, hnorm_all]
    by_cases hmem : r ∈ Icc R₀ R₁
    · simp only [mem_Icc.mp hmem, and_self, ↓reduceIte, intervalIntegral.integral_const,
        sub_neg_eq_add, smul_eq_mul, indicator_of_mem hmem]
      ring
    · have hmem' : ¬ (R₀ ≤ r ∧ r ≤ R₁) := fun h ↦ hmem (mem_Icc.mpr h)
      simp only [hmem', ↓reduceIte, mul_zero, intervalIntegral.integral_zero,
        indicator_of_notMem hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hIoi,
    setIntegral_indicator measurableSet_Icc,
    setIntegral_congr_set (Ioi_inter_Icc_ae_eq_Ioc hR₀),
    ← intervalIntegral.integral_of_le hR₀₁,
    intervalIntegral.integral_const_mul]

/-- Exact mass of a uniform annular density on `EuclideanSpace ℝ (Fin 2)`:
for `0 ≤ R₀ ≤ R₁`, `∫ x, annularDensity2D c R₀ R₁ x = c * π * (R₁ ^ 2 - R₀ ^ 2)`. -/
theorem integral_annularDensity2D {c R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀₁ : R₀ ≤ R₁) :
    ∫ x : EuclideanSpace ℝ (Fin 2), annularDensity2D c R₀ R₁ x =
      c * π * (R₁ ^ 2 - R₀ ^ 2) := by
  have h := integral_radial_mul_annularDensity2D
    (f := fun _ ↦ (1 : ℝ)) continuous_const (c := c) hR₀ hR₀₁
  simp only [one_mul, mul_one] at h
  rw [h, integral_id]
  ring

/-- Exact quadratic convolution on any annulus (`0 ≤ R₀ ≤ R₁`):
`∫ y, (‖x - y‖ ^ 2 / 2) * annularDensity2D c R₀ R₁ y =
  (M / 2) * ‖x‖ ^ 2 + (c * π / 4) * (R₁ ^ 4 - R₀ ^ 4)`
where `M = c * π * (R₁ ^ 2 - R₀ ^ 2)`. -/
theorem quadConvolution_annularDensity2D {c R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀₁ : R₀ ≤ R₁)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y : EuclideanSpace ℝ (Fin 2), (‖x - y‖ ^ 2 / 2) * annularDensity2D c R₀ R₁ y =
      (c * π * (R₁ ^ 2 - R₀ ^ 2) / 2) * ‖x‖ ^ 2 + (c * π / 4) * (R₁ ^ 4 - R₀ ^ 4) := by
  let ρ := annularDensity2D c R₀ R₁
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2 / 2) * ρ y) :=
    (integrable_annularDensity2D c R₀ R₁).const_mul _
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, y⟫ * ρ y) :=
    integrable_annularDensity2D_mul
      ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R₁)) c R₀
  have h12 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2 / 2) * ρ y - ⟪x, y⟫ * ρ y) :=
    h1.sub h2
  have h3 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 / 2) * ρ y) :=
    integrable_annularDensity2D_mul
      (((continuous_norm.pow 2).div_const 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R₁)) c R₀
  have hsplit : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖x - y‖ ^ 2 / 2) * ρ y) =
      fun y ↦ ((‖x‖ ^ 2 / 2) * ρ y - ⟪x, y⟫ * ρ y) + (‖y‖ ^ 2 / 2) * ρ y := by
    ext y
    rw [norm_sub_sq_real]
    ring
  have hcross : ∫ y : EuclideanSpace ℝ (Fin 2), ⟪x, y⟫ * ρ y = 0 := by
    have hneg : (∫ y : EuclideanSpace ℝ (Fin 2), ⟪x, -y⟫ * ρ (-y)) =
        ∫ y : EuclideanSpace ℝ (Fin 2), ⟪x, y⟫ * ρ y :=
      integral_neg_eq_self (μ := volume) (fun y ↦ ⟪x, y⟫ * ρ y)
    have hodd : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, -y⟫ * ρ (-y)) =
        fun y ↦ -(⟪x, y⟫ * ρ y) := by
      ext y
      simp [ρ, inner_neg_right, neg_mul]
    rw [hodd, integral_neg] at hneg
    linarith
  have hrad : ∫ y : EuclideanSpace ℝ (Fin 2), (‖y‖ ^ 2 / 2) * ρ y =
      (c * π / 4) * (R₁ ^ 4 - R₀ ^ 4) := by
    have h := integral_radial_mul_annularDensity2D
      (f := fun r ↦ r ^ 2 / 2) (by fun_prop) (c := c) hR₀ hR₀₁
    have hpow : (fun r : ℝ ↦ r * (r ^ 2 / 2)) = fun r ↦ (1 / 2 : ℝ) * r ^ 3 := by
      ext r; ring
    rw [h, hpow, intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [hsplit, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_annularDensity2D hR₀ hR₀₁, hcross, sub_zero, hrad]
  ring

private lemma hasDerivAt_sq_half_mul_log {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) (s * Real.log s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
    simpa using ((hasDerivAt_pow 2 s).div_const 2)
  have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (s / 2) s := by
    have := (hasDerivAt_pow 2 s).div_const 4
    convert this using 1
    ring
  convert (h1.mul h2).sub h3 using 1
  field_simp [hs.ne']
  ring

private lemma intervalIntegral_id_mul_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, s * Real.log s =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  have hF_cont : Continuous (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) := by
    have h2 : (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) =
        fun t ↦ (t / 2) * (t * Real.log t) - t ^ 2 / 4 := by
      ext t; ring
    rw [h2]
    exact ((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
      ((continuous_pow 2).div_const 4)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont.continuousOn
    (fun s hs ↦ hasDerivAt_sq_half_mul_log (lt_of_le_of_lt ha hs.1))
    (Real.continuous_mul_log.intervalIntegrable a b)

private lemma intervalIntegral_id_mul_log_max {R₀ R₁ r : ℝ}
    (hR₀ : 0 ≤ R₀) (hr₀ : R₀ ≤ r) (hr₁ : r ≤ R₁) :
    ∫ s in R₀..R₁, s * Real.log (max r s) =
      (r ^ 2 - R₁ ^ 2) / 4 + R₁ ^ 2 / 2 * Real.log R₁ - R₀ ^ 2 / 2 * Real.log r := by
  have hint_left : IntervalIntegrable (fun s : ℝ ↦ s * Real.log (max r s)) volume R₀ r := by
    have hint_r : IntervalIntegrable (fun s : ℝ ↦ s * Real.log r) volume R₀ r :=
      (continuous_id.mul continuous_const).intervalIntegrable R₀ r
    refine hint_r.congr fun s hs ↦ ?_
    rw [uIoc_of_le hr₀] at hs
    simp only [max_eq_left hs.2]
  have hint_right : IntervalIntegrable (fun s : ℝ ↦ s * Real.log (max r s)) volume r R₁ := by
    have hint_s : IntervalIntegrable (fun s : ℝ ↦ s * Real.log s) volume r R₁ :=
      Real.continuous_mul_log.intervalIntegrable r R₁
    refine hint_s.congr fun s hs ↦ ?_
    rw [uIoc_of_le hr₁] at hs
    simp only [max_eq_right hs.1.le]
  have hleft : ∫ s in R₀..r, s * Real.log (max r s) = (r ^ 2 - R₀ ^ 2) / 2 * Real.log r := by
    have heq : EqOn (fun s : ℝ ↦ s * Real.log (max r s)) (fun s : ℝ ↦ s * Real.log r)
        (uIcc R₀ r) := fun s hs ↦ by
      rw [uIcc_of_le hr₀] at hs
      simp only [max_eq_left hs.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const, integral_id]
  have hright : ∫ s in r..R₁, s * Real.log (max r s) =
      (R₁ ^ 2 / 2 * Real.log R₁ - R₁ ^ 2 / 4) - (r ^ 2 / 2 * Real.log r - r ^ 2 / 4) := by
    have heq : EqOn (fun s : ℝ ↦ s * Real.log (max r s)) (fun s : ℝ ↦ s * Real.log s)
        (uIcc r R₁) := fun s hs ↦ by
      rw [uIcc_of_le hr₁] at hs
      simp only [max_eq_right hs.1]
    rw [intervalIntegral.integral_congr heq]
    exact intervalIntegral_id_mul_log (hR₀.trans hr₀) hr₁
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hleft, hright]
  ring

private lemma integrableOn_log_norm_sub_closedBall (x : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.log ‖x - y‖) (closedBall 0 R₁) := by
  have hloc : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖u‖)
      (closedBall (-x) R₁) :=
    TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall (-x) R₁)
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x) volume volume :=
    measurePreserving_sub_right volume x
  have hpre :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x) ⁻¹' closedBall (-x) R₁ = closedBall 0 R₁ := by
    ext y
    simp [mem_closedBall, dist_eq_norm]
  have hcomp : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y - x‖)
      (closedBall 0 R₁) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.subRight x).measurableEmbedding).mpr hloc
  have hrev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.log ‖x - y‖) =
      fun y ↦ -(Real.log ‖y - x‖) := by
    ext y
    rw [norm_sub_rev]
  rw [hrev]
  exact hcomp.neg

/-- Exact logarithmic convolution on any annulus (`0 ≤ R₀ ≤ R₁`, `R₀ ≤ ‖x‖ ≤ R₁`):
`∫ y, (-Real.log ‖x - y‖) * annularDensity2D c R₀ R₁ y =
  -(c * π / 2) * ‖x‖ ^ 2 + c * π * R₀ ^ 2 * Real.log ‖x‖ +
    (c * π / 2) * R₁ ^ 2 - c * π * R₁ ^ 2 * Real.log R₁`. -/
theorem negLogConvolution_annularDensity2D {c R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀₁ : R₀ ≤ R₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : R₀ ≤ ‖x‖) (hx₁ : ‖x‖ ≤ R₁) :
    ∫ y : EuclideanSpace ℝ (Fin 2), (-Real.log ‖x - y‖) * annularDensity2D c R₀ R₁ y =
      -(c * π / 2) * ‖x‖ ^ 2 + c * π * R₀ ^ 2 * Real.log ‖x‖ +
        (c * π / 2) * R₁ ^ 2 - c * π * R₁ ^ 2 * Real.log R₁ := by
  have hint : Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-Real.log ‖x - y‖) * annularDensity2D c R₀ R₁ y) :=
    integrable_annularDensity2D_mul (integrableOn_log_norm_sub_closedBall x R₁) c R₀
  rw [integral_euclideanSpace_finTwo_eq_polar hint]
  have hae : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      s * ∫ φ in (-π)..π,
          (-Real.log ‖x - !₂[s * Real.cos φ, s * Real.sin φ]‖) *
            annularDensity2D c R₀ R₁ !₂[s * Real.cos φ, s * Real.sin φ] =
        (Icc R₀ R₁).indicator (fun s : ℝ ↦ -(2 * π * c) * (s * Real.log (max ‖x‖ s))) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ‖x‖)] with s hs_pos hs_ne
    have hs : 0 < s := mem_Ioi.mp hs_pos
    have hxs : ‖x‖ ≠ s := hs_ne.symm
    have hnorm_all : ∀ φ : ℝ,
        ‖(!₂[s * Real.cos φ, s * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = s :=
      fun φ ↦ norm_circleVec hs.le
    simp_rw [annularDensity2D_def, hnorm_all]
    by_cases hmem : s ∈ Icc R₀ R₁
    · simp only [mem_Icc.mp hmem, and_self, ↓reduceIte, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_neg, intervalIntegral_log_norm_sub_circle hs hxs,
        indicator_of_mem hmem]
      ring
    · have hmem' : ¬ (R₀ ≤ s ∧ s ≤ R₁) := fun h ↦ hmem (mem_Icc.mpr h)
      simp only [hmem', ↓reduceIte, mul_zero, intervalIntegral.integral_zero,
        indicator_of_notMem hmem]
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hae),
    setIntegral_indicator measurableSet_Icc,
    setIntegral_congr_set (Ioi_inter_Icc_ae_eq_Ioc hR₀),
    ← intervalIntegral.integral_of_le hR₀₁,
    intervalIntegral.integral_const_mul,
    intervalIntegral_id_mul_log_max hR₀ hx₀ hx₁]
  ring

/-- Integrability of `y ↦ quadLogKernel2D (x - y) * annularDensity2D c R₀ R₁ y` for any
`x : EuclideanSpace ℝ (Fin 2)` and parameters `c, R₀, R₁ : ℝ`. -/
theorem integrable_quadLogKernel2D_mul_annularDensity2D
    (c R₀ R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      quadLogKernel2D (x - y) * annularDensity2D c R₀ R₁ y) := by
  let ρ := annularDensity2D c R₀ R₁
  have hquad_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖x - y‖ ^ 2 / 2) * ρ y) :=
    integrable_annularDensity2D_mul
      ((((continuous_const.sub continuous_id).norm.pow 2).div_const 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 R₁)) c R₀
  have hlog_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-Real.log ‖x - y‖) * ρ y) :=
    integrable_annularDensity2D_mul (integrableOn_log_norm_sub_closedBall x R₁) c R₀
  have hsplit : (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadLogKernel2D (x - y) * ρ y) =
      fun y ↦ (‖x - y‖ ^ 2 / 2) * ρ y + (-Real.log ‖x - y‖) * ρ y := by
    ext y
    rw [quadLogKernel2D_def]
    ring
  rw [hsplit]
  exact hquad_int.add hlog_int

/-- Combined quadratic-logarithmic convolution on an annulus (`0 ≤ R₀ ≤ R₁`, `R₀ ≤ ‖x‖ ≤ R₁`). -/
theorem quadLogConvolution_annularDensity2D {c R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀₁ : R₀ ≤ R₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : R₀ ≤ ‖x‖) (hx₁ : ‖x‖ ≤ R₁) :
    ∫ y : EuclideanSpace ℝ (Fin 2), quadLogKernel2D (x - y) * annularDensity2D c R₀ R₁ y =
      ((c * π * (R₁ ^ 2 - R₀ ^ 2) - c * π) / 2) * ‖x‖ ^ 2 +
        c * π * R₀ ^ 2 * Real.log ‖x‖ +
        ((c * π / 4) * (R₁ ^ 4 - R₀ ^ 4) + (c * π / 2) * R₁ ^ 2 -
          c * π * R₁ ^ 2 * Real.log R₁) := by
  let ρ := annularDensity2D c R₀ R₁
  have hquad_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖x - y‖ ^ 2 / 2) * ρ y) :=
    integrable_annularDensity2D_mul
      ((((continuous_const.sub continuous_id).norm.pow 2).div_const 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 R₁)) c R₀
  have hlog_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-Real.log ‖x - y‖) * ρ y) :=
    integrable_annularDensity2D_mul (integrableOn_log_norm_sub_closedBall x R₁) c R₀
  have hsplit : (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadLogKernel2D (x - y) * ρ y) =
      fun y ↦ (‖x - y‖ ^ 2 / 2) * ρ y + (-Real.log ‖x - y‖) * ρ y := by
    ext y
    rw [quadLogKernel2D_def]
    ring
  rw [hsplit, integral_add hquad_int hlog_int,
    quadConvolution_annularDensity2D hR₀ hR₀₁ x,
    negLogConvolution_annularDensity2D hR₀ hR₀₁ hx₀ hx₁]
  ring

/-- **General annular rotating-mill potential formula**:
for `0 < R₀ < R₁`, `c α β : ℝ`, and `x : EuclideanSpace ℝ (Fin 2)` with `R₀ ≤ ‖x‖ ≤ R₁`,
with `M = c * π * (R₁ ^ 2 - R₀ ^ 2)`,
`(∫ y, quadLogKernel2D (x - y) * annularDensity2D c R₀ R₁ y) - (α / β) * Real.log ‖x‖`
`= ((M - c * π) / 2) * ‖x‖ ^ 2 + (c * π * R₀ ^ 2 - α / β) * Real.log ‖x‖ + C_ann`
where `C_ann` is
`(c * π / 4) * (R₁ ^ 4 - R₀ ^ 4) + (c * π / 2) * R₁ ^ 2 - c * π * R₁ ^ 2 * Real.log R₁`
and is independent of `x`. -/
theorem annularMillPotential_eq {c R₀ R₁ α β : ℝ} (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : R₀ ≤ ‖x‖) (hx₁ : ‖x‖ ≤ R₁) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
        quadLogKernel2D (x - y) * annularDensity2D c R₀ R₁ y) - (α / β) * Real.log ‖x‖ =
      ((c * π * (R₁ ^ 2 - R₀ ^ 2) - c * π) / 2) * ‖x‖ ^ 2 +
        (c * π * R₀ ^ 2 - α / β) * Real.log ‖x‖ +
        ((c * π / 4) * (R₁ ^ 4 - R₀ ^ 4) + (c * π / 2) * R₁ ^ 2 -
          c * π * R₁ ^ 2 * Real.log R₁) := by
  rw [quadLogConvolution_annularDensity2D hR₀.le hR₀₁.le hx₀ hx₁]
  ring

end AnnularKernel

/-! ### 3. Example 8: 2D Negative Gaussian Kernel and Initial Square Density -/

section Example8

/-- The 2D attractive Gaussian interaction kernel `W(x) = -exp (-‖x‖ ^ 2) / π`. -/
def negGaussianKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.exp (-‖x‖ ^ 2) / π

/-- Defining formula for `negGaussianKernel2D`. -/
theorem negGaussianKernel2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    negGaussianKernel2D x = -Real.exp (-‖x‖ ^ 2) / π := rfl

@[simp, grind =]
theorem negGaussianKernel2D_neg (x : EuclideanSpace ℝ (Fin 2)) :
    negGaussianKernel2D (-x) = negGaussianKernel2D x := by
  simp [negGaussianKernel2D_def]

private lemma integral_euclideanSpace_finTwo_prod_mul (f g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (x 0) * g (x 1) = (∫ t : ℝ, f t) * ∫ t : ℝ, g t := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving (⇑e) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hfun : (fun p : ℝ × ℝ ↦ f (e.symm p 0) * g (e.symm p 1)) =
      fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
    ext p
    simp [e, MeasurableEquiv.finTwoArrow_symm_apply]
  rw [← he.symm.integral_comp', hfun, Measure.volume_eq_prod, integral_prod_mul]

/-- The 2D negative Gaussian interaction kernel has unit `L¹` norm:
`∫ x : EuclideanSpace ℝ (Fin 2), |negGaussianKernel2D x| = 1`. -/
theorem integral_abs_negGaussianKernel2D :
    ∫ x : EuclideanSpace ℝ (Fin 2), |negGaussianKernel2D x| = 1 := by
  have habs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |negGaussianKernel2D x|) =
      fun x ↦ ((1 / π : ℝ) * Real.exp (-(x 0) ^ 2)) * Real.exp (-(x 1) ^ 2) := by
    ext x
    rw [negGaussianKernel2D_def, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos Real.pi_pos, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      neg_add, Real.exp_add]
    ring
  rw [habs, integral_euclideanSpace_finTwo_prod_mul (fun t ↦ (1 / π : ℝ) * Real.exp (-t ^ 2))
    (fun t ↦ Real.exp (-t ^ 2)), integral_const_mul]
  have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = √π := by
    simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  rw [hg, one_div, mul_assoc, ← sq, Real.sq_sqrt Real.pi_pos.le, inv_mul_cancel₀ Real.pi_ne_zero]

/-- The initial density `(1 / 4) χ_{[-3, 3] × [-3, 3]}` on `EuclideanSpace ℝ (Fin 2)`. -/
def squareInitialDensity2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if |x 0| ≤ 3 ∧ |x 1| ≤ 3 then 1 / 4 else 0

/-- Defining formula for `squareInitialDensity2D`. -/
theorem squareInitialDensity2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    squareInitialDensity2D x = if |x 0| ≤ 3 ∧ |x 1| ≤ 3 then 1 / 4 else 0 := rfl

/-- Total mass of the initial square density `fun x ↦ if |x 0| ≤ 3 ∧ |x 1| ≤ 3 then 1 / 4 else 0`
equals `9`. -/
theorem integral_squareInitialDensity2D :
    ∫ x : EuclideanSpace ℝ (Fin 2), squareInitialDensity2D x = 9 := by
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦ squareInitialDensity2D x) =
      fun x ↦ (if |x 0| ≤ 3 then (1 / 2 : ℝ) else 0) *
        (if |x 1| ≤ 3 then (1 / 2 : ℝ) else 0) := by
    ext x
    rw [squareInitialDensity2D_def]
    by_cases h0 : |x 0| ≤ 3 <;> by_cases h1 : |x 1| ≤ 3 <;> simp [h0, h1]
    norm_num
  have h1d : (∫ t : ℝ, if |t| ≤ 3 then (1 / 2 : ℝ) else 0) = 3 := by
    have hind : (fun t : ℝ ↦ if |t| ≤ 3 then (1 / 2 : ℝ) else 0) =
        (Icc (-3 : ℝ) 3).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext t
      simp [Set.indicator_apply, abs_le]
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    norm_num
  rw [hsplit, integral_euclideanSpace_finTwo_prod_mul (fun t ↦ if |t| ≤ 3 then (1 / 2 : ℝ) else 0)
    (fun t ↦ if |t| ≤ 3 then (1 / 2 : ℝ) else 0), h1d]
  norm_num

end Example8

/-! ### 4. Example 9: Unit Disk Steady State for Quadratic-Logarithmic Kernel -/

section Example9

/-- The exact unit-disk steady state `ρ_∞ = (1 / π) χ_{B_1(0)}` for the 2D
quadratic-attractive, logarithmic-repulsive kernel. -/
def unitDiskSteadyState2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
  annularDensity2D (1 / π) 0 1

/-- Defining formula for `unitDiskSteadyState2D`. -/
theorem unitDiskSteadyState2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskSteadyState2D x = annularDensity2D (1 / π) 0 1 x := rfl

/-- `unitDiskSteadyState2D` agrees with the indicator of `Metric.closedBall 0 1` scaled by
`1 / π`. -/
theorem unitDiskSteadyState2D_eq_indicator :
    unitDiskSteadyState2D =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ 1 / π) := by
  classical
  ext x
  rw [unitDiskSteadyState2D_def, annularDensity2D_def, Set.indicator_apply]
  simp [norm_nonneg]

/-- Total mass of `unitDiskSteadyState2D` equals `1`. -/
theorem integral_unitDiskSteadyState2D :
    ∫ x : EuclideanSpace ℝ (Fin 2), unitDiskSteadyState2D x = 1 := by
  have h := integral_annularDensity2D (c := 1 / π) le_rfl zero_le_one
  simpa [unitDiskSteadyState2D_def, Real.pi_ne_zero] using h

/-- **Exact stationarity on the unit disk**: for every `x ∈ Metric.closedBall 0 1`,
the potential `∫ y, quadLogKernel2D (x - y) * unitDiskSteadyState2D y` is constant and equals
`3 / 4`. -/
theorem quadLogConvolution_unitDiskSteadyState2D {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall 0 1) :
    ∫ y : EuclideanSpace ℝ (Fin 2), quadLogKernel2D (x - y) * unitDiskSteadyState2D y =
      3 / 4 := by
  have hx0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have h := quadLogConvolution_annularDensity2D (c := 1 / π) le_rfl zero_le_one hx0 hx1
  simp only [unitDiskSteadyState2D_def]
  rw [h]
  norm_num [Real.pi_ne_zero]

end Example9

/-! ### 5. Example 10: Repaired Annular Rotating-Mill Steady State -/

section Example10

/-- Repaired uniform annular steady-state density for the 2D rotating mill with mass `M > 0`
and logarithmic confinement parameters `α, β > 0`:
constant value `M / π` on the annulus `√(α / (M * β)) ≤ ‖x‖ ≤ √(α / (M * β) + 1)`. -/
def repairedMillDensity (M α β : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  annularDensity2D (M / π) √(α / (M * β)) √(α / (M * β) + 1)

/-- Defining formula for `repairedMillDensity`. -/
theorem repairedMillDensity_def (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    repairedMillDensity M α β x =
      annularDensity2D (M / π) √(α / (M * β)) √(α / (M * β) + 1) x := rfl

/-- Total mass of `repairedMillDensity M α β` equals `M` for `M > 0`, `α > 0`, `β > 0`. -/
theorem integral_repairedMillDensity {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : EuclideanSpace ℝ (Fin 2), repairedMillDensity M α β x = M := by
  have hu : 0 ≤ α / (M * β) := by positivity
  have hR₀ : 0 ≤ √(α / (M * β)) := Real.sqrt_nonneg _
  have hR₀₁ : √(α / (M * β)) ≤ √(α / (M * β) + 1) := Real.sqrt_le_sqrt (by linarith)
  simp only [repairedMillDensity]
  rw [integral_annularDensity2D hR₀ hR₀₁, Real.sq_sqrt (by linarith), Real.sq_sqrt hu]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Exact stationarity of the repaired annular rotating mill**:
for `M > 0`, `α > 0`, `β > 0`, on the entire support annulus
`√(α / (M * β)) ≤ ‖x‖ ≤ √(α / (M * β) + 1)`, the chemical potential
`(∫ y, quadLogKernel2D (x - y) * repairedMillDensity M α β y) - (α / β) * Real.log ‖x‖`
is constant (independent of `x`) and equals
`3 * M / 4 + α / β - (M / 2) * (α / (M * β) + 1) * Real.log (α / (M * β) + 1)`. -/
theorem repairedMill_stationary {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : √(α / (M * β)) ≤ ‖x‖) (hx₁ : ‖x‖ ≤ √(α / (M * β) + 1)) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
        quadLogKernel2D (x - y) * repairedMillDensity M α β y) - (α / β) * Real.log ‖x‖ =
      3 * M / 4 + α / β - (M / 2) * (α / (M * β) + 1) * Real.log (α / (M * β) + 1) := by
  have hu : 0 < α / (M * β) := by positivity
  have hu1 : 0 ≤ α / (M * β) + 1 := by positivity
  have hR₀ : 0 < √(α / (M * β)) := Real.sqrt_pos.mpr hu
  have hR₀₁ : √(α / (M * β)) < √(α / (M * β) + 1) := Real.sqrt_lt_sqrt hu.le (by linarith)
  simp only [repairedMillDensity]
  rw [annularMillPotential_eq hR₀ hR₀₁ hx₀ hx₁]
  have hsq₀ : √(α / (M * β)) ^ 2 = α / (M * β) := Real.sq_sqrt hu.le
  have hsq₁ : √(α / (M * β) + 1) ^ 2 = α / (M * β) + 1 := Real.sq_sqrt hu1
  have hpow₄₀ : √(α / (M * β)) ^ 4 = (α / (M * β)) ^ 2 := by
    calc √(α / (M * β)) ^ 4 = (√(α / (M * β)) ^ 2) ^ 2 := by ring
      _ = (α / (M * β)) ^ 2 := by rw [hsq₀]
  have hpow₄₁ : √(α / (M * β) + 1) ^ 4 = (α / (M * β) + 1) ^ 2 := by
    calc √(α / (M * β) + 1) ^ 4 = (√(α / (M * β) + 1) ^ 2) ^ 2 := by ring
      _ = (α / (M * β) + 1) ^ 2 := by rw [hsq₁]
  have hlog : Real.log √(α / (M * β) + 1) = Real.log (α / (M * β) + 1) / 2 :=
    Real.log_sqrt hu1
  rw [hsq₀, hsq₁, hpow₄₀, hpow₄₁, hlog]
  field_simp [Real.pi_ne_zero, hM.ne', hβ.ne']
  ring

end Example10

end Papers.arxiv_1402_4252

end
