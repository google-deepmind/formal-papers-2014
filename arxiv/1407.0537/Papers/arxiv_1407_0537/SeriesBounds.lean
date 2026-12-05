module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaskar Tungatarov, S. A. Abdymanapov, D.
   K. Akhmed-Zaki, "The boundary value problem for second order ordinary linear differential
   equations with variable coefficients", arXiv:1407.0537 (v1), https://arxiv.org/abs/1407.0537.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0537.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Operator Bounds, Series Solutions, and Uniform Estimates for `arXiv:1407.0537v1`

This module proves the inductive norm estimates `(10)` and `(11)` for `B^n u`, `a_k`, and `b_k`,
defines the series solutions `I₁(x)`, `I₂(x)`, `F(x)`, and `u(x)` in `(12)`, proves their
summability and continuity on `[0, x₁]`, and establishes the uniform series bounds `(13)`.

## Main declarations

* `Papers.arxiv_1407_0537.abs_iterIntOpB_le`: inequality `(10)`,
  `|(B^n u)(x)| ≤ 2 |u|₁ (|a|₀ x₁² / 2)^n`.
* `Papers.arxiv_1407_0537.abs_seqA_le`, `Papers.arxiv_1407_0537.abs_seqB_le`: inequalities
  `(11)` for `a_k(x)` and `b_k(x)`.
* `Papers.arxiv_1407_0537.fundSol1`, `Papers.arxiv_1407_0537.fundSol2`: the fundamental
  solutions `I₁(x)` and `I₂(x)`.
* `Papers.arxiv_1407_0537.partSolF`: the particular solution `F(x) = -∑_{k=0}^∞ (B^k g)(x)`.
* `Papers.arxiv_1407_0537.generalSol`: the linear combination `c₁ I₁(x) + c₂ I₂(x) + F(x)`.
* `Papers.arxiv_1407_0537.abs_fundSol1_le`, `Papers.arxiv_1407_0537.abs_fundSol2_le`,
  `Papers.arxiv_1407_0537.abs_partSolF_le`: the uniform series bounds `(13)`.

## Source correspondence

Formalizes equations `(10)`–`(13)` of Section 2 (`main.tex:156–185`) of `arXiv:1407.0537v1`.

## Formalization notes

* With `g(x) = ∫_0^x ∫_y^{x₁} f(t) dt dy`, `partSolF` is defined with the minus sign
  `F(x) = -∑_{k=0}^∞ (B^k g)(x)` so that `F''(x) = f(x) - a(x) F(x)` in `(16)` holds.
* In `(11)` and the `|I₂(x)|` estimate of `(13)`, strict `<` fails at `x = 0` or `|a|₀ = 0`;
  non-strict `≤` holds on all of `[0, x₁]`.
* In `(13)`, the bound for `|I₁(x)|` is `2 x / (2 - |a|₀ x₁²) ≤ 2 x₁ / (2 - |a|₀ x₁²)` (with
  the factor `x` or `x₁` omitted in the numerator of `(13)` at `main.tex:182`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

namespace Papers.arxiv_1407_0537

/-- The contraction ratio `q = |a|₀ · x₁² / 2` governing the Neumann series `(10)`–`(13)`. -/
@[expose] noncomputable def contractionRatio (a : ℝ → ℝ) (x₁ : ℝ) : ℝ :=
  essSupNormOn x₁ a * x₁ ^ 2 / 2

/-- Unfolding lemma for `contractionRatio`. -/
theorem contractionRatio_def (a : ℝ → ℝ) (x₁ : ℝ) :
    contractionRatio a x₁ = essSupNormOn x₁ a * x₁ ^ 2 / 2 :=
  rfl

/-- `contractionRatio` is non-negative. -/
theorem contractionRatio_nonneg (a : ℝ → ℝ) (x₁ : ℝ) : 0 ≤ contractionRatio a x₁ :=
  div_nonneg (mul_nonneg (essSupNormOn_nonneg x₁ a) (sq_nonneg x₁)) (by norm_num)

/-- Under `SmallnessCond a x₁`, `contractionRatio a x₁ < 1`. -/
theorem contractionRatio_lt_one {a : ℝ → ℝ} {x₁ : ℝ} (hsmall : SmallnessCond a x₁) :
    contractionRatio a x₁ < 1 := by
  rw [contractionRatio_def, div_lt_one (by norm_num)]
  exact (smallnessCond_def a x₁).mp hsmall

/-! ### Double-Integral Estimates -/

private lemma integral_sub_le_half_sq (x₁ x : ℝ) :
    ∫ y in (0 : ℝ)..x, (x₁ - y) ≤ x₁ ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..x, (x₁ - y) = x₁ * x - x ^ 2 / 2 := by
    have hcont : Continuous (fun y : ℝ ↦ y) := continuous_id
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 x)]
    simp [integral_id, mul_comm]
  rw [h1]
  nlinarith [sq_nonneg (x₁ - x)]

private lemma integral_half_sq_sub_le {x₁ x : ℝ} (hx₀ : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, (x₁ ^ 2 - y ^ 2) / 2 ≤ x₁ ^ 2 / 2 * x := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) volume 0 x :=
    (continuous_pow 2).intervalIntegrable 0 x
  have h1 : ∫ y in (0 : ℝ)..x, (x₁ ^ 2 - y ^ 2) / 2 =
      (x₁ ^ 2 * x - x ^ 3 / 3) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const hint]
    simp [integral_pow, mul_comm]
    ring
  rw [h1]
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx₀ 3
  nlinarith

private lemma abs_double_integral_le_of_ae_bound {x₁ M : ℝ} (hx₁ : 0 ≤ x₁) (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : InLInfOn x₁ h)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁), |h t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, h t| ≤ M * (x₁ ^ 2 / 2) := by
  have h_inner : ∀ y ∈ Icc 0 x, |∫ t in y..x₁, h t| ≤ M * (x₁ - y) := by
    intro y hy
    have hyx₁ : y ≤ x₁ := le_trans hy.2 hx.2
    have hint_h : IntervalIntegrable h volume y x₁ :=
      (hh.intervalIntegrable hx₁).mono_set (by
        rw [uIcc_of_le hx₁, uIcc_of_le hyx₁]; exact Icc_subset_Icc_left hy.1)
    calc
      |∫ t in y..x₁, h t| ≤ ∫ t in y..x₁, |h t| :=
        intervalIntegral.abs_integral_le_integral_abs hyx₁
      _ ≤ ∫ _t in y..x₁, M := by
        refine intervalIntegral.integral_mono_ae_restrict hyx₁ hint_h.abs
          intervalIntegrable_const ?_
        exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hy.1) le_rfl) hbound
      _ = M * (x₁ - y) := by simp [mul_comm]
  have h_outer_int : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, h t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ (hh.intervalIntegrable hx₁)).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have h_bound_int : IntervalIntegrable (fun y ↦ M * (x₁ - y)) volume 0 x :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
      hx.1
  calc
    |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, h t|
      ≤ ∫ y in (0 : ℝ)..x, |∫ t in y..x₁, h t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ y in (0 : ℝ)..x, M * (x₁ - y) := by
        refine intervalIntegral.integral_mono_on hx.1 h_outer_int.abs h_bound_int ?_
        exact h_inner
    _ = M * ∫ y in (0 : ℝ)..x, (x₁ - y) := intervalIntegral.integral_const_mul M _
    _ ≤ M * (x₁ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (integral_sub_le_half_sq x₁ x) hM

private lemma abs_double_integral_le_of_ae_linear_bound {x₁ M : ℝ} (hx₁ : 0 ≤ x₁) (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : InLInfOn x₁ h)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁), |h t| ≤ M * t)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, h t| ≤ M * (x₁ ^ 2 / 2) * x := by
  have h_inner : ∀ y ∈ Icc 0 x, |∫ t in y..x₁, h t| ≤ M * ((x₁ ^ 2 - y ^ 2) / 2) := by
    intro y hy
    have hyx₁ : y ≤ x₁ := le_trans hy.2 hx.2
    have hint_h : IntervalIntegrable h volume y x₁ :=
      (hh.intervalIntegrable hx₁).mono_set (by
        rw [uIcc_of_le hx₁, uIcc_of_le hyx₁]; exact Icc_subset_Icc_left hy.1)
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ M * t) volume y x₁ :=
      (continuous_const.mul continuous_id).intervalIntegrable y x₁
    calc
      |∫ t in y..x₁, h t| ≤ ∫ t in y..x₁, |h t| :=
        intervalIntegral.abs_integral_le_integral_abs hyx₁
      _ ≤ ∫ t in y..x₁, M * t := by
        refine intervalIntegral.integral_mono_ae_restrict hyx₁ hint_h.abs hint_rhs ?_
        exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hy.1) le_rfl) hbound
      _ = M * ∫ t in y..x₁, t := intervalIntegral.integral_const_mul M _
      _ = M * ((x₁ ^ 2 - y ^ 2) / 2) := by simp [integral_id]
  have h_outer_int : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, h t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ (hh.intervalIntegrable hx₁)).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have h_bound_int : IntervalIntegrable (fun y ↦ M * ((x₁ ^ 2 - y ^ 2) / 2)) volume 0 x := by
    have hcont : Continuous (fun y : ℝ ↦ M * ((x₁ ^ 2 - y ^ 2) / 2)) :=
      continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const 2)
    exact hcont.intervalIntegrable 0 x
  calc
    |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, h t|
      ≤ ∫ y in (0 : ℝ)..x, |∫ t in y..x₁, h t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ y in (0 : ℝ)..x, M * ((x₁ ^ 2 - y ^ 2) / 2) :=
        intervalIntegral.integral_mono_on hx.1 h_outer_int.abs h_bound_int h_inner
    _ = M * ∫ y in (0 : ℝ)..x, (x₁ ^ 2 - y ^ 2) / 2 := intervalIntegral.integral_const_mul M _
    _ ≤ M * (x₁ ^ 2 / 2 * x) :=
        mul_le_mul_of_nonneg_left (integral_half_sq_sub_le hx.1) hM
    _ = M * (x₁ ^ 2 / 2) * x := by ring

/-! ### Bounds `(10)` and `(11)` -/

/-- One-step supremum norm bound `|(Bu)(x)| ≤ |u|₁ · (|a|₀ x₁² / 2)`. -/
theorem abs_intOpB_le {a u : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |intOpB a x₁ u x| ≤ supNormOn x₁ u * contractionRatio a x₁ := by
  have ha_ae := ae_abs_le_essSupNormOn ha
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁),
      |a t * u t| ≤ essSupNormOn x₁ a * supNormOn x₁ u := by
    filter_upwards [ha_ae, ae_restrict_mem measurableSet_Icc] with t hta htx
    rw [abs_mul]
    exact mul_le_mul hta (abs_le_supNormOn hu htx) (abs_nonneg _) (essSupNormOn_nonneg x₁ a)
  have h := abs_double_integral_le_of_ae_bound hx₁
    (mul_nonneg (essSupNormOn_nonneg x₁ a) (supNormOn_nonneg x₁ u))
    (ha.mul_continuousOn hu) hbound hx
  rw [intOpB_def, contractionRatio_def]
  calc
    |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t * u t|
      ≤ essSupNormOn x₁ a * supNormOn x₁ u * (x₁ ^ 2 / 2) := h
    _ = supNormOn x₁ u * (essSupNormOn x₁ a * x₁ ^ 2 / 2) := by ring

/-- Inductive bound `(10)` on `B^n u`: `|(B^n u)(x)| ≤ |u|₁ · (|a|₀ x₁² / 2)^n`. -/
theorem abs_iterIntOpB_le_sharp {a u : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |iterIntOpB a x₁ n u x| ≤ supNormOn x₁ u * contractionRatio a x₁ ^ n := by
  induction n generalizing x with
  | zero =>
    simpa [iterIntOpB_zero] using abs_le_supNormOn hu hx
  | succ n ih =>
    have hcont : ContinuousOn (iterIntOpB a x₁ n u) (Icc 0 x₁) :=
      continuousOn_iterIntOpB hx₁ ha hu n
    have hsup : supNormOn x₁ (iterIntOpB a x₁ n u) ≤
        supNormOn x₁ u * contractionRatio a x₁ ^ n :=
      supNormOn_le hx₁ (fun t ht ↦ ih ht)
    calc
      |iterIntOpB a x₁ (n + 1) u x|
        ≤ supNormOn x₁ (iterIntOpB a x₁ n u) * contractionRatio a x₁ :=
          abs_intOpB_le hx₁ ha hcont hx
      _ ≤ (supNormOn x₁ u * contractionRatio a x₁ ^ n) * contractionRatio a x₁ :=
          mul_le_mul_of_nonneg_right hsup (contractionRatio_nonneg a x₁)
      _ = supNormOn x₁ u * contractionRatio a x₁ ^ (n + 1) := by ring

/-- Equation `(10)` of `arXiv:1407.0537v1`:
`|(B^n u)(x)| ≤ 2 |u|₁ · (|a|₀^n · x₁^{2n} / 2^n)`. -/
theorem abs_iterIntOpB_le {a u : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |iterIntOpB a x₁ n u x| ≤
      2 * supNormOn x₁ u * (essSupNormOn x₁ a ^ n * x₁ ^ (2 * n) / 2 ^ n) := by
  have h1 := abs_iterIntOpB_le_sharp hx₁ ha hu n hx
  have hq : contractionRatio a x₁ ^ n = essSupNormOn x₁ a ^ n * x₁ ^ (2 * n) / 2 ^ n := by
    rw [contractionRatio_def, div_pow, mul_pow, ← pow_mul]
  have hnonneg : 0 ≤ supNormOn x₁ u * contractionRatio a x₁ ^ n :=
    mul_nonneg (supNormOn_nonneg x₁ u) (pow_nonneg (contractionRatio_nonneg a x₁) n)
  rw [← hq]
  linarith

/-- First bound in `(11)`: `|a_k(x)| ≤ (|a|₀^k · x₁^{2k} / 2^k) · x` for all `k ≥ 1` and
`x ∈ [0, x₁]`. -/
theorem abs_seqA_le {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |seqA a x₁ k x| ≤ (essSupNormOn x₁ a ^ k * x₁ ^ (2 * k) / 2 ^ k) * x := by
  have hq : ∀ m : ℕ, contractionRatio a x₁ ^ m = essSupNormOn x₁ a ^ m * x₁ ^ (2 * m) / 2 ^ m := by
    intro m; rw [contractionRatio_def, div_pow, mul_pow, ← pow_mul]
  rw [← hq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m generalizing x with
  | zero =>
    have ha_ae := ae_abs_le_essSupNormOn ha
    have hta_linf : InLInfOn x₁ (fun t ↦ t * a t) := by
      simpa [mul_comm] using ha.mul_continuousOn continuousOn_id
    have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁), |t * a t| ≤ essSupNormOn x₁ a * t := by
      filter_upwards [ha_ae, ae_restrict_mem measurableSet_Icc] with t hta htx
      rw [abs_mul, abs_of_nonneg htx.1]
      calc
        t * |a t| ≤ t * essSupNormOn x₁ a := mul_le_mul_of_nonneg_left hta htx.1
        _ = essSupNormOn x₁ a * t := mul_comm _ _
    have h := abs_double_integral_le_of_ae_linear_bound hx₁ (essSupNormOn_nonneg x₁ a)
      hta_linf hbound hx
    rw [seqA_one, contractionRatio_def, pow_one]
    calc
      |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, t * a t|
        ≤ essSupNormOn x₁ a * (x₁ ^ 2 / 2) * x := h
      _ = essSupNormOn x₁ a * x₁ ^ 2 / 2 * x := by ring
  | succ m ih =>
    have ha_ae := ae_abs_le_essSupNormOn ha
    have hcont := continuousOn_seqA hx₁ ha (m + 1)
    have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁),
        |a t * seqA a x₁ (m + 1) t| ≤
          (essSupNormOn x₁ a * contractionRatio a x₁ ^ (m + 1)) * t := by
      filter_upwards [ha_ae, ae_restrict_mem measurableSet_Icc] with t hta htx
      rw [abs_mul]
      calc
        |a t| * |seqA a x₁ (m + 1) t|
          ≤ essSupNormOn x₁ a * (contractionRatio a x₁ ^ (m + 1) * t) :=
            mul_le_mul hta (ih htx) (abs_nonneg _) (essSupNormOn_nonneg x₁ a)
        _ = (essSupNormOn x₁ a * contractionRatio a x₁ ^ (m + 1)) * t := by ring
    have h := abs_double_integral_le_of_ae_linear_bound hx₁
      (mul_nonneg (essSupNormOn_nonneg x₁ a) (pow_nonneg (contractionRatio_nonneg a x₁) (m + 1)))
      (ha.mul_continuousOn hcont) hbound hx
    rw [seqA_succ_succ, intOpB_def]
    calc
      |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t * seqA a x₁ (m + 1) t|
        ≤ essSupNormOn x₁ a * contractionRatio a x₁ ^ (m + 1) * (x₁ ^ 2 / 2) * x := h
      _ = contractionRatio a x₁ ^ (m + 2) * x := by
        rw [contractionRatio_def]; ring

/-- Sharp second bound for `b_k`: `|b_k(x)| ≤ (|a|₀ x₁² / 2)^k` for `k ≥ 1` and `x ∈ [0, x₁]`. -/
theorem abs_seqB_le_sharp {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |seqB a x₁ k x| ≤ contractionRatio a x₁ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m generalizing x with
  | zero =>
    have h := abs_double_integral_le_of_ae_bound hx₁ (essSupNormOn_nonneg x₁ a) ha
      (ae_abs_le_essSupNormOn ha) hx
    rw [seqB_one, contractionRatio_def, pow_one]
    calc
      |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t|
        ≤ essSupNormOn x₁ a * (x₁ ^ 2 / 2) := h
      _ = essSupNormOn x₁ a * x₁ ^ 2 / 2 := by ring
  | succ m ih =>
    have ha_ae := ae_abs_le_essSupNormOn ha
    have hcont := continuousOn_seqB hx₁ ha (m + 1)
    have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 x₁),
        |a t * seqB a x₁ (m + 1) t| ≤ essSupNormOn x₁ a * contractionRatio a x₁ ^ (m + 1) := by
      filter_upwards [ha_ae, ae_restrict_mem measurableSet_Icc] with t hta htx
      rw [abs_mul]
      exact mul_le_mul hta (ih htx) (abs_nonneg _) (essSupNormOn_nonneg x₁ a)
    have h := abs_double_integral_le_of_ae_bound hx₁
      (mul_nonneg (essSupNormOn_nonneg x₁ a) (pow_nonneg (contractionRatio_nonneg a x₁) (m + 1)))
      (ha.mul_continuousOn hcont) hbound hx
    rw [seqB_succ_succ, intOpB_def]
    calc
      |∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t * seqB a x₁ (m + 1) t|
        ≤ essSupNormOn x₁ a * contractionRatio a x₁ ^ (m + 1) * (x₁ ^ 2 / 2) := h
      _ = contractionRatio a x₁ ^ (m + 2) := by
        rw [contractionRatio_def]; ring

/-- Second bound in `(11)`: `|b_k(x)| ≤ 2 · (|a|₀^k · x₁^{2k} / 2^k)` for `k ≥ 1`. -/
theorem abs_seqB_le {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |seqB a x₁ k x| ≤ 2 * (essSupNormOn x₁ a ^ k * x₁ ^ (2 * k) / 2 ^ k) := by
  have h1 := abs_seqB_le_sharp hx₁ ha k hk hx
  have hq : contractionRatio a x₁ ^ k = essSupNormOn x₁ a ^ k * x₁ ^ (2 * k) / 2 ^ k := by
    rw [contractionRatio_def, div_pow, mul_pow, ← pow_mul]
  rw [← hq]
  have hnonneg : 0 ≤ contractionRatio a x₁ ^ k := pow_nonneg (contractionRatio_nonneg a x₁) k
  linarith

/-! ### Series Solutions `(12)` and Bounds `(13)` -/

/-- The first fundamental solution `I₁(x) = x + ∑_{k=1}^∞ a_k(x)` in `(12)`. -/
@[expose] noncomputable def fundSol1 (a : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  x + ∑' k : ℕ, seqA a x₁ (k + 1) x

/-- Unfolding lemma for `fundSol1`. -/
theorem fundSol1_def (a : ℝ → ℝ) (x₁ x : ℝ) :
    fundSol1 a x₁ x = x + ∑' k : ℕ, seqA a x₁ (k + 1) x :=
  rfl

/-- The second fundamental solution `I₂(x) = 1 + ∑_{k=1}^∞ b_k(x)` in `(12)`. -/
@[expose] noncomputable def fundSol2 (a : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  1 + ∑' k : ℕ, seqB a x₁ (k + 1) x

/-- Unfolding lemma for `fundSol2`. -/
theorem fundSol2_def (a : ℝ → ℝ) (x₁ x : ℝ) :
    fundSol2 a x₁ x = 1 + ∑' k : ℕ, seqB a x₁ (k + 1) x :=
  rfl

/-- The particular solution `F(x) = -∑_{k=0}^∞ (B^k g)(x)` solving `F'' + a F = f`. -/
@[expose] noncomputable def partSolF (a f : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  -∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x

/-- Unfolding lemma for `partSolF`. -/
theorem partSolF_def (a f : ℝ → ℝ) (x₁ x : ℝ) :
    partSolF a f x₁ x = -∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x :=
  rfl

/-- The general solution formula `u(x) = c₁ I₁(x) + c₂ I₂(x) + F(x)` in `(12)`. -/
@[expose] noncomputable def generalSol (a f : ℝ → ℝ) (x₁ c₁ c₂ x : ℝ) : ℝ :=
  c₁ * fundSol1 a x₁ x + c₂ * fundSol2 a x₁ x + partSolF a f x₁ x

/-- Unfolding lemma for `generalSol`. -/
theorem generalSol_def (a f : ℝ → ℝ) (x₁ c₁ c₂ x : ℝ) :
    generalSol a f x₁ c₁ c₂ x = c₁ * fundSol1 a x₁ x + c₂ * fundSol2 a x₁ x + partSolF a f x₁ x :=
  rfl

private lemma abs_seqA_succ_le_geom {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |seqA a x₁ (k + 1) x| ≤ (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k := by
  have h1 := abs_seqA_le hx₁ ha (k + 1) (by omega) hx
  have hq : contractionRatio a x₁ ^ (k + 1) =
      essSupNormOn x₁ a ^ (k + 1) * x₁ ^ (2 * (k + 1)) / 2 ^ (k + 1) := by
    rw [contractionRatio_def, div_pow, mul_pow, ← pow_mul]
  rw [← hq] at h1
  calc
    |seqA a x₁ (k + 1) x| ≤ contractionRatio a x₁ ^ (k + 1) * x := h1
    _ = (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k := by ring

/-- Summability of `k ↦ seqA a x₁ (k + 1) x` for `x ∈ [0, x₁]`. -/
theorem summable_seqA {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    Summable (fun k : ℕ ↦ seqA a x₁ (k + 1) x) := by
  have hgeom : Summable (fun k : ℕ ↦ (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_seqA_succ_le_geom hx₁ ha k hx

/-- Summability of `k ↦ seqB a x₁ (k + 1) x` for `x ∈ [0, x₁]`. -/
theorem summable_seqB {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    Summable (fun k : ℕ ↦ seqB a x₁ (k + 1) x) := by
  have hgeom : Summable (fun k : ℕ ↦ contractionRatio a x₁ * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, ← pow_succ']
  exact abs_seqB_le_sharp hx₁ ha (k + 1) (by omega) hx

/-- Summability of `k ↦ iterIntOpB a x₁ k (inhomTermG f x₁) x` for `x ∈ [0, x₁]`. -/
theorem summable_iterIntOpB_g {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    Summable (fun k : ℕ ↦ iterIntOpB a x₁ k (inhomTermG f x₁) x) := by
  have hg := continuousOn_inhomTermG hx₁ hf
  have hgeom : Summable (fun k : ℕ ↦ supNormOn x₁ (inhomTermG f x₁) * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_iterIntOpB_le_sharp hx₁ ha hg k hx

/-- Uniform convergence of `∑_{k=0}^∞ seqA a x₁ (k + 1) x` on `[0, x₁]`. -/
theorem tendstoUniformlyOn_seqA {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, seqA a x₁ (k + 1) x)
      (fun x ↦ ∑' k : ℕ, seqA a x₁ (k + 1) x) atTop (Icc 0 x₁) := by
  refine tendstoUniformlyOn_tsum_nat
    (u := fun k ↦ (contractionRatio a x₁ * x₁) * contractionRatio a x₁ ^ k)
    ((summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _) fun k x hx ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |seqA a x₁ (k + 1) x| ≤ (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k :=
      abs_seqA_succ_le_geom hx₁ ha k hx
    _ ≤ (contractionRatio a x₁ * x₁) * contractionRatio a x₁ ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx.2 (contractionRatio_nonneg a x₁))
          (pow_nonneg (contractionRatio_nonneg a x₁) _)

/-- Uniform convergence of `∑_{k=0}^∞ seqB a x₁ (k + 1) x` on `[0, x₁]`. -/
theorem tendstoUniformlyOn_seqB {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, seqB a x₁ (k + 1) x)
      (fun x ↦ ∑' k : ℕ, seqB a x₁ (k + 1) x) atTop (Icc 0 x₁) := by
  refine tendstoUniformlyOn_tsum_nat
    (u := fun k ↦ contractionRatio a x₁ * contractionRatio a x₁ ^ k)
    ((summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _) fun k x hx ↦ ?_
  rw [Real.norm_eq_abs, ← pow_succ']
  exact abs_seqB_le_sharp hx₁ ha (k + 1) (by omega) hx

/-- Uniform convergence of `∑_{k=0}^∞ iterIntOpB a x₁ k (inhomTermG f x₁) x` on `[0, x₁]`. -/
theorem tendstoUniformlyOn_iterIntOpB_g {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, iterIntOpB a x₁ k (inhomTermG f x₁) x)
      (fun x ↦ ∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x) atTop (Icc 0 x₁) := by
  have hg := continuousOn_inhomTermG hx₁ hf
  refine tendstoUniformlyOn_tsum_nat
    (u := fun k ↦ supNormOn x₁ (inhomTermG f x₁) * contractionRatio a x₁ ^ k)
    ((summable_geometric_of_lt_one (contractionRatio_nonneg a x₁)
      (contractionRatio_lt_one hsmall)).mul_left _) fun k x hx ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_iterIntOpB_le_sharp hx₁ ha hg k hx

private lemma continuousOn_sum_range {s : Set ℝ} {f : ℕ → ℝ → ℝ} (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k ∈ Finset.range n, f k x) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun k hk ↦ hf k ?_).add (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))

/-- `I₁(x)` is continuous on `[0, x₁]`. -/
theorem continuousOn_fundSol1 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) : ContinuousOn (fundSol1 a x₁) (Icc 0 x₁) := by
  refine continuousOn_id.add
    ((tendstoUniformlyOn_seqA hx₁ ha hsmall).continuousOn
      (Eventually.of_forall fun n ↦ ?_).frequently)
  exact continuousOn_sum_range n fun k _ ↦ continuousOn_seqA hx₁ ha (k + 1)

/-- `I₂(x)` is continuous on `[0, x₁]`. -/
theorem continuousOn_fundSol2 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) : ContinuousOn (fundSol2 a x₁) (Icc 0 x₁) := by
  refine continuousOn_const.add
    ((tendstoUniformlyOn_seqB hx₁ ha hsmall).continuousOn
      (Eventually.of_forall fun n ↦ ?_).frequently)
  exact continuousOn_sum_range n fun k _ ↦ continuousOn_seqB hx₁ ha (k + 1)

/-- `F(x)` is continuous on `[0, x₁]`. -/
theorem continuousOn_partSolF {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) :
    ContinuousOn (partSolF a f x₁) (Icc 0 x₁) := by
  have hg := continuousOn_inhomTermG hx₁ hf
  refine ((tendstoUniformlyOn_iterIntOpB_g hx₁ ha hf hsmall).continuousOn
    (Eventually.of_forall fun n ↦ ?_).frequently).neg
  exact continuousOn_sum_range n fun k _ ↦ continuousOn_iterIntOpB hx₁ ha hg k

/-- First bound in `(13)`: `|I₁(x)| ≤ 2 x / (2 - |a|₀ x₁²) ≤ 2 x₁ / (2 - |a|₀ x₁²)`. -/
theorem abs_fundSol1_le {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |fundSol1 a x₁ x| ≤ 2 * x / (2 - essSupNormOn x₁ a * x₁ ^ 2) ∧
      |fundSol1 a x₁ x| ≤ 2 * x₁ / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
  have hq0 := contractionRatio_nonneg a x₁
  have hq1 := contractionRatio_lt_one hsmall
  have hsum_geom : Summable (fun k : ℕ ↦ (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum_bound : |∑' k : ℕ, seqA a x₁ (k + 1) x| ≤
      (contractionRatio a x₁ * x) * (1 - contractionRatio a x₁)⁻¹ := by
    calc
      |∑' k : ℕ, seqA a x₁ (k + 1) x|
        ≤ ∑' k : ℕ, |seqA a x₁ (k + 1) x| := by
          simpa [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_seqA hx₁ ha hsmall hx).norm
      _ ≤ ∑' k : ℕ, (contractionRatio a x₁ * x) * contractionRatio a x₁ ^ k :=
          Summable.tsum_le_tsum (fun k ↦ abs_seqA_succ_le_geom hx₁ ha k hx)
            (summable_seqA hx₁ ha hsmall hx).abs hsum_geom
      _ = (contractionRatio a x₁ * x) * (1 - contractionRatio a x₁)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hdenom : 0 < 2 - essSupNormOn x₁ a * x₁ ^ 2 :=
    sub_pos.mpr ((smallnessCond_def a x₁).mp hsmall)
  have h1 : |fundSol1 a x₁ x| ≤ 2 * x / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
    rw [fundSol1_def]
    calc
      |x + ∑' k : ℕ, seqA a x₁ (k + 1) x|
        ≤ |x| + |∑' k : ℕ, seqA a x₁ (k + 1) x| := abs_add_le _ _
      _ = x + |∑' k : ℕ, seqA a x₁ (k + 1) x| := by rw [abs_of_nonneg hx.1]
      _ ≤ x + (contractionRatio a x₁ * x) * (1 - contractionRatio a x₁)⁻¹ := by linarith
      _ = 2 * x / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
        have hne : 1 - contractionRatio a x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
        have hne2 : 2 - essSupNormOn x₁ a * x₁ ^ 2 ≠ 0 := ne_of_gt hdenom
        rw [contractionRatio_def] at hne ⊢
        field_simp [hne, hne2]
        ring
  refine ⟨h1, h1.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith [hx.2]) (le_of_lt hdenom)

/-- Second bound in `(13)`: `|I₂(x)| ≤ (2 + |a|₀ x₁²) / (2 - |a|₀ x₁²)`. -/
theorem abs_fundSol2_le {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |fundSol2 a x₁ x| ≤
      (2 + essSupNormOn x₁ a * x₁ ^ 2) / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
  have hq0 := contractionRatio_nonneg a x₁
  have hq1 := contractionRatio_lt_one hsmall
  have hsum_geom : Summable (fun k : ℕ ↦ contractionRatio a x₁ * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum_bound : |∑' k : ℕ, seqB a x₁ (k + 1) x| ≤
      contractionRatio a x₁ * (1 - contractionRatio a x₁)⁻¹ := by
    calc
      |∑' k : ℕ, seqB a x₁ (k + 1) x|
        ≤ ∑' k : ℕ, |seqB a x₁ (k + 1) x| := by
          simpa [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_seqB hx₁ ha hsmall hx).norm
      _ ≤ ∑' k : ℕ, contractionRatio a x₁ * contractionRatio a x₁ ^ k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_seqB hx₁ ha hsmall hx).abs hsum_geom
          rw [← pow_succ']
          exact abs_seqB_le_sharp hx₁ ha (k + 1) (by omega) hx
      _ = contractionRatio a x₁ * (1 - contractionRatio a x₁)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hdenom : 0 < 2 - essSupNormOn x₁ a * x₁ ^ 2 :=
    sub_pos.mpr ((smallnessCond_def a x₁).mp hsmall)
  have hq_nonneg : 0 ≤ essSupNormOn x₁ a * x₁ ^ 2 :=
    mul_nonneg (essSupNormOn_nonneg x₁ a) (sq_nonneg x₁)
  rw [fundSol2_def]
  calc
    |1 + ∑' k : ℕ, seqB a x₁ (k + 1) x|
      ≤ |1| + |∑' k : ℕ, seqB a x₁ (k + 1) x| := abs_add_le _ _
    _ ≤ 1 + contractionRatio a x₁ * (1 - contractionRatio a x₁)⁻¹ := by norm_num; linarith
    _ = 2 / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
      have hne : 1 - contractionRatio a x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
      have hne2 : 2 - essSupNormOn x₁ a * x₁ ^ 2 ≠ 0 := ne_of_gt hdenom
      rw [contractionRatio_def] at hne ⊢
      field_simp [hne, hne2]
      ring
    _ ≤ (2 + essSupNormOn x₁ a * x₁ ^ 2) / (2 - essSupNormOn x₁ a * x₁ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenom)

/-- Third bound in `(13)`: `|F(x)| ≤ |g|₁ · (2 + |a|₀ x₁²) / (2 - |a|₀ x₁²)`. -/
theorem abs_partSolF_le {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |partSolF a f x₁ x| ≤ supNormOn x₁ (inhomTermG f x₁) *
      ((2 + essSupNormOn x₁ a * x₁ ^ 2) / (2 - essSupNormOn x₁ a * x₁ ^ 2)) := by
  have hq0 := contractionRatio_nonneg a x₁
  have hq1 := contractionRatio_lt_one hsmall
  have hg := continuousOn_inhomTermG hx₁ hf
  have hsum_geom :
      Summable (fun k : ℕ ↦ supNormOn x₁ (inhomTermG f x₁) * contractionRatio a x₁ ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum_bound : |∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x| ≤
      supNormOn x₁ (inhomTermG f x₁) * (1 - contractionRatio a x₁)⁻¹ := by
    calc
      |∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x|
        ≤ ∑' k : ℕ, |iterIntOpB a x₁ k (inhomTermG f x₁) x| := by
          simpa [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_iterIntOpB_g hx₁ ha hf hsmall hx).norm
      _ ≤ ∑' k : ℕ, supNormOn x₁ (inhomTermG f x₁) * contractionRatio a x₁ ^ k :=
          Summable.tsum_le_tsum (fun k ↦ abs_iterIntOpB_le_sharp hx₁ ha hg k hx)
            (summable_iterIntOpB_g hx₁ ha hf hsmall hx).abs hsum_geom
      _ = supNormOn x₁ (inhomTermG f x₁) * (1 - contractionRatio a x₁)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hdenom : 0 < 2 - essSupNormOn x₁ a * x₁ ^ 2 :=
    sub_pos.mpr ((smallnessCond_def a x₁).mp hsmall)
  rw [partSolF_def, abs_neg]
  calc
    |∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x|
      ≤ supNormOn x₁ (inhomTermG f x₁) * (1 - contractionRatio a x₁)⁻¹ := htsum_bound
    _ ≤ supNormOn x₁ (inhomTermG f x₁) *
          ((2 + essSupNormOn x₁ a * x₁ ^ 2) / (2 - essSupNormOn x₁ a * x₁ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (supNormOn_nonneg x₁ _)
      have hne : 1 - contractionRatio a x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
      have hne2 : 2 - essSupNormOn x₁ a * x₁ ^ 2 ≠ 0 := ne_of_gt hdenom
      have hq_nonneg : 0 ≤ essSupNormOn x₁ a * x₁ ^ 2 :=
        mul_nonneg (essSupNormOn_nonneg x₁ a) (sq_nonneg x₁)
      have heq : (1 - contractionRatio a x₁)⁻¹ = 2 / (2 - essSupNormOn x₁ a * x₁ ^ 2) := by
        rw [contractionRatio_def] at hne ⊢
        field_simp [hne, hne2]
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenom)

end Papers.arxiv_1407_0537
