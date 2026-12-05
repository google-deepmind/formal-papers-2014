module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Sun, Gang Zhu, Chao Shen, Xuan Li,
   Zhangdui Zhong, "A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered
   Communication Networks", arXiv:1403.3665 (v1), https://arxiv.org/abs/1403.3665. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_3665.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Unguarded Domain Bounds in `arXiv:1403.3665v1`

This module provides compiling Lean 4 counterexamples on genuine `WpcnParams 1` parameters
demonstrating why the implicit upper bound $\bar{R} < \frac{\gamma_i \tau_0}{\ln 2}$ and
positivity hypothesis $\tau_0 > 0, \bar{R} > 0$ are necessary in Lemma 2 (`IGBSG_V7.tex:277-286`).

## Main declarations

- `errataBenchmarkParams`: genuine single-user `WpcnParams 1` instance with
  $\gamma_0 = 1$.
- `lemma2_unbounded_target_no_solution`: for $\tau_0 = 1/2$ and $\bar{R} = 1$, we have
  $\bar{R} > \frac{\gamma_0 \tau_0}{\ln 2}$ and $R(\gamma_0, \tau_0, \tau_1) < \bar{R}$ for
  every $\tau_1 \ge 0$, so Eq. (15b) has no solution.
- `lemma2_unbounded_target_no_fixed_point`: for the same parameters, the fixed-point map
  $f(x) = \bar{R} / \log_2(1 + \gamma_0 \tau_0 / x)$ satisfies $x < f(x)$ for all $x > 0$, so
  no positive fixed point exists.
- `lemma2_zero_wpt_time_nonunique`: when $\tau_0 = 0$ and $\bar{R} = 0$, every
  $\tau_1 \in [0, 1]$ satisfies $R(\gamma_0, 0, \tau_1) = 0$, violating uniqueness.

## Source correspondence

- `IGBSG_V7.tex:277-286` (Lemma 2, Eq. (15b), Eq. (16))

## Formalization notes

See `Papers/arxiv-1403.3665/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1403_3665

/-- Genuine single-user WPCN parameter configuration with $\xi_0 = 1/2$, $h_0 = g_0 = 1$,
$\sigma_0^2 = 1/2$, $P_{\max} = 1$, and $\Gamma = 1$, yielding $\gamma_0 = 1$. -/
noncomputable def errataBenchmarkParams : WpcnParams 1 where
  ξ := fun _ ↦ (1 : ℝ) / 2
  h := fun _ ↦ 1
  g := fun _ ↦ 1
  σSq := fun _ ↦ (1 : ℝ) / 2
  pMax := 1
  snrGap := 1
  hξ₀ := fun _ ↦ by norm_num
  hξ₁ := fun _ ↦ by norm_num
  hh := fun _ ↦ by norm_num
  hg := fun _ ↦ by norm_num
  hσ := fun _ ↦ by norm_num
  hpMax := by norm_num
  hGamma := by norm_num

@[simp]
theorem errataBenchmarkParams_snrFactor :
    errataBenchmarkParams.snrFactor 0 = 1 := by
  rw [WpcnParams.snrFactor_def]
  simp only [errataBenchmarkParams]
  norm_num

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

/-- Counterexample to unguarded solvability of Eq. (15b) in Lemma 2 (`IGBSG_V7.tex:277-283`):
on `errataBenchmarkParams` ($\gamma_0 = 1$) with $\tau_0 = 1/2 \in (0, 1)$ and $\bar{R} = 1$,
we have $\frac{\gamma_0 \tau_0}{\ln 2} < \bar{R}$ and $R(\gamma_0, \tau_0, \tau_1) < \bar{R}$ for
all $\tau_1 \ge 0$, so no solution exists. -/
theorem lemma2_unbounded_target_no_solution :
    let P := errataBenchmarkParams
    let τ₀ : ℝ := 1 / 2
    let Rbar : ℝ := 1
    P.snrFactor 0 * τ₀ / Real.log 2 < Rbar ∧
      ∀ τ₁ : ℝ, 0 ≤ τ₁ → userThroughput (P.snrFactor 0) τ₀ τ₁ ≠ Rbar := by
  intro P τ₀ Rbar
  have hγ : P.snrFactor 0 = 1 := errataBenchmarkParams_snrFactor
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  refine ⟨?_, fun τ₁ hτ₁ heq ↦ ?_⟩
  · rw [hγ]
    dsimp only [τ₀, Rbar]
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  · rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
    · rw [userThroughput_zero_right] at heq
      dsimp only [Rbar] at heq
      norm_num at heq
    rw [userThroughput_def, hγ] at heq
    dsimp only [τ₀, Rbar] at heq
    have harg_pos : 0 < 1 + 1 * ((1 : ℝ) / 2) / τ₁ := by
      have : 0 < 1 * ((1 : ℝ) / 2) / τ₁ := div_pos (by norm_num) hτ₁_pos
      linarith
    have hlog_lt : Real.log (1 + 1 * ((1 : ℝ) / 2) / τ₁) < 1 * ((1 : ℝ) / 2) / τ₁ := by
      have hne : 1 + 1 * ((1 : ℝ) / 2) / τ₁ ≠ 1 := by
        have : 0 < 1 * ((1 : ℝ) / 2) / τ₁ := div_pos (by norm_num) hτ₁_pos
        linarith
      linarith [Real.log_lt_sub_one_of_pos harg_pos hne]
    have hmul_lt : τ₁ * Real.logb 2 (1 + 1 * ((1 : ℝ) / 2) / τ₁) < 1 := by
      simp only [Real.logb]
      have h1 : τ₁ * (Real.log (1 + 1 * ((1 : ℝ) / 2) / τ₁) / Real.log 2) <
          τ₁ * ((1 * ((1 : ℝ) / 2) / τ₁) / Real.log 2) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog_lt hlog2_pos) hτ₁_pos
      have h2 : τ₁ * ((1 * ((1 : ℝ) / 2) / τ₁) / Real.log 2) = (1 / 2) / Real.log 2 := by
        field_simp [hτ₁_pos.ne']
      rw [h2] at h1
      have h3 : (1 : ℝ) / 2 / Real.log 2 < 1 := by
        rw [div_lt_iff₀ hlog2_pos]
        linarith
      linarith
    linarith

/-- Counterexample to unguarded fixed-point convergence in Lemma 2 (`IGBSG_V7.tex:278-286`):
when $\gamma_0 = 1$, $\tau_0 = 1/2$, and $\bar{R} = 1$, the iteration map
$f(x) = \bar{R} / \log_2(1 + \gamma_0 \tau_0 / x)$ satisfies $x < f(x)$ for every $x > 0$, so
no positive fixed point exists. -/
theorem lemma2_unbounded_target_no_fixed_point :
    let P := errataBenchmarkParams
    let τ₀ : ℝ := 1 / 2
    let Rbar : ℝ := 1
    ∀ x : ℝ, 0 < x → x < Rbar / Real.logb 2 (1 + P.snrFactor 0 * τ₀ / x) := by
  intro P τ₀ Rbar x hx
  have hγ : P.snrFactor 0 = 1 := errataBenchmarkParams_snrFactor
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [hγ]
  dsimp only [τ₀, Rbar]
  have hdiv_pos : 0 < 1 * ((1 : ℝ) / 2) / x := div_pos (by norm_num) hx
  have harg_pos : 0 < 1 + 1 * ((1 : ℝ) / 2) / x := by linarith
  have hlog_pos : 0 < Real.logb 2 (1 + 1 * ((1 : ℝ) / 2) / x) :=
    Real.logb_pos (by norm_num) (by linarith)
  rw [lt_div_iff₀ hlog_pos]
  simp only [Real.logb]
  have hlog_lt : Real.log (1 + 1 * ((1 : ℝ) / 2) / x) < 1 * ((1 : ℝ) / 2) / x := by
    linarith [Real.log_lt_sub_one_of_pos harg_pos (by linarith)]
  calc
    x * (Real.log (1 + 1 * ((1 : ℝ) / 2) / x) / Real.log 2)
      < x * ((1 * ((1 : ℝ) / 2) / x) / Real.log 2) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog_lt hlog2_pos) hx
    _ = ((1 : ℝ) / 2) / Real.log 2 := by field_simp [hx.ne']
    _ < 1 := by
        rw [div_lt_iff₀ hlog2_pos]
        linarith

/-- Boundary degeneracy at $\tau_0 = 0, \bar{R} = 0$: every $\tau_1 \in [0, 1]$ solves
Eq. (15b), so the solution is not unique without $\tau_0 > 0$ and $\bar{R} > 0$. -/
theorem lemma2_zero_wpt_time_nonunique (τ₁ : ℝ) :
    userThroughput (errataBenchmarkParams.snrFactor 0) 0 τ₁ = 0 :=
  userThroughput_zero_left _ τ₁

end Papers.arxiv_1403_3665
