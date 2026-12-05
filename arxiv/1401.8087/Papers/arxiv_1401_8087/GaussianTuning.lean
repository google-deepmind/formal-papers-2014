module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Bierkens,
   "Non-reversible Metropolis-Hastings", arXiv:1401.8087 (arXiv:1401.8087v3),
   https://arxiv.org/abs/1401.8087 (Stat. Comput. 26, 1213-1228, 2016,
   DOI: 10.1007/s11222-015-9598-x). Original paper copyright (c) 2014 Joris Bierkens,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1401_8087.GaussianNRMH
public import Papers.arxiv_1401_8087.LyapunovBounds

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Parameter Tuning, Empirical Autocorrelation, and 3D Gaussian Benchmark

This module formalizes the step-size, diffusivity, and vorticity-scaling optimization from
Remark 4.3, the empirical autocorrelation function from Section 4.4, and the three-dimensional
Hwang–Hwang-Ma–Sheu Gaussian benchmark from Section 4.4.1 of Joris Bierkens,
*Non-reversible Metropolis–Hastings* (`arXiv:1401.8087v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1401.8087».ouMaxSigmaSq`, `Papers.«arxiv-1401.8087».ouMaxSigma`,
  `Papers.«arxiv-1401.8087».ouMaxVorticityScale`, `Papers.«arxiv-1401.8087».ouStepsizeObjective`,
  `Papers.«arxiv-1401.8087».ouStepsizeObjective_two_div`,
  `Papers.«arxiv-1401.8087».ouStepsizeObjective_pos`.
* `Papers.«arxiv-1401.8087».ouOptimalStepsizeLt`,
  `Papers.«arxiv-1401.8087».ouOptimalStepsizeLt_quadratic`,
  `Papers.«arxiv-1401.8087».ouOptimalStepsizeLt_mem_Ioo`,
  `Papers.«arxiv-1401.8087».ouStepsizeObjective_lt_of_ne_lt`,
  `Papers.«arxiv-1401.8087».isMaxOn_ouStepsizeObjective_lt`.
* `Papers.«arxiv-1401.8087».ouOptimalStepsizeEq`,
  `Papers.«arxiv-1401.8087».ouOptimalStepsizeEq_mem_Ioo`,
  `Papers.«arxiv-1401.8087».ouMaxSigmaSq_ouOptimalStepsizeEq`,
  `Papers.«arxiv-1401.8087».ouStepsizeObjective_lt_of_ne_eq`,
  `Papers.«arxiv-1401.8087».isMaxOn_ouStepsizeObjective_eq`,
  `Papers.«arxiv-1401.8087».ouOptimalStepsize`,
  `Papers.«arxiv-1401.8087».ouOptimalStepsize_mem_Ioo`,
  `Papers.«arxiv-1401.8087».ouStepsizeObjective_lt_ouOptimalStepsize`,
  `Papers.«arxiv-1401.8087».isMaxOn_ouStepsizeObjective_ouOptimalStepsize`.
* `Papers.«arxiv-1401.8087».ouHeuristicStepsize`,
  `Papers.«arxiv-1401.8087».tendsto_mul_ouOptimalStepsizeLt`,
  `Papers.«arxiv-1401.8087».tendsto_ouMaxSigmaSq_ouHeuristicStepsize`,
  `Papers.«arxiv-1401.8087».exists_commuting_nonreversible_ouConstC1_lt_ouConstC2`.
* `Papers.«arxiv-1401.8087».empiricalMean`, `Papers.«arxiv-1401.8087».empiricalAutocorr`,
  `Papers.«arxiv-1401.8087».empiricalAutocorr_zero_nonneg`,
  `Papers.«arxiv-1401.8087».empiricalAutocorr_add_const`.
* `Papers.«arxiv-1401.8087».hwangTargetCov`, `Papers.«arxiv-1401.8087».hwangSkewMatrix`,
  `Papers.«arxiv-1401.8087».posDef_hwangTargetCov`,
  `Papers.«arxiv-1401.8087».transpose_hwangSkewMatrix`,
  `Papers.«arxiv-1401.8087».not_commute_hwangSkewMatrix_hwangTargetCov`,
  `Papers.«arxiv-1401.8087».spectralAbscissa_neg_inv_hwangTargetCov`,
  `Papers.«arxiv-1401.8087».charpoly_ouDrift_hwang`,
  `Papers.«arxiv-1401.8087».spectralAbscissa_ouDrift_hwang`,
  `Papers.«arxiv-1401.8087».spectralAbscissa_ouDrift_hwang_eq_neg_trace_div_three`,
  `Papers.«arxiv-1401.8087».spectralAbscissa_ouDrift_hwang_lt_reversible`,
  `Papers.«arxiv-1401.8087».ouTunedGaussianNRMHKernel`,
  `Papers.«arxiv-1401.8087».invariant_ouTunedGaussianNRMHKernel`,
  `Papers.«arxiv-1401.8087».isReversible_ouTunedGaussianNRMHKernel_iff`,
  `Papers.«arxiv-1401.8087».hwangGaussianNRMHKernel_invariant_and_nonreversible`.

## Source correspondence

* Section 4.3, Remark 4.3 (Eq. (28)) and Figure 1: `ouMaxSigmaSq`, `ouMaxSigma`,
  `ouMaxVorticityScale`, `ouStepsizeObjective`, `ouOptimalStepsizeLt`,
  `ouOptimalStepsizeLt_mem_Ioo`, `ouStepsizeObjective_lt_of_ne_lt`, `ouOptimalStepsizeEq`,
  `ouMaxSigmaSq_ouOptimalStepsizeEq`, `ouStepsizeObjective_lt_of_ne_eq`, `ouOptimalStepsize`,
  `ouHeuristicStepsize`, `tendsto_mul_ouOptimalStepsizeLt`,
  `tendsto_ouMaxSigmaSq_ouHeuristicStepsize`,
  `exists_commuting_nonreversible_ouConstC1_lt_ouConstC2`, `ouTunedGaussianNRMHKernel`,
  `invariant_ouTunedGaussianNRMHKernel`, `isReversible_ouTunedGaussianNRMHKernel_iff`.
* Section 4.4: `empiricalMean`, `empiricalAutocorr`, `empiricalAutocorr_zero_nonneg`,
  `empiricalAutocorr_add_const`.
* Section 4.4.1: `hwangTargetCov`, `hwangSkewMatrix`, `posDef_hwangTargetCov`,
  `transpose_hwangSkewMatrix`, `not_commute_hwangSkewMatrix_hwangTargetCov`,
  `spectralAbscissa_neg_inv_hwangTargetCov`, `charpoly_ouDrift_hwang`,
  `spectralAbscissa_ouDrift_hwang`, `spectralAbscissa_ouDrift_hwang_eq_neg_trace_div_three`,
  `spectralAbscissa_ouDrift_hwang_lt_reversible`,
  `hwangGaussianNRMHKernel_invariant_and_nonreversible`.

## Formalization Notes

* In Remark 4.3, the parenthetical note states that $C_1 < C_2$ is the case in which $S$ and $V$
  do not commute. Commutativity of $S$ and $V$ does not imply $C_1 = C_2$
  (`exists_commuting_nonreversible_ouConstC1_lt_ouConstC2`), nor does non-reversibility imply
  $C_1 < C_2$ (`exists_nonreversible_ouConstC1_eq_ouConstC2`).
* In Remark 4.3, the first-order large-$n$ approximation is written $h \approx 4 / (C_2 (n + 2))$.
  For fixed $0 < C_1 < C_2$, the exact maximizer $h_n^\star$ in Eq. (28) satisfies
  $n h_n^\star \to 4 / C_1$ rather than $4 / C_2$ as $n \to \infty$
  (`tendsto_mul_ouOptimalStepsizeLt`), whereas the simplified heuristic step size
  $h_n = 4 / (C_2 (n + 2))$ satisfies $h_n \in (0, 2 / C_2)$ and
  $(n + 2)(1 - \sigma^2(h_n)) \to 2 C_1 / C_2$ (`tendsto_ouMaxSigmaSq_ouHeuristicStepsize`).
-/

public section

noncomputable section

namespace Papers.arxiv_1401_8087

open Filter Matrix Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Maximal Diffusivity, Vorticity Scaling, and Step-Size Objective -/

section ObjectiveDefs

/-- Maximal admissible squared diffusivity $\sigma^2(h) = (2 - h C_2) / (2 - h (C_2 - C_1))$. -/
def ouMaxSigmaSq (C₁ C₂ h : ℝ) : ℝ := (2 - h * C₂) / (2 - h * (C₂ - C₁))
theorem ouMaxSigmaSq_def (C₁ C₂ h : ℝ) :
    ouMaxSigmaSq C₁ C₂ h = (2 - h * C₂) / (2 - h * (C₂ - C₁)) := by rfl

/-- Maximal admissible diffusivity multiplier $\sigma(h) = \sqrt{\sigma^2(h)}$. -/
def ouMaxSigma (C₁ C₂ h : ℝ) : ℝ := Real.sqrt (ouMaxSigmaSq C₁ C₂ h)
theorem ouMaxSigma_def (C₁ C₂ h : ℝ) : ouMaxSigma C₁ C₂ h = Real.sqrt (ouMaxSigmaSq C₁ C₂ h) := by
  rfl

/-- Maximal admissible vorticity scaling factor $c(h) = \sigma(h)^n$. -/
def ouMaxVorticityScale (n : ℕ) (C₁ C₂ h : ℝ) : ℝ := ouMaxSigma C₁ C₂ h ^ n
theorem ouMaxVorticityScale_def (n : ℕ) (C₁ C₂ h : ℝ) :
    ouMaxVorticityScale n C₁ C₂ h = ouMaxSigma C₁ C₂ h ^ n := by rfl

/-- Step-size tuning objective $h \mapsto h \sigma(h)^n$ balancing step size and vorticity. -/
def ouStepsizeObjective (n : ℕ) (C₁ C₂ h : ℝ) : ℝ := h * ouMaxVorticityScale n C₁ C₂ h
theorem ouStepsizeObjective_def (n : ℕ) (C₁ C₂ h : ℝ) :
    ouStepsizeObjective n C₁ C₂ h = h * ouMaxVorticityScale n C₁ C₂ h := by rfl

@[simp] theorem ouMaxSigmaSq_zero (C₁ C₂ : ℝ) : ouMaxSigmaSq C₁ C₂ 0 = 1 := by
  rw [ouMaxSigmaSq_def]; norm_num

@[simp] theorem ouMaxSigma_zero (C₁ C₂ : ℝ) : ouMaxSigma C₁ C₂ 0 = 1 := by
  rw [ouMaxSigma_def, ouMaxSigmaSq_zero, Real.sqrt_one]

/-- The step-size tuning objective vanishes at $h = 0$. -/
@[simp] theorem ouStepsizeObjective_zero (n : ℕ) (C₁ C₂ : ℝ) :
    ouStepsizeObjective n C₁ C₂ 0 = 0 := by rw [ouStepsizeObjective_def, zero_mul]

/-- For $n \ge 1$ and $C_2 > 0$, the step-size tuning objective vanishes at $h = 2 / C_2$. -/
theorem ouStepsizeObjective_two_div {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₂ : 0 < C₂) :
    ouStepsizeObjective n C₁ C₂ (2 / C₂) = 0 := by
  have hnum : 2 - 2 / C₂ * C₂ = 0 := by rw [div_mul_cancel₀ 2 hC₂.ne', sub_self]
  rw [ouStepsizeObjective_def, ouMaxVorticityScale_def, ouMaxSigma_def, ouMaxSigmaSq_def, hnum,
    zero_div, Real.sqrt_zero, zero_pow hn.ne', mul_zero]

private lemma denom_pos_of_mem_Icc {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Icc 0 (2 / C₂)) : 0 < 2 - h * (C₂ - C₁) := by
  have hle : h * C₂ ≤ 2 := (le_div_iff₀ (lt_of_lt_of_le hC₁ hC₁₂)).mp hh.2
  rcases eq_or_lt_of_le hh.1 with rfl | hpos
  · norm_num
  · linarith [mul_pos hpos hC₁]

/-- Nonnegativity of $\sigma^2(h)$ on $[0, 2 / C_2]$ when $0 < C_1 \le C_2$. -/
theorem ouMaxSigmaSq_nonneg {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Icc 0 (2 / C₂)) : 0 ≤ ouMaxSigmaSq C₁ C₂ h := by
  rw [ouMaxSigmaSq_def]
  exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (lt_of_lt_of_le hC₁ hC₁₂)).mp hh.2))
    (denom_pos_of_mem_Icc hC₁ hC₁₂ hh).le

/-- Upper bound $\sigma^2(h) \le 1$ on $[0, 2 / C_2]$ when $0 < C_1 \le C_2$. -/
theorem ouMaxSigmaSq_le_one {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Icc 0 (2 / C₂)) : ouMaxSigmaSq C₁ C₂ h ≤ 1 := by
  rw [ouMaxSigmaSq_def, div_le_one (denom_pos_of_mem_Icc hC₁ hC₁₂ hh)]; nlinarith [hh.1]

/-- Nonnegativity of the step-size objective on $[0, 2 / C_2]$. -/
theorem ouStepsizeObjective_nonneg (n : ℕ) {C₁ C₂ h : ℝ} (hh : h ∈ Set.Icc 0 (2 / C₂)) :
    0 ≤ ouStepsizeObjective n C₁ C₂ h := by
  rw [ouStepsizeObjective_def, ouMaxVorticityScale_def, ouMaxSigma_def]
  exact mul_nonneg hh.1 (pow_nonneg (Real.sqrt_nonneg _) n)

/-- Strict positivity of $\sigma^2(h)$ on $(0, 2 / C_2)$. -/
theorem ouMaxSigmaSq_pos {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Ioo 0 (2 / C₂)) : 0 < ouMaxSigmaSq C₁ C₂ h := by
  rw [ouMaxSigmaSq_def]
  exact div_pos (sub_pos.mpr ((lt_div_iff₀ (lt_of_lt_of_le hC₁ hC₁₂)).mp hh.2))
    (denom_pos_of_mem_Icc hC₁ hC₁₂ ⟨hh.1.le, hh.2.le⟩)

/-- Strict positivity of $\sigma(h)$ on $(0, 2 / C_2)$. -/
theorem ouMaxSigma_pos {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Ioo 0 (2 / C₂)) : 0 < ouMaxSigma C₁ C₂ h := by
  rw [ouMaxSigma_def]; exact Real.sqrt_pos.mpr (ouMaxSigmaSq_pos hC₁ hC₁₂ hh)

/-- Strict positivity of $\sigma(h)^n$ on $(0, 2 / C_2)$. -/
theorem ouMaxVorticityScale_pos (n : ℕ) {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Ioo 0 (2 / C₂)) : 0 < ouMaxVorticityScale n C₁ C₂ h := by
  rw [ouMaxVorticityScale_def]; exact pow_pos (ouMaxSigma_pos hC₁ hC₁₂ hh) n

/-- Strict positivity of $h \sigma(h)^n$ on $(0, 2 / C_2)$. -/
theorem ouStepsizeObjective_pos (n : ℕ) {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Ioo 0 (2 / C₂)) : 0 < ouStepsizeObjective n C₁ C₂ h := by
  rw [ouStepsizeObjective_def]; exact mul_pos hh.1 (ouMaxVorticityScale_pos n hC₁ hC₁₂ hh)

end ObjectiveDefs

/-! ### 2. Unimodal Derivative Analysis and Global Maximization on `[0, 2 / C₂]` -/

section Optimization

private def ouStepsizeQuadratic (n : ℕ) (C₁ C₂ h : ℝ) : ℝ :=
  C₂ * (C₂ - C₁) * h ^ 2 - (4 * C₂ + ((n : ℝ) - 2) * C₁) * h + 4

private def ouSquaredObjective (n : ℕ) (C₁ C₂ h : ℝ) : ℝ := h ^ 2 * ouMaxSigmaSq C₁ C₂ h ^ n

private lemma ouStepsizeObjective_sq_eq (n : ℕ) {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hh : h ∈ Set.Icc 0 (2 / C₂)) :
    ouStepsizeObjective n C₁ C₂ h ^ 2 = ouSquaredObjective n C₁ C₂ h := by
  rw [ouStepsizeObjective_def, ouMaxVorticityScale_def, ouMaxSigma_def, ouSquaredObjective,
    mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (ouMaxSigmaSq_nonneg hC₁ hC₁₂ hh)]

private lemma hasDerivAt_ouMaxSigmaSq {C₁ C₂ h : ℝ} (hdenom : 2 - h * (C₂ - C₁) ≠ 0) :
    HasDerivAt (ouMaxSigmaSq C₁ C₂) (-2 * C₁ / (2 - h * (C₂ - C₁)) ^ 2) h := by
  have hu : HasDerivAt (fun x ↦ 2 - x * C₂) (-C₂) h := by
    simpa [one_mul] using ((hasDerivAt_id' h).mul_const C₂).const_sub 2
  have hv : HasDerivAt (fun x ↦ 2 - x * (C₂ - C₁)) (-(C₂ - C₁)) h := by
    simpa [one_mul] using ((hasDerivAt_id' h).mul_const (C₂ - C₁)).const_sub 2
  have hq : HasDerivAt (ouMaxSigmaSq C₁ C₂)
      ((-C₂ * (2 - h * (C₂ - C₁)) - (2 - h * C₂) * -(C₂ - C₁)) /
        (2 - h * (C₂ - C₁)) ^ 2) h := hu.div hv hdenom
  have heq : (-C₂ * (2 - h * (C₂ - C₁)) - (2 - h * C₂) * -(C₂ - C₁)) /
      (2 - h * (C₂ - C₁)) ^ 2 = -2 * C₁ / (2 - h * (C₂ - C₁)) ^ 2 := by ring
  rwa [heq] at hq

private lemma hasDerivAt_ouSquaredObjective {n : ℕ} (hn : 0 < n) {C₁ C₂ h : ℝ}
    (hdenom : 2 - h * (C₂ - C₁) ≠ 0) :
    HasDerivAt (ouSquaredObjective n C₁ C₂) (2 * h * ouMaxSigmaSq C₁ C₂ h ^ (n - 1) /
      (2 - h * (C₂ - C₁)) ^ 2 * ouStepsizeQuadratic n C₁ C₂ h) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hmul : HasDerivAt (ouSquaredObjective n C₁ C₂) (2 * h * ouMaxSigmaSq C₁ C₂ h ^ n +
      h ^ 2 * ((n : ℝ) * ouMaxSigmaSq C₁ C₂ h ^ (n - 1) * (-2 * C₁ / (2 - h * (C₂ - C₁)) ^ 2))) h :=
    h1.mul ((hasDerivAt_ouMaxSigmaSq hdenom).pow n)
  have hpow : ouMaxSigmaSq C₁ C₂ h ^ n =
      ouMaxSigmaSq C₁ C₂ h ^ (n - 1) * ((2 - h * C₂) / (2 - h * (C₂ - C₁))) := by
    rw [← ouMaxSigmaSq_def, ← pow_succ, Nat.sub_add_cancel hn]
  have halg : 2 * h * ouMaxSigmaSq C₁ C₂ h ^ n +
      h ^ 2 * ((n : ℝ) * ouMaxSigmaSq C₁ C₂ h ^ (n - 1) * (-2 * C₁ / (2 - h * (C₂ - C₁)) ^ 2)) =
      2 * h * ouMaxSigmaSq C₁ C₂ h ^ (n - 1) / (2 - h * (C₂ - C₁)) ^ 2 *
        ouStepsizeQuadratic n C₁ C₂ h := by
    rw [hpow, ouStepsizeQuadratic]; field_simp [hdenom]; ring
  rwa [halg] at hmul

private lemma strict_max_of_quadratic_sign {n : ℕ} (hn : 0 < n) {C₁ C₂ hstar : ℝ}
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hmem : hstar ∈ Set.Ioo 0 (2 / C₂))
    (hpos : ∀ h ∈ Set.Ioo 0 hstar, 0 < ouStepsizeQuadratic n C₁ C₂ h)
    (hneg : ∀ h ∈ Set.Ioo hstar (2 / C₂), ouStepsizeQuadratic n C₁ C₂ h < 0)
    {h : ℝ} (hh : h ∈ Set.Icc 0 (2 / C₂)) (hne : h ≠ hstar) :
    ouStepsizeObjective n C₁ C₂ h < ouStepsizeObjective n C₁ C₂ hstar := by
  have hcont : ContinuousOn (ouSquaredObjective n C₁ C₂) (Set.Icc 0 (2 / C₂)) := fun x hx ↦
    (hasDerivAt_ouSquaredObjective hn
      (denom_pos_of_mem_Icc hC₁ hC₁₂ hx).ne').continuousAt.continuousWithinAt
  have hfac : ∀ x ∈ Set.Ioo 0 (2 / C₂),
      0 < 2 * x * ouMaxSigmaSq C₁ C₂ x ^ (n - 1) / (2 - x * (C₂ - C₁)) ^ 2 := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hs := ouMaxSigmaSq_pos hC₁ hC₁₂ hx
    have hd := denom_pos_of_mem_Icc hC₁ hC₁₂ ⟨hx.1.le, hx.2.le⟩
    positivity
  have hF_lt : ouSquaredObjective n C₁ C₂ h < ouSquaredObjective n C₁ C₂ hstar := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine strictMonoOn_of_deriv_pos (convex_Icc 0 hstar)
        (hcont.mono (Set.Icc_subset_Icc_right hmem.2.le)) (fun x hx ↦ ?_)
        ⟨hh.1, hlt.le⟩ ⟨hmem.1.le, le_rfl⟩ hlt
      rw [interior_Icc] at hx; have hxIoo : x ∈ Set.Ioo 0 (2 / C₂) := ⟨hx.1, hx.2.trans hmem.2⟩
      rw [(hasDerivAt_ouSquaredObjective hn
        (denom_pos_of_mem_Icc hC₁ hC₁₂ ⟨hxIoo.1.le, hxIoo.2.le⟩).ne').deriv]
      exact mul_pos (hfac x hxIoo) (hpos x hx)
    · refine strictAntiOn_of_deriv_neg (convex_Icc hstar (2 / C₂))
        (hcont.mono (Set.Icc_subset_Icc_left hmem.1.le)) (fun x hx ↦ ?_)
        ⟨le_rfl, hmem.2.le⟩ ⟨hgt.le, hh.2⟩ hgt
      rw [interior_Icc] at hx; have hxIoo : x ∈ Set.Ioo 0 (2 / C₂) := ⟨hmem.1.trans hx.1, hx.2⟩
      rw [(hasDerivAt_ouSquaredObjective hn
        (denom_pos_of_mem_Icc hC₁ hC₁₂ ⟨hxIoo.1.le, hxIoo.2.le⟩).ne').deriv]
      exact mul_neg_of_pos_of_neg (hfac x hxIoo) (hneg x hx)
  rw [← ouStepsizeObjective_sq_eq n hC₁ hC₁₂ hh,
    ← ouStepsizeObjective_sq_eq n hC₁ hC₁₂ ⟨hmem.1.le, hmem.2.le⟩] at hF_lt
  have h0 := ouStepsizeObjective_nonneg (C₁ := C₁) (C₂ := C₂) n hh
  have hs0 := (ouStepsizeObjective_pos n hC₁ hC₁₂ hmem).le
  by_contra hge; push Not at hge; nlinarith

/-- Optimal step size maximizing $h \sigma(h)^n$ on $[0, 2 / C_2]$ when $0 < C_1 < C_2$. -/
def ouOptimalStepsizeLt (n : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  2 / C₂ + ((n + 2 : ℝ) * C₁) / (2 * C₂ * (C₂ - C₁)) -
    Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) / (2 * C₂ * (C₂ - C₁))
theorem ouOptimalStepsizeLt_def (n : ℕ) (C₁ C₂ : ℝ) :
    ouOptimalStepsizeLt n C₁ C₂ = 2 / C₂ + ((n + 2 : ℝ) * C₁) / (2 * C₂ * (C₂ - C₁)) -
      Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) /
        (2 * C₂ * (C₂ - C₁)) := by rfl

private def ouDiscriminant (n : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  ((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂

private lemma ouDiscriminant_pos {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    0 < ouDiscriminant n C₁ C₂ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; rw [ouDiscriminant]; positivity

private lemma ouOptimalStepsizeLt_eq_sub_div {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ < C₂) (n : ℕ) :
    ouOptimalStepsizeLt n C₁ C₂ =
      (4 * C₂ + ((n : ℝ) - 2) * C₁ - Real.sqrt (ouDiscriminant n C₁ C₂)) /
        (2 * C₂ * (C₂ - C₁)) := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂; have hsub : 0 < C₂ - C₁ := sub_pos.mpr hC₁₂
  rw [ouOptimalStepsizeLt_def, ouDiscriminant]; field_simp [hC₂.ne', hsub.ne']; ring

private def ouConjugateRoot (n : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  (4 * C₂ + ((n : ℝ) - 2) * C₁ + Real.sqrt (ouDiscriminant n C₁ C₂)) / (2 * C₂ * (C₂ - C₁))

private lemma ouStepsizeQuadratic_factor {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) (h : ℝ) : ouStepsizeQuadratic n C₁ C₂ h =
      C₂ * (C₂ - C₁) * (h - ouOptimalStepsizeLt n C₁ C₂) * (h - ouConjugateRoot n C₁ C₂) := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂; have hsub : 0 < C₂ - C₁ := sub_pos.mpr hC₁₂
  have hsq := Real.sq_sqrt (ouDiscriminant_pos hn hC₁ hC₂).le
  rw [ouOptimalStepsizeLt_eq_sub_div hC₁ hC₁₂ n, ouConjugateRoot, ouStepsizeQuadratic]
  field_simp [hC₂.ne', hsub.ne']; dsimp only [ouDiscriminant] at hsq ⊢; linear_combination hsq

/-- For $n \ge 1$ and $0 < C_1 < C_2$, `ouOptimalStepsizeLt n C₁ C₂` satisfies
$C_2 (C_2 - C_1) h^2 - (4 C_2 + (n - 2) C_1) h + 4 = 0$. -/
theorem ouOptimalStepsizeLt_quadratic {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) : C₂ * (C₂ - C₁) * ouOptimalStepsizeLt n C₁ C₂ ^ 2 -
      (4 * C₂ + ((n : ℝ) - 2) * C₁) * ouOptimalStepsizeLt n C₁ C₂ + 4 = 0 := by
  change ouStepsizeQuadratic n C₁ C₂ (ouOptimalStepsizeLt n C₁ C₂) = 0
  rw [ouStepsizeQuadratic_factor hn hC₁ hC₁₂, sub_self, mul_zero, zero_mul]

/-- Rationalized positive-denominator representation of `ouOptimalStepsizeLt n C₁ C₂`. -/
theorem ouOptimalStepsizeLt_eq_eight_div {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) : ouOptimalStepsizeLt n C₁ C₂ = 8 / (4 * C₂ + ((n : ℝ) - 2) * C₁ +
      Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂)) := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂; have hsub : 0 < C₂ - C₁ := sub_pos.mpr hC₁₂
  have hnC₁ : 0 < (n : ℝ) * C₁ := mul_pos (Nat.cast_pos.mpr hn) hC₁
  have hΔ := ouDiscriminant_pos hn hC₁ hC₂
  have hden : 0 < 4 * C₂ + ((n : ℝ) - 2) * C₁ + Real.sqrt (ouDiscriminant n C₁ C₂) :=
    add_pos (by linarith) (Real.sqrt_pos.mpr hΔ)
  have hsq := Real.sq_sqrt hΔ.le
  rw [ouOptimalStepsizeLt_eq_sub_div hC₁ hC₁₂ n, ← ouDiscriminant,
    div_eq_div_iff (by positivity) hden.ne']
  dsimp only [ouDiscriminant] at hsq ⊢; linear_combination -hsq

/-- For $n \ge 1$ and $0 < C_1 < C_2$, the optimal step size lies strictly inside $(0, 2 / C_2)$. -/
theorem ouOptimalStepsizeLt_mem_Ioo {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) : ouOptimalStepsizeLt n C₁ C₂ ∈ Set.Ioo 0 (2 / C₂) := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂; have hsub : 0 < C₂ - C₁ := sub_pos.mpr hC₁₂
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC₁ : 0 < (n : ℝ) * C₁ := mul_pos hn' hC₁
  refine ⟨?_, ?_⟩
  · rw [ouOptimalStepsizeLt_eq_eight_div hn hC₁ hC₁₂]
    exact div_pos (by norm_num)
      (add_pos (by linarith) (Real.sqrt_pos.mpr (ouDiscriminant_pos hn hC₁ hC₂)))
  · have hlt_sq : (((n : ℝ) + 2) * C₁) ^ 2 <
        ((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂ := by
      have hpos : 0 < 8 * (n : ℝ) * C₁ * (C₂ - C₁) := by positivity
      nlinarith
    have hlt_sqrt : ((n : ℝ) + 2) * C₁ <
        Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((n : ℝ) + 2) * C₁)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    rw [ouOptimalStepsizeLt_def]
    have hneg : ((n + 2 : ℝ) * C₁ -
        Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂)) /
          (2 * C₂ * (C₂ - C₁)) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt_sqrt) (by positivity)
    rw [sub_div] at hneg; linarith

private lemma two_div_lt_ouConjugateRoot {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) : 2 / C₂ < ouConjugateRoot n C₁ C₂ := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂; have hsub : 0 < C₂ - C₁ := sub_pos.mpr hC₁₂
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔ := ouDiscriminant_pos hn hC₁ hC₂
  have heq : ouConjugateRoot n C₁ C₂ - 2 / C₂ =
      (((n : ℝ) + 2) * C₁ + Real.sqrt (ouDiscriminant n C₁ C₂)) / (2 * C₂ * (C₂ - C₁)) := by
    rw [ouConjugateRoot]; field_simp [hC₂.ne', hsub.ne']; ring
  linarith [show 0 < ouConjugateRoot n C₁ C₂ - 2 / C₂ by rw [heq]; positivity]

/-- Strict global optimality on $[0, 2 / C_2]$ when $0 < C_1 < C_2$. -/
theorem ouStepsizeObjective_lt_of_ne_lt {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) {h : ℝ} (hh : h ∈ Set.Icc 0 (2 / C₂))
    (hne : h ≠ ouOptimalStepsizeLt n C₁ C₂) :
    ouStepsizeObjective n C₁ C₂ h <
      ouStepsizeObjective n C₁ C₂ (ouOptimalStepsizeLt n C₁ C₂) := by
  have hA : 0 < C₂ * (C₂ - C₁) := mul_pos (hC₁.trans hC₁₂) (sub_pos.mpr hC₁₂)
  have hmem := ouOptimalStepsizeLt_mem_Ioo hn hC₁ hC₁₂
  have hconj := two_div_lt_ouConjugateRoot hn hC₁ hC₁₂
  refine strict_max_of_quadratic_sign hn hC₁ hC₁₂.le hmem (fun x hx ↦ ?_) (fun x hx ↦ ?_) hh hne
  · rw [ouStepsizeQuadratic_factor hn hC₁ hC₁₂, mul_assoc]
    exact mul_pos hA (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2)
      (sub_neg.mpr ((hx.2.trans hmem.2).trans hconj)))
  · rw [ouStepsizeQuadratic_factor hn hC₁ hC₁₂, mul_assoc]
    exact mul_neg_of_pos_of_neg hA
      (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr (hx.2.trans hconj)))

/-- `ouOptimalStepsizeLt n C₁ C₂` maximizes `ouStepsizeObjective n C₁ C₂` on $[0, 2 / C_2]$. -/
theorem isMaxOn_ouStepsizeObjective_lt {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) : IsMaxOn (ouStepsizeObjective n C₁ C₂) (Set.Icc 0 (2 / C₂))
      (ouOptimalStepsizeLt n C₁ C₂) := by
  rw [isMaxOn_iff]; intro h hh
  rcases eq_or_ne h (ouOptimalStepsizeLt n C₁ C₂) with rfl | hne
  · exact le_rfl
  · exact (ouStepsizeObjective_lt_of_ne_lt hn hC₁ hC₁₂ hh hne).le

/-- Optimal step size $h^\star = 4 / ((n + 2) C_2)$ when $C_1 = C_2 > 0$. -/
def ouOptimalStepsizeEq (n : ℕ) (C₂ : ℝ) : ℝ := 4 / (((n : ℝ) + 2) * C₂)
theorem ouOptimalStepsizeEq_def (n : ℕ) (C₂ : ℝ) :
    ouOptimalStepsizeEq n C₂ = 4 / (((n : ℝ) + 2) * C₂) := by rfl

/-- For $n \ge 1$ and $C_2 > 0$, `ouOptimalStepsizeEq n C₂` lies strictly inside $(0, 2 / C_2)$. -/
theorem ouOptimalStepsizeEq_mem_Ioo {n : ℕ} (hn : 0 < n) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ouOptimalStepsizeEq n C₂ ∈ Set.Ioo 0 (2 / C₂) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; rw [ouOptimalStepsizeEq_def]
  exact ⟨by positivity, (div_lt_div_iff₀ (by positivity) hC₂).mpr (by nlinarith)⟩

/-- When $C_1 = C_2 > 0$, evaluating $\sigma^2(h)$ at `ouOptimalStepsizeEq n C₂` gives
$1 - 2 / (n + 2)$. -/
theorem ouMaxSigmaSq_ouOptimalStepsizeEq (n : ℕ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ouMaxSigmaSq C₂ C₂ (ouOptimalStepsizeEq n C₂) = 1 - 2 / ((n : ℝ) + 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [ouMaxSigmaSq_def, ouOptimalStepsizeEq_def, sub_self, mul_zero, sub_zero]
  field_simp [hC₂.ne', hn2.ne']; ring

/-- Strict global optimality on $[0, 2 / C_2]$ when $C_1 = C_2 > 0$. -/
theorem ouStepsizeObjective_lt_of_ne_eq {n : ℕ} (hn : 0 < n) {C₂ : ℝ} (hC₂ : 0 < C₂) {h : ℝ}
    (hh : h ∈ Set.Icc 0 (2 / C₂)) (hne : h ≠ ouOptimalStepsizeEq n C₂) :
    ouStepsizeObjective n C₂ C₂ h < ouStepsizeObjective n C₂ C₂ (ouOptimalStepsizeEq n C₂) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmem := ouOptimalStepsizeEq_mem_Ioo hn hC₂
  have hquad (x : ℝ) : ouStepsizeQuadratic n C₂ C₂ x =
      -((n : ℝ) + 2) * C₂ * (x - ouOptimalStepsizeEq n C₂) := by
    rw [ouStepsizeQuadratic, ouOptimalStepsizeEq_def, sub_self, mul_zero, zero_mul, zero_sub]
    field_simp [hC₂.ne', hn2.ne']; ring
  refine strict_max_of_quadratic_sign hn hC₂ le_rfl hmem (fun x hx ↦ ?_) (fun x hx ↦ ?_) hh hne
  · rw [hquad]; nlinarith [hx.2, mul_pos hn2 hC₂]
  · rw [hquad]; nlinarith [hx.1, mul_pos hn2 hC₂]

/-- `ouOptimalStepsizeEq n C₂` maximizes `ouStepsizeObjective n C₂ C₂` on $[0, 2 / C_2]$. -/
theorem isMaxOn_ouStepsizeObjective_eq {n : ℕ} (hn : 0 < n) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    IsMaxOn (ouStepsizeObjective n C₂ C₂) (Set.Icc 0 (2 / C₂)) (ouOptimalStepsizeEq n C₂) := by
  rw [isMaxOn_iff]; intro h hh
  rcases eq_or_ne h (ouOptimalStepsizeEq n C₂) with rfl | hne
  · exact le_rfl
  · exact (ouStepsizeObjective_lt_of_ne_eq hn hC₂ hh hne).le

/-- Unified matrix-parameterized optimal step size for covariance $V$ and skew-symmetric $S$. -/
def ouOptimalStepsize {ι : Type*} [Fintype ι] [DecidableEq ι] (V S : Matrix ι ι ℝ) : ℝ :=
  if ouConstC1 V S < ouConstC2 V S then
    ouOptimalStepsizeLt (Fintype.card ι) (ouConstC1 V S) (ouConstC2 V S)
  else ouOptimalStepsizeEq (Fintype.card ι) (ouConstC2 V S)
theorem ouOptimalStepsize_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V S : Matrix ι ι ℝ) :
    ouOptimalStepsize V S = if ouConstC1 V S < ouConstC2 V S then
      ouOptimalStepsizeLt (Fintype.card ι) (ouConstC1 V S) (ouConstC2 V S)
    else ouOptimalStepsizeEq (Fintype.card ι) (ouConstC2 V S) := by rfl

/-- For positive definite $V$ and skew-symmetric $S$, `ouOptimalStepsize V S` lies in
$(0, 2 / C_2(V, S))$. -/
theorem ouOptimalStepsize_mem_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    ouOptimalStepsize V S ∈ Set.Ioo 0 (2 / ouConstC2 V S) := by
  rw [ouOptimalStepsize_def]; split_ifs with hlt
  · exact ouOptimalStepsizeLt_mem_Ioo Fintype.card_pos (ouConstC1_pos hV hS) hlt
  · exact ouOptimalStepsizeEq_mem_Ioo Fintype.card_pos (ouConstC2_pos hV hS)

/-- Strict global optimality of `ouOptimalStepsize V S` on $[0, 2 / C_2(V, S)]$. -/
theorem ouStepsizeObjective_lt_ouOptimalStepsize {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) {h : ℝ}
    (hh : h ∈ Set.Icc 0 (2 / ouConstC2 V S)) (hne : h ≠ ouOptimalStepsize V S) :
    ouStepsizeObjective (Fintype.card ι) (ouConstC1 V S) (ouConstC2 V S) h <
      ouStepsizeObjective (Fintype.card ι) (ouConstC1 V S) (ouConstC2 V S)
        (ouOptimalStepsize V S) := by
  rw [ouOptimalStepsize_def] at hne ⊢; split_ifs at hne ⊢ with hlt
  · exact ouStepsizeObjective_lt_of_ne_lt Fintype.card_pos (ouConstC1_pos hV hS) hlt hh hne
  · rw [le_antisymm (ouConstC1_le_ouConstC2 hV hS) (not_lt.mp hlt)]
    exact ouStepsizeObjective_lt_of_ne_eq Fintype.card_pos (ouConstC2_pos hV hS) hh hne

/-- `ouOptimalStepsize V S` maximizes $h \mapsto h \sigma(h)^n$ on $[0, 2 / C_2(V, S)]$. -/
theorem isMaxOn_ouStepsizeObjective_ouOptimalStepsize {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {V S : Matrix ι ι ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    IsMaxOn (ouStepsizeObjective (Fintype.card ι) (ouConstC1 V S) (ouConstC2 V S))
      (Set.Icc 0 (2 / ouConstC2 V S)) (ouOptimalStepsize V S) := by
  rw [isMaxOn_iff]; intro h hh
  rcases eq_or_ne h (ouOptimalStepsize V S) with rfl | hne
  · exact le_rfl
  · exact (ouStepsizeObjective_lt_ouOptimalStepsize hV hS hh hne).le

end Optimization

/-! ### 3. Large-Dimension Asymptotics -/

section Asymptotics

/-- Simplified large-dimension heuristic step size $h_n = 4 / (C_2 (n + 2))$. -/
def ouHeuristicStepsize (n : ℕ) (C₂ : ℝ) : ℝ := 4 / (C₂ * ((n : ℝ) + 2))
theorem ouHeuristicStepsize_def (n : ℕ) (C₂ : ℝ) :
    ouHeuristicStepsize n C₂ = 4 / (C₂ * ((n : ℝ) + 2)) := by rfl

/-- For $n \ge 1$ and $C_2 > 0$, `ouHeuristicStepsize n C₂` lies strictly inside $(0, 2 / C_2)$. -/
theorem ouHeuristicStepsize_mem_Ioo {n : ℕ} (hn : 0 < n) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ouHeuristicStepsize n C₂ ∈ Set.Ioo 0 (2 / C₂) := by
  have heq : ouHeuristicStepsize n C₂ = ouOptimalStepsizeEq n C₂ := by
    rw [ouHeuristicStepsize_def, ouOptimalStepsizeEq_def, mul_comm]
  rw [heq]; exact ouOptimalStepsizeEq_mem_Ioo hn hC₂

/-- For fixed $0 < C_1 < C_2$, the rescaled exact optimal step size $n \cdot h_n^\star$ converges to
$4 / C_1$ (strictly exceeding $4 / C_2$) as $n \to \infty$. -/
theorem tendsto_mul_ouOptimalStepsizeLt {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ < C₂) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ouOptimalStepsizeLt n C₁ C₂) atTop (𝓝 (4 / C₁)) := by
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let g : ℕ → ℝ := fun n ↦ 8 / ((4 * C₂ - 2 * C₁) * (n : ℝ)⁻¹ + C₁ +
    Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹))
  have hg_eq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ouOptimalStepsizeLt n C₁ C₂ = g n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnC₁ : 0 < (n : ℝ) * C₁ := mul_pos hn' hC₁
    rw [ouOptimalStepsizeLt_eq_eight_div hn hC₁ hC₁₂]; dsimp only [g]
    have hrad : (n : ℝ) *
        Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹) =
        Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) := by
      calc (n : ℝ) * Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹)
          = Real.sqrt ((n : ℝ) ^ 2) *
              Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹) := by
            rw [Real.sqrt_sq hn'.le]
        _ = Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) := by
            rw [← Real.sqrt_mul (sq_nonneg (n : ℝ))]; congr 1; field_simp [hn'.ne']
    have hlin : (n : ℝ) * ((4 * C₂ - 2 * C₁) * (n : ℝ)⁻¹ + C₁) = 4 * C₂ + ((n : ℝ) - 2) * C₁ := by
      field_simp [hn'.ne']; ring
    have hden2 : 4 * C₂ + ((n : ℝ) - 2) * C₁ +
        Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) =
        (n : ℝ) * ((4 * C₂ - 2 * C₁) * (n : ℝ)⁻¹ + C₁ +
          Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹)) := by
      rw [mul_add, hlin, hrad]
    have hden_pos : 0 < 4 * C₂ + ((n : ℝ) - 2) * C₁ +
        Real.sqrt (((n : ℝ) - 2) ^ 2 * C₁ ^ 2 + 8 * (n : ℝ) * C₁ * C₂) :=
      add_pos (by linarith) (Real.sqrt_pos.mpr (ouDiscriminant_pos hn hC₁ hC₂))
    have hden1 : 0 < (4 * C₂ - 2 * C₁) * (n : ℝ)⁻¹ + C₁ +
        Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹) := by
      rw [hden2] at hden_pos; nlinarith
    rw [hden2]; field_simp [hn'.ne', hden1.ne']
  have hlim_rad : Tendsto
      (fun n : ℕ ↦ (1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹)
      atTop (𝓝 (C₁ ^ 2)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2)).pow 2).mul_const
      (C₁ ^ 2)
    convert h1.add (hinv.const_mul (8 * C₁ * C₂)) using 2; ring
  have hsqrt : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹))
      atTop (𝓝 C₁) := by
    have hc := (Real.continuous_sqrt.tendsto (C₁ ^ 2)).comp hlim_rad
    rwa [Real.sqrt_sq hC₁.le] at hc
  have hlim_den : Tendsto
      (fun n : ℕ ↦ (4 * C₂ - 2 * C₁) * (n : ℝ)⁻¹ + C₁ +
        Real.sqrt ((1 - 2 * (n : ℝ)⁻¹) ^ 2 * C₁ ^ 2 + 8 * C₁ * C₂ * (n : ℝ)⁻¹))
      atTop (𝓝 (2 * C₁)) := by
    convert ((hinv.const_mul (4 * C₂ - 2 * C₁)).add tendsto_const_nhds).add hsqrt using 2; ring
  have hg_lim : Tendsto g atTop (𝓝 (4 / C₁)) := by
    convert tendsto_const_nhds.div hlim_den (by positivity : (2 * C₁ : ℝ) ≠ 0) using 2
    field_simp [hC₁.ne']; ring
  exact hg_lim.congr' (EventuallyEq.symm hg_eq)

/-- Under $h_n = 4 / (C_2 (n + 2))$, $(n + 2)(1 - \sigma^2(h_n)) \to 2 C_1 / C_2$ as $n \to \infty$
for all $0 < C_1 \le C_2$. -/
theorem tendsto_ouMaxSigmaSq_ouHeuristicStepsize {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * (1 - ouMaxSigmaSq C₁ C₂ (ouHeuristicStepsize n C₂)))
      atTop (𝓝 (2 * C₁ / C₂)) := by
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hC₁₂
  have h_to_zero : Tendsto (fun n : ℕ ↦ ouHeuristicStepsize n C₂) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul := hinv.const_mul (4 / C₂); rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ by
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [ouHeuristicStepsize_def]; field_simp [hC₂.ne', hn2.ne']
  have heq : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 2) * (1 - ouMaxSigmaSq C₁ C₂ (ouHeuristicStepsize n C₂)) =
        (4 * C₁ / C₂) / (2 - ouHeuristicStepsize n C₂ * (C₂ - C₁)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmem := ouHeuristicStepsize_mem_Ioo hn hC₂
    have hden := denom_pos_of_mem_Icc hC₁ hC₁₂ ⟨hmem.1.le, hmem.2.le⟩
    have h1sub : 1 - ouMaxSigmaSq C₁ C₂ (ouHeuristicStepsize n C₂) =
        ouHeuristicStepsize n C₂ * C₁ / (2 - ouHeuristicStepsize n C₂ * (C₂ - C₁)) := by
      rw [ouMaxSigmaSq_def]; field_simp [hden.ne']; ring
    rw [h1sub, mul_div_assoc', ouHeuristicStepsize_def]; congr 1; field_simp [hC₂.ne', hn2.ne']
  have hden_lim : Tendsto (fun n : ℕ ↦ 2 - ouHeuristicStepsize n C₂ * (C₂ - C₁))
      atTop (𝓝 (2 - 0 * (C₂ - C₁))) :=
    tendsto_const_nhds.sub (h_to_zero.mul_const (C₂ - C₁))
  have hquot : Tendsto
      (fun n : ℕ ↦ (4 * C₁ / C₂) / (2 - ouHeuristicStepsize n C₂ * (C₂ - C₁)))
      atTop (𝓝 (2 * C₁ / C₂)) := by
    convert tendsto_const_nhds.div hden_lim (by norm_num : (2 - 0 * (C₂ - C₁) : ℝ) ≠ 0) using 2
    ring
  exact hquot.congr' (EventuallyEq.symm heq)

end Asymptotics

/-! ### 4. Empirical Mean and Empirical Autocorrelation Function -/

section EmpiricalAutocorr

/-- Coordinatewise empirical mean $\widehat{\mu}^i = \frac{1}{P} \sum_{p=0}^{P-1} X_p^i$. -/
def empiricalMean {ι : Type*} (P : ℕ) (X : Fin P → ι → ℝ) (i : ι) : ℝ :=
  (1 / (P : ℝ)) * ∑ p : Fin P, X p i
theorem empiricalMean_def {ι : Type*} (P : ℕ) (X : Fin P → ι → ℝ) (i : ι) :
    empiricalMean P X i = (1 / (P : ℝ)) * ∑ p : Fin P, X p i := by rfl

/-- Coordinatewise empirical autocorrelation function at lag $k$ for a trajectory of length $P$. -/
def empiricalAutocorr {ι : Type*} (P k : ℕ) (X : ℕ → ι → ℝ) (i : ι) : ℝ :=
  (1 / ((P - k : ℕ) : ℝ)) * ∑ p ∈ Finset.range (P - k),
    (X p i - (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, X q i) *
      (X (p + k) i - (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, X q i)
theorem empiricalAutocorr_def {ι : Type*} (P k : ℕ) (X : ℕ → ι → ℝ) (i : ι) :
    empiricalAutocorr P k X i = (1 / ((P - k : ℕ) : ℝ)) * ∑ p ∈ Finset.range (P - k),
      (X p i - (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, X q i) *
        (X (p + k) i - (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, X q i) := by rfl

/-- Equivalence between the `Fin P`-indexed empirical mean and the `Finset.range P` average. -/
theorem empiricalMean_fin_eq_range {ι : Type*} (P : ℕ) (X : ℕ → ι → ℝ) (i : ι) :
    empiricalMean P (fun p ↦ X p.val) i = (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, X q i := by
  rw [empiricalMean_def, Fin.sum_univ_eq_sum_range (fun q ↦ X q i) P]

/-- For $P > 0$, shifting a trajectory by a constant vector shifts its empirical mean. -/
theorem empiricalMean_add_const {ι : Type*} {P : ℕ} (hP : 0 < P) (X : Fin P → ι → ℝ) (c : ι → ℝ)
    (i : ι) : empiricalMean P (fun p j ↦ X p j + c j) i = empiricalMean P X i + c i := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [empiricalMean_def, empiricalMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
    one_div_mul_cancel hP', one_mul]

/-- For trajectory length $P > 0$, the zero-lag empirical autocorrelation $r^i(0)$ is
nonnegative. -/
theorem empiricalAutocorr_zero_nonneg {ι : Type*} {P : ℕ} (hP : 0 < P) (X : ℕ → ι → ℝ)
    (i : ι) : 0 ≤ empiricalAutocorr P 0 X i := by
  have hP_pos : (0 : ℝ) < 1 / (P : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hP)
  rw [empiricalAutocorr_def, Nat.sub_zero]
  refine mul_nonneg hP_pos.le (Finset.sum_nonneg fun p _ ↦ ?_)
  rw [add_zero]; exact mul_self_nonneg _

/-- For $0 \le k < P$, shifting every sample by a deterministic vector leaves `empiricalAutocorr`
invariant. -/
theorem empiricalAutocorr_add_const {ι : Type*} {P k : ℕ} (hk : k < P) (X : ℕ → ι → ℝ)
    (c : ι → ℝ) (i : ι) :
    empiricalAutocorr P k (fun p j ↦ X p j + c j) i = empiricalAutocorr P k X i := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hk).ne'
  have hmean : (1 / (P : ℝ)) * ∑ q ∈ Finset.range P, (X q i + c i) =
      (1 / (P : ℝ)) * (∑ q ∈ Finset.range P, X q i) + c i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
      ← mul_assoc, one_div_mul_cancel hP', one_mul]
  rw [empiricalAutocorr_def, empiricalAutocorr_def, hmean]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring

end EmpiricalAutocorr

/-! ### 5. Three-Dimensional Hwang–Hwang-Ma–Sheu Benchmark and Commutativity Witness -/

section HwangThreeDim

/-- Diagonal target covariance matrix $V = \mathrm{diag}(1, 1, 1/4)$ on $\mathbb{R}^3$. -/
def hwangTargetCov : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 1 / 4]
theorem hwangTargetCov_def : hwangTargetCov = Matrix.diagonal ![1, 1, 1 / 4] := by rfl

/-- Optimal skew-symmetric drift perturbation matrix for `hwangTargetCov`. -/
def hwangSkewMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, Real.sqrt 3, 1], ![-Real.sqrt 3, 0, 1], ![-1, -1, 0]]
theorem hwangSkewMatrix_def : hwangSkewMatrix =
    Matrix.of ![![0, Real.sqrt 3, 1], ![-Real.sqrt 3, 0, 1], ![-1, -1, 0]] := by rfl

/-- `hwangTargetCov` is positive definite. -/
theorem posDef_hwangTargetCov : hwangTargetCov.PosDef := by
  rw [hwangTargetCov_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `hwangSkewMatrix` is skew-symmetric. -/
theorem transpose_hwangSkewMatrix : hwangSkewMatrixᵀ = -hwangSkewMatrix := by
  rw [hwangSkewMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `hwangSkewMatrix` and `hwangTargetCov` do not commute. -/
theorem not_commute_hwangSkewMatrix_hwangTargetCov :
    ¬ Commute hwangSkewMatrix hwangTargetCov := by
  intro hcomm
  have h02 := congrFun (congrFun (show hwangSkewMatrix * hwangTargetCov =
    hwangTargetCov * hwangSkewMatrix from hcomm) 0) 2
  rw [hwangSkewMatrix_def, hwangTargetCov_def] at h02
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- Explicit inverse `hwangTargetCov⁻¹ = diag(1, 1, 4)`. -/
theorem inv_hwangTargetCov : hwangTargetCov⁻¹ = Matrix.diagonal ![1, 1, 4] := by
  apply Matrix.inv_eq_left_inv; rw [hwangTargetCov_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Commuting non-reversible counterexample on $\mathbb{R}^3$: there exist a positive definite
diagonal covariance $V$ and a nonzero skew-symmetric matrix $S$ commuting with $V$ such that
$C_1(V, S) < C_2(V, S)$. -/
theorem exists_commuting_nonreversible_ouConstC1_lt_ouConstC2 :
    ∃ (V S : Matrix (Fin 3) (Fin 3) ℝ),
      V.PosDef ∧ Sᵀ = -S ∧ S ≠ 0 ∧ Commute S V ∧ ouConstC1 V S < ouConstC2 V S := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hV := posDef_hwangTargetCov
  have hS : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hSne : S ≠ 0 := fun h0 ↦ by simpa [S] using congrFun (congrFun h0 0) 1
  have hcomm : Commute S hwangTargetCov := by
    change S * hwangTargetCov = hwangTargetCov * S; rw [hwangTargetCov_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  refine ⟨hwangTargetCov, S, hV, hS, hSne, hcomm, ?_⟩
  let P := posSemidefRpow (-1 / 2) hwangTargetCov
  let Q := posSemidefRpow (1 / 2) hwangTargetCov
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring,
      posSemidefRpow_zero_of_posDef hV]
  have hPP : P * P = hwangTargetCov⁻¹ := by
    dsimp only [P]
    have h1 : posSemidefRpow (-1) hwangTargetCov * hwangTargetCov = 1 := by
      calc posSemidefRpow (-1) hwangTargetCov * hwangTargetCov
          = posSemidefRpow (-1) hwangTargetCov * posSemidefRpow 1 hwangTargetCov := by
            rw [posSemidefRpow_one hV.isHermitian]
        _ = posSemidefRpow 0 hwangTargetCov := by
            rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 : ℝ) + 1 = 0 by ring]
        _ = 1 := posSemidefRpow_zero_of_posDef hV
    rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring]
    exact (Matrix.inv_eq_left_inv h1).symm
  have hQQ : Q * Q = hwangTargetCov := by
    dsimp only [Q]
    rw [posSemidefRpow_mul_posSemidefRpow hV.posSemidef, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring,
      posSemidefRpow_one hV.isHermitian]
  have hmid : (1 + S) * hwangTargetCov⁻¹ * (1 - S) =
      (2 / 3 : ℝ) • hwangTargetCov⁻¹ + (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [inv_hwangTargetCov]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hC1_mat : P * (1 + S) * hwangTargetCov⁻¹ * (1 - S) * Q =
      Matrix.diagonal ![(2 : ℝ), 2, 4] := by
    have hPVQ : P * hwangTargetCov⁻¹ * Q = hwangTargetCov⁻¹ := by
      rw [← hPP, Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have hassoc : P * (1 + S) * hwangTargetCov⁻¹ * (1 - S) * Q =
        P * ((1 + S) * hwangTargetCov⁻¹ * (1 - S)) * Q := by simp only [Matrix.mul_assoc]
    rw [hassoc, hmid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPVQ, hPQ, inv_hwangTargetCov]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hC1_le : ouConstC1 hwangTargetCov S ≤ 4 := by
    rw [ouConstC1_def]; change ‖P * (1 + S) * hwangTargetCov⁻¹ * (1 - S) * Q‖ ≤ 4
    rw [hC1_mat, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    intro i; fin_cases i <;> norm_num
  have hV_ge : 1 ≤ ‖hwangTargetCov‖ := by
    rw [hwangTargetCov_def, Matrix.l2_opNorm_diagonal]
    simpa using norm_le_pi_norm (![(1 : ℝ), 1, 1 / 4]) 0
  let e : Fin 3 → ℝ := ![0, 0, 2]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Q *ᵥ e)
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin 3, ‖w i‖ ^ 2) = (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) := by simp [w, dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_posSemidefRpow (1 / 2) hwangTargetCov).eq, Matrix.mulVec_mulVec, hQQ,
      hwangTargetCov_def]
    simp [e, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; norm_num
  have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let M := P * (1 + S) * P
  have hMT : Mᵀ = P * (1 - S) * P := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      (isSymm_posSemidefRpow (-1 / 2) hwangTargetCov).eq,
      Matrix.transpose_add, Matrix.transpose_one, hS, sub_eq_add_neg, Matrix.mul_assoc]
  have hMTw : Mᵀ *ᵥ w.ofLp = P *ᵥ e := by
    have h1Se : (1 - S) *ᵥ e = e := by
      ext i; fin_cases i <;> simp [S, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change Mᵀ *ᵥ (Q *ᵥ e) = P *ᵥ e
    rw [hMT, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, h1Se]
  let u : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm (Mᵀ *ᵥ w.ofLp)
  have hu_sq : ‖u‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin 3, ‖u i‖ ^ 2) = (P *ᵥ e) ⬝ᵥ (P *ᵥ e) := by simp [u, hMTw, dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_posSemidefRpow (-1 / 2) hwangTargetCov).eq, Matrix.mulVec_mulVec, hPP,
      inv_hwangTargetCov]
    simp [e, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; norm_num
  have hM_ge : 4 ≤ ‖M‖ := by
    have hu4 : ‖u‖ = 4 := by nlinarith [norm_nonneg u]
    have hbound : ‖u‖ ≤ ‖Mᵀ‖ * ‖w‖ := Matrix.l2_opNorm_mulVec Mᵀ w
    rwa [hu4, hw_norm, mul_one, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose] at hbound
  have hC2_ge : 16 ≤ ouConstC2 hwangTargetCov S := by
    rw [ouConstC2_def]; change 16 ≤ ‖M‖ ^ 2 * ‖hwangTargetCov‖
    have hM2 : 16 ≤ ‖M‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg hwangTargetCov]
  linarith

/-- The reversible Ornstein–Uhlenbeck drift $-V^{-1}$ for `hwangTargetCov` has spectral abscissa
$\mathfrak{s}(-V^{-1}) = -1$. -/
theorem spectralAbscissa_neg_inv_hwangTargetCov :
    spectralAbscissa (-hwangTargetCov⁻¹) = -1 := by
  apply le_antisymm
  · obtain ⟨z, hz, hzr⟩ := exists_mem_spectrum_re_eq_spectralAbscissa (-hwangTargetCov⁻¹)
    rw [← hzr]
    obtain ⟨v, hv, hmv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    rw [inv_hwangTargetCov] at hmv
    have hv0 : -v 0 = z * v 0 := by simpa [Matrix.mulVec_diagonal] using congrFun hmv 0
    have hv1 : -v 1 = z * v 1 := by simpa [Matrix.mulVec_diagonal] using congrFun hmv 1
    have hv2 : -4 * v 2 = z * v 2 := by simpa [Matrix.mulVec_diagonal] using congrFun hmv 2
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])
    rcases hne with h0 | h1 | h2
    · simp [show z = -1 from mul_right_cancel₀ h0 (by linear_combination -hv0)]
    · simp [show z = -1 from mul_right_cancel₀ h1 (by linear_combination -hv1)]
    · rw [show z = -4 from mul_right_cancel₀ h2 (by linear_combination -hv2)]; norm_num
  · have hmem : (-1 : ℂ) ∈ spectrum ℂ ((-hwangTargetCov⁻¹).map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨![1, 0, 0], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
      rw [inv_hwangTargetCov]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa using re_le_spectralAbscissa hmem

private lemma ouDrift_hwang_entries :
    let B := ouDrift hwangTargetCov hwangSkewMatrix
    B 0 0 = -1 ∧ B 0 1 = -Real.sqrt 3 ∧ B 0 2 = -4 ∧
    B 1 0 = Real.sqrt 3 ∧ B 1 1 = -1 ∧ B 1 2 = -4 ∧
    B 2 0 = 1 ∧ B 2 1 = 1 ∧ B 2 2 = -4 := by
  dsimp only; rw [ouDrift_def, inv_hwangTargetCov, hwangSkewMatrix_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

open Polynomial in
/-- Characteristic polynomial of $B = -(I + S) V^{-1}$ in the three-dimensional Hwang example:
$\det(X I - B) = (X + 2)(X^2 + 4 X + 12)$, whose roots $-2$ and $-2 \pm 2\sqrt{2}\,i$ all have
real part $-2$. -/
theorem charpoly_ouDrift_hwang :
    (ouDrift hwangTargetCov hwangSkewMatrix).charpoly =
      (X + C 2) * (X ^ 2 + C 4 * X + C 12) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := ouDrift_hwang_entries
  set B := ouDrift hwangTargetCov hwangSkewMatrix
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr : B.trace = -6 := by rw [Matrix.trace_fin_three, h00, h11, h22]; norm_num
  have hmin : (B 0 0 * B 1 1 - B 0 1 * B 1 0) + (B 0 0 * B 2 2 - B 0 2 * B 2 0) +
      (B 1 1 * B 2 2 - B 1 2 * B 2 1) = 20 := by
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]; linear_combination hsq3
  have hdet : B.det = -24 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    linear_combination -4 * hsq3
  rw [Matrix.charpoly_fin_three_eq, htr, hmin, hdet]; simp only [map_neg, map_ofNat]; ring

private lemma mem_spectrum_map_iff_eval_charpoly_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (z : ℂ) :
    z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔
      ((A.map Complex.ofRealHom).charpoly).eval z = 0 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, hmv⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hmv⟩ ↦ ⟨v, hv, ?_⟩⟩
  · simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmv]
  · simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv

open Polynomial in
/-- Every complex eigenvalue of `ouDrift hwangTargetCov hwangSkewMatrix` has real part $-2$. -/
theorem re_eq_neg_two_of_mem_spectrum_ouDrift_hwang {z : ℂ}
    (hz : z ∈ spectrum ℂ ((ouDrift hwangTargetCov hwangSkewMatrix).map Complex.ofRealHom)) :
    z.re = -2 := by
  rw [mem_spectrum_map_iff_eval_charpoly_eq_zero, Matrix.charpoly_map, charpoly_ouDrift_hwang] at hz
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat, eval_mul, eval_add,
    eval_pow, eval_X, eval_C] at hz
  rcases mul_eq_zero.mp hz with hlin | hquad
  · simp [show z = -2 by linear_combination hlin]
  · have hsq : (z + 2) ^ 2 = -8 := by linear_combination hquad
    have him := congrArg Complex.im hsq; have hre := congrArg Complex.re hsq
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.add_re, Complex.add_im] at him hre
    norm_num at him hre
    rcases mul_eq_zero.mp (show (z.re + 2) * z.im = 0 by linarith) with hre0 | him0
    · linarith
    · exfalso; nlinarith [sq_nonneg (z.re + 2)]

/-- Optimal non-reversible spectral abscissa $\mathfrak{s}(B) = -2$ for the Hwang example. -/
theorem spectralAbscissa_ouDrift_hwang :
    spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix) = -2 := by
  obtain ⟨z, hz, hzr⟩ :=
    exists_mem_spectrum_re_eq_spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix)
  rw [← hzr, re_eq_neg_two_of_mem_spectrum_ouDrift_hwang hz]

/-- `hwangSkewMatrix` attains $\mathfrak{s}(B) = -\mathrm{tr}(V^{-1}) / 3 = -2$. -/
theorem spectralAbscissa_ouDrift_hwang_eq_neg_trace_div_three :
    spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix) = -(hwangTargetCov⁻¹).trace / 3 := by
  rw [spectralAbscissa_ouDrift_hwang, inv_hwangTargetCov, Matrix.trace_fin_three]; simp; norm_num

/-- Strict continuous-time convergence-rate improvement:
$\mathfrak{s}(B) = -2 < -1 = \mathfrak{s}(-V^{-1})$. -/
theorem spectralAbscissa_ouDrift_hwang_lt_reversible :
    spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix) <
      spectralAbscissa (-hwangTargetCov⁻¹) := by
  rw [spectralAbscissa_ouDrift_hwang, spectralAbscissa_neg_inv_hwangTargetCov]; norm_num

/-- Admissibility of `ouOptimalStepsize hwangTargetCov hwangSkewMatrix` in the Hwang benchmark. -/
theorem ouOptimalStepsize_hwang_mem_Ioo :
    ouOptimalStepsize hwangTargetCov hwangSkewMatrix ∈
      Set.Ioo 0 (2 / ouConstC2 hwangTargetCov hwangSkewMatrix) :=
  ouOptimalStepsize_mem_Ioo posDef_hwangTargetCov transpose_hwangSkewMatrix

end HwangThreeDim

/-! ### 5. End-to-End Tuned Gaussian NRMH Algorithm and 3D Benchmark Realization -/

section TunedGaussianNRMH

open MeasureTheory ProbabilityTheory

/-- The parameter-tuned Gaussian NRMH transition kernel implementing the initialization and
sampling procedure on `EuclideanSpace ℝ (Fin n)` with optimal step size
$h^\star = \mathrm{ouOptimalStepsize}(V, S)$, $\sigma = \sigma(h^\star)$, and
$c = \sigma(h^\star)^n$. -/
def ouTunedGaussianNRMHKernel {n : ℕ} (V S : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  let h := ouOptimalStepsize V S
  let σ := ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) h
  let c := ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) h
  ouGaussianNRMHKernel V S h σ c

theorem ouTunedGaussianNRMHKernel_def {n : ℕ} (V S : Matrix (Fin n) (Fin n) ℝ) :
    ouTunedGaussianNRMHKernel V S =
      ouGaussianNRMHKernel V S (ouOptimalStepsize V S)
        (ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S))
        (ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S)) := by rfl

/-- `ouTunedGaussianNRMHKernel V S` is a Markov kernel for every $V \succ 0$ and $S^{\top} = -S$
in dimension $n \ge 1$. -/
theorem isMarkovKernel_ouTunedGaussianNRMHKernel {n : ℕ} [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    IsMarkovKernel (ouTunedGaussianNRMHKernel V S) := by
  have hC₁ := ouConstC1_pos hV hS
  have hC₁₂ := ouConstC1_le_ouConstC2 hV hS
  have hh_mem := ouOptimalStepsize_mem_Ioo hV hS
  have hσ_pos : 0 < ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) := by
    rw [ouMaxSigma_def]; exact Real.sqrt_pos.mpr (ouMaxSigmaSq_pos hC₁ hC₁₂ hh_mem)
  rw [ouTunedGaussianNRMHKernel_def]
  exact isMarkovKernel_ouGaussianNRMHKernel V S _ hh_mem.1 hσ_pos

/-- For every positive definite covariance $V$ and skew-symmetric matrix $S$ in dimension $n \ge 1$,
the parameter-tuned kernel `ouTunedGaussianNRMHKernel V S` is a Markov kernel leaving
$\mathcal{N}(0, V)$ invariant with vorticity density $\sigma(h^\star)^n \gamma$. -/
theorem invariant_ouTunedGaussianNRMHKernel {n : ℕ} [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    have : IsMarkovKernel (ouTunedGaussianNRMHKernel V S) :=
      isMarkovKernel_ouTunedGaussianNRMHKernel hV hS
    let h := ouOptimalStepsize V S
    let σ := ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) h
    let c := ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) h
    IsMarkovKernel (ouTunedGaussianNRMHKernel V S) ∧
      (ouTunedGaussianNRMHKernel V S).Invariant (ProbabilityTheory.multivariateGaussian 0 V) ∧
      vorticityMeasureOf (ProbabilityTheory.multivariateGaussian 0 V)
          (ouTunedGaussianNRMHKernel V S) =
        (volume.prod volume).withDensityᵥ (fun p ↦ c * ouVorticityDensity V S h σ p.1 p.2) := by
  intro _
  have hC₁ := ouConstC1_pos hV hS
  have hC₁₂ := ouConstC1_le_ouConstC2 hV hS
  have hh_mem := ouOptimalStepsize_mem_Ioo hV hS
  have hσ_sq_pos : 0 < ouMaxSigmaSq (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) :=
    ouMaxSigmaSq_pos hC₁ hC₁₂ hh_mem
  have hσ_pos : 0 < ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) := by
    rw [ouMaxSigma_def]; exact Real.sqrt_pos.mpr hσ_sq_pos
  have hc_pos :
      0 < ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) := by
    rw [ouMaxVorticityScale_def]; exact pow_pos hσ_pos n
  have hσ_le :
      ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ^ 2 ≤
        (2 - ouOptimalStepsize V S * ouConstC2 V S) /
          (2 - ouOptimalStepsize V S * (ouConstC2 V S - ouConstC1 V S)) := by
    rw [ouMaxSigma_def, Real.sq_sqrt hσ_sq_pos.le, ← ouMaxSigmaSq_def]
  have hc_le :
      ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ≤
        ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ^ n := by
    rw [ouMaxVorticityScale_def]
  simpa only [ouTunedGaussianNRMHKernel_def] using
    invariant_and_vorticityMeasureOf_ouGaussianNRMHKernel hV hS hc_pos hh_mem.1 hσ_pos hh_mem.2
      hσ_le hc_le

/-- The parameter-tuned Gaussian NRMH kernel is reversible with respect to $\mathcal{N}(0, V)$ if
and only if $S = 0$. -/
theorem isReversible_ouTunedGaussianNRMHKernel_iff {n : ℕ} [NeZero n]
    {V S : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hS : Sᵀ = -S) :
    (ouTunedGaussianNRMHKernel V S).IsReversible (ProbabilityTheory.multivariateGaussian 0 V) ↔
      S = 0 := by
  have hC₁ := ouConstC1_pos hV hS
  have hC₁₂ := ouConstC1_le_ouConstC2 hV hS
  have hh_mem := ouOptimalStepsize_mem_Ioo hV hS
  have hσ_sq_pos : 0 < ouMaxSigmaSq (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) :=
    ouMaxSigmaSq_pos hC₁ hC₁₂ hh_mem
  have hσ_pos : 0 < ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) := by
    rw [ouMaxSigma_def]; exact Real.sqrt_pos.mpr hσ_sq_pos
  have hc_pos :
      0 < ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) := by
    rw [ouMaxVorticityScale_def]; exact pow_pos hσ_pos n
  have hσ_le :
      ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ^ 2 ≤
        (2 - ouOptimalStepsize V S * ouConstC2 V S) /
          (2 - ouOptimalStepsize V S * (ouConstC2 V S - ouConstC1 V S)) := by
    rw [ouMaxSigma_def, Real.sq_sqrt hσ_sq_pos.le, ← ouMaxSigmaSq_def]
  have hc_le :
      ouMaxVorticityScale n (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ≤
        ouMaxSigma (ouConstC1 V S) (ouConstC2 V S) (ouOptimalStepsize V S) ^ n := by
    rw [ouMaxVorticityScale_def]
  rw [ouTunedGaussianNRMHKernel_def]
  exact isReversible_ouGaussianNRMHKernel_iff hV hS hc_pos hh_mem.1 hσ_pos hh_mem.2 hσ_le hc_le

/-- Complete three-dimensional Hwang–Hwang-Ma–Sheu benchmark realization: the parameter-tuned
Gaussian NRMH kernel for `(hwangTargetCov, hwangSkewMatrix)` is a Markov kernel leaving
$\mathcal{N}(0, \mathrm{diag}(1, 1, 1/4))$ invariant, is strictly non-reversible, and strictly
improves the continuous-time OU spectral abscissa from $-1$ to $-\mathrm{tr}(V^{-1}) / 3 = -2$. -/
theorem hwangGaussianNRMHKernel_invariant_and_nonreversible :
    IsMarkovKernel (ouTunedGaussianNRMHKernel hwangTargetCov hwangSkewMatrix) ∧
    (ouTunedGaussianNRMHKernel hwangTargetCov hwangSkewMatrix).Invariant
      (ProbabilityTheory.multivariateGaussian 0 hwangTargetCov) ∧
    ¬ (ouTunedGaussianNRMHKernel hwangTargetCov hwangSkewMatrix).IsReversible
      (ProbabilityTheory.multivariateGaussian 0 hwangTargetCov) ∧
    spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix) = -2 ∧
    spectralAbscissa (ouDrift hwangTargetCov hwangSkewMatrix) <
      spectralAbscissa (-hwangTargetCov⁻¹) := by
  have hinv := invariant_ouTunedGaussianNRMHKernel posDef_hwangTargetCov transpose_hwangSkewMatrix
  have hSne : hwangSkewMatrix ≠ 0 := fun h0 ↦ by
    have h02 := congrFun (congrFun h0 0) 2
    rw [hwangSkewMatrix_def] at h02; norm_num at h02
  refine ⟨hinv.1, hinv.2.1, fun hrev ↦ hSne
    ((isReversible_ouTunedGaussianNRMHKernel_iff posDef_hwangTargetCov
      transpose_hwangSkewMatrix).mp hrev),
    spectralAbscissa_ouDrift_hwang, spectralAbscissa_ouDrift_hwang_lt_reversible⟩

end TunedGaussianNRMH

end Papers.arxiv_1401_8087

end
