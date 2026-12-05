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

public import Papers.arxiv_1402_4252.Examples2D

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Formalization Notes Analysis: Rotating-Mill Steady State and 1D Keller–Segel Regimes

This module formalizes three statement discrepancies in Carrillo, Chertock, and Huang
(`arXiv:1402.4252v2`):

1. **Rotating-mill steady state (Subsection 3.4, Example 10)**:
   For `W(x) = ‖x‖ ^ 2 / 2 - log ‖x‖` and confinement `-(α / β) log ‖x‖`, the stated profile
   `ρ_∞ = 2 χ_{R₀ ≤ ‖x‖ ≤ R₁}` (`R₀ = √(α / β)`, `R₁ = √(α / β + M / (2 * π))`) has mass `M`,
   but its chemical potential retains `((M - 2 * π) / 2) * ‖x‖ ^ 2` and
   `(2 * π - 1) * (α / β) * log ‖x‖` and is never constant for `M, α, β > 0`. The repaired
   profile `repairedMillDensity M α β` restores both mass `M` and constant chemical potential.
2. **1D critical-mass caption (Figure 3.7(c), Example 5)**:
   For `m = 3 / 2`, `α = -1 / 2`, `ν = 1`, `H(r) = (2 / 3) * r ^ (3 / 2)`, and
   `W(x) = -2 * |x| ^ (-1 / 2)`, `critMassCaptionInit (53 / 100)` has mass `53 / 100`
   (`integral_critMassCaptionInit`) and strictly negative free energy `critMassCaptionEnergy`
   (`erratum_fig_critmass_neg_energy`). Under mass-preserving dilation, `critMassCaptionEnergy`
   scales by `lam ^ (1 / 2)` and diverges to `-∞` (`erratum_fig_critmass_tendsto_bot`), while any
   uniformly bounded nonnegative mass-`53 / 100` profile obeys `critMassEnergy_ge_of_bound`,
   preventing uniform decay to zero (`erratum_fig_critmass_no_decay`).
3. **1D aggregation-dominated caption (Figure 3.10, Example 6)**:
   Under the 1D scaling threshold `erratumKsThreshold α = 1 - α`, `(m, α) = (8 / 5, -1 / 2)`
   (`m = 1.6, α = -0.5`) lies strictly in the diffusion-dominated regime
   `erratumKsThreshold (-1 / 2) < 8 / 5` (`erratum_fig_kssubexp_regime`).

## Main declarations

* Rotating-mill profile, potential, counterexamples, and repair:
  `paperMillDensity`, `paperMillDensity_of_mem`, `paperMillDensity_of_notMem`,
  `integrable_paperMillDensity`, `integral_paperMillDensity`,
  `integrable_quadLogKernel2D_mul_paperMillDensity`, `paperMillPotential`, `paperMillPotential_eq`,
  `erratum_ex311_mill_counterexample`, `not_const_paperMillPotential`, `repairedMill_fixes_ex311`.
* 1D critical-mass caption analysis:
  `critMassCaptionInit`, `critMassCaptionInit_nonneg`, `integrable_critMassCaptionInit`,
  `integral_critMassCaptionInit`, `integral_critMassCaptionInit_dilation`, `critMassCaptionEnergy`,
  `critMassCaptionEnergy_eq_sub`, `integrable_critMassCaptionEnergy_of_bound`,
  `erratum_fig_critmass_neg_energy`, `critMassCaptionEnergy_dilation`,
  `erratum_fig_critmass_tendsto_bot`, `critMassEnergy_ge_of_bound`, `erratum_fig_critmass_no_decay`.
* 1D parameter-regime caption analysis:
  `erratumKsThreshold`, `erratumKsThreshold_scaling_iff`, `erratum_fig_kssubexp_regime`.

## Source correspondence

* `arxiv_preprint.tex`, Subsection 3.4, Example 10 (lines 918–948)
  and Figure 3.15(a):
  `paperMillDensity`, `paperMillPotential`, `integral_paperMillDensity`, `paperMillPotential_eq`,
  `erratum_ex311_mill_counterexample`, `not_const_paperMillPotential`, `repairedMill_fixes_ex311`.
* `arxiv_preprint.tex`, Subsection 3.2:
  Figure 3.7(c) (lines 729–732) and Example 5 (lines 741–747):
  `critMassCaptionInit`, `integral_critMassCaptionInit`, `critMassCaptionEnergy`,
  `erratum_fig_critmass_neg_energy`, `critMassCaptionEnergy_dilation`,
  `erratum_fig_critmass_tendsto_bot`, `critMassEnergy_ge_of_bound`, `erratum_fig_critmass_no_decay`;
  scaling regimes (lines 714–719, 766–771) and Figure 3.10 (lines 784–794):
  `erratumKsThreshold`, `erratumKsThreshold_scaling_iff`, `erratum_fig_kssubexp_regime`.

## Formalization notes

* In Example 10 (lines 926–932), the stated steady state `ρ_∞ = 2` on
  `[√(α / β), √(α / β + M / (2 * π))]` yields a nonconstant chemical potential for all
  `M, α, β > 0` (`not_const_paperMillPotential`, `erratum_ex311_mill_counterexample`);
  stationarity holds instead for `repairedMillDensity M α β` (`repairedMill_fixes_ex311`).
* In Figure 3.7(c) (lines 729–732, cf. Example 5 lines 744–746), the caption states
  `M = 0.53 < M_c = 0.55` for a decaying solution, whereas Example 5 and Figure 3.7(b) report
  `M_c ≈ 0.055` (`0.053 < 0.055`). At `M = 53 / 100`,
  `critMassCaptionEnergy (critMassCaptionInit (53 / 100)) < 0` (`erratum_fig_critmass_neg_energy`),
  dilations diverge to `-∞` (`erratum_fig_critmass_tendsto_bot`), and uniform decay to zero is
  excluded (`erratum_fig_critmass_no_decay`), confirming a typographical decimal-point discrepancy.
* In Figure 3.10 (line 790), the caption states the aggregation-dominated regime (`m < 1 - α`)
  while listing `(m = 1.6, α = -0.5)`. Since `1 - (-0.5) = 1.5 < 1.6`, these parameters lie in the
  diffusion-dominated regime (`erratum_fig_kssubexp_regime`), repeating the parameters from
  Figure 3.9 (line 779).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1402_4252

open MeasureTheory Real

/-! ### 1. Stated Annular Rotating-Mill Profile and Exact Chemical Potential -/

section PaperMillProfile

/-- Uniform annular density of height `2` supported on
`{x : √(α / β) ≤ ‖x‖ ∧ ‖x‖ ≤ √(α / β + M / (2 * π))}` in `EuclideanSpace ℝ (Fin 2)`. -/
def paperMillDensity (M α β : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  annularDensity2D 2 √(α / β) √(α / β + M / (2 * π))

/-- Defining formula for `paperMillDensity`. -/
theorem paperMillDensity_def (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperMillDensity M α β x =
      annularDensity2D 2 √(α / β) √(α / β + M / (2 * π)) x := rfl

@[simp, grind =]
theorem paperMillDensity_neg (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperMillDensity M α β (-x) = paperMillDensity M α β x := by
  simp [paperMillDensity_def]

/-- Evaluation of `paperMillDensity` on its closed support annulus. -/
theorem paperMillDensity_of_mem {M α β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : √(α / β) ≤ ‖x‖) (hx₁ : ‖x‖ ≤ √(α / β + M / (2 * π))) :
    paperMillDensity M α β x = 2 :=
  paperMillDensity_def M α β x ▸ annularDensity2D_of_mem hx₀ hx₁

/-- Evaluation of `paperMillDensity` outside its closed support annulus. -/
theorem paperMillDensity_of_notMem {M α β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (√(α / β) ≤ ‖x‖ ∧ ‖x‖ ≤ √(α / β + M / (2 * π)))) :
    paperMillDensity M α β x = 0 :=
  paperMillDensity_def M α β x ▸ annularDensity2D_of_notMem hx

/-- `paperMillDensity M α β` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_paperMillDensity (M α β : ℝ) : Integrable (paperMillDensity M α β) :=
  integrable_annularDensity2D 2 √(α / β) √(α / β + M / (2 * π))

/-- For `M > 0`, `α > 0`, and `β > 0`, `paperMillDensity M α β` has total mass `M`. -/
theorem integral_paperMillDensity {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : EuclideanSpace ℝ (Fin 2), paperMillDensity M α β x = M := by
  have hu₀ : 0 ≤ α / β := by positivity
  have hstep : 0 ≤ M / (2 * π) := by positivity
  have hR₀ : 0 ≤ √(α / β) := Real.sqrt_nonneg _
  have hR₀₁ : √(α / β) ≤ √(α / β + M / (2 * π)) := Real.sqrt_le_sqrt (by linarith)
  simp_rw [paperMillDensity_def]
  rw [integral_annularDensity2D hR₀ hR₀₁, Real.sq_sqrt (by linarith), Real.sq_sqrt hu₀]
  field_simp [Real.pi_ne_zero]
  ring

/-- Integrability of `y ↦ quadLogKernel2D (x - y) * paperMillDensity M α β y` for every point
`x : EuclideanSpace ℝ (Fin 2)` and parameters `M`, `α`, `β`. -/
theorem integrable_quadLogKernel2D_mul_paperMillDensity
    (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      quadLogKernel2D (x - y) * paperMillDensity M α β y) :=
  integrable_quadLogKernel2D_mul_annularDensity2D 2 √(α / β) √(α / β + M / (2 * π)) x

/-- Chemical potential `(W * ρ)(x) - (α / β) log ‖x‖` associated with `paperMillDensity M α β`
for the quadratic-logarithmic interaction kernel `quadLogKernel2D` and logarithmic confinement
`-(α / β) log ‖x‖`. -/
def paperMillPotential (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin 2), quadLogKernel2D (x - y) * paperMillDensity M α β y) -
    (α / β) * Real.log ‖x‖

/-- Defining formula for `paperMillPotential`. -/
theorem paperMillPotential_def (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperMillPotential M α β x =
      (∫ y : EuclideanSpace ℝ (Fin 2), quadLogKernel2D (x - y) * paperMillDensity M α β y) -
        (α / β) * Real.log ‖x‖ := rfl

@[simp, grind =]
theorem paperMillPotential_neg (M α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperMillPotential M α β (-x) = paperMillPotential M α β x := by
  rw [paperMillPotential_def, paperMillPotential_def, norm_neg]
  congr 1
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving e.toMeasurableEquiv volume volume := e.measurePreserving
  rw [← hmp.integral_comp'
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadLogKernel2D (-x - y) * paperMillDensity M α β y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have he : e.toMeasurableEquiv y = -y := rfl
  rw [he, paperMillDensity_neg, show -x - -y = -(x - y) by abel, quadLogKernel2D_neg]

/-- **Closed-form radial evaluation of `paperMillPotential` on its support annulus**:
for `M > 0`, `α > 0`, `β > 0`, and `√(α / β) ≤ ‖x‖ ≤ √(α / β + M / (2 * π))`,
`paperMillPotential M α β x` equals
`((M - 2 * π) / 2) * ‖x‖ ^ 2 + (2 * π - 1) * (α / β) * Real.log ‖x‖ + C_paper`,
where `C_paper` depends only on `M`, `α`, and `β`. -/
theorem paperMillPotential_eq {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : √(α / β) ≤ ‖x‖) (hx₁ : ‖x‖ ≤ √(α / β + M / (2 * π))) :
    paperMillPotential M α β x =
      ((M - 2 * π) / 2) * ‖x‖ ^ 2 + (2 * π - 1) * (α / β) * Real.log ‖x‖ +
        (M / 2 + M ^ 2 / (8 * π) + (M / 2 + π) * (α / β) -
          (π * (α / β) + M / 2) * Real.log (α / β + M / (2 * π))) := by
  have hu₀ : 0 < α / β := div_pos hα hβ
  have hstep : 0 < M / (2 * π) := div_pos hM (mul_pos two_pos Real.pi_pos)
  have hu₁ : 0 ≤ α / β + M / (2 * π) := by positivity
  have hR₀ : 0 < √(α / β) := Real.sqrt_pos.mpr hu₀
  have hR₀₁ : √(α / β) < √(α / β + M / (2 * π)) := Real.sqrt_lt_sqrt hu₀.le (by linarith)
  rw [paperMillPotential_def]; simp_rw [paperMillDensity_def]
  rw [annularMillPotential_eq hR₀ hR₀₁ hx₀ hx₁]
  have hsq₀ : √(α / β) ^ 2 = α / β := Real.sq_sqrt hu₀.le
  have hsq₁ : √(α / β + M / (2 * π)) ^ 2 = α / β + M / (2 * π) := Real.sq_sqrt hu₁
  have hpow₄₀ : √(α / β) ^ 4 = (α / β) ^ 2 := by
    rw [show √(α / β) ^ 4 = (√(α / β) ^ 2) ^ 2 by ring, hsq₀]
  have hpow₄₁ : √(α / β + M / (2 * π)) ^ 4 = (α / β + M / (2 * π)) ^ 2 := by
    rw [show √(α / β + M / (2 * π)) ^ 4 = (√(α / β + M / (2 * π)) ^ 2) ^ 2 by ring, hsq₁]
  rw [hsq₀, hsq₁, hpow₄₀, hpow₄₁, Real.log_sqrt hu₁]
  field_simp [Real.pi_ne_zero, hβ.ne']
  ring

end PaperMillProfile

/-! ### 2. Concrete Counterexample, General Non-Constancy, and Repaired Steady State -/

section CounterexampleAndRepair

private lemma norm_axis_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(!₂[r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq hr]

private lemma paperMillPotential_sub_eq {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁₀ : √(α / β) ≤ ‖x₁‖) (hx₁₁ : ‖x₁‖ ≤ √(α / β + M / (2 * π)))
    (hx₂₀ : √(α / β) ≤ ‖x₂‖) (hx₂₁ : ‖x₂‖ ≤ √(α / β + M / (2 * π))) :
    paperMillPotential M α β x₂ - paperMillPotential M α β x₁ =
      ((M - 2 * π) / 2) * (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) +
        (2 * π - 1) * (α / β) * (Real.log ‖x₂‖ - Real.log ‖x₁‖) := by
  rw [paperMillPotential_eq hM hα hβ hx₂₀ hx₂₁, paperMillPotential_eq hM hα hβ hx₁₀ hx₁₁]
  ring

/-- **Concrete counterexample at `M = 1`, `α = 1 / 4`, `β = 2 * π`**:
the rational points `x₁ = (1 / 4, 0)` and `x₂ = (3 / 8, 0)` lie strictly inside the open annulus
`√((1 / 4) / (2 * π)) < ‖x₁‖ < ‖x₂‖ < √((1 / 4) / (2 * π) + 1 / (2 * π))`, yet take distinct
values under `paperMillPotential 1 (1 / 4) (2 * π)`, so no constant `C` matches
`paperMillPotential 1 (1 / 4) (2 * π)` across the support annulus. -/
theorem erratum_ex311_mill_counterexample :
    √((1 / 4 : ℝ) / (2 * π)) < ‖(!₂[(1 / 4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(!₂[(1 / 4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ <
        ‖(!₂[(3 / 8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(!₂[(3 / 8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ <
        √((1 / 4 : ℝ) / (2 * π) + 1 / (2 * π)) ∧
      paperMillPotential 1 (1 / 4) (2 * π) !₂[(1 / 4 : ℝ), 0] ≠
        paperMillPotential 1 (1 / 4) (2 * π) !₂[(3 / 8 : ℝ), 0] ∧
      ¬ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        √((1 / 4 : ℝ) / (2 * π)) ≤ ‖x‖ →
          ‖x‖ ≤ √((1 / 4 : ℝ) / (2 * π) + 1 / (2 * π)) →
            paperMillPotential 1 (1 / 4) (2 * π) x = C := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 4 : ℝ), 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 8 : ℝ), 0]
  have hx₁_norm : ‖x₁‖ = 1 / 4 := norm_axis_of_nonneg (by norm_num)
  have hx₂_norm : ‖x₂‖ = 3 / 8 := norm_axis_of_nonneg (by norm_num)
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi4 : π < 4 := Real.pi_lt_four
  have hr₀_sq : (1 / 4 : ℝ) / (2 * π) < (1 / 4 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hr₁_sq : (3 / 8 : ℝ) ^ 2 < (1 / 4 : ℝ) / (2 * π) + 1 / (2 * π) := by
    have hsum : (1 / 4 : ℝ) / (2 * π) + 1 / (2 * π) = 5 / (8 * π) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hsum, lt_div_iff₀ (by positivity)]; linarith
  have hx₁_gt : √((1 / 4 : ℝ) / (2 * π)) < ‖x₁‖ := by
    calc √((1 / 4 : ℝ) / (2 * π)) < √((1 / 4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hr₀_sq
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
      _ = ‖x₁‖ := hx₁_norm.symm
  have hx₁₂ : ‖x₁‖ < ‖x₂‖ := by rw [hx₁_norm, hx₂_norm]; norm_num
  have hx₂_lt : ‖x₂‖ < √((1 / 4 : ℝ) / (2 * π) + 1 / (2 * π)) := by
    calc ‖x₂‖ = 3 / 8 := hx₂_norm
      _ = √((3 / 8 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < √((1 / 4 : ℝ) / (2 * π) + 1 / (2 * π)) := Real.sqrt_lt_sqrt (by norm_num) hr₁_sq
  have hdiff := paperMillPotential_sub_eq (M := 1) (α := 1 / 4) (β := 2 * π)
    one_pos (by norm_num) (by positivity)
    hx₁_gt.le (hx₁₂.trans hx₂_lt).le (hx₁_gt.trans hx₁₂).le hx₂_lt.le
  have hlog_sub : Real.log (3 / 8 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlog_lt : Real.log (3 / 2 : ℝ) < 1 / 2 := by
    linarith [Real.log_lt_sub_one_of_pos (x := 3 / 2) (by norm_num) (by norm_num)]
  have hcoeff_lt : ((1 / 4 : ℝ) / (2 * π)) * Real.log (3 / 2 : ℝ) < 5 / 128 := by
    have h1 : (1 / 4 : ℝ) / (2 * π) < 1 / 24 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : ((1 / 4 : ℝ) / (2 * π)) * Real.log (3 / 2 : ℝ) < (1 / 24 : ℝ) * (1 / 2) :=
      mul_lt_mul'' h1 hlog_lt (by positivity) (Real.log_pos (by norm_num)).le
    linarith
  have hsub_neg : paperMillPotential 1 (1 / 4) (2 * π) x₂ -
      paperMillPotential 1 (1 / 4) (2 * π) x₁ < 0 := by
    rw [hdiff, hx₁_norm, hx₂_norm, hlog_sub]
    have hfac : ((1 - 2 * π) / 2) * ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) +
        (2 * π - 1) * ((1 / 4 : ℝ) / (2 * π)) * Real.log (3 / 2 : ℝ) =
          (2 * π - 1) * (((1 / 4 : ℝ) / (2 * π)) * Real.log (3 / 2 : ℝ) - 5 / 128) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hcoeff_lt)
  have hne : paperMillPotential 1 (1 / 4) (2 * π) x₁ ≠
      paperMillPotential 1 (1 / 4) (2 * π) x₂ := fun heq ↦ by linarith
  refine ⟨hx₁_gt, hx₁₂, hx₂_lt, hne, fun ⟨C, hC⟩ ↦ hne ?_⟩
  exact (hC x₁ hx₁_gt.le (hx₁₂.trans hx₂_lt).le).trans
    (hC x₂ (hx₁_gt.trans hx₁₂).le hx₂_lt.le).symm

private lemma paperMillPotential_sub_axis_sqrt {M α β u v : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β)
    (hu₀ : α / β ≤ u) (hu₁ : u ≤ α / β + M / (2 * π))
    (hv₀ : α / β ≤ v) (hv₁ : v ≤ α / β + M / (2 * π)) :
    paperMillPotential M α β !₂[√v, 0] - paperMillPotential M α β !₂[√u, 0] =
      ((M - 2 * π) / 2) * (v - u) +
        ((2 * π - 1) * (α / β) / 2) * (Real.log v - Real.log u) := by
  have hu_pos : 0 < u := (div_pos hα hβ).trans_le hu₀
  have hv_pos : 0 < v := (div_pos hα hβ).trans_le hv₀
  have hxu : ‖(!₂[√u, 0] : EuclideanSpace ℝ (Fin 2))‖ = √u :=
    norm_axis_of_nonneg (Real.sqrt_nonneg _)
  have hxv : ‖(!₂[√v, 0] : EuclideanSpace ℝ (Fin 2))‖ = √v :=
    norm_axis_of_nonneg (Real.sqrt_nonneg _)
  have hdiff := paperMillPotential_sub_eq hM hα hβ
    (by rw [hxu]; exact Real.sqrt_le_sqrt hu₀) (by rw [hxu]; exact Real.sqrt_le_sqrt hu₁)
    (by rw [hxv]; exact Real.sqrt_le_sqrt hv₀) (by rw [hxv]; exact Real.sqrt_le_sqrt hv₁)
  rw [hdiff, hxu, hxv, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le,
    Real.log_sqrt hu_pos.le, Real.log_sqrt hv_pos.le]
  ring

/-- **General non-constancy of `paperMillPotential` on the stated annulus**:
for every `M > 0`, `α > 0`, and `β > 0`, there is no constant `C : ℝ` such that
`paperMillPotential M α β x = C` for all `x` in the closed annulus
`√(α / β) ≤ ‖x‖ ≤ √(α / β + M / (2 * π))`. -/
theorem not_const_paperMillPotential {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β) :
    ¬ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      √(α / β) ≤ ‖x‖ → ‖x‖ ≤ √(α / β + M / (2 * π)) →
        paperMillPotential M α β x = C := by
  rintro ⟨C, hC⟩
  have hu₀ : 0 < α / β := div_pos hα hβ
  have hδ : 0 < M / (2 * π) := div_pos hM (mul_pos two_pos Real.pi_pos)
  let u₁ : ℝ := α / β + M / (2 * π) / 4
  let u₂ : ℝ := α / β + M / (2 * π) / 2
  let u₃ : ℝ := α / β + 3 * (M / (2 * π)) / 4
  have hu₁ : α / β ≤ u₁ ∧ u₁ ≤ α / β + M / (2 * π) := by dsimp [u₁]; constructor <;> linarith
  have hu₂ : α / β ≤ u₂ ∧ u₂ ≤ α / β + M / (2 * π) := by dsimp [u₂]; constructor <;> linarith
  have hu₃ : α / β ≤ u₃ ∧ u₃ ≤ α / β + M / (2 * π) := by dsimp [u₃]; constructor <;> linarith
  have hmem : ∀ {u : ℝ}, α / β ≤ u → u ≤ α / β + M / (2 * π) →
      paperMillPotential M α β !₂[√u, 0] = C := fun {u} hu_lo hu_hi ↦ by
    have hnorm : ‖(!₂[√u, 0] : EuclideanSpace ℝ (Fin 2))‖ = √u :=
      norm_axis_of_nonneg (Real.sqrt_nonneg _)
    exact hC !₂[√u, 0] (by rw [hnorm]; exact Real.sqrt_le_sqrt hu_lo)
      (by rw [hnorm]; exact Real.sqrt_le_sqrt hu_hi)
  have hdiff₁₂ := paperMillPotential_sub_axis_sqrt hM hα hβ hu₁.1 hu₁.2 hu₂.1 hu₂.2
  have hdiff₂₃ := paperMillPotential_sub_axis_sqrt hM hα hβ hu₂.1 hu₂.2 hu₃.1 hu₃.2
  rw [hmem hu₁.1 hu₁.2, hmem hu₂.1 hu₂.2, sub_self] at hdiff₁₂
  rw [hmem hu₂.1 hu₂.2, hmem hu₃.1 hu₃.2, sub_self] at hdiff₂₃
  have hmid : u₂ - u₁ = u₃ - u₂ := by dsimp [u₁, u₂, u₃]; ring
  have hlin : ((2 * π - 1) * (α / β) / 2) * (2 * Real.log u₂ - Real.log u₁ - Real.log u₃) = 0 := by
    linear_combination -hdiff₁₂ + hdiff₂₃ + ((M - 2 * π) / 2) * hmid
  have hu₁_pos : 0 < u₁ := hu₀.trans_le hu₁.1
  have hu₃_pos : 0 < u₃ := hu₀.trans_le hu₃.1
  have hgm : u₁ * u₃ < u₂ ^ 2 := by
    have hid : u₂ ^ 2 - u₁ * u₃ = (M / (2 * π) / 4) ^ 2 := by dsimp [u₁, u₂, u₃]; ring
    linarith [sq_pos_of_pos (show 0 < M / (2 * π) / 4 by positivity)]
  have hlog_strict : Real.log u₁ + Real.log u₃ < 2 * Real.log u₂ := by
    have hlt := Real.log_lt_log (mul_pos hu₁_pos hu₃_pos) hgm
    rw [Real.log_mul hu₁_pos.ne' hu₃_pos.ne', Real.log_pow] at hlt
    simpa using hlt
  have hB_pos : 0 < (2 * π - 1) * (α / β) / 2 := by
    have h2pi : 0 < 2 * π - 1 := by linarith [Real.pi_gt_three]
    positivity
  linarith [mul_pos hB_pos (show 0 < 2 * Real.log u₂ - Real.log u₁ - Real.log u₃ by linarith)]

/-- **Repaired annular rotating-mill steady state**:
for every `M > 0`, `α > 0`, and `β > 0`, `repairedMillDensity M α β` simultaneously has total
mass `M` and constant chemical potential across its support annulus
`√(α / (M * β)) ≤ ‖x‖ ≤ √(α / (M * β) + 1)`. -/
theorem repairedMill_fixes_ex311 {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β) :
    (∫ x : EuclideanSpace ℝ (Fin 2), repairedMillDensity M α β x = M) ∧
      ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        √(α / (M * β)) ≤ ‖x‖ → ‖x‖ ≤ √(α / (M * β) + 1) →
          (∫ y : EuclideanSpace ℝ (Fin 2),
              quadLogKernel2D (x - y) * repairedMillDensity M α β y) -
            (α / β) * Real.log ‖x‖ = C :=
  ⟨integral_repairedMillDensity hM hα hβ,
    ⟨3 * M / 4 + α / β - (M / 2) * (α / (M * β) + 1) * Real.log (α / (M * β) + 1),
      fun _ hx₀ hx₁ ↦ repairedMill_stationary hM hα hβ hx₀ hx₁⟩⟩

end CounterexampleAndRepair

/-! ### 3. Critical-Mass Caption Discrepancy (Figure 3.7(c), lines 729–732) -/

section CritMassCaption

/-- Initial Gaussian density `ρ₀(x) = M * Real.exp (-x ^ 2) / √π` from the caption of
Figure 3.7(c). -/
def critMassCaptionInit (M x : ℝ) : ℝ :=
  M * Real.exp (-x ^ 2) / √π

/-- Defining formula for `critMassCaptionInit`. -/
theorem critMassCaptionInit_def (M x : ℝ) :
    critMassCaptionInit M x = M * Real.exp (-x ^ 2) / √π := rfl

@[simp, grind =]
theorem critMassCaptionInit_neg (M x : ℝ) :
    critMassCaptionInit M (-x) = critMassCaptionInit M x := by
  simp [critMassCaptionInit_def]

/-- Nonnegativity of `critMassCaptionInit M` when `0 ≤ M`. -/
theorem critMassCaptionInit_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    0 ≤ critMassCaptionInit M x := by
  rw [critMassCaptionInit_def]
  positivity

/-- `critMassCaptionInit M` is integrable on `ℝ` for every `M : ℝ`. -/
theorem integrable_critMassCaptionInit (M : ℝ) : Integrable (critMassCaptionInit M) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) :=
    integrable_exp_neg_mul_sq zero_lt_one
  have h2 : (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) = fun x : ℝ ↦ Real.exp (-x ^ 2) := by
    ext x; ring_nf
  rw [h2] at h1
  have h3 : critMassCaptionInit M = fun x : ℝ ↦ (M * (√π)⁻¹) * Real.exp (-x ^ 2) := by
    ext x; simp only [critMassCaptionInit_def, div_eq_mul_inv]; ring
  rw [h3]
  exact h1.const_mul _

/-- Total mass of `critMassCaptionInit M` equals `M` for every `M : ℝ`. -/
theorem integral_critMassCaptionInit (M : ℝ) : ∫ x : ℝ, critMassCaptionInit M x = M := by
  have h : (fun x : ℝ ↦ critMassCaptionInit M x) =
      fun x : ℝ ↦ (M / √π) * Real.exp (-1 * x ^ 2) := by
    ext x; simp only [critMassCaptionInit_def]; ring_nf
  rw [h, integral_const_mul, integral_gaussian (1 : ℝ), div_one]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Mass-preserving dilations `x ↦ lam * critMassCaptionInit M (lam * x)` (`0 < lam`) have
total mass `M`. -/
theorem integral_critMassCaptionInit_dilation (M : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, lam * critMassCaptionInit M (lam * x) = M := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (critMassCaptionInit M) lam,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hlam), integral_critMassCaptionInit]
  field_simp [hlam.ne']

/-- One-dimensional free energy functional for the balanced generalized Keller–Segel parameters
`m = 3 / 2`, `α = -1 / 2`, `ν = 1`, `H(r) = (2 / 3) * r ^ (3 / 2)`, and
`W(x) = -2 * |x| ^ (-(1 / 2))`. -/
def critMassCaptionEnergy (ρ : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) +
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (-2 * |x - y| ^ (-(1 / 2 : ℝ))) * ρ x * ρ y

/-- Defining formula for `critMassCaptionEnergy`. -/
theorem critMassCaptionEnergy_def (ρ : ℝ → ℝ) :
    critMassCaptionEnergy ρ =
      (∫ x : ℝ, (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) +
        (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (-2 * |x - y| ^ (-(1 / 2 : ℝ))) * ρ x * ρ y := rfl

/-- Equivalent difference form of `critMassCaptionEnergy` obtained by cancelling `(1 / 2) * (-2)`
inside the iterated Bochner integral. -/
theorem critMassCaptionEnergy_eq_sub (ρ : ℝ → ℝ) :
    critMassCaptionEnergy ρ =
      (∫ x : ℝ, (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) -
        ∫ x : ℝ, ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y := by
  rw [critMassCaptionEnergy_def]
  have hin : ∀ x : ℝ, (∫ y : ℝ, (-2 * |x - y| ^ (-(1 / 2 : ℝ))) * ρ x * ρ y) =
      (-2 : ℝ) * ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y := fun x ↦ by
    rw [← integral_const_mul]; congr 1 with y; ring
  simp_rw [hin]; rw [integral_const_mul (-2 : ℝ) _]; ring

private lemma intervalIntegrable_abs_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) volume a b := by
  have hnn : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) volume 0 c := fun c hc ↦
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr
      fun t ht ↦ by rw [Set.uIoc_of_le hc] at ht; rw [abs_of_pos ht.1]
  have half : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) volume 0 c := fun c ↦
    (le_total 0 c).elim (hnn c) fun hc ↦ by
      rw [IntervalIntegrable.iff_comp_neg, neg_zero]; simpa [abs_neg] using hnn (-c) (by linarith)
  exact (half a).symm.trans (half b)

private lemma integral_abs_rpow_neg_half_symm {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (-R)..R, |t| ^ (-(1 / 2 : ℝ)) = 4 * R ^ (1 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_rpow_neg_half (-R) 0) (intervalIntegrable_abs_rpow_neg_half 0 R)]
  have hsym : ∫ t in (-R)..0, |t| ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..R, |t| ^ (-(1 / 2 : ℝ)) := by
    simpa [neg_zero, neg_neg, abs_neg] using
      intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) (a := -R) (b := 0)
  have h0R : ∫ t in (0 : ℝ)..R, |t| ^ (-(1 / 2 : ℝ)) = 2 * R ^ (1 / 2 : ℝ) := by
    have heq : ∫ t in (0 : ℝ)..R, |t| ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..R, t ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        rw [Set.uIoc_of_le hR] at ht; rw [abs_of_pos ht.1])
    rw [heq, integral_rpow (Or.inl (by norm_num))]; norm_num; ring
  rw [hsym, h0R]; ring

private def rot45Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let rotFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ !₂[(v 0 + v 1) / √2, (v 0 - v 1) / √2]
  have rotInv : ∀ v : EuclideanSpace ℝ (Fin 2), rotFun (rotFun v) = v := fun v ↦ by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rotFun,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      (field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [h2]; ring)
  { toLinearEquiv :=
      { toFun := rotFun
        map_add' := fun v w ↦ by
          ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rotFun,
            PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
            ring
        map_smul' := fun c v ↦ by
          ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rotFun,
            PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
            ring
        invFun := rotFun
        left_inv := rotInv
        right_inv := rotInv }
    norm_map' := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotFun,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [hsq]; ring }

private def prodToRot45MeasEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    (rot45Equiv.toHomeomorph.toMeasurableEquiv.trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))))

private lemma prodToRot45MeasEquiv_measurePreserving :
    MeasurePreserving prodToRot45MeasEquiv volume volume :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    ((PiLp.volume_preserving_toLp (Fin 2)).symm.comp
      (rot45Equiv.measurePreserving.comp
        ((PiLp.volume_preserving_toLp (Fin 2)).comp
          (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm)))

private lemma prodToRot45MeasEquiv_apply (p : ℝ × ℝ) :
    prodToRot45MeasEquiv p = ((p.1 + p.2) / √2, (p.1 - p.2) / √2) := by
  simp [prodToRot45MeasEquiv, rot45Equiv]

private lemma integrable_exp_neg_sq_mul_abs_rpow :
    Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ))) := by
  have hIcc : IntegrableOn (fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ))) (Set.Icc (-1) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_abs_rpow_neg_half (-1) 1)
  have hdom : Integrable (fun v : ℝ ↦
      (Set.Icc (-1 : ℝ) 1).indicator (fun w ↦ |w| ^ (-(1 / 2 : ℝ))) v + Real.exp (-v ^ 2)) :=
    ((integrable_indicator_iff measurableSet_Icc).2 hIcc).add
      (by simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one)
  refine hdom.mono' (by fun_prop : Measurable (fun v : ℝ ↦
      Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
  by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hv]
    have hexp_le : Real.exp (-v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    linarith [mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (abs_nonneg v) (-(1 / 2 : ℝ))),
      Real.exp_pos (-v ^ 2)]
  · rw [Set.indicator_of_notMem hv, zero_add]
    have hv_gt : 1 < |v| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
      rcases hv with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    exact mul_le_of_le_one_right (Real.exp_pos _).le (by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hv_gt.le (by norm_num : -(1 / 2 : ℝ) ≤ 0))

private lemma integral_exp_neg_sq_mul_abs_rpow_ge :
    (16 / 5 : ℝ) ≤ ∫ v : ℝ, Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) := by
  have hint := integrable_exp_neg_sq_mul_abs_rpow
  have hset_le : ∫ v in (-1 : ℝ)..1, Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) ≤
      ∫ v : ℝ, Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun v ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
  have hsplit_eq : (fun v : ℝ ↦ (1 - v ^ 2) * |v| ^ (-(1 / 2 : ℝ))) =
      fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ)) - |v| ^ (3 / 2 : ℝ) := by
    ext v; rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [sub_mul, one_mul]; congr 1
      rw [← sq_abs v, ← Real.rpow_natCast |v| 2, ← Real.rpow_add (abs_pos.mpr hv)]; norm_num
  have hpow32_cont : Continuous fun v : ℝ ↦ |v| ^ (3 / 2 : ℝ) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hlow_int :
      IntervalIntegrable (fun v : ℝ ↦ (1 - v ^ 2) * |v| ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
    rw [hsplit_eq]
    exact (intervalIntegrable_abs_rpow_neg_half (-1) 1).sub (hpow32_cont.intervalIntegrable (-1) 1)
  have hmono : ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) ≤
      ∫ v in (-1 : ℝ)..1, Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_mono_on (by norm_num) hlow_int
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint.integrableOn)
      fun v _ ↦ mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-v ^ 2)])
        (Real.rpow_nonneg (abs_nonneg _) _)
  have h32_val : ∫ v in (-1 : ℝ)..1, |v| ^ (3 / 2 : ℝ) = 4 / 5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hpow32_cont.intervalIntegrable (-1) 0) (hpow32_cont.intervalIntegrable 0 1)]
    have hsym : ∫ v in (-1 : ℝ)..0, |v| ^ (3 / 2 : ℝ) = ∫ v in (0 : ℝ)..1, |v| ^ (3 / 2 : ℝ) := by
      simpa [neg_zero, neg_neg, abs_neg] using
        intervalIntegral.integral_comp_neg (fun v : ℝ ↦ |v| ^ (3 / 2 : ℝ)) (a := -1) (b := 0)
    have h01_val : ∫ v in (0 : ℝ)..1, |v| ^ (3 / 2 : ℝ) = 2 / 5 := by
      have heq : ∫ v in (0 : ℝ)..1, |v| ^ (3 / 2 : ℝ) = ∫ v in (0 : ℝ)..1, v ^ (3 / 2 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hv; rw [abs_of_pos hv.1])
      rw [heq, integral_rpow (Or.inl (by norm_num))]; norm_num
    rw [hsym, h01_val]; norm_num
  have hlow_val : ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) * |v| ^ (-(1 / 2 : ℝ)) = 16 / 5 := by
    rw [hsplit_eq, intervalIntegral.integral_sub (intervalIntegrable_abs_rpow_neg_half (-1) 1)
      (hpow32_cont.intervalIntegrable (-1) 1), integral_abs_rpow_neg_half_symm zero_le_one, h32_val]
    norm_num
  linarith

private lemma critMassInit_interaction_ge (M : ℝ) :
    (16 / 5 : ℝ) * M ^ 2 / ((2 : ℝ) ^ (1 / 4 : ℝ) * √π) ≤
      ∫ x : ℝ, ∫ y : ℝ,
        |x - y| ^ (-(1 / 2 : ℝ)) * critMassCaptionInit M x * critMassCaptionInit M y := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    |p.1 - p.2| ^ (-(1 / 2 : ℝ)) * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)
  let h : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1 ^ 2) *
    ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (-q.2 ^ 2) * |q.2| ^ (-(1 / 2 : ℝ))))
  have hu : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hh_int : Integrable h (volume.prod volume) :=
    hu.mul_prod (integrable_exp_neg_sq_mul_abs_rpow.const_mul _)
  have hcomp_eq : ∀ p : ℝ × ℝ, h (prodToRot45MeasEquiv p) = g p := fun p ↦ by
    rw [prodToRot45MeasEquiv_apply]; dsimp only [h, g]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h_exp : Real.exp (-((p.1 + p.2) / √2) ^ 2) * Real.exp (-((p.1 - p.2) / √2) ^ 2) =
        Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [h2pos.ne']; rw [h2]; ring
    have h_rpow : |((p.1 - p.2) / √2)| ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * |p.1 - p.2| ^ (-(1 / 2 : ℝ)) := by
      rw [abs_div, abs_of_pos h2pos, div_eq_mul_inv,
        Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr h2pos.le), Real.inv_rpow h2pos.le,
        Real.rpow_neg h2pos.le, inv_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [mul_comm]
    have h24 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [h_rpow]
    linear_combination (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) *
      |p.1 - p.2| ^ (-(1 / 2 : ℝ)) * h_exp +
      (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)) * |p.1 - p.2| ^ (-(1 / 2 : ℝ)) * h24
  have hg_int : Integrable g (volume.prod volume) :=
    ((prodToRot45MeasEquiv_measurePreserving.integrable_comp_emb
      prodToRot45MeasEquiv.measurableEmbedding).mpr hh_int).congr
        (Filter.Eventually.of_forall hcomp_eq)
  have hprod_eq : (∫ x : ℝ, ∫ y : ℝ, g (x, y)) =
      √π * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * ∫ v : ℝ, Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ))) := by
    have h1 : (∫ p : ℝ × ℝ, g p ∂(volume.prod volume)) =
        ∫ q : ℝ × ℝ, h q ∂(volume.prod volume) := by
      have h0 : (fun p : ℝ × ℝ ↦ g p) = fun p ↦ h (prodToRot45MeasEquiv p) :=
        funext fun p ↦ (hcomp_eq p).symm
      rw [h0]; exact prodToRot45MeasEquiv_measurePreserving.integral_comp' h
    rw [← integral_prod g hg_int, h1,
      integral_prod_mul (fun u : ℝ ↦ Real.exp (-u ^ 2))
        (fun v : ℝ ↦ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (-v ^ 2) * |v| ^ (-(1 / 2 : ℝ)))),
      integral_const_mul, show ∫ u : ℝ, Real.exp (-u ^ 2) = √π by simpa using integral_gaussian 1]
  have hpi_pos : 0 < π := Real.pi_pos
  have hfactor : (∫ x : ℝ, ∫ y : ℝ,
        |x - y| ^ (-(1 / 2 : ℝ)) * critMassCaptionInit M x * critMassCaptionInit M y) =
      (M ^ 2 / π) * ∫ x : ℝ, ∫ y : ℝ, g (x, y) := by
    have hin : ∀ x : ℝ, (∫ y : ℝ,
          |x - y| ^ (-(1 / 2 : ℝ)) * critMassCaptionInit M x * critMassCaptionInit M y) =
        (M ^ 2 / π) * ∫ y : ℝ, g (x, y) := fun x ↦ by
      rw [← integral_const_mul]; congr 1 with y; simp only [critMassCaptionInit_def, g]
      field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne']
      rw [show √π ^ 2 = π by exact Real.sq_sqrt hpi_pos.le]
    simp_rw [hin]; exact integral_const_mul (M ^ 2 / π) _
  rw [hfactor, hprod_eq]
  have hconst_nn : 0 ≤ (M ^ 2 / π) * (√π * (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by positivity
  have hmul := mul_le_mul_of_nonneg_left integral_exp_neg_sq_mul_abs_rpow_ge hconst_nn
  have hlhs_eq : (M ^ 2 / π) * (√π * (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (16 / 5 : ℝ) =
      (16 / 5 : ℝ) * M ^ 2 / ((2 : ℝ) ^ (1 / 4 : ℝ) * √π) := by
    rw [Real.rpow_neg (by norm_num)]
    field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
    rw [show √π ^ 2 = π by exact Real.sq_sqrt hpi_pos.le]
  linarith

private lemma critMassInit_internal_eq {M : ℝ} (hM : 0 ≤ M) :
    (∫ x : ℝ, (2 / 3 : ℝ) * (critMassCaptionInit M x) ^ (3 / 2 : ℝ)) =
      (2 / 3 : ℝ) * (M / √π) ^ (3 / 2 : ℝ) * √(2 * π / 3) := by
  have heq : (fun x : ℝ ↦ (2 / 3 : ℝ) * (critMassCaptionInit M x) ^ (3 / 2 : ℝ)) =
      fun x : ℝ ↦ ((2 / 3 : ℝ) * (M / √π) ^ (3 / 2 : ℝ)) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    ext x
    have hinit : critMassCaptionInit M x = (M / √π) * Real.exp (-x ^ 2) := by
      simp only [critMassCaptionInit_def]; ring
    rw [hinit, Real.mul_rpow (div_nonneg hM (Real.sqrt_nonneg _)) (Real.exp_pos _).le,
      ← Real.exp_mul]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (3 / 2 : ℝ),
    show π / (3 / 2 : ℝ) = 2 * π / 3 by ring]

/-- **Critical-mass caption discrepancy (Figure 3.7(c))**:
the Gaussian initial profile `critMassCaptionInit (53 / 100)` of mass `M = 0.53` has strictly
negative 1D free energy `critMassCaptionEnergy` at `m = 3 / 2`, `α = -1 / 2`, `ν = 1`. -/
theorem erratum_fig_critmass_neg_energy :
    critMassCaptionEnergy (critMassCaptionInit (53 / 100)) < 0 := by
  rw [critMassCaptionEnergy_eq_sub, critMassInit_internal_eq (by norm_num)]
  have hsqrt_pi_lt : √π < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hsqrt4_pi_gt : (13 / 10 : ℝ) < √(√π) := by
    rw [Real.lt_sqrt (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num; linarith [Real.pi_gt_three]
  have hrpow2_lt : (2 : ℝ) ^ (1 / 4 : ℝ) < 6 / 5 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_lt' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hint_lt : (2 / 3 : ℝ) * ((53 / 100 : ℝ) / √π) ^ (3 / 2 : ℝ) * √(2 * π / 3) < 17 / 100 := by
    have hsqrt_53 : √(53 / 100 : ℝ) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt_23 : √(2 / 3 : ℝ) < 5 / 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt_pi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : ∀ a : ℝ, 0 < a → a ^ (3 / 2 : ℝ) = a * √a := fun a ha ↦ by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsimp : (2 / 3 : ℝ) * ((53 / 100 : ℝ) / √π) ^ (3 / 2 : ℝ) * √(2 * π / 3) =
        (53 / 150 : ℝ) * (√(53 / 100 : ℝ) * √(2 / 3 : ℝ)) / √(√π) := by
      rw [Real.div_rpow (by norm_num) hsqrt_pi_pos.le, h1 (53 / 100) (by norm_num),
        h1 (√π) hsqrt_pi_pos, show 2 * π / 3 = (2 / 3 : ℝ) * π by ring, Real.sqrt_mul (by norm_num)]
      field_simp [hsqrt_pi_pos.ne']; ring
    rw [hsimp, div_lt_iff₀ (Real.sqrt_pos.mpr hsqrt_pi_pos)]
    have hmul1 := mul_lt_mul'' hsqrt_53 hsqrt_23 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hinter_gt : (17 / 100 : ℝ) <
      (16 / 5 : ℝ) * (53 / 100 : ℝ) ^ 2 / ((2 : ℝ) ^ (1 / 4 : ℝ) * √π) := by
    rw [lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.sqrt_pos.mpr Real.pi_pos))]
    have hden_lt := mul_lt_mul'' hrpow2_lt hsqrt_pi_lt
      (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
    nlinarith
  linarith [critMassInit_interaction_ge (53 / 100)]

/-- Homogeneity of `critMassCaptionEnergy` under mass-preserving dilation `x ↦ lam * ρ (lam * x)`:
for any nonnegative `ρ` and `0 < lam`, `critMassCaptionEnergy` scales by `lam ^ (1 / 2)`. -/
theorem critMassCaptionEnergy_dilation {ρ : ℝ → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    {lam : ℝ} (hlam : 0 < lam) :
    critMassCaptionEnergy (fun x ↦ lam * ρ (lam * x)) =
      lam ^ (1 / 2 : ℝ) * critMassCaptionEnergy ρ := by
  rw [critMassCaptionEnergy_eq_sub, critMassCaptionEnergy_eq_sub]
  have hinv_abs : |lam⁻¹| = lam⁻¹ := abs_of_pos (inv_pos.mpr hlam)
  have hrpow_sub1 : ∀ p : ℝ, lam ^ p * lam⁻¹ = lam ^ (p - 1) := fun p ↦ by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlam, sub_eq_add_neg]
  have h_int1 : (∫ x : ℝ, (2 / 3 : ℝ) * (lam * ρ (lam * x)) ^ (3 / 2 : ℝ)) =
      lam ^ (1 / 2 : ℝ) * ∫ x : ℝ, (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ) := by
    have heq : (fun x : ℝ ↦ (2 / 3 : ℝ) * (lam * ρ (lam * x)) ^ (3 / 2 : ℝ)) =
        fun x : ℝ ↦ lam ^ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (ρ (lam * x)) ^ (3 / 2 : ℝ)) := by
      ext x; rw [Real.mul_rpow hlam.le (hρ (lam * x))]; ring
    rw [heq, integral_const_mul, Measure.integral_comp_mul_left
      (fun z ↦ (2 / 3 : ℝ) * (ρ z) ^ (3 / 2 : ℝ)) lam,
      smul_eq_mul, hinv_abs, ← mul_assoc, hrpow_sub1 (3 / 2)]; norm_num
  have h_int2 :
      (∫ x : ℝ, ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * (lam * ρ (lam * x)) * (lam * ρ (lam * y))) =
        lam ^ (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y := by
    have hin : ∀ x : ℝ,
        (∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * (lam * ρ (lam * x)) * (lam * ρ (lam * y))) =
          lam ^ (3 / 2 : ℝ) * ∫ v : ℝ, |lam * x - v| ^ (-(1 / 2 : ℝ)) * ρ (lam * x) * ρ v :=
      fun x ↦ by
        have heq_y :
            (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ)) * (lam * ρ (lam * x)) * (lam * ρ (lam * y))) =
              fun y : ℝ ↦ lam ^ (5 / 2 : ℝ) *
                (|lam * x - lam * y| ^ (-(1 / 2 : ℝ)) * ρ (lam * x) * ρ (lam * y)) := by
          ext y
          have hdiff : |x - y| = lam⁻¹ * |lam * x - lam * y| := by
            rw [← mul_sub, abs_mul, abs_of_pos hlam, inv_mul_cancel_left₀ hlam.ne']
          have hpow52 : lam ^ (1 / 2 : ℝ) * (lam * lam) = lam ^ (5 / 2 : ℝ) := by
            rw [show lam * lam = lam ^ (1 : ℝ) * lam ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hlam, ← Real.rpow_add hlam]; norm_num
          rw [hdiff, Real.mul_rpow (inv_nonneg.mpr hlam.le) (abs_nonneg _),
            Real.inv_rpow hlam.le, Real.rpow_neg hlam.le, inv_inv]
          linear_combination (|lam * x - lam * y| ^ (-(1 / 2 : ℝ)) * ρ (lam * x) * ρ (lam * y)) *
            hpow52
        rw [heq_y, integral_const_mul, Measure.integral_comp_mul_left
          (fun v ↦ |lam * x - v| ^ (-(1 / 2 : ℝ)) * ρ (lam * x) * ρ v) lam,
          smul_eq_mul, hinv_abs, ← mul_assoc, hrpow_sub1 (5 / 2)]; norm_num
    simp_rw [hin]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ ∫ v : ℝ, |u - v| ^ (-(1 / 2 : ℝ)) * ρ u * ρ v) lam,
      smul_eq_mul, hinv_abs, ← mul_assoc, hrpow_sub1 (3 / 2)]; norm_num
  rw [h_int1, h_int2]; ring

/-- Along mass-preserving dilations `x ↦ lam * critMassCaptionInit (53 / 100) (lam * x)`
(`lam → ∞`), `critMassCaptionEnergy` diverges to `-∞`. -/
theorem erratum_fig_critmass_tendsto_bot :
    Filter.Tendsto
      (fun lam : ℝ ↦
        critMassCaptionEnergy (fun x ↦ lam * critMassCaptionInit (53 / 100) (lam * x)))
      Filter.atTop Filter.atBot := by
  have hE : critMassCaptionEnergy (critMassCaptionInit (53 / 100)) < 0 :=
    erratum_fig_critmass_neg_energy
  have hmul := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_mul_const_of_neg hE
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
  exact (critMassCaptionEnergy_dilation
    (fun x ↦ critMassCaptionInit_nonneg (by norm_num) x) hlam).symm

private lemma critMass_inner_bound {ρ : ℝ → ℝ} {M K : ℝ} (hM : 0 < M)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_bound : ∀ x, ρ x ≤ K) (hρ_mass : ∫ x : ℝ, ρ x = M) :
    0 < K ∧ Integrable ρ ∧ ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ)) * ρ y) ∧
        ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ y ≤ 4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
  have hρ_int : Integrable ρ := by_contra fun h ↦ hM.ne' (hρ_mass ▸ integral_undef h)
  have hK_pos : 0 < K := by
    by_contra hle; push Not at hle
    have hzero : ∀ x : ℝ, ρ x = 0 := fun x ↦ le_antisymm ((hρ_bound x).trans hle) (hρ_nonneg x)
    simp_rw [hzero, integral_zero] at hρ_mass; exact hM.ne' hρ_mass.symm
  let R : ℝ := M / (4 * K)
  have hR_pos : 0 < R := div_pos hM (mul_pos (by norm_num) hK_pos)
  refine ⟨hK_pos, hρ_int, fun x ↦ ?_⟩
  let S := Set.Icc (x - R) (x + R)
  have hS_int : IntegrableOn (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ))) S := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simpa [show x - (x - R) = R by ring, show x - (x + R) = -R by ring] using
      ((intervalIntegrable_abs_rpow_neg_half (-R) R).comp_sub_left x).symm
  have hS_val : ∫ y in S, |x - y| ^ (-(1 / 2 : ℝ)) = 4 * R ^ (1 / 2 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hc := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) x (a := x - R) (b := x + R)
    rw [show x - (x + R) = -R by ring, show x - (x - R) = R by ring] at hc
    rw [hc, integral_abs_rpow_neg_half_symm hR_pos.le]
  let dom : ℝ → ℝ := fun y ↦
    S.indicator (fun z ↦ K * |x - z| ^ (-(1 / 2 : ℝ))) y + R ^ (-(1 / 2 : ℝ)) * ρ y
  have h1_int : Integrable (S.indicator fun z : ℝ ↦ K * |x - z| ^ (-(1 / 2 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (hS_int.const_mul K)
  have hdom_int : Integrable dom := h1_int.add (hρ_int.const_mul _)
  have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ)) * ρ y) volume :=
    (by fun_prop : Measurable (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable.mul
      hρ_int.aestronglyMeasurable
  have hpt : ∀ y : ℝ, ‖|x - y| ^ (-(1 / 2 : ℝ)) * ρ y‖ ≤ dom y := fun y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hρ_nonneg y))]
    by_cases hy : y ∈ S
    · simp only [dom, Set.indicator_of_mem hy]
      have h1 := mul_le_mul_of_nonneg_left (hρ_bound y)
        (Real.rpow_nonneg (abs_nonneg (x - y)) (-(1 / 2 : ℝ)))
      linarith [mul_nonneg (Real.rpow_nonneg hR_pos.le (-(1 / 2 : ℝ))) (hρ_nonneg y)]
    · simp only [dom, Set.indicator_of_notMem hy, zero_add]
      have hdist : R < |x - y| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h <;> [rw [abs_of_pos (by linarith)]; rw [abs_of_neg (by linarith)]] <;>
          linarith
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR_pos hdist.le (by norm_num)) (hρ_nonneg y)
  have hf_int : Integrable (fun y : ℝ ↦ |x - y| ^ (-(1 / 2 : ℝ)) * ρ y) :=
    hdom_int.mono' hf_meas (Filter.Eventually.of_forall hpt)
  have hdom_eval : ∫ y : ℝ, dom y = 4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
    rw [integral_add h1_int (hρ_int.const_mul _), integral_indicator measurableSet_Icc,
      integral_const_mul, hS_val, integral_const_mul, hρ_mass]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hR12 : R ^ (1 / 2 : ℝ) = M ^ (1 / 2 : ℝ) / (2 * K ^ (1 / 2 : ℝ)) := by
      rw [Real.div_rpow hM.le (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hK_pos.le, h4]
    rw [Real.rpow_neg hR_pos.le, hR12, inv_div]
    field_simp [(Real.rpow_pos_of_pos hK_pos _).ne', (Real.rpow_pos_of_pos hM _).ne']
    rw [show (K ^ (1 / 2 : ℝ)) ^ 2 = K by rw [sq, ← Real.rpow_add hK_pos]; norm_num,
      show (M ^ (1 / 2 : ℝ)) ^ 2 = M by rw [sq, ← Real.rpow_add hM]; norm_num]; ring
  exact ⟨hf_int, (integral_mono hf_int hdom_int fun y ↦
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hpt y)).trans hdom_eval.le⟩

private lemma critMass_inner_mul_eq (ρ : ℝ → ℝ) (x : ℝ) :
    (∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) =
      ρ x * ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ y := by
  rw [← integral_const_mul]; congr 1 with y; ring

/-- Both the internal energy integrand and the iterated interaction integrand of
`critMassCaptionEnergy ρ` are `Integrable` whenever `ρ ≥ 0` has positive mass `M = ∫ x, ρ x`
and uniform upper bound `K`. -/
theorem integrable_critMassCaptionEnergy_of_bound {ρ : ℝ → ℝ} {M K : ℝ} (hM : 0 < M)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_bound : ∀ x, ρ x ≤ K) (hρ_mass : ∫ x : ℝ, ρ x = M) :
    Integrable (fun x : ℝ ↦ (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) ∧
      Integrable (fun x : ℝ ↦ ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) := by
  obtain ⟨_, hρ_int, hinner⟩ := critMass_inner_bound hM hρ_nonneg hρ_bound hρ_mass
  have h1_meas : AEStronglyMeasurable (fun x : ℝ ↦ (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) volume :=
    ((continuous_const.mul (continuous_id.rpow_const fun _ ↦
      Or.inr (by norm_num))).measurable.comp_aemeasurable
      hρ_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have h1_int : Integrable (fun x : ℝ ↦ (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ)) := by
    refine (hρ_int.const_mul ((2 / 3 : ℝ) * K ^ (1 / 2 : ℝ))).mono' h1_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hρ_nonneg x) _))]
    have hpow : (ρ x) ^ (3 / 2 : ℝ) = ρ x * (ρ x) ^ (1 / 2 : ℝ) := by
      rcases (hρ_nonneg x).eq_or_lt with hx0 | hxpos
      · rw [← hx0]; simp
      · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
    have hpow_le := Real.rpow_le_rpow (hρ_nonneg x) (hρ_bound x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hpow]; nlinarith [hρ_nonneg x]
  have h2_meas :
      AEStronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) volume := by
    simp_rw [critMass_inner_mul_eq]
    exact hρ_int.aestronglyMeasurable.mul
      (((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          |p.1 - p.2| ^ (-(1 / 2 : ℝ))).aestronglyMeasurable.mul
        (hρ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).integral_prod_right')
  have h2_int : Integrable (fun x : ℝ ↦ ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) := by
    refine (hρ_int.const_mul (4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ))).mono' h2_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hρ_nonneg x)) (hρ_nonneg y)),
      critMass_inner_mul_eq, mul_comm (4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) (ρ x)]
    exact mul_le_mul_of_nonneg_left (hinner x).2 (hρ_nonneg x)
  exact ⟨h1_int, h2_int⟩

/-- **Pointwise energy lower bound**: every nonnegative density `ρ` with total mass
`M = ∫ x, ρ x > 0` and uniform upper bound `∀ x, ρ x ≤ K` satisfies
`-4 * M ^ (3 / 2) * K ^ (1 / 2) ≤ critMassCaptionEnergy ρ`. -/
theorem critMassEnergy_ge_of_bound {ρ : ℝ → ℝ} {M K : ℝ} (hM : 0 < M)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_bound : ∀ x, ρ x ≤ K) (hρ_mass : ∫ x : ℝ, ρ x = M) :
    -4 * M ^ (3 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ critMassCaptionEnergy ρ := by
  obtain ⟨_, hρ_int, hinner⟩ := critMass_inner_bound hM hρ_nonneg hρ_bound hρ_mass
  have hint_outer := (integrable_critMassCaptionEnergy_of_bound hM hρ_nonneg hρ_bound hρ_mass).2
  have hpt_outer : ∀ x : ℝ,
      (∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) ≤
        (4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) * ρ x := fun x ↦ by
    rw [critMass_inner_mul_eq, mul_comm (4 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) (ρ x)]
    exact mul_le_mul_of_nonneg_left (hinner x).2 (hρ_nonneg x)
  have houter_le := integral_mono hint_outer (hρ_int.const_mul _) hpt_outer
  rw [integral_const_mul, hρ_mass] at houter_le
  have hM32 : M ^ (1 / 2 : ℝ) * M = M ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hM]; norm_num
  have houter_le' :
      (∫ x : ℝ, ∫ y : ℝ, |x - y| ^ (-(1 / 2 : ℝ)) * ρ x * ρ y) ≤
        4 * M ^ (3 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
    linear_combination houter_le + 4 * K ^ (1 / 2 : ℝ) * hM32
  have hinternal_nonneg : 0 ≤ ∫ x : ℝ, (2 / 3 : ℝ) * (ρ x) ^ (3 / 2 : ℝ) :=
    integral_nonneg fun x ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (hρ_nonneg x) _)
  rw [critMassCaptionEnergy_eq_sub]
  linarith

/-- **No uniform decay to zero at `M = 53 / 100`**: any nonnegative mass-`53 / 100` profile with
`critMassCaptionEnergy ρ ≤ critMassCaptionEnergy (critMassCaptionInit (53 / 100))` and uniform
upper bound `∀ x, ρ x ≤ K` obeys a strictly positive lower bound `c₀ ≤ K`, where
`c₀ = ((-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) / (4 * (53 / 100) ^ (3 / 2))) ^ 2`.
-/
theorem erratum_fig_critmass_no_decay {ρ : ℝ → ℝ} {K : ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x : ℝ, ρ x = 53 / 100)
    (hρ_bound : ∀ x, ρ x ≤ K)
    (hρ_energy :
      critMassCaptionEnergy ρ ≤ critMassCaptionEnergy (critMassCaptionInit (53 / 100))) :
    0 < ((-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) /
        (4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ))) ^ 2 ∧
      ((-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) /
        (4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ))) ^ 2 ≤ K := by
  have hE0 : critMassCaptionEnergy (critMassCaptionInit (53 / 100)) < 0 :=
    erratum_fig_critmass_neg_energy
  have hden_pos : 0 < 4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hc_pos : 0 < (-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) /
      (4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ)) := div_pos (neg_pos.mpr hE0) hden_pos
  have hK_nonneg : 0 ≤ K := by
    by_contra hlt; push Not at hlt
    have hzero : ∀ x : ℝ, ρ x = 0 := fun x ↦ le_antisymm ((hρ_bound x).trans hlt.le) (hρ_nonneg x)
    simp_rw [hzero, integral_zero] at hρ_mass; norm_num at hρ_mass
  have hlb := critMassEnergy_ge_of_bound (by norm_num : (0 : ℝ) < 53 / 100)
    hρ_nonneg hρ_bound hρ_mass
  have hle_sqrt : (-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) /
      (4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ)) ≤ K ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hden_pos]; linarith
  have hsq : ((-critMassCaptionEnergy (critMassCaptionInit (53 / 100))) /
      (4 * (53 / 100 : ℝ) ^ (3 / 2 : ℝ))) ^ 2 ≤ (K ^ (1 / 2 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Real.rpow_nonneg hK_nonneg (1 / 2 : ℝ)]) hle_sqrt
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hK_nonneg] at hsq
  exact ⟨sq_pos_of_pos hc_pos, hsq⟩

end CritMassCaption

/-! ### 4. Parameter-Regime Caption Discrepancy (Figure 3.10, line 790) -/

section KSSubexpRegime

/-- One-dimensional generalized Keller–Segel critical diffusion exponent `1 - α` separating
diffusion-dominated (`erratumKsThreshold α < m`), balanced (`m = erratumKsThreshold α`), and
aggregation-dominated (`m < erratumKsThreshold α`) regimes. -/
def erratumKsThreshold (α : ℝ) : ℝ := 1 - α

/-- Defining formula for `erratumKsThreshold`. -/
theorem erratumKsThreshold_def (α : ℝ) : erratumKsThreshold α = 1 - α := rfl

/-- Equivalence between the 1D regime threshold `erratumKsThreshold α = 1 - α` and comparison of
the dilation scaling exponents `m - 1` (diffusion) and `-α` (interaction). -/
theorem erratumKsThreshold_scaling_iff (m α : ℝ) :
    (erratumKsThreshold α < m ↔ -α < m - 1) ∧
      (m < erratumKsThreshold α ↔ m - 1 < -α) ∧
      (m = erratumKsThreshold α ↔ m - 1 = -α) := by
  rw [erratumKsThreshold_def]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- **Aggregation-dominated caption discrepancy (Figure 3.10)**:
the parameters `(m = 8 / 5, α = -1 / 2)` (`m = 1.6, α = -0.5`) listed in the caption of
Figure 3.10 satisfy `erratumKsThreshold (-1 / 2) < 8 / 5`, placing them strictly
in the diffusion-dominated regime rather than the aggregation-dominated regime
`8 / 5 < erratumKsThreshold (-1 / 2)`. -/
theorem erratum_fig_kssubexp_regime :
    (erratumKsThreshold (-1 / 2 : ℝ) < (8 / 5 : ℝ)) ∧
      ¬ ((8 / 5 : ℝ) < erratumKsThreshold (-1 / 2 : ℝ)) := by
  rw [erratumKsThreshold_def]
  constructor <;> norm_num

end KSSubexpRegime

end Papers.arxiv_1402_4252

end
