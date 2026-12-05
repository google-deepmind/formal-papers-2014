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

public import Papers.arxiv_1402_4252.Continuous
public import Papers.arxiv_1402_4252.FiniteVolume1D

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Generalized Keller–Segel Scaling Regimes and Repulsive–Attractive Kernels

Formalization of Subsection 3.2 (generalized Keller–Segel kernel, local integrability threshold,
mass-preserving dilation scaling, parameter regimes, and initial Gaussian masses) and
Subsection 3.3 (Example 7: Morse and power-law repulsive–attractive kernels, the `a = 2, b = 1`
interval steady state, and exact vs. midpoint quadrature comparison) of Carrillo, Chertock, and
Huang (`arXiv:1402.4252v2`).

## Main declarations

- **Generalized Keller–Segel kernel & integrability**: `genKSRadial`, `strictMonoOn_genKSRadial`,
  `genKSKernel`, `genKSKernel_def`, `genKSKernel_neg`, `genKSKernel_zero`,
  `genKSKernel_lt_of_norm_lt`, `strictMonoOn_genKSKernel_smul`, `locallyIntegrable_genKSKernel`,
  `not_integrableOn_ball_genKSKernel`, `integrableOn_ball_genKSKernel_iff`,
  `not_integrableOn_ball_one_genKSKernel_oneD`, `locallyIntegrable_genKSKernel_newtonian`,
  `genKSKernel_newtonian_eq`.
- **Dilation scaling & parameter regimes**: `dilationProfile`, `dilationProfile_def`,
  `integral_dilationProfile`, `integral_ksInternalEnergy_dilationProfile`,
  `integral_interaction_genKSKernel_dilationProfile_of_ne_zero`,
  `nonlocalFreeEnergy_genKSKernel_dilationProfile_of_ne_zero`,
  `integral_interaction_genKSKernel_zero_dilationProfile`,
  `nonlocalFreeEnergy_genKSKernel_zero_dilationProfile`, `isDiffusionDominatedKS`,
  `isBalancedKS`, `isAggregationDominatedKS`, `isBalancedKS_newtonian_iff`,
  `tendsto_nonlocalFreeEnergy_dilationProfile_diffusionDominated`,
  `nonlocalFreeEnergy_dilationProfile_balanced`,
  `tendsto_nonlocalFreeEnergy_dilationProfile_aggregationDominated`, `ksRegimes_bump_witness`,
  `twoBumpGaussianKS`, `singleGaussianKS`, `integral_twoBumpGaussianKS`,
  `integral_singleGaussianKS`.
- **Repulsive–attractive kernels & Example 7**: `morseKernel1D`,
  `morseTurningPoint`, `strictAntiOn_morseKernel1D`, `strictMonoOn_morseKernel1D`,
  `powerLawKernel`, `strictAntiOn_powerLawKernel`, `strictMonoOn_powerLawKernel`,
  `quadAbsKernel1D`, `powerLawKernel_two_one`, `intervalSteadyState1D`,
  `integral_intervalSteadyState1D`, `integral_quadAbsKernel1D_mul_intervalSteadyState1D`,
  `integral_quadAbsKernel1D_mul_intervalSteadyState1D_of_one_le_abs`,
  `nonlocalConvolution_quadAbs_intervalSteadyState1D`, `cellAverageInt_quadAbsKernel1D_of_ne`,
  `cellAverageInt_quadAbsKernel1D_self`, `cellAverageInt_quadAbsKernel1D_sub_midpoint`,
  `discreteVel1D_quadAbs_exact_add_quarter_dxSq_eq_midpoint`.

## Source correspondence

- `arxiv_preprint.tex`:
  - Subsection 3.2 (lines 694–798), Equations (3.4)–(3.5), Figure 3.7, Examples 5–6.
  - Subsection 3.3 (lines 803–866), Morse potential, power-law potential, Example 7,
    Equation (3.6).

## Formalization notes

- In the caption of Figure 3.10 (line 790 of `arxiv_preprint.tex`), the parameters
  `m = 1.6, \alpha = -0.5` are stated as lying in the aggregation-dominated regime; for `d = 1`
  they satisfy `m > 1 - \alpha = 1.5` (`isDiffusionDominatedKS 0 (8 / 5) (-1 / 2)`), matching
  Figure 3.9 rather than aggregation dominance.
- In the caption of Figure 3.7(c) (line 731), `M = 0.53 < M_c = 0.55` appears alongside
  `M_c \approx 0.055` in `(a)` and `(b)`.
- Both typos are confined to figure captions and do not affect any mathematical theorem.
-/

@[expose] public section

namespace Papers.arxiv_1402_4252

open MeasureTheory Set Filter Topology NumericalAnalysis.FiniteVolume

/-! ### 1. Generalized Keller–Segel Kernel and Local Integrability -/

section GenKSKernel

/-- Radial profile of the generalized Keller–Segel kernel (`log r` at `0`, `r ^ α / α` else). -/
noncomputable def genKSRadial (α r : ℝ) : ℝ := if α = 0 then Real.log r else r ^ α / α

theorem genKSRadial_def (α r : ℝ) :
    genKSRadial α r = if α = 0 then Real.log r else r ^ α / α := rfl

/-- For every `α : ℝ`, `genKSRadial α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_genKSRadial (α : ℝ) : StrictMonoOn (genKSRadial α) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · simp only [genKSRadial_def, hα.ne, ↓reduceIte, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (Real.rpow_lt_rpow_of_neg hr₁ hlt hα) (inv_lt_zero.mpr hα)
  · simpa [genKSRadial_def] using Real.log_lt_log hr₁ hlt
  · simp only [genKSRadial_def, hα.ne', ↓reduceIte]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (mem_Ioi.mp hr₁).le hlt hα) hα

/-- Generalized Keller–Segel kernel on `EuclideanSpace ℝ (Fin (d + 1))`
(`log ‖x‖` at `α = 0`, `‖x‖ ^ α / α` otherwise). -/
noncomputable def genKSKernel (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if α = 0 then Real.log ‖x‖ else ‖x‖ ^ α / α

theorem genKSKernel_def (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    genKSKernel d α x = if α = 0 then Real.log ‖x‖ else ‖x‖ ^ α / α := rfl
@[simp, grind =] theorem genKSKernel_zero (d : ℕ) (α : ℝ) :
    genKSKernel d α (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  by_cases hα : α = 0 <;> simp [genKSKernel_def, hα]
@[simp, grind =] theorem genKSKernel_neg (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    genKSKernel d α (-x) = genKSKernel d α x := by simp [genKSKernel_def]

/-- Formula for `genKSKernel` when `α ≠ 0`. -/
theorem genKSKernel_of_ne_zero {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : genKSKernel d α x = ‖x‖ ^ α / α := by
  simp [genKSKernel_def, hα]

/-- Formula for `genKSKernel` when `α = 0`. -/
theorem genKSKernel_zero_exp (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    genKSKernel d 0 x = Real.log ‖x‖ := by simp [genKSKernel_def]

/-- Homogeneity of `genKSKernel` under nonnegative scaling for `α ≠ 0`. -/
theorem genKSKernel_smul_of_ne_zero {d : ℕ} {α lam : ℝ} (hα : α ≠ 0) (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    genKSKernel d α (lam • x) = lam ^ α * genKSKernel d α x := by
  rw [genKSKernel_of_ne_zero hα, genKSKernel_of_ne_zero hα, norm_smul, Real.norm_of_nonneg hlam,
    Real.mul_rpow hlam (norm_nonneg x), mul_div_assoc]

/-- Shift property of `genKSKernel` at `α = 0` under positive scaling for `x ≠ 0`. -/
theorem genKSKernel_zero_exp_smul {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    genKSKernel d 0 (lam • x) = genKSKernel d 0 x + Real.log lam := by
  rw [genKSKernel_zero_exp, genKSKernel_zero_exp, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.log_mul hlam.ne' (norm_pos_iff.mpr hx).ne', add_comm]

/-- Radial strict monotonicity of `genKSKernel` on `EuclideanSpace ℝ (Fin (d + 1)) \ {0}`. -/
theorem genKSKernel_lt_of_norm_lt {d : ℕ} {α : ℝ}
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) (hxy : ‖x‖ < ‖y‖) :
    genKSKernel d α x < genKSKernel d α y :=
  strictMonoOn_genKSRadial α (norm_pos_iff.mpr hx) ((norm_pos_iff.mpr hx).trans hxy) hxy

/-- Along any unit ray `r ↦ r • u`, `genKSKernel d α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_genKSKernel_smul (d : ℕ) (α : ℝ)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) :
    StrictMonoOn (fun r : ℝ ↦ genKSKernel d α (r • u)) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  refine genKSKernel_lt_of_norm_lt (fun h0 ↦ hr₁.ne' (by
    simpa [norm_smul, hu, Real.norm_of_nonneg hr₁.le] using congrArg norm h0)) ?_
  simpa [norm_smul, hu, Real.norm_of_nonneg (mem_Ioi.mp hr₁).le,
    Real.norm_of_nonneg (mem_Ioi.mp hr₂).le] using hlt

/-- For `α < 0` and `x ≠ 0`, `genKSKernel d α x < 0`. -/
theorem genKSKernel_neg_of_alpha_neg {d : ℕ} {α : ℝ} (hα : α < 0)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) : genKSKernel d α x < 0 := by
  rw [genKSKernel_of_ne_zero hα.ne]
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α) hα

/-- Local integrability of `genKSKernel d α` on `EuclideanSpace ℝ (Fin (d + 1))` above
`-((d + 1 : ℝ)) < α`. -/
theorem locallyIntegrable_genKSKernel {d : ℕ} {α : ℝ} (hα : -((d + 1 : ℝ)) < α) :
    LocallyIntegrable (genKSKernel d α) volume := by
  by_cases hα0 : α = 0
  · subst hα0; rw [show genKSKernel d 0 = fun x ↦ Real.log ‖x‖ from funext (genKSKernel_zero_exp d)]
    exact TauCeti.locallyIntegrable_log_norm
  · have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [finrank_euclideanSpace_fin]; omega
    have hα_lt : -α < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [finrank_euclideanSpace_fin]; push_cast; linarith
    have hdecay : ∀ᵐ x : EuclideanSpace ℝ (Fin (d + 1)) ∂volume,
        ‖genKSKernel d α x‖ ≤ |α|⁻¹ * ‖x‖ ^ (-(-α)) := Filter.Eventually.of_forall fun x ↦ by
      rw [genKSKernel_of_ne_zero hα0, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), neg_neg, div_eq_inv_mul, mul_comm]
    have hmeas : AEStronglyMeasurable (genKSKernel d α) volume := by
      rw [show genKSKernel d α = fun x ↦ ‖x‖ ^ α / α from funext (genKSKernel_of_ne_zero hα0)]
      exact ((measurable_norm.pow_const α).div_const α).aestronglyMeasurable
    exact locallyIntegrable_of_norm_le_rpow hdim hα_lt hdecay hmeas

/-- Sharpness of `-((d + 1 : ℝ)) < α`: for `R > 0` and `α ≤ -((d + 1 : ℝ))`,
`genKSKernel d α` is not integrable on `Metric.ball 0 R`. -/
theorem not_integrableOn_ball_genKSKernel {d : ℕ} {α R : ℝ}
    (hα : α ≤ -((d + 1 : ℝ))) (hR : 0 < R) :
    ¬ IntegrableOn (genKSKernel d α) (Metric.ball 0 R) volume := by
  have hα_neg : α < 0 := lt_of_le_of_lt hα (neg_lt_zero.mpr (by positivity))
  intro hint
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin (d + 1)))
    (mu := volume) hR).mp ((hint.const_mul α).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [genKSKernel_of_ne_zero hα_neg.ne, mul_div_cancel₀ _ hα_neg.ne]))
  rw [finrank_euclideanSpace_fin] at hlt; push_cast at hlt; linarith

/-- Characterization of local integrability on centered balls for `genKSKernel` (`R > 0`). -/
theorem integrableOn_ball_genKSKernel_iff {d : ℕ} {α R : ℝ} (hR : 0 < R) :
    IntegrableOn (genKSKernel d α) (Metric.ball 0 R) volume ↔ -((d + 1 : ℝ)) < α :=
  ⟨fun h ↦ by_contra fun hn ↦ not_integrableOn_ball_genKSKernel (not_lt.mp hn) hR h,
    fun h ↦ ((locallyIntegrable_genKSKernel h).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall⟩

/-- In 1D (`d = 0`), `genKSKernel 0 α` is not integrable on `B_1(0)` whenever `α ≤ -1`. -/
theorem not_integrableOn_ball_one_genKSKernel_oneD {α : ℝ} (hα : α ≤ -1) :
    ¬ IntegrableOn (genKSKernel 0 α) (Metric.ball 0 1) volume :=
  not_integrableOn_ball_genKSKernel (d := 0) (by simpa using hα) one_pos

/-- The Newtonian potential exponent `α = 2 - (d + 1 : ℝ)` always satisfies local integrability. -/
theorem locallyIntegrable_genKSKernel_newtonian (d : ℕ) :
    LocallyIntegrable (genKSKernel d (2 - (d + 1 : ℝ))) volume :=
  locallyIntegrable_genKSKernel (by linarith)

/-- Newtonian potential evaluation in 1D (`d = 0`), 2D (`d = 1`), and `d ≥ 2`. -/
theorem genKSKernel_newtonian_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (d = 0 → genKSKernel d (2 - (d + 1 : ℝ)) x = ‖x‖) ∧
    (d = 1 → genKSKernel d (2 - (d + 1 : ℝ)) x = Real.log ‖x‖) ∧
    (2 ≤ d → genKSKernel d (2 - (d + 1 : ℝ)) x = -(‖x‖ ^ (1 - (d : ℝ)) / ((d : ℝ) - 1))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun hd ↦ ?_⟩
  · subst h; norm_num [genKSKernel_def]
  · subst h; norm_num [genKSKernel_def]
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [genKSKernel_of_ne_zero (by linarith), show (2 - (d + 1 : ℝ)) = -((d : ℝ) - 1) by ring,
      div_neg, neg_sub]

end GenKSKernel

/-! ### 2. Mass-Preserving Dilation and Free-Energy Scaling -/

section DilationScaling

/-- Mass-preserving spatial dilation $\rho_\lambda(x) = \lambda^{d+1}\rho(\lambda x)$ on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def dilationProfile (d : ℕ) (lam : ℝ) (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := lam ^ (d + 1) * ρ (lam • x)

theorem dilationProfile_def (d : ℕ) (lam : ℝ) (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    dilationProfile d lam ρ x = lam ^ (d + 1) * ρ (lam • x) := rfl
@[simp, grind =] theorem dilationProfile_one (d : ℕ) (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : dilationProfile d 1 ρ x = ρ x := by
  simp [dilationProfile_def]

/-- Integrability of `dilationProfile d lam ρ` is equivalent to integrability of `ρ` (`lam ≠ 0`). -/
theorem integrable_dilationProfile_iff {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    Integrable (dilationProfile d lam ρ) volume ↔ Integrable ρ volume := by
  change Integrable (fun x ↦ lam ^ (d + 1) * ρ (lam • x)) volume ↔ _
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero (d + 1) hlam))]
  exact integrable_comp_smul_iff volume ρ hlam

/-- Compact support preservation under `dilationProfile` for `lam ≠ 0`. -/
theorem hasCompactSupport_dilationProfile {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ : HasCompactSupport ρ) :
    HasCompactSupport (dilationProfile d lam ρ) :=
  HasCompactSupport.of_support_subset_isCompact (hρ.image (continuous_const_smul lam⁻¹))
    fun _ hx ↦ ⟨_, subset_tsupport ρ (right_ne_zero_of_mul hx), by
      dsimp only; rw [inv_smul_smul₀ hlam]⟩

/-- **Mass invariance under `dilationProfile`**: `∫ x, dilationProfile d lam ρ x = ∫ y, ρ y`
for `0 < lam`. -/
theorem integral_dilationProfile {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), dilationProfile d lam ρ x = ∫ y, ρ y := by
  simp_rw [dilationProfile_def, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) ρ lam (hR := hlam.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero (d + 1) hlam.ne'), one_mul]

/-- **Internal energy scaling**: for `H(r) = (ν / m) * r ^ m`, `lam > 0`, and `0 ≤ ρ`,
the internal energy scales by `lam ^ ((d + 1 : ℝ) * (m - 1))`. -/
theorem integral_ksInternalEnergy_dilationProfile {d : ℕ} {lam ν m : ℝ} (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (ν / m) * (dilationProfile d lam ρ x) ^ m =
      lam ^ ((d + 1 : ℝ) * (m - 1)) * ∫ y, (ν / m) * (ρ y) ^ m := by
  have hpt : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (ν / m) * (dilationProfile d lam ρ x) ^ m) =
      fun x ↦ lam ^ ((d + 1 : ℝ) * m) * ((ν / m) * (ρ (lam • x)) ^ m) := by
    ext x; rw [dilationProfile_def, Real.mul_rpow (pow_nonneg hlam.le _) (hρ (lam • x)),
      ← Real.rpow_natCast lam (d + 1), ← Real.rpow_mul hlam.le, Nat.cast_add, Nat.cast_one]; ring
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume) (fun y ↦ (ν / m) * (ρ y) ^ m) lam
      (hR := hlam.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast lam (d + 1),
    ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam, Nat.cast_add, Nat.cast_one,
    show (d + 1 : ℝ) * m + -(d + 1 : ℝ) = (d + 1 : ℝ) * (m - 1) by ring]

private lemma integral_interaction_dilation_subst {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin (d + 1)), ∫ y : EuclideanSpace ℝ (Fin (d + 1)),
        W (x - y) * dilationProfile d lam ρ x * dilationProfile d lam ρ y) =
      ∫ u : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ v : EuclideanSpace ℝ (Fin (d + 1)), W (lam⁻¹ • (u - v)) * ρ u * ρ v := by
  have hinner : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      (∫ y : EuclideanSpace ℝ (Fin (d + 1)),
        W (x - y) * dilationProfile d lam ρ x * dilationProfile d lam ρ y) =
      lam ^ (d + 1) * ∫ v : EuclideanSpace ℝ (Fin (d + 1)),
        W (lam⁻¹ • (lam • x - v)) * ρ (lam • x) * ρ v := fun x ↦ by
    have hpt : (fun y ↦ W (x - y) * dilationProfile d lam ρ x * dilationProfile d lam ρ y) =
        fun y ↦ (lam ^ (d + 1) * lam ^ (d + 1)) *
          (W (lam⁻¹ • (lam • x - lam • y)) * ρ (lam • x) * ρ (lam • y)) := by
      ext y
      rw [show x - y = lam⁻¹ • (lam • x - lam • y) by
        rw [← smul_sub, inv_smul_smul₀ hlam.ne'], dilationProfile_def, dilationProfile_def]; ring
    rw [hpt, integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun v ↦ W (lam⁻¹ • (lam • x - v)) * ρ (lam • x) * ρ v) lam (hR := hlam.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_assoc (lam ^ (d + 1)) (lam ^ (d + 1)) _,
      mul_inv_cancel₀ (pow_ne_zero (d + 1) hlam.ne'), mul_one]
  simp_rw [hinner, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun u ↦ ∫ v, W (lam⁻¹ • (u - v)) * ρ u * ρ v) lam (hR := hlam.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero (d + 1) hlam.ne'), one_mul]

/-- **Interaction energy scaling for `α ≠ 0`**: scales by `lam ^ (-α)` under `dilationProfile`. -/
theorem integral_interaction_genKSKernel_dilationProfile_of_ne_zero {d : ℕ} {α lam : ℝ}
    (hα : α ≠ 0) (hlam : 0 < lam) (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin (d + 1)), ∫ y : EuclideanSpace ℝ (Fin (d + 1)),
        genKSKernel d α (x - y) * dilationProfile d lam ρ x * dilationProfile d lam ρ y) =
      lam ^ (-α) * ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d α (x - y) * ρ x * ρ y := by
  rw [integral_interaction_dilation_subst hlam (genKSKernel d α) ρ]
  have hpt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)),
      genKSKernel d α (lam⁻¹ • (u - v)) * ρ u * ρ v =
        lam ^ (-α) * (genKSKernel d α (u - v) * ρ u * ρ v) := fun u v ↦ by
    rw [genKSKernel_smul_of_ne_zero hα (inv_nonneg.mpr hlam.le), Real.inv_rpow hlam.le,
      ← Real.rpow_neg hlam.le]; ring
  simp_rw [hpt, integral_const_mul]

/-- **Free-energy scaling for `α ≠ 0`**: connects directly to `nonlocalFreeEnergy` from
`Continuous.lean` with `H(r) = (ν / m) * r ^ m`, `V = 0`, and `W = genKSKernel d α`. -/
theorem nonlocalFreeEnergy_genKSKernel_dilationProfile_of_ne_zero {d : ℕ} {α lam ν m : ℝ}
    (hα : α ≠ 0) (hlam : 0 < lam) {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) :
    nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0 (genKSKernel d α)
        (dilationProfile d lam ρ) =
      lam ^ ((d + 1 : ℝ) * (m - 1)) * (∫ x, (ν / m) * (ρ x) ^ m) +
        lam ^ (-α) * ((1 / 2 : ℝ) * ∫ x, ∫ y, genKSKernel d α (x - y) * ρ x * ρ y) := by
  rw [nonlocalFreeEnergy_def, integral_ksInternalEnergy_dilationProfile hlam hρ,
    integral_interaction_genKSKernel_dilationProfile_of_ne_zero hα hlam]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  rw [mul_left_comm (1 / 2 : ℝ)]

private lemma integrable_of_bounded_compactSupport {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ B, ∀ x, |ρ x| ≤ B) (hρ_supp : HasCompactSupport ρ) : Integrable ρ volume := by
  obtain ⟨B, hB⟩ := hρ_bdd; obtain ⟨R, _, hKR⟩ := hρ_supp.isBounded.exists_pos_norm_lt
  have hdom : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).indicator
      (fun _ ↦ max B 0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 R).measure_ne_top)
  refine hdom.mono hρ_meas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ le_max_right B 0) _)]
  by_cases hx : x ∈ Metric.closedBall 0 R
  · rw [Set.indicator_of_mem hx]; exact (hB x).trans (le_max_left _ _)
  · have h0 : ρ x = 0 := Function.notMem_support.mp fun hs ↦
      hx (Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hKR x (subset_tsupport ρ hs))))
    rw [Set.indicator_of_notMem hx, h0, abs_zero]

private lemma ae_ne_prod_volume (d : ℕ) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))
      ∂(volume.prod volume), p.1 ≠ p.2 := by
  have hdiag : MeasurableSet
      {p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  have hnull : volume.prod volume
      {p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag]
    have hpt : ∀ x, volume (Prod.mk x ⁻¹'
        {p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) | p.1 = p.2}) = 0 :=
      fun x ↦ by rw [show Prod.mk x ⁻¹' {p | p.1 = p.2} = ({x} : Set _) by ext y; simp [eq_comm],
        measure_singleton]
    simp_rw [hpt, lintegral_zero]
  rwa [ae_iff, show {p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) |
      ¬ p.1 ≠ p.2} = {p | p.1 = p.2} by ext p; simp]

private lemma measurable_genKSKernel (d : ℕ) (α : ℝ) : Measurable (genKSKernel d α) := by
  by_cases hα0 : α = 0
  · rw [hα0, show genKSKernel d 0 = fun x ↦ Real.log ‖x‖ from funext (genKSKernel_zero_exp d)]
    exact measurable_norm.log
  · rw [show genKSKernel d α = fun x ↦ ‖x‖ ^ α / α from funext (genKSKernel_of_ne_zero hα0)]
    exact (measurable_norm.pow_const α).div_const α

private lemma integrableOn_genKSKernel_sub_ball_bound {d : ℕ} {α : ℝ}
    (hα : -((d + 1 : ℝ)) < α) (x : EuclideanSpace ℝ (Fin (d + 1))) {R : ℝ}
    (hx : x ∈ Metric.closedBall 0 R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ genKSKernel d α (x - y))
        (Metric.closedBall 0 R) volume ∧
      ∫ y in Metric.closedBall 0 R, |genKSKernel d α (x - y)| ≤
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * R),
          |genKSKernel d α z| := by
  have hloc := (locallyIntegrable_genKSKernel hα).integrableOn_isCompact
    (isCompact_closedBall 0 (2 * R))
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ x - y) volume volume := by
    rw [show (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ x - y) =
        (fun z ↦ -z) ∘ (fun y ↦ y - x) by ext y; simp [neg_sub]]
    exact (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume x)
  have himg : Metric.closedBall 0 R ⊆
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ x - y) ⁻¹' Metric.closedBall 0 (2 * R) :=
    fun y hy ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hx_n : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hy_n : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact (norm_sub_le _ _).trans (by linarith)
  have hpre_int := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr
    hloc
  refine ⟨hpre_int.mono_set himg, ?_⟩
  calc ∫ y in Metric.closedBall 0 R, |genKSKernel d α (x - y)| ≤
        ∫ y in (fun y ↦ x - y) ⁻¹' Metric.closedBall 0 (2 * R), |genKSKernel d α (x - y)| :=
      setIntegral_mono_set hpre_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ himg)
    _ = ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * R),
          |genKSKernel d α z| :=
      hmp.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
        (fun z ↦ |genKSKernel d α z|) (Metric.closedBall 0 (2 * R))

/-- **Product integrability** of `genKSKernel d α (x - y) * ρ x * ρ y` for `-((d + 1 : ℝ)) < α`
and any measurable bounded compactly supported density `ρ`. -/
theorem integrable_genKSKernel_prod {d : ℕ} {α : ℝ} (hα : -((d + 1 : ℝ)) < α)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bdd : ∃ B, ∀ x, |ρ x| ≤ B)
    (hρ_supp : HasCompactSupport ρ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      genKSKernel d α (p.1 - p.2) * ρ p.1 * ρ p.2) (volume.prod volume) := by
  obtain ⟨B₀, hB₀⟩ := hρ_bdd
  let B : ℝ := max B₀ 0
  have hB : ∀ x, |ρ x| ≤ B := fun x ↦ (hB₀ x).trans (le_max_left _ _)
  have hB_nn : 0 ≤ B := le_max_right _ _
  obtain ⟨R, _, hKR⟩ := hρ_supp.isBounded.exists_pos_norm_lt
  have hsupp_cb : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R, ρ x = 0 :=
    fun x hx ↦ Function.notMem_support.mp fun hs ↦
      hx (Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hKR x (subset_tsupport ρ hs))))
  have hf_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
        genKSKernel d α (p.1 - p.2) * ρ p.1 * ρ p.2) (volume.prod volume) :=
    (((measurable_genKSKernel d α).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hρ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (hρ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff hf_meas]
  have hpt_le : ∀ x y, ‖genKSKernel d α (x - y) * ρ x * ρ y‖ ≤
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).indicator
        (fun y ↦ B ^ 2 * |genKSKernel d α (x - y)|) y := fun x y ↦ by
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
    · rw [Set.indicator_of_mem hy, abs_mul, abs_mul]
      calc |genKSKernel d α (x - y)| * |ρ x| * |ρ y| =
            (|ρ x| * |ρ y|) * |genKSKernel d α (x - y)| := by ring
        _ ≤ B ^ 2 * |genKSKernel d α (x - y)| := mul_le_mul_of_nonneg_right
            ((sq B).symm ▸ mul_le_mul (hB x) (hB y) (abs_nonneg _) hB_nn) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy, hsupp_cb y hy, mul_zero, abs_zero]
  have hslice_dom : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R,
      Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).indicator
        (fun y ↦ B ^ 2 * |genKSKernel d α (x - y)|)) volume := fun x hx ↦
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_genKSKernel_sub_ball_bound hα x hx).1.abs.const_mul (B ^ 2))
  have hslice : ∀ x, Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      genKSKernel d α (x - y) * ρ x * ρ y) volume := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
    · refine (hslice_dom x hx).mono ((((measurable_genKSKernel d α).comp
          (measurable_const.sub measurable_id)).mul measurable_const).aestronglyMeasurable.mul
        hρ_meas) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg
        (indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg B) (abs_nonneg _)) _)]
      exact hpt_le x y
    · have hz : (fun y ↦ genKSKernel d α (x - y) * ρ x * ρ y) = 0 := by
        ext y; simp [hsupp_cb x hx]
      rw [hz]; exact integrable_zero _ _ _
  refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
  let C : ℝ := ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * R),
    |genKSKernel d α z|
  have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
  have houter_dom : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).indicator
      (fun _ ↦ B ^ 2 * C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 R).measure_ne_top)
  refine houter_dom.mono hf_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg B) hC_nn) _)]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
  · rw [Set.indicator_of_mem hx]
    calc ∫ y, ‖genKSKernel d α (x - y) * ρ x * ρ y‖ ≤
          ∫ y, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R).indicator
            (fun y ↦ B ^ 2 * |genKSKernel d α (x - y)|) y :=
        integral_mono (hslice x).norm (hslice_dom x hx) (hpt_le x)
      _ = B ^ 2 * ∫ y in Metric.closedBall 0 R, |genKSKernel d α (x - y)| := by
        rw [integral_indicator measurableSet_closedBall, integral_const_mul]
      _ ≤ B ^ 2 * C := mul_le_mul_of_nonneg_left
          (integrableOn_genKSKernel_sub_ball_bound hα x hx).2 (sq_nonneg B)
  · rw [Set.indicator_of_notMem hx]; simp [hsupp_cb x hx]

/-- **Interaction energy scaling at `α = 0`**: for `lam > 0` and measurable bounded compactly
supported `ρ` (`M = ∫ y, ρ y`), the interaction energy shifts by `-(M ^ 2 / 2) * log lam`. -/
theorem integral_interaction_genKSKernel_zero_dilationProfile {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bdd : ∃ B, ∀ x, |ρ x| ≤ B)
    (hρ_supp : HasCompactSupport ρ) :
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin (d + 1)), ∫ y : EuclideanSpace ℝ (Fin (d + 1)),
        genKSKernel d 0 (x - y) * dilationProfile d lam ρ x * dilationProfile d lam ρ y) =
      (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d 0 (x - y) * ρ x * ρ y) -
        ((∫ y, ρ y) ^ 2 / 2) * Real.log lam := by
  have hρ_int := integrable_of_bounded_compactSupport hρ_meas hρ_bdd hρ_supp
  have hprod_int := integrable_genKSKernel_prod (d := d) (α := 0) (by linarith)
    hρ_meas hρ_bdd hρ_supp
  have hconst_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.log lam * (ρ p.1 * ρ p.2)) (volume.prod volume) :=
    (hρ_int.mul_prod hρ_int).const_mul (Real.log lam)
  have hae_eq :
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
        genKSKernel d 0 (lam⁻¹ • (p.1 - p.2)) * ρ p.1 * ρ p.2) =ᵐ[volume.prod volume]
      fun p ↦ genKSKernel d 0 (p.1 - p.2) * ρ p.1 * ρ p.2 - Real.log lam * (ρ p.1 * ρ p.2) := by
    filter_upwards [ae_ne_prod_volume d] with p hp
    rw [genKSKernel_zero_exp_smul (inv_pos.mpr hlam) (sub_ne_zero.mpr hp), Real.log_inv]; ring
  rw [integral_interaction_dilation_subst hlam (genKSKernel d 0) ρ,
    ← integral_prod _ ((hprod_int.sub hconst_int).congr hae_eq.symm),
    integral_congr_ae hae_eq, integral_sub hprod_int hconst_int, integral_prod _ hprod_int,
    integral_const_mul, integral_prod_mul ρ ρ]
  ring

/-- **Free-energy scaling at `α = 0`**: connects directly to `nonlocalFreeEnergy` from
`Continuous.lean`, showing the exact `-(M ^ 2 / 2) * Real.log lam` logarithmic shift. -/
theorem nonlocalFreeEnergy_genKSKernel_zero_dilationProfile {d : ℕ} {lam ν m : ℝ}
    (hlam : 0 < lam) {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ B, ∀ x, |ρ x| ≤ B) (hρ_supp : HasCompactSupport ρ) :
    nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0 (genKSKernel d 0)
        (dilationProfile d lam ρ) =
      lam ^ ((d + 1 : ℝ) * (m - 1)) * (∫ x, (ν / m) * (ρ x) ^ m) +
        ((1 / 2 : ℝ) * (∫ x, ∫ y, genKSKernel d 0 (x - y) * ρ x * ρ y) -
          ((∫ y, ρ y) ^ 2 / 2) * Real.log lam) := by
  rw [nonlocalFreeEnergy_def, integral_ksInternalEnergy_dilationProfile hlam hρ_nn,
    integral_interaction_genKSKernel_zero_dilationProfile hlam hρ_meas hρ_bdd hρ_supp]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]

end DilationScaling

/-! ### 3. Parameter Regimes and Initial Gaussian Masses -/

section ScalingRegimesAndGaussians

/-- **Diffusion-dominated regime** on `ℝ^{d+1}`: `((d + 1) - α) / (d + 1) < m`. -/
def isDiffusionDominatedKS (d : ℕ) (m α : ℝ) : Prop :=
  ((d + 1 : ℝ) - α) / (d + 1 : ℝ) < m

/-- **Balanced (critical-mass) regime** on `ℝ^{d+1}`: `m = ((d + 1) - α) / (d + 1)`. -/
def isBalancedKS (d : ℕ) (m α : ℝ) : Prop :=
  m = ((d + 1 : ℝ) - α) / (d + 1 : ℝ)

/-- **Aggregation-dominated regime** on `ℝ^{d+1}`: `m < ((d + 1) - α) / (d + 1)`. -/
def isAggregationDominatedKS (d : ℕ) (m α : ℝ) : Prop :=
  m < ((d + 1 : ℝ) - α) / (d + 1 : ℝ)

@[simp, grind =] theorem isDiffusionDominatedKS_iff (d : ℕ) (m α : ℝ) :
    isDiffusionDominatedKS d m α ↔ ((d + 1 : ℝ) - α) / (d + 1 : ℝ) < m := Iff.rfl
@[simp, grind =] theorem isBalancedKS_iff (d : ℕ) (m α : ℝ) :
    isBalancedKS d m α ↔ m = ((d + 1 : ℝ) - α) / (d + 1 : ℝ) := Iff.rfl
@[simp, grind =] theorem isAggregationDominatedKS_iff (d : ℕ) (m α : ℝ) :
    isAggregationDominatedKS d m α ↔ m < ((d + 1 : ℝ) - α) / (d + 1 : ℝ) := Iff.rfl
theorem isDiffusionDominatedKS_zero_iff (m α : ℝ) :
    isDiffusionDominatedKS 0 m α ↔ 1 - α < m := by simp [isDiffusionDominatedKS_iff]
theorem isBalancedKS_zero_iff (m α : ℝ) :
    isBalancedKS 0 m α ↔ m = 1 - α := by simp [isBalancedKS_iff]
theorem isAggregationDominatedKS_zero_iff (m α : ℝ) :
    isAggregationDominatedKS 0 m α ↔ m < 1 - α := by simp [isAggregationDominatedKS_iff]

/-- For the Newtonian potential `α = 2 - (d + 1)`, `isBalancedKS` reduces to
`m = 2 * d / (d + 1)`. -/
theorem isBalancedKS_newtonian_iff (d : ℕ) (m : ℝ) :
    isBalancedKS d m (2 - (d + 1 : ℝ)) ↔ m = 2 * (d : ℝ) / (d + 1 : ℝ) := by
  rw [isBalancedKS_iff]; have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [show ((d + 1 : ℝ) - (2 - (d + 1 : ℝ))) / (d + 1 : ℝ) =
    2 * (d : ℝ) / (d + 1 : ℝ) by field_simp [hd]; ring]

private lemma integrable_rho_of_pos_integral {d : ℕ} {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ_mass : 0 < ∫ x, ρ x) : Integrable ρ volume := by
  by_contra hnot; rw [integral_undef hnot] at hρ_mass; linarith

private lemma integral_ksInternalEnergy_pos {d : ℕ} {ν m : ℝ} (hν : 0 < ν) (hm : 1 < m)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_bdd : ∃ B, ∀ x, ρ x ≤ B) (hρ_supp : HasCompactSupport ρ) (hρ_mass : 0 < ∫ x, ρ x) :
    0 < ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (ν / m) * (ρ x) ^ m := by
  have hm0 : 0 < m := by linarith
  have hρ_int := integrable_rho_of_pos_integral hρ_mass
  obtain ⟨B₀, hB₀⟩ := hρ_bdd
  have hpow_int : Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (ρ x) ^ m) volume := by
    refine integrable_of_bounded_compactSupport
      ((Real.continuous_rpow_const hm0.le).comp_aestronglyMeasurable hρ_int.aestronglyMeasurable)
      ⟨(max B₀ 0) ^ m, fun x ↦ ?_⟩ (HasCompactSupport.of_support_subset_isCompact hρ_supp
        fun x hx ↦ subset_tsupport ρ fun h0 ↦ hx (by simp [h0, Real.zero_rpow hm0.ne']))
    rw [abs_of_nonneg (Real.rpow_nonneg (hρ_nn x) m)]
    exact Real.rpow_le_rpow (hρ_nn x) ((hB₀ x).trans (le_max_left _ _)) hm0.le
  have hpow_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (ρ x) ^ m := by
    by_contra hle
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hρ_nn x) m)
      hpow_int).mp (le_antisymm (not_lt.mp hle)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (hρ_nn x) m))
    rw [integral_eq_zero_of_ae (hae0.mono fun x hx ↦ (Real.rpow_eq_zero (hρ_nn x) hm0.ne').mp hx)]
      at hρ_mass
    exact lt_irrefl 0 hρ_mass
  rw [integral_const_mul]; exact mul_pos (div_pos hν hm0) hpow_pos

private lemma integral_interaction_genKSKernel_neg {d : ℕ} {α : ℝ}
    (hα_lo : -((d + 1 : ℝ)) < α) (hα_hi : α < 0)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_bdd : ∃ B, ∀ x, ρ x ≤ B) (hρ_supp : HasCompactSupport ρ) (hρ_mass : 0 < ∫ x, ρ x) :
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d α (x - y) * ρ x * ρ y) < 0 := by
  have hρ_int := integrable_rho_of_pos_integral hρ_mass
  obtain ⟨B, hB⟩ := hρ_bdd
  have hprod_int := integrable_genKSKernel_prod hα_lo hρ_int.aestronglyMeasurable
    ⟨B, fun x ↦ by rw [abs_of_nonneg (hρ_nn x)]; exact hB x⟩ hρ_supp
  have hneg_pt : ∀ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)),
      genKSKernel d α (p.1 - p.2) * ρ p.1 * ρ p.2 ≤ 0 := fun p ↦ by
    have hW : genKSKernel d α (p.1 - p.2) ≤ 0 := by
      by_cases h0 : p.1 - p.2 = 0 <;> [simp [h0]; exact (genKSKernel_neg_of_alpha_neg hα_hi h0).le]
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hW (mul_nonneg (hρ_nn p.1) (hρ_nn p.2))
  have hint_neg : ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d α (x - y) * ρ x * ρ y < 0 := by
    rw [← integral_prod _ hprod_int]; by_contra hge
    have hnn : 0 ≤ -(∫ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)),
        genKSKernel d α (p.1 - p.2) * ρ p.1 * ρ p.2 ∂(volume.prod volume)) := by
      rw [← integral_neg]
      exact integral_nonneg (μ := volume.prod volume) fun p ↦ neg_nonneg.mpr (hneg_pt p)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun p ↦ neg_nonneg.mpr (hneg_pt p))
      hprod_int.neg).mp (by rw [integral_neg]; linarith [not_lt.mp hge])
    have hρρ0 : (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
        ρ p.1 * ρ p.2) =ᵐ[volume.prod volume] 0 := by
      filter_upwards [hae0, ae_ne_prod_volume d] with p hp0 hpne
      exact (mul_eq_zero.mp (by linarith [show -(genKSKernel d α (p.1 - p.2) * ρ p.1 * ρ p.2) = 0
        from hp0])).resolve_left (genKSKernel_neg_of_alpha_neg hα_hi (sub_ne_zero.mpr hpne)).ne
    have hmass2 : (∫ x, ρ x) * (∫ y, ρ y) = 0 := by
      rw [← integral_prod_mul ρ ρ, integral_eq_zero_of_ae hρρ0]
    linarith [mul_pos hρ_mass hρ_mass]
  linarith

private lemma nonlocalFreeEnergy_ks_factor {d : ℕ} {ν m α lam : ℝ} (hα : α ≠ 0) (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) :
    nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0 (genKSKernel d α)
        (dilationProfile d lam ρ) =
      lam ^ (-α) * ((∫ x, (ν / m) * (ρ x) ^ m) * lam ^ ((d + 1 : ℝ) * (m - 1) - (-α)) +
          (1 / 2 : ℝ) * ∫ x, ∫ y, genKSKernel d α (x - y) * ρ x * ρ y) := by
  have hpow : lam ^ ((d + 1 : ℝ) * (m - 1)) =
      lam ^ (-α) * lam ^ ((d + 1 : ℝ) * (m - 1) - (-α)) := by
    rw [← Real.rpow_add hlam, add_sub_cancel]
  rw [nonlocalFreeEnergy_genKSKernel_dilationProfile_of_ne_zero hα hlam hρ_nn, hpow]; ring

private lemma le_rpow_of_rpow_inv_le {c δ lam : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (h : c ^ δ⁻¹ ≤ lam) : c ≤ lam ^ δ := by
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hc _) h hδ.le
  rwa [← Real.rpow_mul hc, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hp

/-- **Diffusion-dominated Keller–Segel regime**: when `ν > 0`, `m > 1`, `-((d + 1 : ℝ)) < α < 0`,
and `isDiffusionDominatedKS d m α`, for nontrivial nonnegative bounded compactly supported `ρ`,
the free energy along `dilationProfile d lam ρ` tends to `+∞` as `lam → +∞`. -/
theorem tendsto_nonlocalFreeEnergy_dilationProfile_diffusionDominated {d : ℕ} {ν m α : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hα_lo : -((d + 1 : ℝ)) < α) (hα_hi : α < 0)
    (hdom : isDiffusionDominatedKS d m α)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_bdd : ∃ B, ∀ x, ρ x ≤ B) (hρ_supp : HasCompactSupport ρ) (hρ_mass : 0 < ∫ x, ρ x) :
    Filter.Tendsto (fun lam : ℝ ↦ nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0
      (genKSKernel d α) (dilationProfile d lam ρ)) Filter.atTop Filter.atTop := by
  set A : ℝ := ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (ν / m) * (ρ x) ^ m
  set B : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
    ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d α (x - y) * ρ x * ρ y
  have hA : 0 < A := integral_ksInternalEnergy_pos hν hm hρ_nn hρ_bdd hρ_supp hρ_mass
  have hB : B < 0 := integral_interaction_genKSKernel_neg hα_lo hα_hi hρ_nn hρ_bdd hρ_supp hρ_mass
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hdiff : 0 < (d + 1 : ℝ) * (m - 1) - (-α) := by
    rw [isDiffusionDominatedKS_iff, div_lt_iff₀ hd_pos] at hdom; linarith
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hK : 0 < max M 0 - B := sub_pos.mpr (lt_of_lt_of_le hB (le_max_right M 0))
  refine ⟨max 1 (((max M 0 - B) / A) ^ ((d + 1 : ℝ) * (m - 1) - (-α))⁻¹), fun lam hlam ↦ ?_⟩
  have h1_le : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hpow := le_rpow_of_rpow_inv_le (div_pos hK hA).le hdiff ((le_max_right _ _).trans hlam)
  rw [nonlocalFreeEnergy_ks_factor hα_hi.ne (zero_lt_one.trans_le h1_le) hρ_nn]
  calc M ≤ max M 0 := le_max_left M 0
    _ = 1 * max M 0 := (one_mul _).symm
    _ ≤ lam ^ (-α) * (A * lam ^ ((d + 1 : ℝ) * (m - 1) - (-α)) + B) :=
      mul_le_mul (Real.one_le_rpow h1_le (neg_pos.mpr hα_hi).le)
        (by linarith [(div_le_iff₀ hA).mp hpow]) (le_max_right M 0) (by positivity)

/-- **Balanced Keller–Segel regime**: when `isBalancedKS d m α` (`α ≠ 0`), for `lam > 0`
and `0 ≤ ρ`, the free energy scales homogeneously with exact factor `lam ^ (-α)`. -/
theorem nonlocalFreeEnergy_dilationProfile_balanced {d : ℕ} {ν m α lam : ℝ}
    (hα : α ≠ 0) (hbal : isBalancedKS d m α) (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) :
    nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0 (genKSKernel d α)
        (dilationProfile d lam ρ) =
      lam ^ (-α) * nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0 (genKSKernel d α) ρ := by
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hexp : (d + 1 : ℝ) * (m - 1) = -α := by
    rw [isBalancedKS_iff] at hbal; rw [hbal]; field_simp [hd_pos.ne']; ring
  rw [nonlocalFreeEnergy_genKSKernel_dilationProfile_of_ne_zero hα hlam hρ_nn, hexp,
    ← mul_add, nonlocalFreeEnergy_def]; simp

/-- **Aggregation-dominated Keller–Segel regime**: when `ν > 0`, `m > 1`, `-((d + 1 : ℝ)) < α < 0`,
and `isAggregationDominatedKS d m α`, for nontrivial nonnegative bounded compactly supported `ρ`,
the free energy along `dilationProfile d lam ρ` tends to `-∞` as `lam → +∞`. -/
theorem tendsto_nonlocalFreeEnergy_dilationProfile_aggregationDominated {d : ℕ} {ν m α : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hα_lo : -((d + 1 : ℝ)) < α) (hα_hi : α < 0)
    (hagg : isAggregationDominatedKS d m α)
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_bdd : ∃ B, ∀ x, ρ x ≤ B) (hρ_supp : HasCompactSupport ρ) (hρ_mass : 0 < ∫ x, ρ x) :
    Filter.Tendsto (fun lam : ℝ ↦ nonlocalFreeEnergy (fun r ↦ (ν / m) * r ^ m) 0
      (genKSKernel d α) (dilationProfile d lam ρ)) Filter.atTop Filter.atBot := by
  set A : ℝ := ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (ν / m) * (ρ x) ^ m
  set B : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
    ∫ y : EuclideanSpace ℝ (Fin (d + 1)), genKSKernel d α (x - y) * ρ x * ρ y
  have hA : 0 < A := integral_ksInternalEnergy_pos hν hm hρ_nn hρ_bdd hρ_supp hρ_mass
  have hB : B < 0 := integral_interaction_genKSKernel_neg hα_lo hα_hi hρ_nn hρ_bdd hρ_supp hρ_mass
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hδ : 0 < -α - (d + 1 : ℝ) * (m - 1) := by
    rw [isAggregationDominatedKS_iff, lt_div_iff₀ hd_pos] at hagg; linarith
  have hq : 0 < -α := neg_pos.mpr hα_hi
  have hnegB : 0 < -B := neg_pos.mpr hB
  rw [Filter.tendsto_atTop_atBot]
  intro M
  let L₁ : ℝ := (2 * A / (-B)) ^ (-α - (d + 1 : ℝ) * (m - 1))⁻¹
  let L₂ : ℝ := (2 * max (-M) 1 / (-B)) ^ (-α)⁻¹
  refine ⟨max 1 (max L₁ L₂), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le ((le_max_left _ _).trans hlam)
  have hL₁ := le_rpow_of_rpow_inv_le (div_pos (mul_pos two_pos hA) hnegB).le hδ
    ((le_max_left L₁ L₂).trans ((le_max_right 1 _).trans hlam))
  have hL₂ := le_rpow_of_rpow_inv_le (div_pos (mul_pos two_pos
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hnegB).le hq
    ((le_max_right L₁ L₂).trans ((le_max_right 1 _).trans hlam))
  have hinv_le : lam ^ (-(-α - (d + 1 : ℝ) * (m - 1))) ≤ (-B) / (2 * A) := by
    rw [Real.rpow_neg hlam_pos.le, show (-B) / (2 * A) = (2 * A / (-B))⁻¹ by rw [inv_div]]
    exact inv_anti₀ (div_pos (mul_pos two_pos hA) hnegB) hL₁
  have hA_term : A * lam ^ (-(-α - (d + 1 : ℝ) * (m - 1))) ≤ (-B) / 2 :=
    (mul_le_mul_of_nonneg_left hinv_le hA.le).trans_eq (by field_simp [hA.ne'])
  have hmul : lam ^ (-α) * (A * lam ^ (-(-α - (d + 1 : ℝ) * (m - 1))) + B) ≤
      (2 * max (-M) 1 / (-B)) * (B / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hlam_pos.le _)).trans
      (mul_le_mul_of_nonpos_right hL₂ (by linarith [hB]))
  have hbound : (2 * max (-M) 1 / (-B)) * (B / 2) = -max (-M) 1 := by field_simp [hB.ne]
  rw [nonlocalFreeEnergy_ks_factor hα_hi.ne hlam_pos hρ_nn,
    show (d + 1 : ℝ) * (m - 1) - -α = -(-α - (d + 1 : ℝ) * (m - 1)) by ring]
  change lam ^ (-α) * (A * lam ^ (-(-α - (d + 1 : ℝ) * (m - 1))) + B) ≤ M
  linarith [hmul, hbound, le_max_left (-M) 1]

/-- **Non-vacuity witness for all three generalized Keller–Segel scaling regimes** on
`EuclideanSpace ℝ (Fin 1)` with `α = -1 / 2`, `ν = 1`, and `m = 8/5, 3/2, 6/5`. -/
theorem ksRegimes_bump_witness (ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) :
    Filter.Tendsto (fun lam : ℝ ↦ nonlocalFreeEnergy (fun r ↦ (1 / (8 / 5 : ℝ)) * r ^ (8 / 5 : ℝ))
        0 (genKSKernel 0 (-1 / 2)) (dilationProfile 0 lam ψ)) Filter.atTop Filter.atTop ∧
      (∀ lam : ℝ, 0 < lam →
        nonlocalFreeEnergy (fun r ↦ (1 / (3 / 2 : ℝ)) * r ^ (3 / 2 : ℝ)) 0
            (genKSKernel 0 (-1 / 2)) (dilationProfile 0 lam ψ) =
          lam ^ (1 / 2 : ℝ) * nonlocalFreeEnergy (fun r ↦ (1 / (3 / 2 : ℝ)) * r ^ (3 / 2 : ℝ)) 0
              (genKSKernel 0 (-1 / 2)) ψ) ∧
      Filter.Tendsto (fun lam : ℝ ↦ nonlocalFreeEnergy (fun r ↦ (1 / (6 / 5 : ℝ)) * r ^ (6 / 5 : ℝ))
        0 (genKSKernel 0 (-1 / 2)) (dilationProfile 0 lam ψ)) Filter.atTop Filter.atBot := by
  have hnn : ∀ x, 0 ≤ ψ x := fun _ ↦ ψ.nonneg
  have hbdd : ∃ B, ∀ x, ψ x ≤ B := ⟨1, fun _ ↦ ψ.le_one⟩
  have hsupp : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) := ψ.hasCompactSupport
  have hmass : 0 < ∫ x, ψ x :=
    ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hsupp hnn
      (by rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)]; exact one_ne_zero)
  refine ⟨?_, fun lam hlam ↦ ?_, ?_⟩
  · exact tendsto_nonlocalFreeEnergy_dilationProfile_diffusionDominated (d := 0) one_pos
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) hnn hbdd hsupp hmass
  · simpa only [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] using
      nonlocalFreeEnergy_dilationProfile_balanced (d := 0) (ν := 1) (m := 3 / 2) (α := -1 / 2)
        (by norm_num) (by simp; norm_num) hlam hnn
  · exact tendsto_nonlocalFreeEnergy_dilationProfile_aggregationDominated (d := 0) one_pos
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) hnn hbdd hsupp hmass

/-- Two-bump Gaussian initial data from Figure 3.7(b). -/
noncomputable def twoBumpGaussianKS (M x : ℝ) : ℝ :=
  M * (Real.exp (-4 * (x + 2) ^ 2) + Real.exp (-4 * (x - 2) ^ 2)) / √Real.pi

theorem twoBumpGaussianKS_def (M x : ℝ) :
    twoBumpGaussianKS M x =
      M * (Real.exp (-4 * (x + 2) ^ 2) + Real.exp (-4 * (x - 2) ^ 2)) / √Real.pi := rfl

/-- Single-bump Gaussian initial data from Figure 3.7(c). -/
noncomputable def singleGaussianKS (M x : ℝ) : ℝ := M * Real.exp (-x ^ 2) / √Real.pi

theorem singleGaussianKS_def (M x : ℝ) :
    singleGaussianKS M x = M * Real.exp (-x ^ 2) / √Real.pi := rfl

/-- Total mass of `twoBumpGaussianKS M` on `ℝ` equals `M`. -/
theorem integral_twoBumpGaussianKS (M : ℝ) : ∫ x : ℝ, twoBumpGaussianKS M x = M := by
  have hg4 : ∫ t : ℝ, Real.exp (-4 * t ^ 2) = √Real.pi / 2 := by
    rw [integral_gaussian (4 : ℝ), Real.sqrt_div Real.pi_pos.le,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).comp_add_right 2
  have h2 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).comp_sub_right 2
  have hrew : (fun x : ℝ ↦ twoBumpGaussianKS M x) =
      fun x ↦ (M / √Real.pi) * (Real.exp (-4 * (x + 2) ^ 2) + Real.exp (-4 * (x - 2) ^ 2)) := by
    ext x; rw [twoBumpGaussianKS_def]; ring
  rw [hrew, integral_const_mul, integral_add h1 h2,
    integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-4 * t ^ 2)) 2,
    integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-4 * t ^ 2)) 2, hg4,
    show √Real.pi / 2 + √Real.pi / 2 = √Real.pi by ring,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Total mass of `singleGaussianKS M` on `ℝ` equals `M`. -/
theorem integral_singleGaussianKS (M : ℝ) : ∫ x : ℝ, singleGaussianKS M x = M := by
  have hg : ∫ x : ℝ, Real.exp (-x ^ 2) = √Real.pi := by
    simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hrew : (fun x : ℝ ↦ singleGaussianKS M x) =
      fun x ↦ (M / √Real.pi) * Real.exp (-x ^ 2) := by ext x; rw [singleGaussianKS_def]; ring
  rw [hrew, integral_const_mul, hg, div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']

end ScalingRegimesAndGaussians

/-! ### 4. Repulsive–Attractive Kernels -/

section RepulsiveAttractiveKernels

/-- 1D Morse potential `W(x) = C * exp (-|x| / ℓ) - exp (-|x|)` (Subsection 3.3). -/
noncomputable def morseKernel1D (C ell x : ℝ) : ℝ :=
  C * Real.exp (-|x| / ell) - Real.exp (-|x|)

theorem morseKernel1D_def (C ell x : ℝ) :
    morseKernel1D C ell x = C * Real.exp (-|x| / ell) - Real.exp (-|x|) := rfl
@[simp, grind =] theorem morseKernel1D_neg (C ell x : ℝ) :
    morseKernel1D C ell (-x) = morseKernel1D C ell x := by simp [morseKernel1D_def]
@[simp, grind =] theorem morseKernel1D_zero (C ell : ℝ) :
    morseKernel1D C ell 0 = C - 1 := by simp [morseKernel1D_def]

/-- Explicit turning radius `r_* = (ℓ / (1 - ℓ)) * log (C / ℓ)` for the Morse potential. -/
noncomputable def morseTurningPoint (C ell : ℝ) : ℝ := (ell / (1 - ell)) * Real.log (C / ell)

theorem morseTurningPoint_def (C ell : ℝ) :
    morseTurningPoint C ell = (ell / (1 - ell)) * Real.log (C / ell) := rfl

/-- Positivity of `morseTurningPoint C ell` when `1 < C`, `0 < ell`, and `ell < 1`. -/
theorem morseTurningPoint_pos {C ell : ℝ} (hC : 1 < C) (hell0 : 0 < ell) (hell1 : ell < 1) :
    0 < morseTurningPoint C ell :=
  mul_pos (div_pos hell0 (sub_pos.mpr hell1))
    (Real.log_pos ((one_lt_div hell0).mpr (hell1.trans hC)))

private lemma hasDerivAt_morseRadial {C ell r : ℝ} (hell : ell ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ C * Real.exp (-t / ell) - Real.exp (-t))
      (Real.exp (-r / ell) * (Real.exp (r * (1 - ell) / ell) - C / ell)) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / ell) (-1 / ell) r :=
    (hasDerivAt_id' r).neg.div_const ell
  have hd1 : HasDerivAt (fun t : ℝ ↦ C * Real.exp (-t / ell))
      (-(C / ell) * Real.exp (-r / ell)) r := (hlin.exp.const_mul C).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_id' r).neg.exp
  refine (hd1.sub hd2).congr_deriv ?_
  have hexp : Real.exp (-r / ell) * Real.exp (r * (1 - ell) / ell) = Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; field_simp [hell]; ring
  rw [mul_sub, hexp]; ring

private lemma morse_turning_mul {C ell : ℝ} (hell0 : ell ≠ 0) (hell1 : 1 - ell ≠ 0) :
    morseTurningPoint C ell * ((1 - ell) / ell) = Real.log (C / ell) := by
  rw [morseTurningPoint_def]; field_simp [hell0, hell1]

/-- **Short-range repulsion** of the Morse potential: `StrictAntiOn` on
`[0, morseTurningPoint C ell]`. -/
theorem strictAntiOn_morseKernel1D {C ell : ℝ} (hC : 1 < C) (hell0 : 0 < ell) (hell1 : ell < 1) :
    StrictAntiOn (morseKernel1D C ell) (Set.Icc 0 (morseTurningPoint C ell)) := by
  let f : ℝ → ℝ := fun r ↦ C * Real.exp (-r / ell) - Real.exp (-r)
  have hf_cont : ContinuousOn f (Set.Icc 0 (morseTurningPoint C ell)) := by
    change ContinuousOn (fun r : ℝ ↦ C * Real.exp (-r / ell) - Real.exp (-r)) _; fun_prop
  refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) hf_cont fun r hr ↦ ?_).congr
    fun r hr ↦ by rw [morseKernel1D_def, abs_of_nonneg hr.1]
  rw [interior_Icc] at hr; rw [(hasDerivAt_morseRadial hell0.ne').deriv]
  have hlog : r * (1 - ell) / ell < Real.log (C / ell) := by
    have hmul := mul_lt_mul_of_pos_right hr.2 (div_pos (sub_pos.mpr hell1) hell0)
    linarith [morse_turning_mul (C := C) hell0.ne' (sub_pos.mpr hell1).ne',
      show r * ((1 - ell) / ell) = r * (1 - ell) / ell by ring]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr
    ((Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (div_pos (zero_lt_one.trans hC) hell0))))

/-- **Long-range attraction** of the Morse potential: `StrictMonoOn` on
`[morseTurningPoint C ell, ∞)`. -/
theorem strictMonoOn_morseKernel1D {C ell : ℝ} (hC : 1 < C) (hell0 : 0 < ell) (hell1 : ell < 1) :
    StrictMonoOn (morseKernel1D C ell) (Set.Ici (morseTurningPoint C ell)) := by
  let f : ℝ → ℝ := fun r ↦ C * Real.exp (-r / ell) - Real.exp (-r)
  have hf_cont : ContinuousOn f (Set.Ici (morseTurningPoint C ell)) := by
    change ContinuousOn (fun r : ℝ ↦ C * Real.exp (-r / ell) - Real.exp (-r)) _; fun_prop
  refine (strictMonoOn_of_deriv_pos (convex_Ici _) hf_cont fun r hr ↦ ?_).congr
    fun r hr ↦ by
      rw [morseKernel1D_def, abs_of_nonneg ((morseTurningPoint_pos hC hell0 hell1).le.trans hr)]
  rw [interior_Ici] at hr; rw [(hasDerivAt_morseRadial hell0.ne').deriv]
  have hlog : Real.log (C / ell) < r * (1 - ell) / ell := by
    have hmul := mul_lt_mul_of_pos_right (mem_Ioi.mp hr) (div_pos (sub_pos.mpr hell1) hell0)
    linarith [morse_turning_mul (C := C) hell0.ne' (sub_pos.mpr hell1).ne',
      show r * ((1 - ell) / ell) = r * (1 - ell) / ell by ring]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr
    ((Real.exp_log (div_pos (zero_lt_one.trans hC) hell0)).symm.trans_lt
      (Real.exp_lt_exp.mpr hlog)))

/-- 1D power-law repulsive–attractive kernel `|x|^a / a - |x|^b / b` with `|x|^0 / 0 = log |x|`. -/
noncomputable def powerLawKernel (a b x : ℝ) : ℝ :=
  (if a = 0 then Real.log |x| else |x| ^ a / a) -
    (if b = 0 then Real.log |x| else |x| ^ b / b)

theorem powerLawKernel_def (a b x : ℝ) :
    powerLawKernel a b x = (if a = 0 then Real.log |x| else |x| ^ a / a) -
      (if b = 0 then Real.log |x| else |x| ^ b / b) := rfl
@[simp, grind =] theorem powerLawKernel_neg (a b x : ℝ) :
    powerLawKernel a b (-x) = powerLawKernel a b x := by simp [powerLawKernel_def]

private lemma continuousOn_powerTerm (c : ℝ) :
    ContinuousOn (fun r : ℝ ↦ if c = 0 then Real.log r else r ^ c / c) (Set.Ioi 0) := by
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]; exact Real.continuousOn_log.mono fun r hr ↦ (mem_Ioi.mp hr).ne'
  · simp only [hc, ↓reduceIte]
    exact (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').div_const c

private lemma hasDerivAt_powerLawKernel_pos (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt ((fun t : ℝ ↦ if a = 0 then Real.log t else t ^ a / a) -
        (fun t : ℝ ↦ if b = 0 then Real.log t else t ^ b / b))
      (r ^ (b - 1) * (r ^ (a - b) - 1)) r := by
  have hd : ∀ c : ℝ, HasDerivAt (fun t : ℝ ↦ if c = 0 then Real.log t else t ^ c / c)
      (r ^ (c - 1)) r := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simp only [↓reduceIte, zero_sub, Real.rpow_neg_one]
      exact Real.hasDerivAt_log hr.ne'
    · simp only [hc, ↓reduceIte]
      exact ((Real.hasDerivAt_rpow_const (p := c) (Or.inl hr.ne')).div_const c).congr_deriv
        (by field_simp [hc])
  refine ((hd a).sub (hd b)).congr_deriv ?_
  rw [mul_sub, mul_one, ← Real.rpow_add hr, show b - 1 + (a - b) = a - 1 by ring]

/-- **Short-range repulsion** of the power-law kernel: for `b < a`, `StrictAntiOn` on `(0, 1]`. -/
theorem strictAntiOn_powerLawKernel {a b : ℝ} (hba : b < a) :
    StrictAntiOn (powerLawKernel a b) (Set.Ioc 0 1) := by
  refine (strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (((continuousOn_powerTerm a).sub (continuousOn_powerTerm b)).mono Set.Ioc_subset_Ioi_self)
    fun r hr ↦ ?_).congr fun r hr ↦ by
      simp only [Pi.sub_apply, powerLawKernel_def, abs_of_pos hr.1]
  rw [interior_Ioc] at hr; rw [(hasDerivAt_powerLawKernel_pos a b hr.1).deriv]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hr.1 _)
    (sub_neg.mpr (Real.rpow_lt_one hr.1.le hr.2 (sub_pos.mpr hba)))

/-- **Long-range attraction** of the power-law kernel: for `b < a`, `StrictMonoOn` on `[1, ∞)`. -/
theorem strictMonoOn_powerLawKernel {a b : ℝ} (hba : b < a) :
    StrictMonoOn (powerLawKernel a b) (Set.Ici 1) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ici 1)
    (((continuousOn_powerTerm a).sub (continuousOn_powerTerm b)).mono
      fun _ hr ↦ zero_lt_one.trans_le hr) fun r hr ↦ ?_).congr fun r hr ↦ by
      simp only [Pi.sub_apply, powerLawKernel_def, abs_of_pos (zero_lt_one.trans_le hr)]
  rw [interior_Ici] at hr; have hr0 : 0 < r := zero_lt_one.trans hr
  rw [(hasDerivAt_powerLawKernel_pos a b hr0).deriv]
  exact mul_pos (Real.rpow_pos_of_pos hr0 _) (sub_pos.mpr (Real.one_lt_rpow hr (sub_pos.mpr hba)))

end RepulsiveAttractiveKernels

/-! ### 5. Example 7: `a = 2, b = 1` Steady State and Quadrature Comparison -/

section Example37

/-- Quadratic attractive and Newtonian 1D repulsive kernel `x ^ 2 / 2 - |x|` (Example 7). -/
noncomputable def quadAbsKernel1D (x : ℝ) : ℝ := x ^ 2 / 2 - |x|

theorem quadAbsKernel1D_def (x : ℝ) : quadAbsKernel1D x = x ^ 2 / 2 - |x| := rfl
@[simp, grind =] theorem quadAbsKernel1D_zero : quadAbsKernel1D 0 = 0 := by
  simp [quadAbsKernel1D_def]
@[simp, grind =] theorem quadAbsKernel1D_neg (x : ℝ) :
    quadAbsKernel1D (-x) = quadAbsKernel1D x := by simp [quadAbsKernel1D_def]

/-- `powerLawKernel 2 1` reduces to `quadAbsKernel1D`. -/
theorem powerLawKernel_two_one (x : ℝ) : powerLawKernel 2 1 x = quadAbsKernel1D x := by
  rw [powerLawKernel_def, quadAbsKernel1D_def]; norm_num [sq_abs]

/-- Exact uniform steady-state profile on `[-1, 1]` of total mass `M` for `quadAbsKernel1D`. -/
noncomputable def intervalSteadyState1D (M x : ℝ) : ℝ := if |x| ≤ 1 then M / 2 else 0

theorem intervalSteadyState1D_def (M x : ℝ) :
    intervalSteadyState1D M x = if |x| ≤ 1 then M / 2 else 0 := rfl
@[simp, grind =] theorem intervalSteadyState1D_neg (M x : ℝ) :
    intervalSteadyState1D M (-x) = intervalSteadyState1D M x := by simp [intervalSteadyState1D_def]

/-- Indicator form of `intervalSteadyState1D M` on `Set.Icc (-1 : ℝ) 1`. -/
theorem intervalSteadyState1D_eq_indicator (M : ℝ) :
    intervalSteadyState1D M = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ M / 2) := by
  classical
  ext x; simp [intervalSteadyState1D_def, Set.indicator_apply, abs_le]

/-- Exact total mass of `intervalSteadyState1D M` equals `M`. -/
theorem integral_intervalSteadyState1D (M : ℝ) : ∫ x : ℝ, intervalSteadyState1D M x = M := by
  rw [intervalSteadyState1D_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring

private lemma intervalIntegral_quadAbs_Icc_neg1_1 (M x : ℝ) :
    ∫ y : ℝ, quadAbsKernel1D (x - y) * intervalSteadyState1D M y =
      (M / 2) * ((x ^ 2 + 1 / 3) - ∫ y in (-1 : ℝ)..1, |x - y|) := by
  have h1 : (fun y : ℝ ↦ quadAbsKernel1D (x - y) * intervalSteadyState1D M y) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun y ↦ quadAbsKernel1D (x - y) * (M / 2)) := by
    ext y; rw [intervalSteadyState1D_eq_indicator, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hquad : ∫ y in (-1 : ℝ)..1, (x - y) ^ 2 / 2 = x ^ 2 + 1 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2 / 2) x,
      show x - -1 = x + 1 by ring, show (fun t : ℝ ↦ t ^ 2 / 2) = fun t ↦ (1 / 2 : ℝ) * t ^ 2
        by ext t; ring, intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_mul_const]
  simp_rw [quadAbsKernel1D_def]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ ↦ (x - y) ^ 2 / 2).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun y : ℝ ↦ |x - y|).intervalIntegrable (-1) 1), hquad]; ring

/-- **Exact steady-state stationarity (Equation (1.5))** for `quadAbsKernel1D`:
for every `x ∈ Set.Icc (-1 : ℝ) 1`, the potential equals `-M / 3`. -/
theorem integral_quadAbsKernel1D_mul_intervalSteadyState1D (M : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ y : ℝ, quadAbsKernel1D (x - y) * intervalSteadyState1D M y = -M / 3 := by
  have habs_l : ∫ y in (-1 : ℝ)..x, |x - y| = (x + 1) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (fun y hy ↦ abs_of_nonneg (sub_nonneg.mpr
        (by rw [Set.uIcc_of_le hx.1] at hy; exact hy.2))),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) x, sub_self, integral_id]; ring
  have heq_r : EqOn (fun y : ℝ ↦ |x - y|) (fun y ↦ y - x) (Set.uIcc x 1) := fun y hy ↦ by
    dsimp only; rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (by rw [Set.uIcc_of_le hx.2] at hy; exact hy.1))
  have habs_r : ∫ y in x..1, |x - y| = (1 - x) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr heq_r,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) x, sub_self, integral_id]; ring
  have habs_tot : ∫ y in (-1 : ℝ)..1, |x - y| = x ^ 2 + 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun y : ℝ ↦ |x - y|).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦ |x - y|).intervalIntegrable _ _), habs_l, habs_r]
    ring
  rw [intervalIntegral_quadAbs_Icc_neg1_1 M x, habs_tot]; ring

/-- Outside `(-1, 1)` (`1 ≤ |x|`), the convolution potential equals
`(M / 2) * (|x| - 1) ^ 2 - M / 3`. -/
theorem integral_quadAbsKernel1D_mul_intervalSteadyState1D_of_one_le_abs (M : ℝ) {x : ℝ}
    (hx : 1 ≤ |x|) :
    ∫ y : ℝ, quadAbsKernel1D (x - y) * intervalSteadyState1D M y =
      (M / 2) * (|x| - 1) ^ 2 - M / 3 := by
  have habs_tot : ∫ y in (-1 : ℝ)..1, |x - y| = 2 * |x| := by
    rcases le_abs.mp hx with hxp | hxn
    · rw [intervalIntegral.integral_congr (fun y hy ↦ abs_of_nonneg
          (by rw [Set.uIcc_of_le (by norm_num)] at hy; linarith [hy.2])),
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) x, integral_id,
        abs_of_nonneg (by linarith)]; ring
    · have heq : EqOn (fun y : ℝ ↦ |x - y|) (fun y ↦ y - x) (Set.uIcc (-1) 1) := fun y hy ↦ by
        dsimp only; rw [abs_sub_comm]
        exact abs_of_nonneg (by rw [Set.uIcc_of_le (by norm_num)] at hy; linarith [hy.1])
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) x, integral_id,
        abs_of_nonpos (by linarith)]; ring
  rw [intervalIntegral_quadAbs_Icc_neg1_1 M x, habs_tot, ← sq_abs x]; ring

/-- Connection to `nonlocalConvolution` from `Continuous.lean` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem nonlocalConvolution_quadAbs_intervalSteadyState1D (M : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : |x 0| ≤ 1) :
    nonlocalConvolution (fun z : EuclideanSpace ℝ (Fin 1) ↦ quadAbsKernel1D (z 0))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ intervalSteadyState1D M (y 0)) x = -M / 3 := by
  let e : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  let u : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp1 : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 1)
  have hmp2 : MeasurePreserving u volume volume := volume_preserving_funUnique (Fin 1) ℝ
  rw [nonlocalConvolution_def, ← hmp1.integral_comp' (g := fun y : EuclideanSpace ℝ (Fin 1) ↦
      quadAbsKernel1D ((x - y) 0) * intervalSteadyState1D M (y 0)),
    show (fun f : Fin 1 → ℝ ↦
        quadAbsKernel1D ((x - e f) 0) * intervalSteadyState1D M (e f 0)) =
      fun f ↦ quadAbsKernel1D (x 0 - u f) * intervalSteadyState1D M (u f) by ext f; simp [e, u],
    hmp2.integral_comp' (g := fun y : ℝ ↦ quadAbsKernel1D (x 0 - y) * intervalSteadyState1D M y)]
  exact integral_quadAbsKernel1D_mul_intervalSteadyState1D M (abs_le.mp hx)

private lemma cellAverageInt_sub_center_shift (W : ℝ → ℝ) (dx : ℝ) (i j : ℤ) :
    cellAverageInt dx (fun s ↦ W (cellCenter dx j - s)) i =
      cellAverageInt dx (fun s ↦ W (cellCenter dx (j - i) - s)) 0 := by
  rw [cellAverageInt_def, cellAverageInt_def]; congr 1
  have hc := intervalIntegral.integral_comp_add_right (fun s ↦ W (cellCenter dx j - s))
    (cellCenter dx i) (a := cellLeftEdge dx 0) (b := cellRightEdge dx 0)
  rw [show cellLeftEdge dx 0 + cellCenter dx i = cellLeftEdge dx i by
      rw [cellLeftEdge_def, cellLeftEdge_def, cellCenter_def]; simp; ring,
    show cellRightEdge dx 0 + cellCenter dx i = cellRightEdge dx i by
      rw [cellRightEdge_def, cellRightEdge_def, cellCenter_def]; simp; ring] at hc
  rw [← hc]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [cellCenter_def, cellCenter_def, cellCenter_def, Int.cast_sub]; ring_nf

private lemma cellAverageInt_quad_zero {dx : ℝ} (hdx : 0 < dx) (k : ℤ) :
    cellAverageInt dx (fun s : ℝ ↦ (cellCenter dx k - s) ^ 2 / 2) 0 =
      (cellCenter dx k) ^ 2 / 2 + dx ^ 2 / 24 := by
  rw [cellAverageInt_def, smul_eq_mul, cellLeftEdge_def, cellRightEdge_def]
  simp only [Int.cast_zero, zero_sub, zero_add]
  have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2 / 2) (cellCenter dx k)
    (a := -(1 / 2 : ℝ) * dx) (b := (1 / 2 : ℝ) * dx)
  rw [hc, show cellCenter dx k - (1 / 2 : ℝ) * dx = cellCenter dx k - dx / 2 by ring,
    show cellCenter dx k - -(1 / 2 : ℝ) * dx = cellCenter dx k + dx / 2 by ring,
    show (fun u : ℝ ↦ u ^ 2 / 2) = fun u ↦ (1 / 2 : ℝ) * u ^ 2 by ext u; ring,
    intervalIntegral.integral_const_mul, integral_pow]
  field_simp [hdx.ne']; ring

/-- **Exact off-diagonal quadrature formula (Equation (3.6)) for `quadAbsKernel1D`**:
for `0 < dx` and `i ≠ j`, the cell average differs from the midpoint value by `dx ^ 2 / 24`. -/
theorem cellAverageInt_quadAbsKernel1D_of_ne {dx : ℝ} (hdx : 0 < dx) {i j : ℤ} (hij : i ≠ j) :
    cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx j - s)) i =
      quadAbsKernel1D (cellCenter dx (j - i)) + dx ^ 2 / 24 := by
  rw [cellAverageInt_sub_center_shift _ dx i j]
  set k : ℤ := j - i
  have hk : k ≠ 0 := sub_ne_zero.mpr hij.symm
  have h1 : Continuous fun s : ℝ ↦ (cellCenter dx k - s) ^ 2 / 2 := by fun_prop
  have h2 : Continuous fun s : ℝ ↦ |cellCenter dx k - s| := by fun_prop
  have hsplit : cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx k - s)) 0 =
      cellAverageInt dx (fun s ↦ (cellCenter dx k - s) ^ 2 / 2) 0 -
        cellAverageInt dx (fun s ↦ |cellCenter dx k - s|) 0 := by
    simp only [cellAverageInt_def, smul_eq_mul, quadAbsKernel1D_def]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      mul_sub]
  have habs : cellAverageInt dx (fun s ↦ |cellCenter dx k - s|) 0 = |cellCenter dx k| := by
    rw [cellAverageInt_def, smul_eq_mul, cellLeftEdge_def, cellRightEdge_def]
    simp only [Int.cast_zero, zero_sub, zero_add, show -(1 / 2 : ℝ) * dx = -dx / 2 by ring,
      show (1 / 2 : ℝ) * dx = dx / 2 by ring]
    have hsign : EqOn (fun s ↦ |cellCenter dx k - s|)
        (fun s ↦ if 0 < k then cellCenter dx k - s else s - cellCenter dx k)
        (Set.uIcc (-dx / 2) (dx / 2)) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      split_ifs with hlt
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast show (1 : ℤ) ≤ k by omega
        rw [cellCenter_def]; exact abs_of_nonneg (by nlinarith [hs.2])
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast show k ≤ -1 by omega
        dsimp only; rw [abs_sub_comm, cellCenter_def]; exact abs_of_nonneg (by nlinarith [hs.1])
    rw [intervalIntegral.integral_congr hsign]
    have hid : Continuous (fun x : ℝ ↦ x) := continuous_id
    split_ifs with hlt
    · have hk0 : 0 ≤ cellCenter dx k := by
        rw [cellCenter_def]; exact mul_nonneg (by exact_mod_cast hlt.le) hdx.le
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hid.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul,
        show (dx / 2 - -dx / 2) * cellCenter dx k - ((dx / 2) ^ 2 - (-dx / 2) ^ 2) / 2 =
          dx * cellCenter dx k by ring, inv_mul_cancel_left₀ hdx.ne', abs_of_nonneg hk0]
    · have hk0 : cellCenter dx k ≤ 0 := by
        have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast show k ≤ 0 by omega
        rw [cellCenter_def]; exact mul_nonpos_of_nonpos_of_nonneg hk_le hdx.le
      rw [intervalIntegral.integral_sub (hid.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul,
        show ((dx / 2) ^ 2 - (-dx / 2) ^ 2) / 2 - (dx / 2 - -dx / 2) * cellCenter dx k =
          dx * (-cellCenter dx k) by ring, inv_mul_cancel_left₀ hdx.ne', abs_of_nonpos hk0]
  rw [hsplit, cellAverageInt_quad_zero hdx k, habs, quadAbsKernel1D_def]; ring

/-- **Exact diagonal quadrature formula (Equation (3.6)) for `quadAbsKernel1D`**:
for `0 < dx` and `i = j`, the exact cell average equals `dx ^ 2 / 24 - dx / 4`. -/
theorem cellAverageInt_quadAbsKernel1D_self {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx j - s)) j =
      dx ^ 2 / 24 - dx / 4 := by
  rw [cellAverageInt_sub_center_shift _ dx j j, sub_self]
  have h1 : Continuous fun s : ℝ ↦ (cellCenter dx 0 - s) ^ 2 / 2 := by fun_prop
  have h2 : Continuous fun s : ℝ ↦ |cellCenter dx 0 - s| := by fun_prop
  have hsplit : cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx 0 - s)) 0 =
      cellAverageInt dx (fun s ↦ (cellCenter dx 0 - s) ^ 2 / 2) 0 -
        cellAverageInt dx (fun s ↦ |cellCenter dx 0 - s|) 0 := by
    simp only [cellAverageInt_def, smul_eq_mul, quadAbsKernel1D_def]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      mul_sub]
  have habs : cellAverageInt dx (fun s ↦ |cellCenter dx 0 - s|) 0 = dx / 4 := by
    rw [cellAverageInt_def, smul_eq_mul, cellCenter_zero, cellLeftEdge_def, cellRightEdge_def]
    simp only [Int.cast_zero, zero_sub, abs_neg]
    rw [show -(1 / 2 : ℝ) * dx = -dx / 2 by ring, show (0 + 1 / 2 : ℝ) * dx = dx / 2 by ring]
    have hl : ∫ t in (-dx / 2)..(0 : ℝ), |t| = dx ^ 2 / 8 := by
      rw [intervalIntegral.integral_congr (fun t ht ↦ abs_of_nonpos
          (by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.2)),
        intervalIntegral.integral_neg, integral_id]; ring
    have hr : ∫ t in (0 : ℝ)..(dx / 2), |t| = dx ^ 2 / 8 := by
      rw [intervalIntegral.integral_congr (fun t ht ↦ abs_of_nonneg
          (by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.1)), integral_id]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ |t|).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ |t|).intervalIntegrable _ _), hl, hr]
    field_simp [hdx.ne']; ring
  have hq := cellAverageInt_quad_zero hdx 0
  simp only [cellCenter_zero] at hsplit hq habs
  rw [cellCenter_zero, hsplit, hq, habs]; ring

/-- Exact difference between Equation (3.6) and the midpoint rule for `quadAbsKernel1D`. -/
theorem cellAverageInt_quadAbsKernel1D_sub_midpoint {dx : ℝ} (hdx : 0 < dx) (i j : ℤ) :
    (i ≠ j → cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx j - s)) i -
        quadAbsKernel1D (cellCenter dx (j - i)) = dx ^ 2 / 24) ∧
    (i = j → cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx j - s)) i -
        quadAbsKernel1D (cellCenter dx (j - i)) = dx ^ 2 / 24 - dx / 4) :=
  ⟨fun hij ↦ by rw [cellAverageInt_quadAbsKernel1D_of_ne hdx hij]; ring,
    fun hij ↦ by subst hij; rw [cellAverageInt_quadAbsKernel1D_self hdx i, sub_self,
      cellCenter_zero, quadAbsKernel1D_zero, sub_zero]⟩

/-- **Why `\epsilon = 0.25 (\Delta x)^2` cures the exact-quadrature boundary overshoot in
Example 7**: adding `H'(r) = (dx ^ 2 / 4) * r` to the exact Equation (3.6) weights cancels
the diagonal `-dx / 4` discrepancy, making every interior `discreteVel1D` match the midpoint
rule. -/
theorem discreteVel1D_quadAbs_exact_add_quarter_dxSq_eq_midpoint (M : ℕ) {dx : ℝ} (hdx : 0 < dx)
    (ρ : ℤ → ℝ) {j : ℤ} (hj : j ∈ Finset.Ico (-(M : ℤ)) M) :
    let Wexact : ℤ → ℝ := fun k ↦
      cellAverageInt dx (fun s ↦ quadAbsKernel1D (cellCenter dx k - s)) 0
    let Wmid : ℤ → ℝ := fun k ↦ quadAbsKernel1D (cellCenter dx k)
    discreteVel1D dx (discreteXi1D M dx Wexact (fun r ↦ (dx ^ 2 / 4) * r) 0 ρ) j =
      discreteVel1D dx (discreteXi1D M dx Wmid 0 0 ρ) j := by
  intro Wexact Wmid
  have hxi : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
      discreteXi1D M dx Wexact (fun r ↦ (dx ^ 2 / 4) * r) 0 ρ k =
        discreteXi1D M dx Wmid 0 0 ρ k + (dx ^ 3 / 24) * ∑ i ∈ Finset.Icc (-(M : ℤ)) M, ρ i := by
    intro k hk
    rw [discreteXi1D_def, discreteXi1D_def]; simp only [Pi.zero_apply, add_zero]
    have hterm : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, Wexact (k - i) * ρ i =
        (Wmid (k - i) * ρ i + (dx ^ 2 / 24) * ρ i) -
          (if i = k then (dx / 4) * ρ k else 0) := fun i _ ↦ by
      by_cases hik : i = k
      · subst hik
        have h0 : Wexact (i - i) = dx ^ 2 / 24 - dx / 4 := by
          simpa [Wexact, sub_self] using cellAverageInt_quadAbsKernel1D_self hdx 0
        have hm0 : Wmid (i - i) = 0 := by simp [Wmid]
        simp only [↓reduceIte, h0, hm0]; ring
      · have hne : (0 : ℤ) ≠ k - i := by omega
        have hk0 : Wexact (k - i) = Wmid (k - i) + dx ^ 2 / 24 := by
          simpa [Wexact, Wmid] using cellAverageInt_quadAbsKernel1D_of_ne hdx hne
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hik, hk0]; ring
    have hsplit : ∑ i ∈ Finset.Icc (-(M : ℤ)) M, Wexact (k - i) * ρ i =
        (∑ i ∈ Finset.Icc (-(M : ℤ)) M, Wmid (k - i) * ρ i) +
          (dx ^ 2 / 24) * (∑ i ∈ Finset.Icc (-(M : ℤ)) M, ρ i) - (dx / 4) * ρ k := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.Icc (-(M : ℤ)) M) k (fun _ ↦ (dx / 4) * ρ k),
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [hsplit]; ring
  rw [Finset.mem_Ico] at hj
  rw [discreteVel1D_def, discreteVel1D_def, hxi j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩),
    hxi (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  ring

end Example37

end Papers.arxiv_1402_4252
