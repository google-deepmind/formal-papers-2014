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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1411_6182.EigenvalueBounds

import all Papers.arxiv_1411_6182.Equations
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Euclidean Quadrature Curve `S₁` and Lemma 3.1 for `arXiv:1411.6182v1`

This module analyzes the Euclidean (`κ > 0`) positive symmetric solution branch $\mathcal{S}_1$
of the mean-curvature Dirichlet problem `(1.4)` on `[0, 1]` using the smooth trigonometric
quadrature substitution $u(x) = u_0 \sin(\psi(\alpha, x))$.

## Main declarations

* `euclKernel`, `euclIntegral`, `euclLam`: trig-substituted quadrature $\tilde{I}(\alpha)$ and
  eigenvalue map $\lambda(\alpha) = 4 \tilde{I}(\alpha)^2$ on $[0, 1]$.
* `euclAlpha`: smooth inverse $\lambda \mapsto \alpha(\lambda)$ on $[8B^2, \pi^2]$.
* `euclPhi`, `euclPhase`, `euclAmp`, `euclSol`: normalized phase diffeomorphism, amplitude
  $\|u_\lambda\|_\infty$, and explicit $C^2([0, 1])$ positive solution $u_\lambda$.
* `isNodalCurvatureSol_pos_one_of_pos`, `eq_euclSol_of_isNodalCurvatureSol`,
  `spectrumCurvePos_eq`: existence, uniqueness, and exact parameterization of $\mathcal{S}_1$.
* `euclSingularLimit`, `lemma_3_1`: singular limit $u_{8B^2}$ and **Lemma 3.1**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 1 (`main.tex:133-159`): $n = 1$ Euclidean problem properties `(1.5)`–`(1.8)`.
* Section 3 (`main.tex:476-494`): Lemma 3.1 (`[1, Theorem 3.2]`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### 1. Smooth Trig-Substituted Euclidean Quadrature -/

/-- Smooth trigonometric quadrature kernel `(1 - α cos² t) / √(1 - (α / 2) cos² t)`. -/
noncomputable def euclKernel (α t : ℝ) : ℝ :=
  (1 - α * (Real.cos t) ^ 2) / Real.sqrt (1 - (α / 2) * (Real.cos t) ^ 2)

/-- Reduced Euclidean quadrature integral `∫ t in 0..π/2, euclKernel α t`. -/
noncomputable def euclIntegral (α : ℝ) : ℝ := ∫ t in (0 : ℝ)..(π / 2), euclKernel α t

/-- Eigenvalue map `λ(α) = 4 * (euclIntegral α)^2` on `[0, 1]`. -/
noncomputable def euclLam (α : ℝ) : ℝ := 4 * (euclIntegral α) ^ 2

theorem euclKernel_def (α t : ℝ) : euclKernel α t =
    (1 - α * (Real.cos t) ^ 2) / Real.sqrt (1 - (α / 2) * (Real.cos t) ^ 2) := by rfl

theorem euclIntegral_def (α : ℝ) :
    euclIntegral α = ∫ t in (0 : ℝ)..(π / 2), euclKernel α t := by rfl

theorem euclLam_def (α : ℝ) : euclLam α = 4 * (euclIntegral α) ^ 2 := by rfl

private lemma eight_constB_sq_pos : 0 < 8 * constB ^ 2 :=
  mul_pos (by norm_num) (sq_pos_of_pos constB_pos)

private lemma euclKernel_rad_ge_half {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (1 / 2 : ℝ) ≤ 1 - (α / 2) * (Real.cos t) ^ 2 := by
  nlinarith [hα.1, hα.2, sq_nonneg (Real.cos t), Real.cos_sq_le_one t]

private lemma euclKernel_rad_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < 1 - (α / 2) * (Real.cos t) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (euclKernel_rad_ge_half hα t)

private lemma euclKernel_num_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 ≤ 1 - α * (Real.cos t) ^ 2 := by
  nlinarith [hα.1, hα.2, sq_nonneg (Real.cos t), Real.cos_sq_le_one t]

private lemma euclKernel_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 ≤ euclKernel α t := div_nonneg (euclKernel_num_nonneg hα t) (Real.sqrt_nonneg _)

private lemma euclKernel_abs_le_two {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ‖euclKernel α t‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (euclKernel_nonneg hα t)]
  have hden : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (α / 2) * (Real.cos t) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith [euclKernel_rad_ge_half hα t])
  rw [euclKernel, div_le_iff₀ (Real.sqrt_pos.mpr (euclKernel_rad_pos hα t))]
  nlinarith [hα.1, sq_nonneg (Real.cos t)]

private lemma euclKernel_continuous {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (euclKernel α) :=
  (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).div
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).sqrt
    fun t ↦ (Real.sqrt_pos.mpr (euclKernel_rad_pos hα t)).ne'

private lemma euclKernel_pos_of_sin_ne_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (hsin : Real.sin t ≠ 0) : 0 < euclKernel α t := by
  have hc_lt : (Real.cos t) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq t, sq_pos_of_ne_zero hsin]
  exact div_pos (by nlinarith [hα.1, hα.2, sq_nonneg (Real.cos t)])
    (Real.sqrt_pos.mpr (euclKernel_rad_pos hα t))

private lemma euclKernel_pi_sub (α t : ℝ) : euclKernel α (π - t) = euclKernel α t := by
  simp [euclKernel, Real.cos_pi_sub]

private lemma euclKernel_periodic (α : ℝ) : Function.Periodic (euclKernel α) π := fun t ↦ by
  simp [euclKernel, Real.cos_add_pi]

theorem euclIntegral_zero : euclIntegral 0 = π / 2 := by simp [euclIntegral, euclKernel]

theorem euclLam_zero : euclLam 0 = π ^ 2 := by rw [euclLam, euclIntegral_zero]; ring

private lemma integrable_sq_div_sqrt_one_sub_pow4 :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ 2 / Real.sqrt (1 - θ ^ 4)) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    simpa [sub_zero] using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := (-1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1 |>.symm
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ ^ 2 / Real.sqrt ((1 + θ) * (1 + θ ^ 2)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_pow 2).div (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦
      (Real.sqrt_pos.mpr (mul_pos (by linarith [hθ.1]) (by positivity))).ne'
  have hmul := hrpow.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul ⊢
  refine hmul.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have h1m : 0 ≤ 1 - θ := by linarith [hθ.2]
  dsimp only
  rw [show 1 - θ ^ 4 = (1 - θ) * ((1 + θ) * (1 + θ ^ 2)) by ring, Real.sqrt_mul h1m,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1m, ← Real.sqrt_eq_rpow]
  ring

theorem euclIntegral_one : euclIntegral 1 = Real.sqrt 2 * constB := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ 2 / Real.sqrt (1 - θ ^ 4)
  let g : ℝ → ℝ := fun θ ↦ Real.sqrt 2 * f θ
  have hsub_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(Real.arcsin r), euclKernel 1 t =
        Real.sqrt 2 * ∫ θ in (0 : ℝ)..r, f θ := fun r hr ↦ by
    have harc_pos : 0 < Real.arcsin r := Real.arcsin_pos.mpr hr.1
    have harc_lt : Real.arcsin r < π / 2 := Real.arcsin_lt_pi_div_two.mpr hr.2
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.arcsin r)
      (f := Real.sin) (f' := Real.cos) (g := g)
      (fun t _ ↦ Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn ?_
    · rw [Real.sin_zero, Real.sin_arcsin (by linarith [hr.1]) hr.2.le] at hcomp
      have hint_eq : ∫ t in (0 : ℝ)..(Real.arcsin r), euclKernel 1 t =
          ∫ t in (0 : ℝ)..(Real.arcsin r), (g ∘ Real.sin) t * Real.cos t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le harc_pos.le] at ht
        have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1],
          ht.2.trans_lt harc_lt⟩
        have h1 := Real.sin_sq_add_cos_sq t
        dsimp only [Function.comp_def, g, f]
        rw [euclKernel, show 1 - 1 * Real.cos t ^ 2 = Real.sin t ^ 2 by linarith,
          show 1 - (1 / 2 : ℝ) * Real.cos t ^ 2 = (1 + Real.sin t ^ 2) / 2 by linarith,
          Real.sqrt_div (by positivity),
          show 1 - Real.sin t ^ 4 = Real.cos t ^ 2 * (1 + Real.sin t ^ 2) by
            nlinarith [sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)],
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_pos.le]
        field_simp [hcos_pos.ne', (Real.sqrt_pos.mpr (by positivity :
          0 < 1 + Real.sin t ^ 2)).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [hint_eq, hcomp]; simp only [g, intervalIntegral.integral_const_mul]
    · rw [Set.uIcc_of_le harc_pos.le]
      refine ContinuousOn.mono (s := Set.Ioo (-1 : ℝ) 1) ?_ (fun θ hθ ↦ ?_)
      · refine continuousOn_const.mul ((continuousOn_pow 2).div
          (continuousOn_const.sub (continuousOn_pow 4)).sqrt fun θ hθ ↦ ?_)
        have hpos : 0 < (1 - θ ^ 2) * (1 + θ ^ 2) :=
          mul_pos (by nlinarith [hθ.1, hθ.2]) (by positivity)
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
      · rcases hθ with ⟨t, ht, rfl⟩
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
          (ht.2.trans (by linarith [Real.pi_pos]))
        have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, ht.1]) harc_lt.le ht.2
        rw [Real.sin_arcsin (by linarith [hr.1]) hr.2.le] at hsin_le
        exact ⟨by linarith, hsin_le.trans_lt hr.2⟩
  have hlhs : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..(Real.arcsin r), euclKernel 1 t)
      (𝓝[<] (1 : ℝ)) (𝓝 (euclIntegral 1)) := by
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (euclKernel_continuous ⟨zero_le_one, le_rfl⟩).intervalIntegrable a b) 0
    exact (by rw [euclIntegral, ← Real.arcsin_one]; exact
      (hprim.comp Real.continuous_arcsin).continuousAt.tendsto : Tendsto (fun r ↦
        ∫ t in (0 : ℝ)..(Real.arcsin r), euclKernel 1 t) (𝓝 (1 : ℝ))
          (𝓝 (euclIntegral 1))).mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun r ↦ Real.sqrt 2 * ∫ θ in (0 : ℝ)..r, f θ)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 2 * constB)) := by
    have hf_on : IntegrableOn f (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact integrable_sq_div_sqrt_one_sub_pow4
    rw [constB_eq_integral_sq_div]
    exact ((continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval hf_on)).continuousWithinAt
      (right_mem_uIcc (a := (0 : ℝ)) (b := 1))).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        rw [Set.uIcc_of_le zero_le_one]
        exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  exact tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hsub_eq)

theorem euclLam_one : euclLam 1 = 8 * constB ^ 2 := by
  rw [euclLam, euclIntegral_one, mul_pow, Real.sq_sqrt zero_le_two]; ring

private lemma euclPrimitive_continuousOn (φ : ℝ) :
    ContinuousOn (fun α ↦ ∫ t in (0 : ℝ)..φ, euclKernel α t) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ (2 : ℝ))
    (fun α ↦ (euclKernel_continuous α.2).aestronglyMeasurable)
    (fun α ↦ Eventually.of_forall fun t _ ↦ euclKernel_abs_le_two α.2 t)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦ Continuous.div
      (continuous_const.sub (continuous_subtype_val.mul continuous_const))
      ((continuous_const.sub ((continuous_subtype_val.div_const 2).mul continuous_const)).sqrt)
      fun α ↦ (Real.sqrt_pos.mpr (euclKernel_rad_pos α.2 t)).ne')

theorem euclIntegral_continuousOn : ContinuousOn euclIntegral (Set.Icc 0 1) :=
  euclPrimitive_continuousOn (π / 2)

theorem euclLam_continuousOn : ContinuousOn euclLam (Set.Icc 0 1) :=
  continuousOn_const.mul (euclIntegral_continuousOn.pow 2)

private lemma sqrt_ratio_strictMono {a₂ a₁ : ℝ} (ha₂ : 0 ≤ a₂) (ha : a₂ < a₁) :
    a₂ / Real.sqrt (1 + a₂) < a₁ / Real.sqrt (1 + a₁) := by
  have ha₁ : 0 < a₁ := ha₂.trans_lt ha
  have h1 : 0 < 1 + a₂ := by linarith
  have h2 : 0 < 1 + a₁ := by linarith
  have hnum_pos : 0 < a₁ ^ 2 * (1 + a₂) - a₂ ^ 2 * (1 + a₁) := by
    rw [show a₁ ^ 2 * (1 + a₂) - a₂ ^ 2 * (1 + a₁) = (a₁ - a₂) * (a₁ + a₂ + a₁ * a₂) by ring]
    exact mul_pos (sub_pos.mpr ha) (by nlinarith [mul_nonneg ha₁.le ha₂])
  have hsq_lt : (a₂ / Real.sqrt (1 + a₂)) ^ 2 < (a₁ / Real.sqrt (1 + a₁)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, div_lt_div_iff₀ h1 h2]; linarith
  by_contra hle
  linarith [pow_le_pow_left₀ (div_pos ha₁ (Real.sqrt_pos.mpr h2)).le (not_lt.mp hle) 2]

private lemma euclKernel_eq_sqrt_two_mul {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    euclKernel α t = Real.sqrt 2 * ((1 - α * (Real.cos t) ^ 2) /
      Real.sqrt (1 + (1 - α * (Real.cos t) ^ 2))) := by
  rw [euclKernel, show 1 - (α / 2) * (Real.cos t) ^ 2 = (1 + (1 - α * (Real.cos t) ^ 2)) / 2 by
    ring, Real.sqrt_div (by linarith [euclKernel_num_nonneg hα t]), div_div_eq_mul_div,
    mul_comm _ (Real.sqrt 2), mul_div_assoc']

theorem euclIntegral_strictAntiOn : StrictAntiOn euclIntegral (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hdiff_nn : ∀ t : ℝ, 0 ≤ euclKernel α₁ t - euclKernel α₂ t := fun t ↦ by
    rcases eq_or_lt_of_le (sq_nonneg (Real.cos t)) with hc0 | hc_pos
    · simp [euclKernel, hc0.symm]
    · rw [euclKernel_eq_sqrt_two_mul hα₁ t, euclKernel_eq_sqrt_two_mul hα₂ t]
      nlinarith [sqrt_ratio_strictMono (euclKernel_num_nonneg hα₂ t)
        (by nlinarith : 1 - α₂ * Real.cos t ^ 2 < 1 - α₁ * Real.cos t ^ 2), Real.sqrt_nonneg 2]
  have hstrict : 0 < euclKernel α₁ (π / 4) - euclKernel α₂ (π / 4) := by
    have hcos_pos : 0 < (Real.cos (π / 4)) ^ 2 := by rw [Real.cos_pi_div_four]; norm_num
    rw [euclKernel_eq_sqrt_two_mul hα₁ (π / 4), euclKernel_eq_sqrt_two_mul hα₂ (π / 4)]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (sqrt_ratio_strictMono
      (euclKernel_num_nonneg hα₂ (π / 4)) (by nlinarith)) (Real.sqrt_pos.mpr zero_lt_two))
  have hpos_int : 0 < ∫ t in (0 : ℝ)..(π / 2), (euclKernel α₁ t - euclKernel α₂ t) :=
    intervalIntegral.integral_pos (by positivity)
      ((euclKernel_continuous hα₁).sub (euclKernel_continuous hα₂)).continuousOn
      (fun t _ ↦ hdiff_nn t) ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, hstrict⟩
  have hsub := intervalIntegral.integral_sub
    ((euclKernel_continuous hα₁).intervalIntegrable (μ := volume) 0 (π / 2))
    ((euclKernel_continuous hα₂).intervalIntegrable (μ := volume) 0 (π / 2))
  change _ = euclIntegral α₁ - euclIntegral α₂ at hsub; linarith

theorem euclIntegral_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 < euclIntegral α :=
  have h1 : 0 < euclIntegral 1 :=
    euclIntegral_one ▸ mul_pos (Real.sqrt_pos.mpr zero_lt_two) constB_pos
  (eq_or_lt_of_le hα.2).elim (fun h ↦ h ▸ h1)
    (fun hlt ↦ h1.trans (euclIntegral_strictAntiOn hα ⟨zero_le_one, le_rfl⟩ hlt))

theorem euclLam_strictAntiOn : StrictAntiOn euclLam (Set.Icc 0 1) := fun _ hα₁ _ hα₂ hlt ↦ by
  have h1 := euclIntegral_strictAntiOn hα₁ hα₂ hlt
  have h2 := euclIntegral_pos hα₂; have h3 := euclIntegral_pos hα₁
  dsimp [euclLam]; nlinarith

private noncomputable def euclKernelDeriv (α t : ℝ) : ℝ :=
  -(Real.cos t) ^ 2 * (3 - α * (Real.cos t) ^ 2) /
    (4 * (1 - (α / 2) * (Real.cos t) ^ 2) * Real.sqrt (1 - (α / 2) * (Real.cos t) ^ 2))

private lemma euclKernelDeriv_continuous {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (euclKernelDeriv α) :=
  ((Real.continuous_cos.pow 2).neg.mul
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))).div
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.pow 2)))).mul
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).sqrt)
    fun t ↦ (mul_pos (mul_pos (by norm_num) (euclKernel_rad_pos hα t))
      (Real.sqrt_pos.mpr (euclKernel_rad_pos hα t))).ne'

private lemma hasDerivAt_euclKernel {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (euclKernel · t) (euclKernelDeriv α t) α := by
  let c : ℝ := (Real.cos t) ^ 2
  have hnum : HasDerivAt (fun a : ℝ ↦ 1 - a * c) (-c) α := by
    simpa using ((hasDerivAt_id' α).mul_const c).const_sub 1
  have hrad : HasDerivAt (fun a : ℝ ↦ 1 - (a / 2) * c) (-c / 2) α :=
    (((hasDerivAt_id' α).div_const 2).mul_const c).const_sub 1 |>.congr_deriv (by ring)
  have hr_pos := euclKernel_rad_pos hα t
  set r : ℝ := Real.sqrt (1 - (α / 2) * c)
  have hr_sq : r ^ 2 = 1 - (α / 2) * c := Real.sq_sqrt hr_pos.le
  have hrne : r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  have hsqrt : HasDerivAt (fun a : ℝ ↦ Real.sqrt (1 - (a / 2) * c)) ((-c / 2) / (2 * r)) α :=
    (HasDerivAt.sqrt hrad hr_pos.ne').congr_deriv (by ring)
  refine (hnum.div hsqrt hrne).congr_deriv ?_
  change (-c * r - (1 - α * c) * ((-c / 2) / (2 * r))) / r ^ 2 =
    -c * (3 - α * c) / (4 * (1 - (α / 2) * c) * r)
  rw [← hr_sq]; field_simp [hrne]; rw [hr_sq]; ring

theorem euclIntegral_hasDerivAt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d < 0, HasDerivAt euclIntegral d α := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (π / 2))
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα
  have hs : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 α := isOpen_Ioo.mem_nhds hα
  have h_bound : ∀ᵐ t ∂μ, ∀ a ∈ Set.Ioo (0 : ℝ) 1, ‖euclKernelDeriv a t‖ ≤ 3 :=
    ae_of_all _ fun t a ha ↦ by
      have hrad_ge := euclKernel_rad_ge_half (Set.Ioo_subset_Icc_self ha) t
      have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (a / 2) * (Real.cos t) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hden_ge : 1 ≤ 4 * (1 - (a / 2) * (Real.cos t) ^ 2) *
          Real.sqrt (1 - (a / 2) * (Real.cos t) ^ 2) := by nlinarith
      have h3_nn : 0 ≤ 3 - a * (Real.cos t) ^ 2 := by nlinarith [ha.1, ha.2, Real.cos_sq_le_one t]
      have hnum_le : (Real.cos t) ^ 2 * (3 - a * (Real.cos t) ^ 2) ≤ 3 := by
        nlinarith [ha.1, sq_nonneg (Real.cos t), Real.cos_sq_le_one t]
      rw [euclKernelDeriv, neg_mul, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) h3_nn), abs_of_pos (by linarith)]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs fun a ha ↦
      (euclKernel_continuous (Set.Ioo_subset_Icc_self ha)).aestronglyMeasurable)
    ((euclKernel_continuous hα_icc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (euclKernelDeriv_continuous hα_icc).aestronglyMeasurable h_bound
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun t a ha ↦ hasDerivAt_euclKernel (Set.Ioo_subset_Icc_self ha) t)).2
  have heq_fn : (fun a ↦ ∫ t, euclKernel a t ∂μ) = euclIntegral := by
    ext a; simp only [euclIntegral, μ]; rw [intervalIntegral.integral_of_le (by positivity)]
  let d : ℝ := ∫ t in (0 : ℝ)..(π / 2), euclKernelDeriv α t
  have hd_eq : ∫ t, euclKernelDeriv α t ∂μ = d := by
    dsimp only [d, μ]; rw [intervalIntegral.integral_of_le (by positivity)]
  rw [heq_fn, hd_eq] at hmain
  have hd_neg : d < 0 := by
    have hneg : ∀ t, 0 ≤ -euclKernelDeriv α t := fun t ↦ by
      have hrad := euclKernel_rad_pos hα_icc t
      have h3_nn : 0 ≤ 3 - α * (Real.cos t) ^ 2 := by nlinarith [hα.1, hα.2, Real.cos_sq_le_one t]
      rw [euclKernelDeriv, neg_mul, neg_div, neg_neg]
      exact div_nonneg (mul_nonneg (sq_nonneg _) h3_nn) (by positivity)
    have hpos : 0 < ∫ t in (0 : ℝ)..(π / 2), -euclKernelDeriv α t := by
      refine intervalIntegral.integral_pos (by positivity)
        (euclKernelDeriv_continuous hα_icc).neg.continuousOn (fun t _ ↦ hneg t)
        ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hcos_pos : 0 < (Real.cos (π / 4)) ^ 2 := by rw [Real.cos_pi_div_four]; norm_num
      have hrad := euclKernel_rad_pos hα_icc (π / 4)
      have h3_pos : 0 < 3 - α * (Real.cos (π / 4)) ^ 2 := by
        nlinarith [hα.1, hα.2, Real.cos_sq_le_one (π / 4)]
      rw [euclKernelDeriv, neg_mul, neg_div, neg_neg]
      exact div_pos (mul_pos hcos_pos h3_pos) (by positivity)
    rw [intervalIntegral.integral_neg] at hpos; linarith
  exact ⟨d, hd_neg, hmain⟩

theorem euclLam_hasDerivAt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d < 0, HasDerivAt euclLam d α := by
  obtain ⟨d, hd_neg, hd⟩ := euclIntegral_hasDerivAt hα
  have hI_pos := euclIntegral_pos (Set.Ioo_subset_Icc_self hα)
  refine ⟨4 * (2 * euclIntegral α * d), by nlinarith, ((hd.pow 2).const_mul 4).congr_deriv ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]

theorem euclLam_image_Icc :
    euclLam '' Set.Icc (0 : ℝ) 1 = Set.Icc (8 * constB ^ 2) (π ^ 2) := by
  have h := euclLam_continuousOn.image_Icc_of_antitoneOn
    zero_le_one euclLam_strictAntiOn.antitoneOn
  rwa [euclLam_zero, euclLam_one] at h

theorem euclLam_image_Ioo :
    euclLam '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (8 * constB ^ 2) (π ^ 2) := by
  have h := euclLam_continuousOn.image_Ioo_of_strictAntiOn zero_le_one euclLam_strictAntiOn
  rwa [euclLam_zero, euclLam_one] at h

/-! ### 2. Quadrature Inversion `euclAlpha` -/

/-- Inverse parameter map `λ ↦ α(λ)` on `[8 B², π²]` satisfying `euclLam (euclAlpha λ) = λ`. -/
noncomputable def euclAlpha (lam : ℝ) : ℝ :=
  sSup {α ∈ Set.Icc (0 : ℝ) 1 | lam ≤ euclLam α}

private lemma euclAlpha_set_eq_Icc {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1) :
    {α ∈ Set.Icc (0 : ℝ) 1 | euclLam α₀ ≤ euclLam α} = Set.Icc 0 α₀ := by
  ext α; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨hα, hle⟩ ↦ ⟨hα.1, ?_⟩, fun ⟨h0, hα⟩ ↦
    ⟨⟨h0, hα.trans hα₀.2⟩, euclLam_strictAntiOn.antitoneOn ⟨h0, hα.trans hα₀.2⟩ hα₀ hα⟩⟩
  by_contra hgt; exact absurd hle (not_le.mpr (euclLam_strictAntiOn hα₀ hα (not_le.mp hgt)))

theorem euclAlpha_euclLam {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    euclAlpha (euclLam α) = α := by rw [euclAlpha, euclAlpha_set_eq_Icc hα]; exact csSup_Icc hα.1

theorem euclLam_euclAlpha {lam : ℝ} (hlam : lam ∈ Set.Icc (8 * constB ^ 2) (π ^ 2)) :
    euclLam (euclAlpha lam) = lam := by
  rw [← euclLam_image_Icc] at hlam; obtain ⟨α, hα, rfl⟩ := hlam; rw [euclAlpha_euclLam hα]

theorem euclAlpha_mem_Icc {lam : ℝ} (hlam : lam ∈ Set.Icc (8 * constB ^ 2) (π ^ 2)) :
    euclAlpha lam ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← euclLam_image_Icc] at hlam; obtain ⟨α, hα, rfl⟩ := hlam; rwa [euclAlpha_euclLam hα]

theorem euclAlpha_mem_Ioo {lam : ℝ} (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    euclAlpha lam ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [← euclLam_image_Ioo] at hlam
  obtain ⟨α, hα, rfl⟩ := hlam; rwa [euclAlpha_euclLam (Set.Ioo_subset_Icc_self hα)]

theorem euclAlpha_eight_constB_sq : euclAlpha (8 * constB ^ 2) = 1 := by
  rw [← euclLam_one, euclAlpha_euclLam ⟨zero_le_one, le_rfl⟩]

theorem euclAlpha_pi_sq : euclAlpha (π ^ 2) = 0 := by
  rw [← euclLam_zero, euclAlpha_euclLam ⟨le_rfl, zero_le_one⟩]

theorem euclAlpha_strictAntiOn : StrictAntiOn euclAlpha (Set.Icc (8 * constB ^ 2) (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; by_contra hle
  have heq := euclLam_strictAntiOn.antitoneOn
    (euclAlpha_mem_Icc hlam₁) (euclAlpha_mem_Icc hlam₂) (not_lt.mp hle)
  rw [euclLam_euclAlpha hlam₁, euclLam_euclAlpha hlam₂] at heq; linarith

theorem euclAlpha_continuousOn : ContinuousOn euclAlpha (Set.Icc (8 * constB ^ 2) (π ^ 2)) := by
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (8 * constB ^ 2) (π ^ 2) :=
    { toFun := fun α ↦ ⟨euclLam α.1, euclLam_image_Icc ▸ ⟨α.1, α.2, rfl⟩⟩
      invFun := fun lam ↦ ⟨euclAlpha lam.1, euclAlpha_mem_Icc lam.2⟩
      left_inv := fun α ↦ Subtype.ext (euclAlpha_euclLam α.2)
      right_inv := fun lam ↦ Subtype.ext (euclLam_euclAlpha lam.2) }
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h := Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuousOn_iff_continuous_domRestrict.mp euclLam_continuousOn).subtype_mk _)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp h.continuous_symm)

theorem euclAlpha_hasDerivAt {lam : ℝ} (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    ∃ d < 0, HasDerivAt euclAlpha d lam := by
  obtain ⟨d, hd_neg, hd⟩ := euclLam_hasDerivAt (euclAlpha_mem_Ioo hlam)
  have hev : ∀ᶠ y in 𝓝 lam, euclLam (euclAlpha y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hlam) fun _ hy ↦
      euclLam_euclAlpha (Set.Ioo_subset_Icc_self hy)
  exact ⟨d⁻¹, inv_neg''.mpr hd_neg,
    hd.of_local_left_inverse (euclAlpha_continuousOn.continuousAt
      (Icc_mem_nhds hlam.1 hlam.2)) hd_neg.ne hev⟩

theorem euclAlpha_differentiableOn :
    DifferentiableOn ℝ euclAlpha (Set.Ioo (8 * constB ^ 2) (π ^ 2)) := fun _ hlam ↦
  (euclAlpha_hasDerivAt hlam).choose_spec.2.differentiableAt.differentiableWithinAt

theorem tendsto_euclAlpha_at_eight_constB_sq :
    Tendsto euclAlpha (𝓝[>] (8 * constB ^ 2)) (𝓝 1) :=
  euclAlpha_eight_constB_sq ▸ (euclAlpha_continuousOn (8 * constB ^ 2)
    ⟨le_rfl, eight_constB_sq_lt_pi_sq.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq)
        Set.Ioo_subset_Icc_self)))

theorem tendsto_euclAlpha_at_pi_sq : Tendsto euclAlpha (𝓝[<] (π ^ 2)) (𝓝 0) :=
  euclAlpha_pi_sq ▸ (euclAlpha_continuousOn (π ^ 2)
    ⟨eight_constB_sq_lt_pi_sq.le, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT eight_constB_sq_lt_pi_sq)
        Set.Ioo_subset_Icc_self)))

/-! ### 3. Phase Diffeomorphism `euclPhi` and Inverse `euclPhase` -/

/-- Normalized angular phase map `Φ(α, φ) = (2 * euclIntegral α)⁻¹ * ∫₀^φ euclKernel α t dt`. -/
noncomputable def euclPhi (α φ : ℝ) : ℝ :=
  (2 * euclIntegral α)⁻¹ * ∫ t in (0 : ℝ)..φ, euclKernel α t

/-- Inverse phase map `x ↦ ψ(α, x)` solving `euclPhi α (euclPhase α x) = x`. -/
noncomputable def euclPhase (α x : ℝ) : ℝ := sSup {φ : ℝ | euclPhi α φ ≤ x}

@[simp] theorem euclPhi_zero (α : ℝ) : euclPhi α 0 = 0 := by simp [euclPhi]

theorem euclPhi_half_pi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : euclPhi α (π / 2) = 1 / 2 := by
  rw [euclPhi]; change (2 * euclIntegral α)⁻¹ * euclIntegral α = 1 / 2
  field_simp [(euclIntegral_pos hα).ne']

private lemma euclIntegral_zero_pi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..π, euclKernel α t = 2 * euclIntegral α := by
  have hcont := euclKernel_continuous hα
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (π / 2))
    (hcont.intervalIntegrable (μ := volume) (π / 2) π)
  have hsub := intervalIntegral.integral_comp_sub_left (f := euclKernel α) (a := π / 2) (b := π) π
  simp only [euclKernel_pi_sub, sub_self, show π - π / 2 = π / 2 by ring] at hsub
  change euclIntegral α + ∫ t in (π / 2)..π, euclKernel α t = _ at hadd
  rw [← hadd, hsub]; change euclIntegral α + euclIntegral α = 2 * euclIntegral α; ring

theorem euclPhi_pi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : euclPhi α π = 1 := by
  rw [euclPhi, euclIntegral_zero_pi hα]; field_simp [(euclIntegral_pos hα).ne']

theorem euclPhi_pi_sub {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    euclPhi α (π - φ) = 1 - euclPhi α φ := by
  have hcont := euclKernel_continuous hα
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (π - φ))
    (hcont.intervalIntegrable (μ := volume) (π - φ) π)
  have htail := intervalIntegral.integral_comp_sub_left (f := euclKernel α)
    (a := π - φ) (b := π) π
  simp only [euclKernel_pi_sub, sub_self, sub_sub_cancel] at htail
  rw [htail, euclIntegral_zero_pi hα] at hadd
  rw [euclPhi, euclPhi, show ∫ t in (0 : ℝ)..(π - φ), euclKernel α t =
    2 * euclIntegral α - ∫ t in (0 : ℝ)..φ, euclKernel α t by linarith]
  field_simp [(euclIntegral_pos hα).ne']

private lemma euclPhi_zsmul_pi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℤ) :
    euclPhi α ((n : ℝ) * π) = n := by
  have hp := (euclKernel_periodic α).intervalIntegral_add_zsmul_eq n 0
    (fun t₁ t₂ ↦ (euclKernel_continuous hα).intervalIntegrable t₁ t₂)
  simp only [zero_add, zsmul_eq_mul] at hp
  rw [euclPhi, hp, euclIntegral_zero_pi hα]; field_simp [(euclIntegral_pos hα).ne']

theorem euclPhi_hasDerivAt {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (euclPhi α) ((2 * euclIntegral α)⁻¹ * euclKernel α φ) φ :=
  (intervalIntegral.integral_hasDerivAt_right
    ((euclKernel_continuous hα).intervalIntegrable 0 φ)
    ((euclKernel_continuous hα).stronglyMeasurableAtFilter _ _)
    (euclKernel_continuous hα).continuousAt).const_mul (2 * euclIntegral α)⁻¹

theorem euclPhi_continuous {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Continuous (euclPhi α) :=
  continuous_iff_continuousAt.mpr fun φ ↦ (euclPhi_hasDerivAt hα φ).continuousAt

theorem euclPhi_strictMono {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : StrictMono (euclPhi α) := by
  intro φ₁ φ₂ hlt
  have hcont := euclKernel_continuous hα
  let δ : ℝ := min ((φ₂ - φ₁) / 4) (π / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_lt_pi : δ < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hs : ∃ s ∈ Set.Icc φ₁ φ₂, Real.sin s ≠ 0 := by
    by_cases h1 : Real.sin (φ₁ + δ) ≠ 0
    · exact ⟨φ₁ + δ, ⟨by linarith, by linarith [min_le_left ((φ₂ - φ₁) / 4) (π / 4)]⟩, h1⟩
    · refine ⟨φ₁ + 2 * δ, ⟨by linarith, by linarith [min_le_left ((φ₂ - φ₁) / 4) (π / 4)]⟩, ?_⟩
      intro h2; obtain ⟨k₀, hk₀⟩ := Real.sin_eq_zero_iff.mp (not_not.mp h1)
      obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.mp h2
      have hdiff : ((k₁ - k₀ : ℤ) : ℝ) * π = δ := by push_cast; linarith
      have hgt0 : (0 : ℤ) < k₁ - k₀ := by
        by_contra hle; have hle' : ((k₁ - k₀ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle
        linarith [mul_nonpos_of_nonpos_of_nonneg hle' Real.pi_pos.le]
      linarith [le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast hgt0 : (1 : ℝ) ≤ k₁ - k₀)]
  obtain ⟨s, hs_icc, hs_sin⟩ := hs
  have hpos_int : 0 < ∫ t in φ₁..φ₂, euclKernel α t :=
    intervalIntegral.integral_pos hlt hcont.continuousOn (fun t _ ↦ euclKernel_nonneg hα t)
      ⟨s, hs_icc, euclKernel_pos_of_sin_ne_zero hα hs_sin⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 φ₁) (hcont.intervalIntegrable (μ := volume) φ₁ φ₂)
  have hsub : euclPhi α φ₂ - euclPhi α φ₁ =
      (2 * euclIntegral α)⁻¹ * ∫ t in φ₁..φ₂, euclKernel α t := by
    rw [euclPhi, euclPhi, ← mul_sub, ← hadd]; ring
  linarith [mul_pos (inv_pos.mpr (by linarith [euclIntegral_pos hα] :
    0 < 2 * euclIntegral α)) hpos_int]

theorem euclPhi_surjective {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Function.Surjective (euclPhi α) := fun x ↦ by
  let n : ℤ := ⌊x⌋
  have hord : (n : ℝ) * π ≤ ((n + 1 : ℤ) : ℝ) * π := by push_cast; nlinarith [Real.pi_pos]
  have hx_mem : x ∈ Set.Icc (euclPhi α ((n : ℝ) * π)) (euclPhi α (((n + 1 : ℤ) : ℝ) * π)) := by
    rw [euclPhi_zsmul_pi hα n, euclPhi_zsmul_pi hα (n + 1)]
    exact ⟨Int.floor_le x, by push_cast; linarith [Int.lt_floor_add_one x]⟩
  obtain ⟨φ, _, hφ⟩ := intermediate_value_Icc hord (euclPhi_continuous hα).continuousOn hx_mem
  exact ⟨φ, hφ⟩

theorem euclPhase_euclPhi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    euclPhase α (euclPhi α φ) = φ := by
  have heq : {t : ℝ | euclPhi α t ≤ euclPhi α φ} = Set.Iic φ := by
    ext t; exact (euclPhi_strictMono hα).le_iff_le
  rw [euclPhase, heq]; exact csSup_Iic

theorem euclPhi_euclPhase {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    euclPhi α (euclPhase α x) = x := by
  obtain ⟨φ, rfl⟩ := euclPhi_surjective hα x; rw [euclPhase_euclPhi hα]

theorem euclPhase_strictMono {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : StrictMono (euclPhase α) := by
  intro x₁ x₂ hlt; by_contra hle
  have h1 := (euclPhi_strictMono hα).monotone (not_lt.mp hle)
  rw [euclPhi_euclPhase hα x₁, euclPhi_euclPhase hα x₂] at h1; linarith

theorem euclPhase_continuous {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Continuous (euclPhase α) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_order.2
    ⟨fun a ha ↦ Filter.eventually_of_mem (Ioi_mem_nhds (by
       simpa [euclPhi_euclPhase hα] using euclPhi_strictMono hα ha))
       fun _ hy ↦ (euclPhi_strictMono hα).lt_iff_lt.mp (by rwa [euclPhi_euclPhase hα]),
     fun b hb ↦ Filter.eventually_of_mem (Iio_mem_nhds (by
       simpa [euclPhi_euclPhase hα] using euclPhi_strictMono hα hb))
       fun _ hy ↦ (euclPhi_strictMono hα).lt_iff_lt.mp (by rwa [euclPhi_euclPhase hα])⟩

@[simp] theorem euclPhase_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : euclPhase α 0 = 0 := by
  conv_lhs => rw [← euclPhi_zero α]; exact euclPhase_euclPhi hα 0

theorem euclPhase_half {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : euclPhase α (1 / 2) = π / 2 := by
  rw [← euclPhi_half_pi hα, euclPhase_euclPhi hα]

theorem euclPhase_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : euclPhase α 1 = π := by
  rw [← euclPhi_pi hα, euclPhase_euclPhi hα]

theorem euclPhase_one_sub {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    euclPhase α (1 - x) = π - euclPhase α x := by
  apply (euclPhi_strictMono hα).injective
  rw [euclPhi_euclPhase hα, euclPhi_pi_sub hα, euclPhi_euclPhase hα]

theorem euclPhase_mem_Ioo {α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    euclPhase α x ∈ Set.Ioo 0 π := by
  rw [← euclPhase_zero hα, ← euclPhase_one hα]
  exact ⟨euclPhase_strictMono hα hx.1, euclPhase_strictMono hα hx.2⟩

theorem euclPhase_hasDerivAt {α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hk : euclKernel α (euclPhase α x) ≠ 0) :
    HasDerivAt (euclPhase α) (2 * euclIntegral α / euclKernel α (euclPhase α x)) x := by
  have hne := mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (euclIntegral_pos hα).ne')) hk
  refine ((euclPhi_hasDerivAt hα (euclPhase α x)).of_local_left_inverse
    (euclPhase_continuous hα).continuousAt hne
    (Eventually.of_forall fun y ↦ euclPhi_euclPhase hα y)).congr_deriv ?_
  rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

private lemma tendsto_euclPhase_at_one (x : ℝ) :
    Tendsto (fun α ↦ euclPhase α x) (𝓝[Set.Icc 0 1] 1) (𝓝 (euclPhase 1 x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let φ₁ := euclPhase 1 x; have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hlt_l : euclPhi 1 (φ₁ - ε) < x := by
    rw [← euclPhi_euclPhase h1 x]; exact euclPhi_strictMono h1 (show φ₁ - ε < φ₁ by linarith)
  have hlt_r : x < euclPhi 1 (φ₁ + ε) := by
    rw [← euclPhi_euclPhase h1 x]; exact euclPhi_strictMono h1 (show φ₁ < φ₁ + ε by linarith)
  have hcont : ∀ φ : ℝ, ContinuousWithinAt (fun α ↦ euclPhi α φ) (Set.Icc 0 1) 1 := fun φ ↦
    ((euclIntegral_continuousOn 1 h1).const_mul 2 |>.inv₀
      (mul_ne_zero two_ne_zero (euclIntegral_pos h1).ne')).mul
      (euclPrimitive_continuousOn φ 1 h1)
  filter_upwards [self_mem_nhdsWithin,
    (hcont (φ₁ - ε)).tendsto.eventually (gt_mem_nhds hlt_l),
    (hcont (φ₁ + ε)).tendsto.eventually (lt_mem_nhds hlt_r)] with α hα hfl hfr
  rw [Real.dist_eq, abs_lt]
  have hl : φ₁ - ε < euclPhase α x :=
    (euclPhi_strictMono hα).lt_iff_lt.mp (by rw [euclPhi_euclPhase hα]; exact hfl)
  have hr : euclPhase α x < φ₁ + ε :=
    (euclPhi_strictMono hα).lt_iff_lt.mp (by rw [euclPhi_euclPhase hα]; exact hfr)
  change -ε < euclPhase α x - φ₁ ∧ euclPhase α x - φ₁ < ε
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Solution Construction, Properties, and Uniqueness (`euclSol`) -/

/-- Amplitude `‖u_λ‖_∞ = √(2 α(λ) / (κ λ))` of the unique `S⁺₁`-solution of `(1.4)`. -/
noncomputable def euclAmp (κ lam : ℝ) : ℝ := Real.sqrt (2 * euclAlpha lam / (κ * lam))

private lemma euclAmp_one_eq {κ : ℝ} (hκ : 0 < κ) :
    Real.sqrt (2 * 1 / (κ * (8 * constB ^ 2))) = 1 / (2 * constB * Real.sqrt κ) := by
  rw [show 2 * 1 / (κ * (8 * constB ^ 2)) = (1 / (2 * constB * Real.sqrt κ)) ^ 2 by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hκ.le]
      field_simp [constB_pos.ne', hκ.ne']; ring,
    Real.sqrt_sq (by have := constB_pos; positivity)]

private noncomputable def euclJet (κ α : ℝ) : ℕ → ℝ → ℝ
  | 0, x => Real.sqrt (2 * α / (κ * euclLam α)) * Real.sin (euclPhase α x)
  | 1, x =>
      Real.sqrt (2 * α / (κ * euclLam α)) * (2 * euclIntegral α) * Real.cos (euclPhase α x) *
        Real.sqrt (1 - (α / 2) * (Real.cos (euclPhase α x)) ^ 2) /
        (1 - α * (Real.cos (euclPhase α x)) ^ 2)
  | 2, x => -(euclLam α * Real.sqrt (2 * α / (κ * euclLam α)) * Real.sin (euclPhase α x)) /
      (1 - α * (Real.cos (euclPhase α x)) ^ 2) ^ 3
  | _ + 3, _ => 0

private lemma euclJet_continuousAt {κ α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hd : 1 - α * (Real.cos (euclPhase α x)) ^ 2 ≠ 0) (j : ℕ) :
    ContinuousAt (euclJet κ α j) x := by
  have hψ := euclPhase_continuous hα
  rcases j with _ | _ | _ | j
  · exact (continuous_const.mul (Real.continuous_sin.comp hψ)).continuousAt
  · exact ((continuous_const.mul (Real.continuous_cos.comp hψ)).mul
      (continuous_const.sub (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).sqrt).continuousAt.div
      (continuous_const.sub (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).continuousAt hd
  · exact (continuous_const.mul (Real.continuous_sin.comp hψ)).neg.continuousAt.div
      ((continuous_const.sub (continuous_const.mul
        ((Real.continuous_cos.comp hψ).pow 2))).pow 3).continuousAt (pow_ne_zero 3 hd)
  · exact continuousAt_const

private lemma euclJet_hasDerivAt {κ α x : ℝ} (hκ : 0 < κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hd : 0 < 1 - α * (Real.cos (euclPhase α x)) ^ 2) :
    HasDerivAt (euclJet κ α 0) (euclJet κ α 1 x) x ∧
      HasDerivAt (euclJet κ α 1) (euclJet κ α 2 x) x ∧
      -(euclJet κ α 2 x) =
        euclLam α * euclJet κ α 0 x * (1 + κ * (euclJet κ α 1 x) ^ 2) ^ (3 / 2 : ℝ) := by
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  let lam := euclLam α; let u₀ := Real.sqrt (2 * α / (κ * lam)); let ψ := euclPhase α
  have hlam_pos : 0 < lam := mul_pos (by norm_num) (sq_pos_of_pos (euclIntegral_pos hα_icc))
  have hu₀_sq : u₀ ^ 2 = 2 * α / (κ * lam) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hα.1.le) (mul_pos hκ hlam_pos).le)
  have hrad_pos := euclKernel_rad_pos hα_icc (ψ x)
  set r : ℝ := Real.sqrt (1 - (α / 2) * (Real.cos (ψ x)) ^ 2)
  have hr_eq : Real.sqrt (1 - (α / 2) * (Real.cos (ψ x)) ^ 2) = r := rfl
  have hr_sq : r ^ 2 = 1 - (α / 2) * (Real.cos (ψ x)) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hsr : r ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hψ_deriv := euclPhase_hasDerivAt hα_icc (div_pos hd (Real.sqrt_pos.mpr hrad_pos)).ne'
  have hd0 : HasDerivAt (euclJet κ α 0) (euclJet κ α 1 x) x := by
    refine (((Real.hasDerivAt_sin (ψ x)).comp x hψ_deriv).const_mul u₀).congr_deriv ?_
    change u₀ * (Real.cos (ψ x) * (2 * euclIntegral α / ((1 - α * Real.cos (ψ x) ^ 2) / r))) =
      u₀ * (2 * euclIntegral α) * Real.cos (ψ x) * r / (1 - α * Real.cos (ψ x) ^ 2)
    field_simp [hd.ne', hsr]
  have hd1 : HasDerivAt (euclJet κ α 1) (euclJet κ α 2 x) x := by
    let F : ℝ → ℝ := fun φ ↦
      Real.cos φ * Real.sqrt (1 - (α / 2) * (Real.cos φ) ^ 2) / (1 - α * (Real.cos φ) ^ 2)
    have hcos_d := Real.hasDerivAt_cos (ψ x)
    have hrad_d : HasDerivAt (fun φ : ℝ ↦ 1 - (α / 2) * (Real.cos φ) ^ 2)
        (α * Real.cos (ψ x) * Real.sin (ψ x)) (ψ x) := by
      refine (((hcos_d.pow 2).const_mul (α / 2)).const_sub 1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hsqrt_d : HasDerivAt (fun φ : ℝ ↦ Real.sqrt (1 - (α / 2) * (Real.cos φ) ^ 2))
        ((α * Real.cos (ψ x) * Real.sin (ψ x)) / (2 * r)) (ψ x) :=
      (hrad_d.sqrt hrad_pos.ne').congr_deriv (by rw [hr_eq])
    have hnum_d : HasDerivAt (fun φ : ℝ ↦ Real.cos φ * Real.sqrt (1 - (α / 2) * (Real.cos φ) ^ 2))
        (-Real.sin (ψ x) * (1 - α * (Real.cos (ψ x)) ^ 2) / r) (ψ x) := by
      refine (hcos_d.mul hsqrt_d).congr_deriv ?_
      rw [hr_eq]; field_simp [hsr]; rw [hr_sq]; ring
    have hden_d : HasDerivAt (fun φ : ℝ ↦ 1 - α * (Real.cos φ) ^ 2)
        (2 * α * Real.cos (ψ x) * Real.sin (ψ x)) (ψ x) :=
      (((hcos_d.pow 2).const_mul α).const_sub 1).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    have hF_d : HasDerivAt F (-Real.sin (ψ x) / ((1 - α * (Real.cos (ψ x)) ^ 2) ^ 2 * r))
        (ψ x) := by
      refine (hnum_d.div hden_d hd.ne').congr_deriv ?_
      rw [hr_eq]; field_simp [hd.ne', hsr]; rw [hr_sq]; ring
    refine (((hF_d.comp x hψ_deriv).const_mul (u₀ * (2 * euclIntegral α))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · change u₀ * (2 * euclIntegral α) * Real.cos (ψ t) *
        Real.sqrt (1 - α / 2 * Real.cos (ψ t) ^ 2) / (1 - α * Real.cos (ψ t) ^ 2) =
        u₀ * (2 * euclIntegral α) * F (ψ t)
      dsimp [F]; ring
    · change u₀ * (2 * euclIntegral α) * (-Real.sin (ψ x) / ((1 - α * Real.cos (ψ x) ^ 2) ^ 2 *
        r) * (2 * euclIntegral α / ((1 - α * Real.cos (ψ x) ^ 2) / r))) =
        -(euclLam α * u₀ * Real.sin (ψ x)) / (1 - α * Real.cos (ψ x) ^ 2) ^ 3
      have h4I : (2 * euclIntegral α) ^ 2 = euclLam α := by dsimp [euclLam]; ring
      field_simp [hd.ne', hsr]; rw [← h4I]; ring
  have hode : -(euclJet κ α 2 x) =
      euclLam α * euclJet κ α 0 x * (1 + κ * (euclJet κ α 1 x) ^ 2) ^ (3 / 2 : ℝ) := by
    let c := Real.cos (ψ x); let d := 1 - α * c ^ 2
    have hsp_eq : 1 + κ * (euclJet κ α 1 x) ^ 2 = (1 / d) ^ 2 := by
      have h4I : (2 * euclIntegral α) ^ 2 = lam := by dsimp [lam, euclLam]; ring
      have hd_ne : d ≠ 0 := hd.ne'
      change 1 + κ * (u₀ * (2 * euclIntegral α) * c * r / d) ^ 2 = (1 / d) ^ 2
      rw [div_pow, mul_pow, mul_pow, mul_pow, hu₀_sq, hr_sq, h4I]
      field_simp [hκ.ne', hlam_pos.ne', hd_ne]; dsimp only [d, c]; ring
    have hpow : (1 + κ * (euclJet κ α 1 x) ^ 2) ^ (3 / 2 : ℝ) = (1 / d) ^ 3 := by
      rw [hsp_eq, ← Real.rpow_natCast (1 / d) 2, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hpow]; change -(-(lam * u₀ * Real.sin (ψ x)) / d ^ 3) =
      lam * (u₀ * Real.sin (ψ x)) * (1 / d) ^ 3
    dsimp only [d, c]; field_simp [hd.ne']
  exact ⟨hd0, hd1, hode⟩

private noncomputable def euclSolCore {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) : ContDiffIcc 2 0 1 ℝ :=
  let α := euclAlpha lam
  let hα := euclAlpha_mem_Ioo hlam
  have hden : ∀ t : ℝ, 0 < 1 - α * (Real.cos (euclPhase α t)) ^ 2 := fun t ↦ by
    nlinarith [hα.1, hα.2, sq_nonneg (Real.cos (euclPhase α t)),
      Real.cos_sq_le_one (euclPhase α t)]
  ContDiffIcc.ofJet (J := euclJet κ α) zero_lt_one
    (fun j _ ↦ Continuous.continuousOn (continuous_iff_continuousAt.mpr
      fun t ↦ euclJet_continuousAt (Set.Ioo_subset_Icc_self hα) (hden t).ne' j))
    (fun j hj t _ ↦ by
      rcases j with _ | _ | j
      · exact (euclJet_hasDerivAt hκ ⟨hα.1, hα.2.le⟩ (hden t)).1
      · exact (euclJet_hasDerivAt hκ ⟨hα.1, hα.2.le⟩ (hden t)).2.1
      · exfalso; omega)

/-- Explicit $C^2([0, 1])$ positive solution $u_\lambda(x) = u_0 \sin(\psi(\alpha(\lambda), x))$
for `κ > 0` and `λ ∈ (8 B², π²)` (zero outside this range). -/
noncomputable def euclSol (κ lam : ℝ) : ContDiffIcc 2 0 1 ℝ :=
  if h : 0 < κ ∧ lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2) then euclSolCore h.1 h.2 else 0

theorem euclSol_apply {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) (x : Set.Icc (0 : ℝ) 1) :
    euclSol κ lam x = euclAmp κ lam * Real.sin (euclPhase (euclAlpha lam) x.1) := by
  simp only [euclSol, hκ, hlam, and_self, ↓reduceDIte, euclSolCore, ContDiffIcc.ofJet_apply,
    euclJet, euclLam_euclAlpha (Set.Ioo_subset_Icc_self hlam), euclAmp]

theorem euclSol_derivMap_one {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) (x : Set.Icc (0 : ℝ) 1) :
    (euclSol κ lam).derivMap 1 x =
      euclAmp κ lam * Real.sqrt lam * Real.cos (euclPhase (euclAlpha lam) x.1) *
        Real.sqrt (1 - (euclAlpha lam / 2) * (Real.cos (euclPhase (euclAlpha lam) x.1)) ^ 2) /
        (1 - euclAlpha lam * (Real.cos (euclPhase (euclAlpha lam) x.1)) ^ 2) := by
  have hI_pos := euclIntegral_pos (euclAlpha_mem_Icc (Set.Ioo_subset_Icc_self hlam))
  have h2I : 2 * euclIntegral (euclAlpha lam) = Real.sqrt lam := by
    have hsq := euclLam_euclAlpha (Set.Ioo_subset_Icc_self hlam)
    rw [euclLam, show 4 * euclIntegral (euclAlpha lam) ^ 2 =
      (2 * euclIntegral (euclAlpha lam)) ^ 2 by ring] at hsq
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * euclIntegral (euclAlpha lam)), hsq]
  simp only [euclSol, hκ, hlam, and_self, ↓reduceDIte, euclSolCore,
    ContDiffIcc.ofJet_derivMap_apply, euclJet,
    euclLam_euclAlpha (Set.Ioo_subset_Icc_self hlam), euclAmp, h2I]

theorem euclSol_derivMap_two {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) (x : Set.Icc (0 : ℝ) 1) :
    (euclSol κ lam).derivMap 2 x =
      -(lam * euclAmp κ lam * Real.sin (euclPhase (euclAlpha lam) x.1)) /
        (1 - euclAlpha lam * (Real.cos (euclPhase (euclAlpha lam) x.1)) ^ 2) ^ 3 := by
  simp only [euclSol, hκ, hlam, and_self, ↓reduceDIte, euclSolCore,
    ContDiffIcc.ofJet_derivMap_apply, euclJet,
    euclLam_euclAlpha (Set.Ioo_subset_Icc_self hlam), euclAmp]

private lemma mem_nodalClass_pos_one_of_pos {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hsol : IsCurvatureSol κ lam u)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩)
    (hder : 0 < u.derivMap 1 ⟨0, by norm_num⟩) :
    IsNodalCurvatureSol κ .pos 1 lam u := by
  have hne : u ≠ 0 := fun hu0 ↦ by
    have hm := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hu0, ContDiffIcc.zero_apply] at hm; exact lt_irrefl 0 hm
  refine IsNodalCurvatureSol.of_sol_mem hsol
    (mem_nodalClass_iff_deriv_pos.mpr ⟨one_pos, ?_, ?_, ?_⟩)
  · intro x hzx; rw [toC1Zero_derivMap_one]
    exact simple_zeros_of_isCurvatureSol hsol hne x (by simpa [toC1Zero_apply] using hzx)
  · rw [show {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1, (toC1Zero u hsol.bc_left
        hsol.bc_right).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} = ∅ by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        toC1Zero_apply]
      exact fun hx ↦ (hpos x hx).ne', Set.ncard_empty]
  · rw [toC1Zero_derivMap_one, Sign.toReal_pos, one_mul]; exact hder

theorem euclSol_isNodalCurvatureSol {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    IsNodalCurvatureSol κ .pos 1 lam (euclSol κ lam) := by
  have hα := euclAlpha_mem_Ioo hlam
  have hα_icc : euclAlpha lam ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα
  have hlam_pos : 0 < lam := lt_trans eight_constB_sq_pos hlam.1
  have hamp_pos : 0 < euclAmp κ lam :=
    Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hα.1) (mul_pos hκ hlam_pos))
  have hsol : IsCurvatureSol κ lam (euclSol κ lam) := by
    refine isCurvatureSol_iff.mpr ((isCurvatureSolOn_def _ _ _).mpr
      ⟨zero_lt_one, fun x ↦ by positivity, fun x ↦ ?_,
       by rw [euclSol_apply hκ hlam, euclPhase_zero hα_icc, Real.sin_zero, mul_zero],
       by rw [euclSol_apply hκ hlam, euclPhase_one hα_icc, Real.sin_pi, mul_zero]⟩)
    have hden : 0 < 1 - euclAlpha lam * (Real.cos (euclPhase (euclAlpha lam) x.1)) ^ 2 := by
      nlinarith [hα.1, hα.2, sq_nonneg (Real.cos (euclPhase (euclAlpha lam) x.1)),
        Real.cos_sq_le_one (euclPhase (euclAlpha lam) x.1)]
    have hode := (euclJet_hasDerivAt hκ ⟨hα.1, hα.2.le⟩ hden).2.2
    rw [euclLam_euclAlpha (Set.Ioo_subset_Icc_self hlam)] at hode
    simpa only [euclSol, hκ, hlam, and_self, ↓reduceDIte, euclSolCore, ContDiffIcc.ofJet_apply,
      ContDiffIcc.ofJet_derivMap_apply, Fin.val_two, Fin.val_one] using hode
  refine mem_nodalClass_pos_one_of_pos hsol (fun x hx ↦ ?_) ?_
  · rw [euclSol_apply hκ hlam]
    exact mul_pos hamp_pos (Real.sin_pos_of_pos_of_lt_pi
      (euclPhase_mem_Ioo hα_icc hx).1 (euclPhase_mem_Ioo hα_icc hx).2)
  · rw [euclSol_derivMap_one hκ hlam, euclPhase_zero hα_icc, Real.cos_zero]
    exact div_pos (mul_pos (mul_pos (mul_pos hamp_pos (Real.sqrt_pos.mpr hlam_pos)) one_pos)
      (Real.sqrt_pos.mpr (by linarith [hα.2]))) (by linarith [hα.2])

theorem euclSol_norm_eq {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    ‖(euclSol κ lam).derivMap 0‖ = euclSol κ lam ⟨1 / 2, by norm_num⟩ ∧
      euclSol κ lam ⟨1 / 2, by norm_num⟩ = euclAmp κ lam := by
  have hu := euclSol_isNodalCurvatureSol hκ hlam
  refine ⟨?_, ?_⟩
  · simpa [zero_add] using positive_bump_norm_eq_midpoint (isCurvatureSol_iff.mp hu.to_sol) hκ.ne'
      fun x hx ↦ by simpa using nodal_bump_first_hump_sign hκ.ne' hu (x := x) (by simpa using hx)
  · rw [euclSol_apply hκ hlam,
      euclPhase_half (euclAlpha_mem_Icc (Set.Ioo_subset_Icc_self hlam)), Real.sin_pi_div_two,
      mul_one]

theorem euclSol_deriv_zero {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩ =
      Real.sqrt (((1 - euclAlpha lam)⁻¹ ^ 2 - 1) / κ) := by
  have hα := euclAlpha_mem_Ioo hlam
  have hlam_pos : 0 < lam := lt_trans eight_constB_sq_pos hlam.1
  rw [euclSol_derivMap_one hκ hlam, euclPhase_zero (Set.Ioo_subset_Icc_self hα), Real.cos_zero]
  have hnn : 0 ≤ euclAmp κ lam * Real.sqrt lam * 1 *
      Real.sqrt (1 - euclAlpha lam / 2 * 1 ^ 2) / (1 - euclAlpha lam * 1 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      zero_le_one) (Real.sqrt_nonneg _)) (by linarith [hα.2])
  rw [← Real.sqrt_sq hnn, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith [hα.2] : 0 ≤ 1 - euclAlpha lam / 2 * 1 ^ 2),
    Real.sq_sqrt hlam_pos.le]
  dsimp only [euclAmp]
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hα.1.le) (mul_pos hκ hlam_pos).le)]
  congr 1; field_simp [hκ.ne', hlam_pos.ne', (sub_pos.mpr hα.2).ne']; ring

theorem isNodalCurvatureSol_pos_one_of_pos {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hsol : IsCurvatureSol κ lam u)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    (∀ x : Set.Icc (0 : ℝ) 1,
      u ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ = u x) ∧
      IsNodalCurvatureSol κ .pos 1 lam u := by
  have hsol_on : IsCurvatureSolOn κ lam u := isCurvatureSol_iff.mp hsol
  refine ⟨fun x ↦ ?_, mem_nodalClass_pos_one_of_pos hsol hpos
    (positive_bump_deriv_pos_left hsol_on hpos)⟩
  by_cases hκ : κ = 0
  · subst hκ
    let W : ℝ → ℝ := fun t ↦ (u.derivMap 1 (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
      lam * (u.extend t) ^ 2
    have hW_cont : ContinuousOn W (Set.Icc 0 1) :=
      ((((u.derivMap 1).continuous.comp continuous_projIcc).pow 2).add
        (continuous_const.mul (u.continuous_extend.pow 2))).continuousOn
    have hW_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 t := fun t ht ↦ by
      let pt : Set.Icc (0 : ℝ) 1 := ⟨t, Set.Ioo_subset_Icc_self ht⟩
      refine (((hasDerivAt_derivMap1_Ioo zero_lt_one u ht).pow 2).add
        (((hasDerivAt_extend_Ioo zero_lt_one u ht).pow 2).const_mul lam)).congr_deriv ?_
      have hode := hsol.ode pt; simp only [zero_mul, add_zero, Real.one_rpow, mul_one] at hode
      have h2 : u.derivMap 2 pt = -(lam * u pt) := by linarith
      rw [Set.projIcc_of_mem zero_le_one pt.2, u.extend_of_mem pt.2]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      dsimp only [pt] at h2 ⊢; rw [h2]; ring
    have hW_eq : W 0 = W 1 := by
      by_contra hneW
      obtain ⟨_, _, hce⟩ := exists_hasDerivAt_eq_slope W (fun _ ↦ 0) zero_lt_one hW_cont hW_deriv
      rw [sub_zero, div_one] at hce; exact hneW (by linarith)
    have hsq : (u.derivMap 1 ⟨0, by norm_num⟩) ^ 2 = (u.derivMap 1 ⟨1, by norm_num⟩) ^ 2 := by
      dsimp only [W] at hW_eq
      rw [Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
        Set.projIcc_of_mem zero_le_one (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
        u.extend_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
        u.extend_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
        hsol.bc_left, hsol.bc_right] at hW_eq; linarith
    have h1eq : u.derivMap 1 ⟨1, by norm_num⟩ = -(u.derivMap 1 ⟨0, by norm_num⟩) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
        linarith [positive_bump_deriv_pos_left hsol_on hpos,
          positive_bump_deriv_neg_right hsol_on hpos]
    have href : reflectIcc zero_lt_one u = u :=
      curvature_ivp_unique hsol_on.reflectIcc.to_ode hsol_on.to_ode ⟨0, by norm_num⟩
        (by rw [reflectIcc_apply, show (⟨0 + 1 - 0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, by norm_num⟩ from Subtype.ext (by norm_num), hsol.bc_right, hsol.bc_left])
        (by rw [reflectIcc_derivMap_one, show (⟨0 + 1 - 0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, by norm_num⟩ from Subtype.ext (by norm_num), h1eq, neg_neg])
    simpa [zero_add, reflectIcc_apply] using congr_arg (fun w : ContDiffIcc 2 0 1 ℝ ↦ w x) href
  · simpa [zero_add] using positive_bump_symm hsol_on hκ hpos x

theorem eq_euclSol_of_isNodalCurvatureSol {κ lam : ℝ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : 0 < κ) (hu : IsNodalCurvatureSol κ .pos 1 lam u) :
    8 * constB ^ 2 < lam ∧ lam < π ^ 2 ∧ u = euclSol κ lam := by
  have hlam_bd := lam_lt_sq_pi_of_pos hκ hu
  have hlam_pos : 0 < lam := hlam_bd.1
  have hlam_lt_pi : lam < π ^ 2 := by simpa using hlam_bd.2
  have hsol : IsCurvatureSolOn κ lam u := isCurvatureSol_iff.mp hu.to_sol
  have hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1),
      0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
    simpa using nodal_bump_first_hump_sign hκ.ne' hu (x := x) (by simpa using hx)
  have hm_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let u₀ : ℝ := u ⟨1 / 2, hm_icc⟩
  have hu₀_pos : 0 < u₀ := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
  have hm_deriv : u.derivMap 1 ⟨1 / 2, hm_icc⟩ = 0 := by
    simpa using positive_bump_deriv_midpoint hsol hκ.ne' hpos
  let α : ℝ := lam * (κ / 2) * u₀ ^ 2
  have hfi : ∀ x : Set.Icc (0 : ℝ) 1,
      (Real.sqrt (1 + κ * (u.derivMap 1 x) ^ 2))⁻¹ =
        1 - α + lam * (κ / 2) * (u x) ^ 2 := fun x ↦ by
    have h := first_integral_curvature_on hsol x ⟨1 / 2, hm_icc⟩; rw [hm_deriv] at h
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_one, inv_one] at h
    dsimp only [α, u₀]; linarith
  have hα_lt_one : α < 1 := by
    have h0 := hfi ⟨0, by norm_num⟩; rw [hu.to_sol.bc_left] at h0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h0
    linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by positivity :
      0 < 1 + κ * (u.derivMap 1 ⟨0, by norm_num⟩) ^ 2))]
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_pos (mul_pos hlam_pos (half_pos hκ)) (sq_pos_of_pos hu₀_pos)).le, hα_lt_one.le⟩
  have hmono := positive_bump_strictMono_left hsol hκ.ne' hpos
  let g : ℝ → ℝ := fun x ↦ Real.arcsin (u.extend x / u₀)
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..(g x), euclKernel α t
  have hH_cont : Continuous H :=
    (intervalIntegral.continuous_primitive (fun a b ↦
      (euclKernel_continuous hα_icc).intervalIntegrable a b) 0).comp
      (Real.continuous_arcsin.comp (u.continuous_extend.div_const u₀))
  have hH_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt H (Real.sqrt lam) x := fun x hx ↦ by
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
    let px : Set.Icc (0 : ℝ) 1 := ⟨x, hx_icc⟩
    have hup : 0 < u px := hpos x ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hult : u px < u₀ := by
      have h1 := hmono ⟨hx.1.le, by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2
      rwa [u.extend_of_mem hx_icc, u.extend_of_mem hm_icc] at h1
    have hg_deriv : HasDerivAt g
        ((u.derivMap 1 px / u₀) / Real.sqrt (1 - (u px / u₀) ^ 2)) x := by
      have hd_ux := (hasDerivAt_extend_Ioo zero_lt_one u
        ⟨hx.1, hx.2.trans (by norm_num)⟩).div_const u₀
      refine ((Real.hasDerivAt_arcsin
        (by rw [u.extend_of_mem hx_icc]; linarith [div_pos hup hu₀_pos])
        (by rw [u.extend_of_mem hx_icc]; exact ((div_lt_one hu₀_pos).mpr hult).ne)).comp x
        hd_ux).congr_deriv ?_
      rw [u.extend_of_mem hx_icc]; ring
    have hcos_eq : Real.cos (g x) = Real.sqrt (1 - (u px / u₀) ^ 2) := by
      dsimp only [g]; rw [Real.cos_arcsin, u.extend_of_mem hx_icc]
    have h1m_pos : 0 < 1 - (u px / u₀) ^ 2 := by
      nlinarith [div_pos hup hu₀_pos, (div_lt_one hu₀_pos).mpr hult]
    have hcos_sq : (Real.cos (g x)) ^ 2 = 1 - (u px / u₀) ^ 2 := by
      rw [hcos_eq, Real.sq_sqrt h1m_pos.le]
    have hinv_eq : (Real.sqrt (1 + κ * (u.derivMap 1 px) ^ 2))⁻¹ =
        1 - α * (Real.cos (g x)) ^ 2 := by
      rw [hfi px, hcos_sq]; dsimp only [α]; field_simp [hu₀_pos.ne']; ring
    have hd_pos : 0 < 1 - α * (Real.cos (g x)) ^ 2 :=
      hinv_eq ▸ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hup_pos : 0 < u.derivMap 1 px := positive_bump_deriv_pos_of_lt hsol hκ.ne' hpos
      (x := px) (by change x < (0 + 1) / 2; linarith [hx.2])
    have hrad_pos := euclKernel_rad_pos hα_icc (g x)
    set r : ℝ := Real.sqrt (1 - (α / 2) * (Real.cos (g x)) ^ 2)
    have hr_sq : r ^ 2 = 1 - (α / 2) * (Real.cos (g x)) ^ 2 := Real.sq_sqrt hrad_pos.le
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have hup_sq : (u.derivMap 1 px) ^ 2 =
        (u₀ * Real.sqrt lam * Real.cos (g x) * r / (1 - α * (Real.cos (g x)) ^ 2)) ^ 2 := by
      have hsq_rad := congr_arg (fun z : ℝ ↦ z⁻¹ ^ 2) hinv_eq
      rw [inv_inv, Real.sq_sqrt (by positivity)] at hsq_rad
      have hmul : κ * (u.derivMap 1 px) ^ 2 = (1 - α * (Real.cos (g x)) ^ 2)⁻¹ ^ 2 - 1 := by
        linarith
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam_pos.le, hr_sq]
      apply mul_left_cancel₀ hκ.ne'; rw [hmul]; field_simp [hd_pos.ne']
      rw [show (1 : ℝ) - (1 - α * Real.cos (g x) ^ 2) ^ 2 =
        2 * α * Real.cos (g x) ^ 2 * (1 - α / 2 * Real.cos (g x) ^ 2) by ring,
        show 2 * α = κ * lam * u₀ ^ 2 by dsimp [α]; ring]; ring
    have hup_eq : u.derivMap 1 px =
        u₀ * Real.sqrt lam * Real.cos (g x) * r / (1 - α * (Real.cos (g x)) ^ 2) := by
      have hrhs_nn : 0 ≤ u₀ * Real.sqrt lam * Real.cos (g x) * r /
          (1 - α * (Real.cos (g x)) ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu₀_pos.le (Real.sqrt_nonneg _))
          (hcos_eq ▸ Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hd_pos.le
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hup_sq with h | h <;> linarith
    have hcont := euclKernel_continuous hα_icc
    have hint_d := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 (g x)) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine (hint_d.comp x hg_deriv).congr_deriv ?_
    change ((1 - α * Real.cos (g x) ^ 2) / r) *
        (u.derivMap 1 px / u₀ / Real.sqrt (1 - (u px / u₀) ^ 2)) = Real.sqrt lam
    rw [hup_eq, ← hcos_eq]
    field_simp [hd_pos.ne', hr_ne, hu₀_pos.ne', (hcos_eq ▸ Real.sqrt_pos.mpr h1m_pos).ne']
  have hH_zero : H 0 = 0 := by
    dsimp only [H, g]
    rw [u.extend_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1), hu.to_sol.bc_left, zero_div,
      Real.arcsin_zero, intervalIntegral.integral_same]
  have hH_val : ∀ c ∈ Set.Ioo (0 : ℝ) (1 / 2), H c = Real.sqrt lam * c := fun c hc ↦ by
    obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ Real.sqrt lam) hc.1
      hH_cont.continuousOn (fun t ht ↦ hH_deriv t ⟨ht.1, ht.2.trans hc.2⟩)
    rw [hH_zero, sub_zero, sub_zero] at hξ; exact (div_eq_iff hc.1.ne').mp hξ.symm
  have hH_half : H (1 / 2) = euclIntegral α := by
    dsimp only [H, g]
    rw [u.extend_of_mem hm_icc, show u ⟨1 / 2, hm_icc⟩ = u₀ from rfl,
      div_self hu₀_pos.ne', Real.arcsin_one, euclIntegral]
  have hI_eq : euclIntegral α = Real.sqrt lam * (1 / 2) :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hH_half ▸ (hH_cont.continuousAt (x := (1 / 2 : ℝ))).tendsto).mono_left
        nhdsWithin_le_nhds)
      (((continuous_const.mul continuous_id).continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)) hH_val)
  have hlam_eq : euclLam α = lam := by
    rw [euclLam, hI_eq, mul_pow, Real.sq_sqrt hlam_pos.le]; ring
  have hlam_gt : 8 * constB ^ 2 < lam := by
    rw [← hlam_eq, ← euclLam_one]
    exact euclLam_strictAntiOn hα_icc ⟨zero_le_one, le_rfl⟩ hα_lt_one
  refine ⟨hlam_gt, hlam_lt_pi, ?_⟩
  have hlam_ioo : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2) := ⟨hlam_gt, hlam_lt_pi⟩
  refine curvature_ivp_unique hsol.to_ode
    (isCurvatureSol_iff.mp (euclSol_isNodalCurvatureSol hκ hlam_ioo).to_sol).to_ode
    ⟨1 / 2, hm_icc⟩ ?_ ?_
  · rw [(euclSol_norm_eq hκ hlam_ioo).2, euclAmp, show euclAlpha lam = α by
      rw [← hlam_eq, euclAlpha_euclLam hα_icc]]
    rw [show 2 * α / (κ * lam) = u₀ ^ 2 by dsimp only [α]; field_simp [hκ.ne', hlam_pos.ne'],
      Real.sqrt_sq hu₀_pos.le]
  · rw [hm_deriv, euclSol_derivMap_one hκ hlam_ioo,
      euclPhase_half (euclAlpha_mem_Icc (Set.Ioo_subset_Icc_self hlam_ioo)), Real.cos_pi_div_two]
    ring

/-! ### 5. Curve Monotonicity, Differentiability, Singular Limit, and Lemma 3.1 -/

theorem euclAmp_strictAntiOn {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (euclAmp κ) (Set.Icc (8 * constB ^ 2) (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le eight_constB_sq_pos hlam₁.1
  have ha_lt := euclAlpha_strictAntiOn hlam₁ hlam₂ hlt
  have hrad_lt : 2 * euclAlpha lam₂ / (κ * lam₂) < 2 * euclAlpha lam₁ / (κ * lam₁) := calc
    2 * euclAlpha lam₂ / (κ * lam₂) ≤ 2 * euclAlpha lam₂ / (κ * lam₁) :=
      div_le_div_of_nonneg_left (by linarith [(euclAlpha_mem_Icc hlam₂).1])
        (mul_pos hκ hlam₁_pos) (mul_lt_mul_of_pos_left hlt hκ).le
    _ < 2 * euclAlpha lam₁ / (κ * lam₁) :=
      div_lt_div_of_pos_right (by linarith) (mul_pos hκ hlam₁_pos)
  exact Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two (euclAlpha_mem_Icc hlam₂).1)
    (mul_pos hκ (hlam₁_pos.trans hlt)).le) hrad_lt

theorem euclAmp_hasDerivAt {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2)) :
    ∃ d < 0, HasDerivAt (euclAmp κ) d lam := by
  obtain ⟨da, hda_neg, hda⟩ := euclAlpha_hasDerivAt hlam
  have hα := euclAlpha_mem_Ioo hlam
  have hlam_pos : 0 < lam := lt_trans eight_constB_sq_pos hlam.1
  have hrad_pos : 0 < 2 * euclAlpha lam / (κ * lam) :=
    div_pos (mul_pos zero_lt_two hα.1) (mul_pos hκ hlam_pos)
  have hq := (hda.const_mul 2).div
    (by simpa using (hasDerivAt_id' lam).const_mul κ : HasDerivAt (fun y : ℝ ↦ κ * y) κ lam)
    (mul_pos hκ hlam_pos).ne'
  have hnum_neg : 2 * da * (κ * lam) - 2 * euclAlpha lam * κ < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (by linarith : 2 * da < 0) (mul_pos hκ hlam_pos),
      mul_pos (mul_pos zero_lt_two hα.1) hκ]
  exact ⟨_, mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg
      (sq_pos_of_pos (mul_pos hκ hlam_pos)))
    (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hrad_pos))),
    HasDerivAt.sqrt hq hrad_pos.ne'⟩

theorem euclAmp_differentiableOn {κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℝ (euclAmp κ) (Set.Ioo (8 * constB ^ 2) (π ^ 2)) := fun _ hlam ↦
  (euclAmp_hasDerivAt hκ hlam).choose_spec.2.differentiableAt.differentiableWithinAt

private lemma tendsto_euclAmp_at_eight_constB_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (euclAmp κ) (𝓝[>] (8 * constB ^ 2)) (𝓝 (1 / (2 * constB * Real.sqrt κ))) := by
  have hrad : Tendsto (fun lam ↦ 2 * euclAlpha lam / (κ * lam)) (𝓝[>] (8 * constB ^ 2))
      (𝓝 (2 * 1 / (κ * (8 * constB ^ 2)))) :=
    (tendsto_const_nhds.mul tendsto_euclAlpha_at_eight_constB_sq).div
      (tendsto_const_nhds.mul continuous_id.continuousWithinAt.tendsto)
      (mul_pos hκ eight_constB_sq_pos).ne'
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hrad).trans_eq
    (congr_arg 𝓝 (euclAmp_one_eq hκ))

theorem tendsto_euclSol_norm_at_eight_constB_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖)
      (𝓝[>] (8 * constB ^ 2)) (𝓝 (1 / (2 * constB * Real.sqrt κ))) := by
  have hev : (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖) =ᶠ[𝓝[>] (8 * constB ^ 2)] euclAmp κ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun lam hlam ↦
      (euclSol_norm_eq hκ hlam).1.trans (euclSol_norm_eq hκ hlam).2
  exact (tendsto_euclAmp_at_eight_constB_sq hκ).congr' hev.symm

theorem tendsto_euclSol_norm_at_pi_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖) (𝓝[<] (π ^ 2)) (𝓝 0) := by
  have hev : (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖) =ᶠ[𝓝[<] (π ^ 2)] euclAmp κ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT eight_constB_sq_lt_pi_sq) fun lam hlam ↦
      (euclSol_norm_eq hκ hlam).1.trans (euclSol_norm_eq hκ hlam).2
  have hrad : Tendsto (fun lam ↦ 2 * euclAlpha lam / (κ * lam)) (𝓝[<] (π ^ 2))
      (𝓝 (2 * 0 / (κ * π ^ 2))) :=
    (tendsto_const_nhds.mul tendsto_euclAlpha_at_pi_sq).div
      (tendsto_const_nhds.mul continuous_id.continuousWithinAt.tendsto)
      (mul_pos hκ (sq_pos_of_pos Real.pi_pos)).ne'
  have hlim : Tendsto (fun lam ↦ Real.sqrt (2 * euclAlpha lam / (κ * lam)))
      (𝓝[<] (π ^ 2)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x := 2 * 0 / (κ * π ^ 2))).tendsto.comp hrad
  exact hlim.congr' hev.symm

theorem spectrumCurvePos_eq {κ : ℝ} (hκ : 0 < κ) : spectrumCurvePos κ =
    (fun lam ↦ (lam, euclAmp κ lam)) '' Set.Ioo (8 * constB ^ 2) (π ^ 2) := by
  ext ⟨lam, y⟩
  change (0 < lam ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
      IsNodalCurvatureSol κ .pos 1 lam u ∧ y = ‖u.derivMap 0‖) ↔
    (lam, y) ∈ (fun lam ↦ (lam, euclAmp κ lam)) '' Set.Ioo (8 * constB ^ 2) (π ^ 2)
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨hgt, hlt, rfl⟩ := eq_euclSol_of_isNodalCurvatureSol hκ hu
    exact ⟨lam, ⟨hgt, hlt⟩, Prod.ext rfl
      (by rw [(euclSol_norm_eq hκ ⟨hgt, hlt⟩).1, (euclSol_norm_eq hκ ⟨hgt, hlt⟩).2])⟩
  · rintro ⟨l, hl, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨lt_trans eight_constB_sq_pos hl.1, euclSol κ l, euclSol_isNodalCurvatureSol hκ hl,
      by rw [(euclSol_norm_eq hκ hl).1, (euclSol_norm_eq hκ hl).2]⟩

theorem euclSol_deriv_zero_strictAntiOn {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioo (8 * constB ^ 2) (π ^ 2)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; dsimp only
  rw [euclSol_deriv_zero hκ hlam₁, euclSol_deriv_zero hκ hlam₂]
  have ha₁ := euclAlpha_mem_Ioo hlam₁; have ha₂ := euclAlpha_mem_Ioo hlam₂
  have h1a₁ : 0 < 1 - euclAlpha lam₁ := sub_pos.mpr ha₁.2
  have h1a₂ : 0 < 1 - euclAlpha lam₂ := sub_pos.mpr ha₂.2
  have ha_lt := euclAlpha_strictAntiOn
    (Set.Ioo_subset_Icc_self hlam₁) (Set.Ioo_subset_Icc_self hlam₂) hlt
  have hinv_lt : (1 - euclAlpha lam₂)⁻¹ < (1 - euclAlpha lam₁)⁻¹ :=
    (inv_lt_inv₀ h1a₂ h1a₁).mpr (by linarith)
  have hinv_ge : 1 ≤ (1 - euclAlpha lam₂)⁻¹ := (one_le_inv₀ h1a₂).mpr (by linarith [ha₂.1])
  exact Real.sqrt_lt_sqrt (div_nonneg (by nlinarith) hκ.le)
    (div_lt_div_of_pos_right (by nlinarith) hκ)

theorem euclSol_deriv_zero_differentiableOn {κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℝ (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioo (8 * constB ^ 2) (π ^ 2)) := fun lam hlam ↦ by
  obtain ⟨_, _, hda⟩ := euclAlpha_hasDerivAt hlam
  have hα := euclAlpha_mem_Ioo hlam; have h1a_pos : 0 < 1 - euclAlpha lam := sub_pos.mpr hα.2
  have hinv_gt1 : 1 < (1 - euclAlpha lam)⁻¹ := (one_lt_inv₀ h1a_pos).mpr (by linarith [hα.1])
  have hd_sqrt := HasDerivAt.sqrt
    ((((hda.const_sub 1).inv h1a_pos.ne').pow 2).sub_const 1 |>.div_const κ)
    (div_pos (by dsimp; nlinarith) hκ).ne'
  exact (hd_sqrt.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hlam)
    fun _ hy ↦ euclSol_deriv_zero hκ hy)).differentiableAt.differentiableWithinAt

theorem tendsto_euclSol_deriv_zero_at_eight_constB_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
      (𝓝[>] (8 * constB ^ 2)) atTop := by
  have hev : (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩) =ᶠ[𝓝[>] (8 * constB ^ 2)]
      fun lam ↦ Real.sqrt (((1 - euclAlpha lam)⁻¹ ^ 2 - 1) / κ) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun _ hlam ↦
      euclSol_deriv_zero hκ hlam
  have h1a : Tendsto (fun lam ↦ 1 - euclAlpha lam) (𝓝[>] (8 * constB ^ 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_euclAlpha_at_eight_constB_sq.const_sub 1).trans_eq (by simp),
       Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun _ hlam ↦
         sub_pos.mpr (euclAlpha_mem_Ioo hlam).2⟩
  have hrad : Tendsto (fun lam ↦ ((1 - euclAlpha lam)⁻¹ ^ 2 - 1) / κ)
      (𝓝[>] (8 * constB ^ 2)) atTop := by
    simpa only [div_eq_mul_inv, sub_eq_add_neg, Function.comp_def] using
      (Filter.tendsto_atTop_add_const_right _ (-1) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_inv_nhdsGT_zero.comp h1a))).atTop_mul_const (inv_pos.mpr hκ)
  exact (Real.tendsto_sqrt_atTop.comp hrad).congr' hev.symm

/-- Singular limit profile `u_{8B²}(x) = (2 B √κ)⁻¹ sin(ψ₁(x))` on `[0, 1]` (`0` outside). -/
noncomputable def euclSingularLimit (κ x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then (1 / (2 * constB * Real.sqrt κ)) * Real.sin (euclPhase 1 x)
  else 0

theorem euclSingularLimit_zero (κ : ℝ) : euclSingularLimit κ 0 = 0 := by
  simp [euclSingularLimit, euclPhase_zero ⟨zero_le_one, le_rfl⟩]

theorem euclSingularLimit_one (κ : ℝ) : euclSingularLimit κ 1 = 0 := by
  simp [euclSingularLimit, euclPhase_one ⟨zero_le_one, le_rfl⟩]

theorem euclSingularLimit_half (κ : ℝ) :
    euclSingularLimit κ (1 / 2) = 1 / (2 * constB * Real.sqrt κ) := by
  simp only [euclSingularLimit, (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1), ↓reduceIte,
    euclPhase_half ⟨zero_le_one, le_rfl⟩, Real.sin_pi_div_two, mul_one]

theorem tendsto_euclSol_at_eight_constB_sq {κ : ℝ} (hκ : 0 < κ) (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam ↦ euclSol κ lam x) (𝓝[>] (8 * constB ^ 2))
      (𝓝 (euclSingularLimit κ x.1)) := by
  have hev : (fun lam ↦ euclSol κ lam x) =ᶠ[𝓝[>] (8 * constB ^ 2)]
      fun lam ↦ euclAmp κ lam * Real.sin (euclPhase (euclAlpha lam) x.1) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun _ hlam ↦
      euclSol_apply hκ hlam x
  have halpha : Tendsto euclAlpha (𝓝[>] (8 * constB ^ 2)) (𝓝[Set.Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_euclAlpha_at_eight_constB_sq,
      Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun _ hlam ↦
        Set.Ioo_subset_Icc_self (euclAlpha_mem_Ioo hlam)⟩
  simp only [euclSingularLimit, x.2, ↓reduceIte]
  exact ((tendsto_euclAmp_at_eight_constB_sq hκ).mul
    (Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_euclPhase_at_one x.1).comp halpha))).congr' hev.symm

private lemma euclPhase_one_den_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - 1 * (Real.cos (euclPhase 1 x)) ^ 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (euclPhase_mem_Ioo ⟨zero_le_one, le_rfl⟩ hx).1
    (euclPhase_mem_Ioo ⟨zero_le_one, le_rfl⟩ hx).2
  linarith [Real.sin_sq_add_cos_sq (euclPhase 1 x), sq_pos_of_pos hsin]

theorem euclSingularLimit_isCurvatureODEOn {κ a b : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ u : ContDiffIcc 2 a b ℝ,
      (∀ x : Set.Icc a b, u x = euclSingularLimit κ x.1) ∧
      IsCurvatureODEOn κ (8 * constB ^ 2) u := by
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : ∀ ⦃x : ℝ⦄, x ∈ Set.Icc a b → x ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  let hc : ∀ j ≤ 2, ContinuousOn (euclJet κ 1 j) (Set.Icc a b) := fun j _ t ht ↦
    (euclJet_continuousAt h1_icc (euclPhase_one_den_pos (hsub ht)).ne' j).continuousWithinAt
  let hd : ∀ j < 2, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (euclJet κ 1 j) (euclJet κ 1 (j + 1) t) t := fun j _ t ht ↦ by
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self ht)
    rcases j with _ | _ | j
    · exact (euclJet_hasDerivAt hκ ⟨zero_lt_one, le_rfl⟩ (euclPhase_one_den_pos ht_ioo)).1
    · exact (euclJet_hasDerivAt hκ ⟨zero_lt_one, le_rfl⟩ (euclPhase_one_den_pos ht_ioo)).2.1
    · exfalso; omega
  let u : ContDiffIcc 2 a b ℝ := ContDiffIcc.ofJet (J := euclJet κ 1) hab hc hd
  refine ⟨u, fun x ↦ ?_,
    (isCurvatureODEOn_def _ _ _).mpr ⟨hab, fun x ↦ by positivity, fun x ↦ ?_⟩⟩
  · have hx_icc01 : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hsub x.2)
    dsimp only [u]
    rw [ContDiffIcc.ofJet_apply hab hc hd x, euclJet, euclLam_one, euclAmp_one_eq hκ]
    simp only [euclSingularLimit, hx_icc01, ↓reduceIte]
  · have hode := (euclJet_hasDerivAt hκ ⟨zero_lt_one, le_rfl⟩
      (euclPhase_one_den_pos (hsub x.2))).2.2
    rw [euclLam_one] at hode
    dsimp only [u]
    rw [ContDiffIcc.ofJet_apply hab hc hd x, ContDiffIcc.ofJet_derivMap_apply hab hc hd 1 x,
      ContDiffIcc.ofJet_derivMap_apply hab hc hd 2 x]
    exact hode

private lemma hasDerivAt_euclSingularLimit_Ioo {κ x : ℝ} (hκ : 0 < κ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (euclSingularLimit κ) (euclJet κ 1 1 x) x := by
  have hev : euclJet κ 1 0 =ᶠ[𝓝 x] euclSingularLimit κ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [euclJet, euclSingularLimit, Set.Ioo_subset_Icc_self hy, ↓reduceIte, euclLam_one,
      euclAmp_one_eq hκ]
  exact (euclJet_hasDerivAt hκ ⟨zero_lt_one, le_rfl⟩
    (euclPhase_one_den_pos hx)).1.congr_of_eventuallyEq hev.symm

private lemma tendsto_deriv_euclSingularLimit_side {κ x₀ : ℝ} (hκ : 0 < κ)
    {F : Filter ℝ} (hψ : Tendsto (euclPhase 1) F (𝓝 x₀)) (hsin : Real.sin x₀ = 0)
    (hpos : ∀ᶠ x in F, x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (deriv (euclSingularLimit κ)) F (if 0 < Real.cos x₀ then atTop else atBot) := by
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc_pos : 0 < Real.sqrt (2 * 1 / (κ * euclLam 1)) * (2 * euclIntegral 1) := by
    have hlam1 : 0 < euclLam 1 := by rw [euclLam_one]; exact eight_constB_sq_pos
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hκ hlam1)))
      (mul_pos (by norm_num) (euclIntegral_pos h1_icc))
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp hψ
  have hnum_lim : Tendsto (fun x ↦ Real.sqrt (2 * 1 / (κ * euclLam 1)) * (2 * euclIntegral 1) *
        Real.cos (euclPhase 1 x) * Real.sqrt (1 - (1 / 2) * (Real.cos (euclPhase 1 x)) ^ 2)) F
      (𝓝 (Real.sqrt (2 * 1 / (κ * euclLam 1)) * (2 * euclIntegral 1) * Real.cos x₀ *
        Real.sqrt (1 - (1 / 2 : ℝ) * (Real.cos x₀) ^ 2))) :=
    (tendsto_const_nhds.mul hcos).mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hcos.pow 2).const_mul (1 / 2 : ℝ) |>.const_sub 1))
  have hinv_den : Tendsto (fun x ↦ ((Real.sin (euclPhase 1 x)) ^ 2)⁻¹) F atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [hsin] using (Real.continuous_sin.continuousAt.tendsto.comp hψ).pow 2,
       hpos.mono fun x hx ↦ sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
         (euclPhase_mem_Ioo h1_icc hx).1 (euclPhase_mem_Ioo h1_icc hx).2)⟩)
  have hsq1 : (Real.cos x₀) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x₀, hsin]
  have hrad_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ) * (Real.cos x₀) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hsq1]; norm_num)
  have hev : (fun x ↦ Real.sqrt (2 * 1 / (κ * euclLam 1)) * (2 * euclIntegral 1) *
        Real.cos (euclPhase 1 x) * Real.sqrt (1 - (1 / 2) * (Real.cos (euclPhase 1 x)) ^ 2) *
        ((Real.sin (euclPhase 1 x)) ^ 2)⁻¹) =ᶠ[F] deriv (euclSingularLimit κ) :=
    hpos.mono fun x hx ↦ by
      rw [(hasDerivAt_euclSingularLimit_Ioo hκ hx).deriv]; dsimp only [euclJet]
      rw [show 1 - 1 * (Real.cos (euclPhase 1 x)) ^ 2 = (Real.sin (euclPhase 1 x)) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (euclPhase 1 x)],
        div_eq_mul_inv _ ((Real.sin (euclPhase 1 x)) ^ 2)]
  refine Tendsto.congr' hev ?_
  split_ifs with hsign
  · exact hnum_lim.pos_mul_atTop (mul_pos (mul_pos hc_pos hsign) hrad_pos) hinv_den
  · have hcos_neg : Real.cos x₀ < 0 := lt_of_le_of_ne (not_lt.mp hsign)
      (fun hz ↦ by rw [hz] at hsq1; norm_num at hsq1)
    exact hnum_lim.neg_mul_atTop
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos hcos_neg) hrad_pos) hinv_den

theorem tendsto_deriv_euclSingularLimit_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (deriv (euclSingularLimit κ)) (𝓝[>] 0) atTop := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hψ : Tendsto (euclPhase 1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((euclPhase_continuous h1).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [euclPhase_zero h1])
  simpa only [Real.cos_zero, zero_lt_one, ↓reduceIte] using
    tendsto_deriv_euclSingularLimit_side hκ hψ Real.sin_zero (Ioo_mem_nhdsGT zero_lt_one)

theorem tendsto_deriv_euclSingularLimit_one {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (deriv (euclSingularLimit κ)) (𝓝[<] 1) atBot := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hψ : Tendsto (euclPhase 1) (𝓝[<] (1 : ℝ)) (𝓝 π) :=
    ((euclPhase_continuous h1).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [euclPhase_one h1])
  simpa only [Real.cos_pi, show ¬((0 : ℝ) < -1) by norm_num, ↓reduceIte] using
    tendsto_deriv_euclSingularLimit_side hκ hψ Real.sin_pi (Ioo_mem_nhdsLT zero_lt_one)

/-- **Lemma 3.1** (`main.tex:476-494`, Section 1 `main.tex:133-159`): Complete characterization of
the symmetric positive solution curve $\mathcal{S}_1$ for `(1.4)` with $\kappa > 0$, including
existence/uniqueness for $\lambda \in (8B^2, \pi^2)$, monotonicity and differentiability of
$\|u_\lambda\|_\infty$ and $u'_\lambda(0)$, boundary limits, and the singular limit $u_{8B^2}$. -/
theorem lemma_3_1 {κ : ℝ} (hκ : 0 < κ) :
    (spectrumCurvePos κ =
      (fun lam ↦ (lam, euclAmp κ lam)) '' Set.Ioo (8 * constB ^ 2) (π ^ 2)) ∧
      StrictAntiOn (euclAmp κ) (Set.Ioo (8 * constB ^ 2) (π ^ 2)) ∧
      DifferentiableOn ℝ (euclAmp κ) (Set.Ioo (8 * constB ^ 2) (π ^ 2)) ∧
      Tendsto (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖)
        (𝓝[>] (8 * constB ^ 2)) (𝓝 (1 / (2 * constB * Real.sqrt κ))) ∧
      Tendsto (fun lam ↦ ‖(euclSol κ lam).derivMap 0‖) (𝓝[<] (π ^ 2)) (𝓝 0) ∧
      (∀ lam ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2),
        IsNodalCurvatureSol κ .pos 1 lam (euclSol κ lam) ∧
          (∀ x : Set.Icc (0 : ℝ) 1,
            euclSol κ lam ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ =
              euclSol κ lam x)) ∧
      (∀ (lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ),
        IsCurvatureSol κ lam u →
        (∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) →
        8 * constB ^ 2 < lam ∧ lam < π ^ 2 ∧ u = euclSol κ lam) ∧
      StrictAntiOn (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * constB ^ 2) (π ^ 2)) ∧
      DifferentiableOn ℝ (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * constB ^ 2) (π ^ 2)) ∧
      Tendsto (fun lam ↦ (euclSol κ lam).derivMap 1 ⟨0, by norm_num⟩)
        (𝓝[>] (8 * constB ^ 2)) atTop ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun lam ↦ euclSol κ lam x) (𝓝[>] (8 * constB ^ 2))
          (𝓝 (euclSingularLimit κ x.1))) ∧
      (∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
        ∃ u : ContDiffIcc 2 a b ℝ, (∀ x : Set.Icc a b, u x = euclSingularLimit κ x.1) ∧
          IsCurvatureODEOn κ (8 * constB ^ 2) u) ∧
      euclSingularLimit κ 0 = 0 ∧ euclSingularLimit κ 1 = 0 ∧
      euclSingularLimit κ (1 / 2) = 1 / (2 * constB * Real.sqrt κ) ∧
      Tendsto (deriv (euclSingularLimit κ)) (𝓝[>] 0) atTop ∧
      Tendsto (deriv (euclSingularLimit κ)) (𝓝[<] 1) atBot := by
  refine ⟨spectrumCurvePos_eq hκ, (euclAmp_strictAntiOn hκ).mono Set.Ioo_subset_Icc_self,
    euclAmp_differentiableOn hκ, tendsto_euclSol_norm_at_eight_constB_sq hκ,
    tendsto_euclSol_norm_at_pi_sq hκ, fun lam hlam ↦ ?_,
    fun lam u hsol hpos ↦ eq_euclSol_of_isNodalCurvatureSol hκ
      (isNodalCurvatureSol_pos_one_of_pos hsol hpos).2,
    euclSol_deriv_zero_strictAntiOn hκ, euclSol_deriv_zero_differentiableOn hκ,
    tendsto_euclSol_deriv_zero_at_eight_constB_sq hκ, tendsto_euclSol_at_eight_constB_sq hκ,
    fun ha hab hb ↦ euclSingularLimit_isCurvatureODEOn hκ ha hab hb,
    euclSingularLimit_zero κ, euclSingularLimit_one κ, euclSingularLimit_half κ,
    tendsto_deriv_euclSingularLimit_zero hκ, tendsto_deriv_euclSingularLimit_one hκ⟩
  have hu := euclSol_isNodalCurvatureSol hκ hlam
  refine ⟨hu, (isNodalCurvatureSol_pos_one_of_pos hu.to_sol fun y hy ↦ ?_).1⟩
  simpa using nodal_bump_first_hump_sign hκ.ne' hu (x := y) (by simpa using hy)

end Papers.arxiv_1411_6182
