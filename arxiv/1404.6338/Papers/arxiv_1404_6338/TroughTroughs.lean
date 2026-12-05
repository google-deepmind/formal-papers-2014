module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Pleshakov, "One Counterexample of
   Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials",
   arXiv:1404.6338 (v1), https://arxiv.org/abs/1404.6338. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PeriodicExtension.Gluing
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_1404_6338.JacksonKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integral Balancing (Lemma 2) and Right/Left `b`-Troughs (Definition 2)

This module formalizes Lemma 2 and Definition 2 of Pleshakov (`arXiv:1404.6338`, equations
(11)–(12)):

* **Lemma 2 (`exists_alpha_integral_eq_zero`, `gridAlpha`, `isTrigPoly_troughAntideriv`)**:
  Existence and explicit construction of `α_b ∈ (0, 1)` such that the antiderivative
  `Q(x; b) = (1 / π) ∫_0^x troughIntegrand s i₀ y b α_b t dt` vanishes at `2π` (eq. (11)),
  and consequently `Q(·; b)` is a trigonometric polynomial of degree `≤ 2N + s - 1`.
* **Definition 2 (`IsRightTrough`, `IsLeftTrough`, `IsLeftTroughLiteral`)**:
  Right and left `C^4` $2\pi$-periodic trough cutoffs `K_{r,b}` and `K_{l,b}` (eq. (12)), plus
  canonical $C^\infty$ realizations `rightTroughFun` and `leftTroughFun` built via
  `Real.smoothTransition` and `PeriodicExtension.periodicExtend`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric PaperLib Set
open scoped BigOperators ContDiff Real

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos'' : 0 < 2 * Real.pi := by positivity

/-- Smoothness (`C^∞`) of the $2\pi$-periodic extension from `[-π, π]` of a globally $C^\infty$
function equal to `1` on neighborhoods of `-π` and `π`. -/
theorem periodicExtend_smooth_of_one_near_ends {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi)
    (hL : ∀ x ∈ Set.Icc (-Real.pi) (-Real.pi + δ), φ x = 1)
    (hR : ∀ x ∈ Set.Icc (Real.pi - δ) Real.pi, φ x = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi) φ) := by
  rw [contDiff_infty]
  intro n
  have hper_end : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hφ_n : ContDiff ℝ n φ := hφ.of_le (by exact_mod_cast le_top)
  refine PeriodicExtension.contDiff_periodicExtend_of_contDiffOn_Icc two_pi_pos''
    hφ_n.contDiffOn fun k hk ↦ ?_
  rw [hper_end]
  have hsubL : Set.Icc (-Real.pi) (-Real.pi + δ) ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc_right (by linarith)
  have hsubR : Set.Icc (Real.pi - δ) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc_left (by linarith)
  have hltL : -Real.pi < -Real.pi + δ := by linarith
  have hltR : Real.pi - δ < Real.pi := by linarith
  rw [← PeriodicExtension.iteratedDerivWithin_Icc_of_subset hltL hsubL
      hφ_n.contDiffOn hk (Set.left_mem_Icc.mpr hltL.le),
    ← PeriodicExtension.iteratedDerivWithin_Icc_of_subset hltR hsubR
      hφ_n.contDiffOn hk (Set.right_mem_Icc.mpr hltR.le),
    iteratedDerivWithin_congr hL (Set.left_mem_Icc.mpr hltL.le),
    iteratedDerivWithin_congr hR (Set.right_mem_Icc.mpr hltR.le),
    PeriodicExtension.iteratedDerivWithin_Icc_eq_iteratedDeriv hltL contDiff_const hk
      (Set.left_mem_Icc.mpr hltL.le),
    PeriodicExtension.iteratedDerivWithin_Icc_eq_iteratedDeriv hltR contDiff_const hk
      (Set.right_mem_Icc.mpr hltR.le)]
  induction k with
  | zero => simp
  | succ m _ => simp [iteratedDeriv_const]

/-! ### 1. Lemma 2: Integral Balancing and Degree `2N + s - 1` -/

section Lemma2

/-- Core integrand for the counterexample polynomial and trough integrals:
`t ↦ sin((t - b) / 2) * sin((t + b) / 2) * Π(t) * (α * J_N(t - d^*) + (1 - α) * J_N(t + d^*))`.
-/
def troughIntegrand (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b α t : ℝ) : ℝ :=
  Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t *
    (α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
     (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))

/-- Definitional formula for `troughIntegrand`. -/
theorem troughIntegrand_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b α t : ℝ) :
    troughIntegrand s i₀ y b α t =
      Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t *
        (α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
         (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
  rfl

private lemma sin_half_sub_mul_add_periodic (b : ℝ) :
    Function.Periodic (fun t : ℝ ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2))
      (2 * Real.pi) := by
  intro t
  dsimp only
  have h1 : ((t + 2 * Real.pi) - b) / 2 = (t - b) / 2 + Real.pi := by ring
  have h2 : ((t + 2 * Real.pi) + b) / 2 = (t + b) / 2 + Real.pi := by ring
  rw [h1, h2, Real.sin_add_pi, Real.sin_add_pi]
  ring

/-- `troughIntegrand s i₀ y b α` is `2π`-periodic. -/
theorem troughIntegrand_periodic (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b α : ℝ) :
    Function.Periodic (troughIntegrand s i₀ y b α) (2 * Real.pi) := by
  intro t
  simp only [troughIntegrand_def]
  have h1 : Real.sin ((t + 2 * Real.pi - b) / 2) * Real.sin ((t + 2 * Real.pi + b) / 2) =
      Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) :=
    sin_half_sub_mul_add_periodic b t
  have h2 := prodSinHalf_periodic s y t
  have h3 : jacksonKernel (gridJacksonDegree s i₀ y)
      ((t + 2 * Real.pi) - gridTargetDist s i₀ y) =
      jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) := by
    rw [show (t + 2 * Real.pi) - gridTargetDist s i₀ y =
      (t - gridTargetDist s i₀ y) + 2 * Real.pi by ring]
    exact jacksonKernel_periodic _ _
  have h4 : jacksonKernel (gridJacksonDegree s i₀ y)
      ((t + 2 * Real.pi) + gridTargetDist s i₀ y) =
      jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) := by
    rw [show (t + 2 * Real.pi) + gridTargetDist s i₀ y =
      (t + gridTargetDist s i₀ y) + 2 * Real.pi by ring]
    exact jacksonKernel_periodic _ _
  rw [h1, h2, h3, h4]

/-- Smoothness (`C^∞`) of `troughIntegrand s i₀ y b α`. -/
theorem troughIntegrand_contDiff (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (troughIntegrand s i₀ y b α) := by
  unfold troughIntegrand
  have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sin ((t - b) / 2)) :=
    Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)
  have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sin ((t + b) / 2)) :=
    Real.contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hj1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y)) :=
    (contDiff_jacksonKernel _).comp (contDiff_id.sub contDiff_const)
  have hj2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
    (contDiff_jacksonKernel _).comp (contDiff_id.add contDiff_const)
  exact ((hs1.mul hs2).mul (prodSinHalf_contDiff s y)).mul
    ((contDiff_const.mul hj1).add (contDiff_const.mul hj2))

/-- Continuity of `troughIntegrand s i₀ y b α`. -/
@[fun_prop] theorem continuous_troughIntegrand (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b α : ℝ) :
    Continuous (troughIntegrand s i₀ y b α) :=
  (troughIntegrand_contDiff s i₀ y b α).continuous

/-- `troughIntegrand s i₀ y b α` is a trigonometric polynomial of degree
`≤ 2 * gridJacksonDegree s i₀ y + s - 1` for any normalized grid. -/
theorem isTrigPoly_troughIntegrand {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b α : ℝ) :
    IsTrigPoly (2 * gridJacksonDegree s i₀ y + s - 1) (troughIntegrand s i₀ y b α) := by
  set N : ℕ := gridJacksonDegree s i₀ y
  have hN : 1 ≤ N := one_le_gridJacksonDegree hy
  have hsin_prod :
      IsTrigPoly 1 (fun t : ℝ ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) := by
    have heq : (fun t : ℝ ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos b - (1 / 2 : ℝ) * Real.cos (1 * t) := by
      ext t
      have h1 : Real.cos b =
          Real.cos ((t + b) / 2) * Real.cos ((t - b) / 2) +
            Real.sin ((t + b) / 2) * Real.sin ((t - b) / 2) := by
        rw [← Real.cos_sub]; congr 1; ring
      have h2 : Real.cos t =
          Real.cos ((t + b) / 2) * Real.cos ((t - b) / 2) -
            Real.sin ((t + b) / 2) * Real.sin ((t - b) / 2) := by
        rw [← Real.cos_add]; congr 1; ring
      rw [one_mul, h1, h2]
      ring
    rw [heq]
    refine (isTrigPoly_const 1 ((1 / 2 : ℝ) * Real.cos b)).sub ?_
    refine ⟨0, fun k ↦ if k = 1 then (1 / 2 : ℝ) else 0, fun _ ↦ 0, fun t ↦ ?_⟩
    simp
  have hkern : IsTrigPoly (2 * N - 2)
      (fun t : ℝ ↦ α * jacksonKernel N (t - gridTargetDist s i₀ y) +
        (1 - α) * jacksonKernel N (t + gridTargetDist s i₀ y)) := by
    have h1 := ((isTrigPoly_jacksonKernel hN).translate (-gridTargetDist s i₀ y)).smul α
    have h2 := ((isTrigPoly_jacksonKernel hN).translate (gridTargetDist s i₀ y)).smul (1 - α)
    simpa only [sub_eq_add_neg] using h1.add h2
  have hmul := (hsin_prod.mul (isTrigPoly_prodSinHalf s y)).mul hkern
  have hdeg : 1 + s + (2 * N - 2) = 2 * N + s - 1 := by omega
  rw [hdeg] at hmul
  exact hmul

/-- Punctured factorization of `troughIntegrand` on a normalized grid. -/
theorem troughIntegrand_eq_punctured {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b α t : ℝ) :
    troughIntegrand s i₀ y b α t =
      Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) *
        prodSinHalfPunctured s i₀ y t *
        (α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
         (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) := by
  rw [troughIntegrand_def, prodSinHalf_eq_punctured_mul_sin_half hy t]
  ring

private lemma deriv_troughBase_bound {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b : ℝ) :
    supNormPeriodic
        (deriv (fun t : ℝ ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) *
          prodSinHalf s y t)) ≤
      gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y := by
  set h : ℝ → ℝ := fun t ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t
  set A : ℝ → ℝ := fun t ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2)
  have hh_eq : h = fun t ↦ A t * prodSinHalfPunctured s i₀ y t := by
    ext t; dsimp only [h, A]; rw [prodSinHalf_eq_punctured_mul_sin_half hy t]; ring
  refine supNormPeriodic_le fun t ↦ ?_
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.sin ((u - b) / 2))
      ((1 / 2 : ℝ) * Real.cos ((t - b) / 2)) t := by
    convert (Real.hasDerivAt_sin ((t - b) / 2)).comp t
      (((hasDerivAt_id t).sub_const b).div_const 2) using 1
    · rfl
    · ring
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sin ((u + b) / 2))
      ((1 / 2 : ℝ) * Real.cos ((t + b) / 2)) t := by
    convert (Real.hasDerivAt_sin ((t + b) / 2)).comp t
      (((hasDerivAt_id t).add_const b).div_const 2) using 1
    · rfl
    · ring
  have hd3 : HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2))
      ((1 / 2 : ℝ) * Real.cos (t / 2)) t := by
    convert (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2) using 1
    · rfl
    · ring
  set A' : ℝ :=
    (1 / 2 : ℝ) * Real.sin t * Real.sin (t / 2) +
      (1 / 2 : ℝ) * Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.cos (t / 2)
  have hdA : HasDerivAt A A' t := by
    have hmul12 := hd1.mul hd2
    have hmul123 := hmul12.mul hd3
    refine hmul123.congr_deriv ?_
    dsimp only [A', Pi.mul_apply]
    have hsin_sum :
        Real.sin ((t - b) / 2) * Real.cos ((t + b) / 2) +
          Real.cos ((t - b) / 2) * Real.sin ((t + b) / 2) = Real.sin t := by
      rw [← Real.sin_add]
      congr 1; ring
    linear_combination (1 / 2 : ℝ) * Real.sin (t / 2) * hsin_sum
  have hdP : HasDerivAt (prodSinHalfPunctured s i₀ y)
      (deriv (prodSinHalfPunctured s i₀ y) t) t :=
    ((prodSinHalfPunctured_contDiff s i₀ y).differentiable (by decide) t).hasDerivAt
  have hdh : HasDerivAt h
      (A' * prodSinHalfPunctured s i₀ y t + A t * deriv (prodSinHalfPunctured s i₀ y) t) t := by
    rw [hh_eq]; exact hdA.mul hdP
  rw [hdh.deriv]
  have hA'_le : |A'| ≤ 1 := by
    dsimp only [A']
    have h1 : |(1 / 2 : ℝ) * Real.sin t * Real.sin (t / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (t / 2),
        abs_nonneg (Real.sin t), abs_nonneg (Real.sin (t / 2))]
    have h2 : |(1 / 2 : ℝ) * Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) *
        Real.cos (t / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h12 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| ≤ 1 := by
        nlinarith [Real.abs_sin_le_one ((t - b) / 2), Real.abs_sin_le_one ((t + b) / 2),
          abs_nonneg (Real.sin ((t - b) / 2)), abs_nonneg (Real.sin ((t + b) / 2))]
      nlinarith [Real.abs_cos_le_one (t / 2), abs_nonneg (Real.cos (t / 2))]
    linarith [abs_add_le ((1 / 2 : ℝ) * Real.sin t * Real.sin (t / 2))
      ((1 / 2 : ℝ) * Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.cos (t / 2))]
  have hA_le : |A t| ≤ 1 := by
    dsimp only [A]
    rw [abs_mul, abs_mul]
    have h12 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| ≤ 1 := by
      nlinarith [Real.abs_sin_le_one ((t - b) / 2), Real.abs_sin_le_one ((t + b) / 2),
        abs_nonneg (Real.sin ((t - b) / 2)), abs_nonneg (Real.sin ((t + b) / 2))]
    nlinarith [Real.abs_sin_le_one (t / 2), abs_nonneg (Real.sin (t / 2))]
  have hP_le := abs_prodSinHalfPunctured_le hy t
  have hP'_le := abs_deriv_prodSinHalfPunctured_le hy t
  calc
    |A' * prodSinHalfPunctured s i₀ y t + A t * deriv (prodSinHalfPunctured s i₀ y) t|
        ≤ |A' * prodSinHalfPunctured s i₀ y t| +
            |A t * deriv (prodSinHalfPunctured s i₀ y) t| := abs_add_le _ _
    _ = |A'| * |prodSinHalfPunctured s i₀ y t| +
            |A t| * |deriv (prodSinHalfPunctured s i₀ y) t| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * gridPuncturedMax s i₀ y + 1 * gridPuncturedDerivMax s i₀ y := by
        exact add_le_add
          (mul_le_mul hA'_le hP_le (abs_nonneg _) zero_le_one)
          (mul_le_mul hA_le hP'_le (abs_nonneg _) zero_le_one)
    _ = gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y := by ring

private lemma integral_troughBase_mul_jacksonKernel_sub_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b x : ℝ) :
    |(1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t) *
          jacksonKernel (gridJacksonDegree s i₀ y) (t - x)) -
      (Real.sin ((x - b) / 2) * Real.sin ((x + b) / 2) * prodSinHalf s y x)| ≤
      (5 / (gridJacksonDegree s i₀ y : ℝ)) *
        (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y) := by
  set N : ℕ := gridJacksonDegree s i₀ y
  have hN : 1 ≤ N := one_le_gridJacksonDegree hy
  set h : ℝ → ℝ := fun t ↦ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t
  have hh_per : Function.Periodic h (2 * Real.pi) := fun t ↦ by
    dsimp only [h]
    have hsin : Real.sin ((t + 2 * Real.pi - b) / 2) * Real.sin ((t + 2 * Real.pi + b) / 2) =
        Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) :=
      sin_half_sub_mul_add_periodic b t
    rw [hsin, prodSinHalf_periodic s y t]
  have hh_cd : ContDiff ℝ 1 h := by
    have hinf : ContDiff ℝ (⊤ : ℕ∞) h :=
      (Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).mul
        (Real.contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2)) |>.mul
        (prodSinHalf_contDiff s y)
    exact hinf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hprod_per : Function.Periodic (fun t ↦ h t * jacksonKernel N (t - x)) (2 * Real.pi) :=
    fun t ↦ by
      dsimp only
      rw [hh_per t, show (t + 2 * Real.pi) - x = (t - x) + 2 * Real.pi by ring,
        jacksonKernel_periodic N (t - x)]
  have hprod_cont : Continuous (fun t ↦ h t * jacksonKernel N (t - x)) :=
    hh_cd.continuous.mul ((continuous_jacksonKernel N).comp (continuous_id.sub continuous_const))
  change |(1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), h t * jacksonKernel N (t - x)) - h x| ≤
    (5 / (N : ℝ)) * (gridPuncturedMax s i₀ y + gridPuncturedDerivMax s i₀ y)
  rw [← intervalIntegral_neg_pi_pi_eq_zero_two_pi hprod_per hprod_cont]
  have hker_int : ∫ t in (-Real.pi)..Real.pi, jacksonKernel N (t - x) = Real.pi := by
    have hsh := intervalIntegral_periodic_sub_const
      (jacksonKernel_periodic N) (continuous_jacksonKernel N) (-Real.pi) x
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
    have hpi := integral_jacksonKernel_eq_pi hN
    rw [hsh]
    field_simp [Real.pi_ne_zero] at hpi ⊢
    exact hpi
  have hsplit :
      (1 / Real.pi) * (∫ t in (-Real.pi)..Real.pi, h t * jacksonKernel N (t - x)) - h x =
      (1 / Real.pi) * ∫ t in (-Real.pi)..Real.pi, (h t - h x) * jacksonKernel N (t - x) := by
    have hint1 : IntervalIntegrable (fun t ↦ h t * jacksonKernel N (t - x))
        volume (-Real.pi) Real.pi := hprod_cont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t ↦ h x * jacksonKernel N (t - x))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((continuous_jacksonKernel N).comp
        (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hfun : (fun t ↦ (h t - h x) * jacksonKernel N (t - x)) =
        fun t ↦ h t * jacksonKernel N (t - x) - h x * jacksonKernel N (t - x) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      hker_int]
    field_simp [Real.pi_ne_zero]
  rw [hsplit, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  refine (abs_integral_sub_mul_jacksonKernel_le hN hh_per hh_cd x).trans ?_
  exact mul_le_mul_of_nonneg_left (deriv_troughBase_bound hy b) (by positivity)

/-- Positivity of `Q_r(2π)` (the `α = 1` integral in Lemma 2). -/
theorem integral_troughIntegrand_one_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    0 < (1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 1 t := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set d : ℝ := gridHalfNearestDist i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set M₁ : ℝ := gridPuncturedDerivMax s i₀ y
  have hd_pos : 0 < d := gridHalfNearestDist_pos hy
  have hd_le : d ≤ Real.pi / 2 := gridHalfNearestDist_le_pi_div_two hy
  have hdStar_gt : (1 / 2 : ℝ) * d < dStar := half_gridHalfNearestDist_lt_targetDist hy
  have hdStar_le : dStar ≤ d := gridTargetDist_le hy
  have hdStar_pos : 0 < dStar := gridTargetDist_pos hy
  have h8 : d / 8 < (dStar - 2 * b) / 2 := gridHalfNearestDist_div_eight_lt hy hb_lt
  have hpi_lt_d : Real.pi / (2 * (N : ℝ)) < d / 4 := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
    have hd_gt := gridHalfNearestDist_gt_forty_div hy
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hN_pos] at hd_gt
    linarith [Real.pi_lt_d2]
  have hb_lt_pi : b < Real.pi / (2 * (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
    have hMbar_gt := two_lt_gridMbar hy
    rw [lt_div_iff₀ (by positivity)] at hb_lt ⊢
    nlinarith [Real.pi_pos]
  have hs1 : Real.sin (d / 8) < Real.sin ((dStar - b) / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs2 : Real.sin (d / 8) < Real.sin ((dStar + b) / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs3 : Real.sin (d / 8) < Real.sin (dStar / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_d8_pos : 0 < Real.sin (d / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hm_le : m ≤ prodSinHalfPunctured s i₀ y dStar :=
    gridPuncturedMin_le hy ⟨by linarith, hdStar_le⟩
  have hm_pos : 0 < m := gridPuncturedMin_pos hy
  have hI1 : m * Real.sin (d / 8) ^ 3 <
      Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * prodSinHalf s y dStar := by
    rw [prodSinHalf_eq_punctured_mul_sin_half hy dStar]
    have hsin3 : Real.sin (d / 8) ^ 3 <
        Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * Real.sin (dStar / 2) := by
      have h12 : Real.sin (d / 8) ^ 2 < Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) :=
        calc Real.sin (d / 8) ^ 2
            = Real.sin (d / 8) * Real.sin (d / 8) := by ring
          _ < Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) :=
              mul_lt_mul'' hs1 hs2 hsin_d8_pos.le hsin_d8_pos.le
      calc Real.sin (d / 8) ^ 3
          = Real.sin (d / 8) ^ 2 * Real.sin (d / 8) := by ring
        _ < (Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2)) * Real.sin (dStar / 2) :=
            mul_lt_mul'' h12 hs3 (sq_nonneg _) hsin_d8_pos.le
    calc m * Real.sin (d / 8) ^ 3
        < m * (Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * Real.sin (dStar / 2)) :=
          mul_lt_mul_of_pos_left hsin3 hm_pos
      _ ≤ prodSinHalfPunctured s i₀ y dStar *
            (Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * Real.sin (dStar / 2)) := by
          gcongr
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      _ = Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) *
            (prodSinHalfPunctured s i₀ y dStar * Real.sin (dStar / 2)) := by ring
  have herr :
      |(1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t) *
            jacksonKernel N (t - dStar)) -
        (Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * prodSinHalf s y dStar)| ≤
      (5 / (N : ℝ)) * (M + M₁) :=
    integral_troughBase_mul_jacksonKernel_sub_le hy b dStar
  have h3 : (5 / (N : ℝ)) * (M + M₁) ≤ m * Real.sin (d / 8) ^ 3 :=
    gridJacksonDegree_spec hy
  have hfun : (fun t ↦ troughIntegrand s i₀ y b 1 t) =
      fun t ↦ (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t) *
        jacksonKernel N (t - dStar) := by
    ext t; simp [troughIntegrand_def, N, dStar]
  rw [← hfun] at herr
  linarith [(abs_le.mp herr).1]

/-- Negativity of `Q_l(2π)` (the `α = 0` integral in Lemma 2). -/
theorem integral_troughIntegrand_zero_neg {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 0 t) < 0 := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set d : ℝ := gridHalfNearestDist i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set M₁ : ℝ := gridPuncturedDerivMax s i₀ y
  have hd_pos : 0 < d := gridHalfNearestDist_pos hy
  have hd_le : d ≤ Real.pi / 2 := gridHalfNearestDist_le_pi_div_two hy
  have hdStar_gt : (1 / 2 : ℝ) * d < dStar := half_gridHalfNearestDist_lt_targetDist hy
  have hdStar_le : dStar ≤ d := gridTargetDist_le hy
  have h8 : d / 8 < (dStar - 2 * b) / 2 := gridHalfNearestDist_div_eight_lt hy hb_lt
  have hpi_lt_d : Real.pi / (2 * (N : ℝ)) < d / 4 := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
    have hd_gt := gridHalfNearestDist_gt_forty_div hy
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hN_pos] at hd_gt
    linarith [Real.pi_lt_d2]
  have hb_lt_pi : b < Real.pi / (2 * (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
    have hMbar_gt := two_lt_gridMbar hy
    rw [lt_div_iff₀ (by positivity)] at hb_lt ⊢
    nlinarith [Real.pi_pos]
  have hs1 : Real.sin (d / 8) < Real.sin ((dStar - b) / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs2 : Real.sin (d / 8) < Real.sin ((dStar + b) / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs3 : Real.sin (d / 8) < Real.sin (dStar / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_d8_pos : 0 < Real.sin (d / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hm_le : m ≤ prodSinHalfPunctured s i₀ y (-dStar) :=
    gridPuncturedMin_le hy ⟨by linarith, by linarith⟩
  have hm_pos : 0 < m := gridPuncturedMin_pos hy
  have hI1 : Real.sin ((-dStar - b) / 2) * Real.sin ((-dStar + b) / 2) * prodSinHalf s y (-dStar) <
      -(m * Real.sin (d / 8) ^ 3) := by
    rw [prodSinHalf_eq_punctured_mul_sin_half hy (-dStar)]
    have hneg1 : Real.sin ((-dStar - b) / 2) = -Real.sin ((dStar + b) / 2) := by
      rw [show (-dStar - b) / 2 = -((dStar + b) / 2) by ring, Real.sin_neg]
    have hneg2 : Real.sin ((-dStar + b) / 2) = -Real.sin ((dStar - b) / 2) := by
      rw [show (-dStar + b) / 2 = -((dStar - b) / 2) by ring, Real.sin_neg]
    have hneg3 : Real.sin (-dStar / 2) = -Real.sin (dStar / 2) := by
      rw [show -dStar / 2 = -(dStar / 2) by ring, Real.sin_neg]
    rw [hneg1, hneg2, hneg3]
    have hsin3 : Real.sin (d / 8) ^ 3 <
        Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) * Real.sin (dStar / 2) := by
      have h12 : Real.sin (d / 8) ^ 2 < Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) :=
        calc Real.sin (d / 8) ^ 2
            = Real.sin (d / 8) * Real.sin (d / 8) := by ring
          _ < Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) :=
              mul_lt_mul'' hs2 hs1 hsin_d8_pos.le hsin_d8_pos.le
      calc Real.sin (d / 8) ^ 3
          = Real.sin (d / 8) ^ 2 * Real.sin (d / 8) := by ring
        _ < (Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2)) * Real.sin (dStar / 2) :=
            mul_lt_mul'' h12 hs3 (sq_nonneg _) hsin_d8_pos.le
    have hpos_prod : m * Real.sin (d / 8) ^ 3 <
        prodSinHalfPunctured s i₀ y (-dStar) *
          (Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) * Real.sin (dStar / 2)) := by
      calc m * Real.sin (d / 8) ^ 3
          < m * (Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) * Real.sin (dStar / 2)) :=
            mul_lt_mul_of_pos_left hsin3 hm_pos
        _ ≤ prodSinHalfPunctured s i₀ y (-dStar) *
              (Real.sin ((dStar + b) / 2) * Real.sin ((dStar - b) / 2) * Real.sin (dStar / 2)) := by
            gcongr
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have herr :
      |(1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t) *
            jacksonKernel N (t - (-dStar))) -
        (Real.sin ((-dStar - b) / 2) * Real.sin ((-dStar + b) / 2) *
          prodSinHalf s y (-dStar))| ≤
      (5 / (N : ℝ)) * (M + M₁) :=
    integral_troughBase_mul_jacksonKernel_sub_le hy b (-dStar)
  have h3 : (5 / (N : ℝ)) * (M + M₁) ≤ m * Real.sin (d / 8) ^ 3 :=
    gridJacksonDegree_spec hy
  have hfun : (fun t ↦ troughIntegrand s i₀ y b 0 t) =
      fun t ↦ (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf s y t) *
        jacksonKernel N (t - (-dStar)) := by
    ext t; simp [troughIntegrand_def, N, dStar, sub_neg_eq_add]
  rw [← hfun] at herr
  linarith [(abs_le.mp herr).2]

/-- Canonical choice of `α_b = -Q_l(2π) / (Q_r(2π) - Q_l(2π))` for Lemma 2. -/
def gridAlpha (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) : ℝ :=
  let qr : ℝ := (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 1 t)
  let ql : ℝ := (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 0 t)
  (-ql) / (qr - ql)

/-- Positivity `0 < α_b` for any normalized grid and `b` in regime (9). -/
theorem gridAlpha_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    0 < gridAlpha s i₀ y b := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  dsimp only [gridAlpha]
  exact div_pos (neg_pos.mpr hql) (sub_pos.mpr (hql.trans hqr))

/-- Upper bound `α_b < 1` for any normalized grid and `b` in regime (9). -/
theorem gridAlpha_lt_one {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    gridAlpha s i₀ y b < 1 := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  dsimp only [gridAlpha]
  rw [div_lt_one (sub_pos.mpr (hql.trans hqr))]
  linarith

/-- Eq. (11) for `gridAlpha s i₀ y b`: `∫_0^{2π} troughIntegrand s i₀ y b (gridAlpha ...) t dt = 0`.
-/
theorem integral_troughIntegrand_gridAlpha (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ)
    (hne :
      (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 1 t) -
      (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 0 t) ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t = 0 := by
  set α : ℝ := gridAlpha s i₀ y b
  have hint1 : IntervalIntegrable (troughIntegrand s i₀ y b 1) volume 0 (2 * Real.pi) :=
    (continuous_troughIntegrand s i₀ y b 1).intervalIntegrable _ _
  have hint0 : IntervalIntegrable (troughIntegrand s i₀ y b 0) volume 0 (2 * Real.pi) :=
    (continuous_troughIntegrand s i₀ y b 0).intervalIntegrable _ _
  have hlin : (fun t ↦ troughIntegrand s i₀ y b α t) =
      fun t ↦ α * troughIntegrand s i₀ y b 1 t + (1 - α) * troughIntegrand s i₀ y b 0 t := by
    ext t; simp [troughIntegrand_def]; ring
  rw [hlin, intervalIntegral.integral_add (hint1.const_mul α) (hint0.const_mul (1 - α)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set Ir : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 1 t
  set Il : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b 0 t
  have hden : Ir - Il ≠ 0 := by
    intro h
    apply hne
    have hmul0 : (1 / Real.pi) * Ir - (1 / Real.pi) * Il = 0 := by
      rw [← mul_sub, h, mul_zero]
    exact hmul0
  have hα_eq : α = (-Il) / (Ir - Il) := by
    dsimp only [α, gridAlpha, Ir, Il]
    field_simp [Real.pi_ne_zero, hden]
  rw [hα_eq]
  field_simp [hden]
  ring

/-- **Lemma 2** (`arXiv:1404.6338`, eq. (11)): for every normalized alternation grid `Y` and
every `0 < b < π / (2 N M̄)`, there exists `α_b ∈ (0, 1)` such that
`Q(2π; b) = (1 / π) ∫_0^{2π} sin((t - b) / 2) sin((t + b) / 2) Π(t) *`
`(α_b J_N(t - d^*) + (1 - α_b) J_N(t + d^*)) dt = 0`. -/
theorem exists_alpha_integral_eq_zero {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        troughIntegrand s i₀ y b α t) = 0 := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  refine ⟨gridAlpha s i₀ y b, gridAlpha_pos hy hb_pos hb_lt, gridAlpha_lt_one hy hb_pos hb_lt, ?_⟩
  rw [integral_troughIntegrand_gridAlpha s i₀ y b (sub_ne_zero.mpr (hql.trans hqr).ne'), mul_zero]

/-- Equality (11) implies that `x ↦ (1 / π) ∫_0^x troughIntegrand s i₀ y b α t dt` is a
trigonometric polynomial of degree `≤ 2N + s - 1`. -/
theorem isTrigPoly_troughAntideriv {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b α : ℝ)
    (hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b α t = 0) :
    IsTrigPoly (2 * gridJacksonDegree s i₀ y + s - 1)
      (fun x : ℝ ↦ (1 / Real.pi) * ∫ t in (0 : ℝ)..x, troughIntegrand s i₀ y b α t) :=
  (isTrigPoly_integral_of_integral_two_pi_eq_zero
    (isTrigPoly_troughIntegrand hy b α) hint0).smul (1 / Real.pi)

end Lemma2

/-! ### 2. Definition 2: Right and Left `b`-Troughs (with Corrected Endpoint) -/

section TroughDefinitions

/-- **Definition 2 (Right `b`-trough)**: $2\pi$-periodic $C^{(4)}$ function `K_{r,b}` with
`0 ≤ K_{r,b} ≤ 1`, `K_{r,b} = 0` on `[-M̄ b / 2, b]`, and
`K_{r,b} = 1` on `[-π, -M̄ b] ∪ [2b, π]`. -/
def IsRightTrough (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) (K : ℝ → ℝ) : Prop :=
  Function.Periodic K (2 * Real.pi) ∧
    ContDiff ℝ 4 K ∧
    (∀ x : ℝ, 0 ≤ K x ∧ K x ≤ 1) ∧
    (∀ x ∈ Set.Icc (-(gridMbar s i₀ y * b / 2)) b, K x = 0) ∧
    (∀ x ∈ Set.Icc (-Real.pi) (-(gridMbar s i₀ y * b)) ∪ Set.Icc (2 * b) Real.pi, K x = 1)

/-- **Definition 2 (Left `b`-trough, corrected)**: $2\pi$-periodic $C^{(4)}$ function `K_{l,b}` with
`0 ≤ K_{l,b} ≤ 1`, `K_{l,b} = 0` on `[-b, M̄ b / 2]`, and
`K_{l,b} = 1` on `[-π, -2b] ∪ [M̄ b, π]`. (See `IsLeftTroughLiteral` for the unscaled `[M̄, π]`
misprint in the source preprint.) -/
def IsLeftTrough (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) (K : ℝ → ℝ) : Prop :=
  Function.Periodic K (2 * Real.pi) ∧
    ContDiff ℝ 4 K ∧
    (∀ x : ℝ, 0 ≤ K x ∧ K x ≤ 1) ∧
    (∀ x ∈ Set.Icc (-b) (gridMbar s i₀ y * b / 2), K x = 0) ∧
    (∀ x ∈ Set.Icc (-Real.pi) (-2 * b) ∪ Set.Icc (gridMbar s i₀ y * b) Real.pi, K x = 1)

/-- **Literal Definition 2 (`arXiv:1404.6338`, eq. (12))**: literal source wording with `[M̄, π]`
in place of `[M̄ b, π]`. Since `M̄ > π`, `[M̄, π] = ∅`, which makes Lemma 4 false. -/
def IsLeftTroughLiteral (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) (K : ℝ → ℝ) : Prop :=
  Function.Periodic K (2 * Real.pi) ∧
    ContDiff ℝ 4 K ∧
    (∀ x : ℝ, 0 ≤ K x ∧ K x ≤ 1) ∧
    (∀ x ∈ Set.Icc (-b) (gridMbar s i₀ y * b / 2), K x = 0) ∧
    (∀ x ∈ Set.Icc (-Real.pi) (-2 * b) ∪ Set.Icc (gridMbar s i₀ y) Real.pi, K x = 1)

/-- Smooth cutoff seed on `[-π, π]` for the right `b`-trough `K_{r,b}`. -/
def rightTroughBase (Mbar b x : ℝ) : ℝ :=
  Real.smoothTransition (((-(Mbar * b / 2)) - x) / (Mbar * b / 2)) +
    Real.smoothTransition ((x - b) / b)

/-- Smooth cutoff seed on `[-π, π]` for the left `b`-trough `K_{l,b}`. -/
def leftTroughBase (Mbar b x : ℝ) : ℝ :=
  Real.smoothTransition ((-b - x) / b) +
    Real.smoothTransition ((x - Mbar * b / 2) / (Mbar * b / 2))

/-- Canonical $C^\infty$ $2\pi$-periodic right `b`-trough `K_{r,b}`. -/
def rightTroughFun (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) : ℝ → ℝ :=
  PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi)
    (rightTroughBase (gridMbar s i₀ y) b)

/-- Canonical $C^\infty$ $2\pi$-periodic left `b`-trough `K_{l,b}`. -/
def leftTroughFun (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) : ℝ → ℝ :=
  PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi)
    (leftTroughBase (gridMbar s i₀ y) b)

private lemma smoothTransition_pair_bounds {u v : ℝ} (huv : ¬ (0 < u ∧ 0 < v)) :
    0 ≤ Real.smoothTransition u + Real.smoothTransition v ∧
      Real.smoothTransition u + Real.smoothTransition v ≤ 1 := by
  refine ⟨add_nonneg (Real.smoothTransition.nonneg u) (Real.smoothTransition.nonneg v), ?_⟩
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.smoothTransition.zero_of_nonpos hu, zero_add]
    exact Real.smoothTransition.le_one v
  · have hv : v ≤ 0 := not_lt.mp fun hv' ↦ huv ⟨hu, hv'⟩
    rw [Real.smoothTransition.zero_of_nonpos hv, add_zero]
    exact Real.smoothTransition.le_one u

private lemma rightTroughBase_contDiff (Mbar b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rightTroughBase Mbar b) := by
  unfold rightTroughBase
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ Real.smoothTransition (((-(Mbar * b / 2)) - x) / (Mbar * b / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.smoothTransition ((x - b) / b)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact h1.add h2

private lemma leftTroughBase_contDiff (Mbar b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (leftTroughBase Mbar b) := by
  unfold leftTroughBase
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.smoothTransition ((-b - x) / b)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ Real.smoothTransition ((x - Mbar * b / 2) / (Mbar * b / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact h1.add h2

/-- Smoothness (`C^∞`) of `rightTroughFun`. -/
theorem rightTroughFun_contDiff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ContDiff ℝ (⊤ : ℕ∞) (rightTroughFun s i₀ y b) := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hN : 1 ≤ gridJacksonDegree s i₀ y := one_le_gridJacksonDegree hy
  have hMbar_gt := two_lt_gridMbar hy
  have hMb_lt : Mbar * b < Real.pi / 2 := by
    have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y := by exact_mod_cast hN
    have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by exact_mod_cast hN
    rw [lt_div_iff₀ (by positivity)] at hb_lt
    nlinarith [Real.pi_pos]
  have h2b_lt : 2 * b < Real.pi / 2 := by nlinarith
  refine periodicExtend_smooth_of_one_near_ends (rightTroughBase_contDiff Mbar b)
    (by positivity) (by linarith [Real.pi_pos]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · dsimp only [rightTroughBase]
    have hMb2 : 0 < Mbar * b / 2 := by positivity
    have hu : 1 ≤ (-(Mbar * b / 2) - x) / (Mbar * b / 2) := by
      rw [le_div_iff₀ hMb2]; linarith [hx.2]
    have hv : (x - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hb_pos.le
    rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
  · dsimp only [rightTroughBase]
    have hMb2 : 0 < Mbar * b / 2 := by positivity
    have hu : (-(Mbar * b / 2) - x) / (Mbar * b / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hMb2.le
    have hv : 1 ≤ (x - b) / b := by
      rw [le_div_iff₀ hb_pos]; linarith [hx.1]
    rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv, zero_add]

/-- Smoothness (`C^∞`) of `leftTroughFun`. -/
theorem leftTroughFun_contDiff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ContDiff ℝ (⊤ : ℕ∞) (leftTroughFun s i₀ y b) := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hN : 1 ≤ gridJacksonDegree s i₀ y := one_le_gridJacksonDegree hy
  have hMbar_gt := two_lt_gridMbar hy
  have hMb_lt : Mbar * b < Real.pi / 2 := by
    have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y := by exact_mod_cast hN
    have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by exact_mod_cast hN
    rw [lt_div_iff₀ (by positivity)] at hb_lt
    nlinarith [Real.pi_pos]
  have h2b_lt : 2 * b < Real.pi / 2 := by nlinarith
  refine periodicExtend_smooth_of_one_near_ends (leftTroughBase_contDiff Mbar b)
    (by positivity) (by linarith [Real.pi_pos]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · dsimp only [leftTroughBase]
    have hMb2 : 0 < Mbar * b / 2 := by positivity
    have hu : 1 ≤ (-b - x) / b := by rw [le_div_iff₀ hb_pos]; linarith [hx.2]
    have hv : (x - Mbar * b / 2) / (Mbar * b / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hMb2.le
    rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
  · dsimp only [leftTroughBase]
    have hMb2 : 0 < Mbar * b / 2 := by positivity
    have hu : (-b - x) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hb_pos.le
    have hv : 1 ≤ (x - Mbar * b / 2) / (Mbar * b / 2) := by
      rw [le_div_iff₀ hMb2]; linarith [hx.1]
    rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv, zero_add]

/-- Verification that `rightTroughFun s i₀ y b` satisfies `IsRightTrough`. -/
theorem isRightTrough_rightTroughFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    IsRightTrough s i₀ y b (rightTroughFun s i₀ y b) := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hMbar_gt := two_lt_gridMbar hy
  have hMb2 : 0 < Mbar * b / 2 := by positivity
  have hper : Function.Periodic (rightTroughFun s i₀ y b) (2 * Real.pi) :=
    PeriodicExtension.periodic_periodicExtend two_pi_pos''.ne' _
  have hcd : ContDiff ℝ 4 (rightTroughFun s i₀ y b) :=
    (rightTroughFun_contDiff hy hb_pos hb_lt).of_le
      (WithTop.coe_le_coe.mpr (le_top : (4 : ℕ∞) ≤ ⊤))
  have hbnd : ∀ x : ℝ, 0 ≤ rightTroughFun s i₀ y b x ∧ rightTroughFun s i₀ y b x ≤ 1 := by
    intro x
    dsimp only [rightTroughFun]
    rw [PeriodicExtension.periodicExtend_apply]
    dsimp only [rightTroughBase]
    refine smoothTransition_pair_bounds ?_
    rintro ⟨h1, h2⟩
    rw [lt_div_iff₀ hMb2, zero_mul] at h1
    rw [lt_div_iff₀ hb_pos, zero_mul] at h2
    linarith
  have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hIcc : Set.EqOn (rightTroughFun s i₀ y b) (rightTroughBase Mbar b)
      (Set.Icc (-Real.pi) Real.pi) := by
    have hbase := PeriodicExtension.eqOn_periodicExtend_Icc (a := -Real.pi) (P := 2 * Real.pi)
      (g := rightTroughBase Mbar b) two_pi_pos'' ?_
    · change Set.EqOn (PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi)
        (rightTroughBase Mbar b)) (rightTroughBase Mbar b) (Set.Icc (-Real.pi) Real.pi)
      rwa [hpi_eq] at hbase
    · rw [hpi_eq]
      have hL : rightTroughBase Mbar b (-Real.pi) = 1 := by
        dsimp only [rightTroughBase]
        have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        rw [lt_div_iff₀ (by positivity)] at hb_lt
        have hu : 1 ≤ (-(Mbar * b / 2) - -Real.pi) / (Mbar * b / 2) := by
          rw [le_div_iff₀ hMb2]; nlinarith [Real.pi_pos]
        have hv : (-Real.pi - b) / b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hb_pos.le
        rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv,
          add_zero]
      have hR : rightTroughBase Mbar b Real.pi = 1 := by
        dsimp only [rightTroughBase]
        have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        rw [lt_div_iff₀ (by positivity)] at hb_lt
        have hu : (-(Mbar * b / 2) - Real.pi) / (Mbar * b / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hMb2.le
        have hv : 1 ≤ (Real.pi - b) / b := by
          rw [le_div_iff₀ hb_pos]; nlinarith [Real.pi_pos]
        rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv,
          zero_add]
      exact hL.trans hR.symm
  refine ⟨hper, hcd, hbnd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi := by
      have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
        by exact_mod_cast one_le_gridJacksonDegree hy
      have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
        by exact_mod_cast one_le_gridJacksonDegree hy
      rw [lt_div_iff₀ (by positivity)] at hb_lt
      exact ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    rw [hIcc hx_pi]
    dsimp only [rightTroughBase]
    have hu : (-(Mbar * b / 2) - x) / (Mbar * b / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hMb2.le
    have hv : (x - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hb_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
  · rcases hx with hx | hx
    · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
      rw [hIcc hx_pi]
      dsimp only [rightTroughBase]
      have hu : 1 ≤ (-(Mbar * b / 2) - x) / (Mbar * b / 2) := by
        rw [le_div_iff₀ hMb2]; linarith [hx.2]
      have hv : (x - b) / b ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hb_pos.le
      rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
    · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨(by linarith [Real.pi_pos] : -Real.pi ≤ 2 * b).trans hx.1, hx.2⟩
      rw [hIcc hx_pi]
      dsimp only [rightTroughBase]
      have hu : (-(Mbar * b / 2) - x) / (Mbar * b / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hMb2.le
      have hv : 1 ≤ (x - b) / b := by
        rw [le_div_iff₀ hb_pos]; linarith [hx.1]
      rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv, zero_add]

/-- Verification that `leftTroughFun s i₀ y b` satisfies `IsLeftTrough`. -/
theorem isLeftTrough_leftTroughFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    IsLeftTrough s i₀ y b (leftTroughFun s i₀ y b) := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hMbar_gt := two_lt_gridMbar hy
  have hMb2 : 0 < Mbar * b / 2 := by positivity
  have hper : Function.Periodic (leftTroughFun s i₀ y b) (2 * Real.pi) :=
    PeriodicExtension.periodic_periodicExtend two_pi_pos''.ne' _
  have hcd : ContDiff ℝ 4 (leftTroughFun s i₀ y b) :=
    (leftTroughFun_contDiff hy hb_pos hb_lt).of_le
      (WithTop.coe_le_coe.mpr (le_top : (4 : ℕ∞) ≤ ⊤))
  have hbnd : ∀ x : ℝ, 0 ≤ leftTroughFun s i₀ y b x ∧ leftTroughFun s i₀ y b x ≤ 1 := by
    intro x
    dsimp only [leftTroughFun]
    rw [PeriodicExtension.periodicExtend_apply]
    dsimp only [leftTroughBase]
    refine smoothTransition_pair_bounds ?_
    rintro ⟨h1, h2⟩
    rw [lt_div_iff₀ hb_pos, zero_mul] at h1
    rw [lt_div_iff₀ hMb2, zero_mul] at h2
    linarith
  have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hIcc : Set.EqOn (leftTroughFun s i₀ y b) (leftTroughBase Mbar b)
      (Set.Icc (-Real.pi) Real.pi) := by
    have hbase := PeriodicExtension.eqOn_periodicExtend_Icc (a := -Real.pi) (P := 2 * Real.pi)
      (g := leftTroughBase Mbar b) two_pi_pos'' ?_
    · change Set.EqOn (PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi)
        (leftTroughBase Mbar b)) (leftTroughBase Mbar b) (Set.Icc (-Real.pi) Real.pi)
      rwa [hpi_eq] at hbase
    · rw [hpi_eq]
      have hL : leftTroughBase Mbar b (-Real.pi) = 1 := by
        dsimp only [leftTroughBase]
        have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        rw [lt_div_iff₀ (by positivity)] at hb_lt
        have hu : 1 ≤ (-b - -Real.pi) / b := by
          rw [le_div_iff₀ hb_pos]; nlinarith [Real.pi_pos]
        have hv : (-Real.pi - Mbar * b / 2) / (Mbar * b / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hMb2.le
        rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv,
          add_zero]
      have hR : leftTroughBase Mbar b Real.pi = 1 := by
        dsimp only [leftTroughBase]
        have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
          by exact_mod_cast one_le_gridJacksonDegree hy
        rw [lt_div_iff₀ (by positivity)] at hb_lt
        have hu : (-b - Real.pi) / b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hb_pos.le
        have hv : 1 ≤ (Real.pi - Mbar * b / 2) / (Mbar * b / 2) := by
          rw [le_div_iff₀ hMb2]; nlinarith [Real.pi_pos]
        rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv,
          zero_add]
      exact hL.trans hR.symm
  refine ⟨hper, hcd, hbnd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi := by
      have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
        by exact_mod_cast one_le_gridJacksonDegree hy
      have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y :=
        by exact_mod_cast one_le_gridJacksonDegree hy
      rw [lt_div_iff₀ (by positivity)] at hb_lt
      exact ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    rw [hIcc hx_pi]
    dsimp only [leftTroughBase]
    have hu : (-b - x) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hb_pos.le
    have hv : (x - Mbar * b / 2) / (Mbar * b / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hMb2.le
    rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
  · rcases hx with hx | hx
    · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
      rw [hIcc hx_pi]
      dsimp only [leftTroughBase]
      have hu : 1 ≤ (-b - x) / b := by
        rw [le_div_iff₀ hb_pos]; linarith [hx.2]
      have hv : (x - Mbar * b / 2) / (Mbar * b / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hMb2.le
      rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos hv, add_zero]
    · have hx_pi : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨(by linarith [Real.pi_pos] : -Real.pi ≤ Mbar * b).trans hx.1, hx.2⟩
      rw [hIcc hx_pi]
      dsimp only [leftTroughBase]
      have hu : (-b - x) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hb_pos.le
      have hv : 1 ≤ (x - Mbar * b / 2) / (Mbar * b / 2) := by
        rw [le_div_iff₀ hMb2]; linarith [hx.1]
      rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le hv, zero_add]

end TroughDefinitions

end Papers.arxiv_1404_6338
