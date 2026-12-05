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

public import Papers.arxiv_1404_6338.TroughTroughs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trough Sign Estimates and Balanced Smooth Cutoff (Lemmas 3–5)

This module formalizes Lemmas 3, 4, and 5 of Pleshakov (`arXiv:1404.6338`, equation (13)):

* **Lemmas 3 & 4 (`integral_rightTrough_pos`, `integral_leftTrough_neg`)**:
  Strict sign estimates for integrals weighted by `K_{r,b}` (`> 0`) and `K_{l,b}` (`< 0`).
* **Lemma 5 (`exists_balancedCutoff`, `balancedCutoffFun`, `balancedCutoffWeight`)**:
  Existence and canonical realization of a $2\pi$-periodic smooth cutoff `K_b` satisfying
  `K_b = 0` on `[-b, b]`, `K_b = 1` on `[-π, -\overline M b] ∪ [\overline M b, π]`,
  `0 ≤ K_b ≤ 1`, and eq. (13).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Real

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos_tc : 0 < 2 * Real.pi := by positivity

/-! ### 1. Lemmas 3 & 4: Sign Estimates for Trough-Weighted Integrals -/

section Lemma3And4

/-- Pointwise nonnegativity and `π * M̃` upper bound for the convex combination of shifted
Jackson kernels `α * J_N(t - d^*) + (1 - α) * J_N(t + d^*)`. -/
theorem kernel_convex_bounds {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ) :
    0 ≤ α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
      (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) ∧
    α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
      (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) ≤
      Real.pi * gridKernelMax s i₀ y := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  have hj1_nn : 0 ≤ jacksonKernel N (t - dStar) := jacksonKernel_nonneg N _
  have hj2_nn : 0 ≤ jacksonKernel N (t + dStar) := jacksonKernel_nonneg N _
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  refine ⟨add_nonneg (mul_nonneg hα0 hj1_nn) (mul_nonneg h1a hj2_nn), ?_⟩
  have hm1 : jacksonKernel N (t - dStar) ≤ Real.pi * gridKernelMax s i₀ y := by
    have h := one_div_pi_mul_jacksonKernel_le (s := s) (i₀ := i₀) (y := y) (t - dStar)
    rw [one_div, inv_mul_le_iff₀ Real.pi_pos] at h
    exact h
  have hm2 : jacksonKernel N (t + dStar) ≤ Real.pi * gridKernelMax s i₀ y := by
    have h := one_div_pi_mul_jacksonKernel_le (s := s) (i₀ := i₀) (y := y) (t + dStar)
    rw [one_div, inv_mul_le_iff₀ Real.pi_pos] at h
    exact h
  calc α * jacksonKernel N (t - dStar) + (1 - α) * jacksonKernel N (t + dStar)
      ≤ α * (Real.pi * gridKernelMax s i₀ y) + (1 - α) * (Real.pi * gridKernelMax s i₀ y) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 hα0) (mul_le_mul_of_nonneg_left hm2 h1a)
    _ = Real.pi * gridKernelMax s i₀ y := by ring

private lemma kernel_convex_lower_on {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {b t : ℝ} (ht_lo : -(gridMbar s i₀ y * b) ≤ t) (ht_hi : t ≤ gridMbar s i₀ y * b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    Real.pi * gridKernelMin s i₀ y ≤
      α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
      (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast one_le_gridJacksonDegree hy
  have hMbar_pos : 0 < gridMbar s i₀ y := by linarith [two_lt_gridMbar hy]
  have hMb_lt : gridMbar s i₀ y * b < Real.pi / (2 * (N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)] at hb_lt ⊢
    nlinarith
  have ht_mem : t ∈ Set.Icc (-(Real.pi / (2 * (N : ℝ)))) (Real.pi / (2 * (N : ℝ))) :=
    ⟨by linarith, by linarith⟩
  have hsub := gridKernelMin_le_sub hy ht_mem
  have hadd := gridKernelMin_le_add hy ht_mem
  rw [one_div, le_inv_mul_iff₀ Real.pi_pos] at hsub hadd
  calc Real.pi * gridKernelMin s i₀ y
      = α * (Real.pi * gridKernelMin s i₀ y) + (1 - α) * (Real.pi * gridKernelMin s i₀ y) := by
        ring
    _ ≤ α * jacksonKernel N (t - dStar) + (1 - α) * jacksonKernel N (t + dStar) :=
        add_le_add (mul_le_mul_of_nonneg_left hsub hα0)
          (mul_le_mul_of_nonneg_left hadd (sub_nonneg.mpr hα1))

private lemma gridMbar_mul_bounds {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ}
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    gridMbar s i₀ y * b < Real.pi / 2 ∧
      gridMbar s i₀ y * b ≤ gridHalfNearestDist i₀ y := by
  have hMbar_gt := two_lt_gridMbar hy
  have hN1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by
    exact_mod_cast one_le_gridJacksonDegree hy
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y := by linarith
  have hd_gt : 40 / (gridJacksonDegree s i₀ y : ℝ) < gridHalfNearestDist i₀ y :=
    gridHalfNearestDist_gt_forty_div hy
  rw [lt_div_iff₀ (by positivity)] at hb_lt
  rw [div_lt_iff₀ hN_pos] at hd_gt
  refine ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_lt_d2]⟩

private lemma mbar_compare_ineq {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b) :
    9 * Real.pi * gridPuncturedMax s i₀ y * gridKernelMax s i₀ y * b ^ 4 / 2 <
      2 * gridPuncturedMin s i₀ y * gridKernelMin s i₀ y *
        (1 - gridMbar s i₀ y / 2) ^ 2 * b ^ 4 / Real.pi ^ 3 := by
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set mT : ℝ := gridKernelMin s i₀ y
  set MT : ℝ := gridKernelMax s i₀ y
  have hm_pos : 0 < m := gridPuncturedMin_pos hy
  have hmT_pos : 0 < mT := gridKernelMin_pos hy
  have hM_pos : 0 < M := hm_pos.trans_le (gridPuncturedMin_le_max hy)
  have hMT_pos : 0 < MT := hmT_pos.trans_le (gridKernelMin_le_max hy)
  have hden_pos : 0 < m * mT := mul_pos hm_pos hmT_pos
  have hnum_nonneg : 0 ≤ (M * MT) / (m * mT) := by positivity
  have hsub_eq : 1 - gridMbar s i₀ y / 2 =
      -(Real.pi ^ 3 / 2) * Real.sqrt ((M * MT) / (m * mT)) := by
    rw [gridMbar_def]
    dsimp only [m, M, mT, MT]
    ring
  have hsq : (1 - gridMbar s i₀ y / 2) ^ 2 = (Real.pi ^ 6 / 4) * ((M * MT) / (m * mT)) := by
    rw [hsub_eq, mul_pow, Real.sq_sqrt hnum_nonneg]
    ring
  have hrhs_eq : 2 * m * mT * (1 - gridMbar s i₀ y / 2) ^ 2 * b ^ 4 / Real.pi ^ 3 =
      (Real.pi ^ 3 / 2) * M * MT * b ^ 4 := by
    rw [hsq]
    field_simp [Real.pi_ne_zero, hm_pos.ne', hmT_pos.ne']
    ring
  rw [hrhs_eq]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_sq : 9 < Real.pi ^ 2 := by nlinarith
  have hcoeff : 9 * Real.pi / 2 < Real.pi ^ 3 / 2 := by nlinarith
  have hfac : 0 < M * MT * b ^ 4 := by positivity
  nlinarith

private lemma troughIntegrand_nonpos_left {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t : ℝ} (ht1 : -(gridMbar s i₀ y * b) ≤ t) (ht2 : t ≤ -b) :
    troughIntegrand s i₀ y b α t ≤ 0 := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hMbar_gt := two_lt_gridMbar hy
  obtain ⟨hMb_lt, hMb_le_d⟩ := gridMbar_mul_bounds hy hb_lt
  rw [troughIntegrand_eq_punctured hy b α t]
  have hs_sub : Real.sin ((t - b) / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  have hs_add : Real.sin ((t + b) / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  have hs_half : Real.sin (t / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  have hP_pos : 0 < prodSinHalfPunctured s i₀ y t :=
    prodSinHalfPunctured_pos_of_mem_Ioo hy ⟨by linarith, by linarith⟩
  have hW_nn := (kernel_convex_bounds (s := s) (i₀ := i₀) (y := y) hα0 hα1 t).1
  have hprod12 : 0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) :=
    mul_nonneg_of_nonpos_of_nonpos hs_sub hs_add
  have hprod123 : Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hprod12 hs_half
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hprod123 hP_pos.le) hW_nn

private lemma troughIntegrand_nonneg_right {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t : ℝ} (ht1 : b ≤ t) (ht2 : t ≤ gridMbar s i₀ y * b) :
    0 ≤ troughIntegrand s i₀ y b α t := by
  set Mbar : ℝ := gridMbar s i₀ y
  have hMbar_gt := two_lt_gridMbar hy
  obtain ⟨hMb_lt, hMb_le_d⟩ := gridMbar_mul_bounds hy hb_lt
  rw [troughIntegrand_eq_punctured hy b α t]
  have hs_sub : 0 ≤ Real.sin ((t - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs_add : 0 ≤ Real.sin ((t + b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs_half : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hP_pos : 0 < prodSinHalfPunctured s i₀ y t :=
    prodSinHalfPunctured_pos_of_mem_Ioo hy ⟨by linarith, by linarith⟩
  have hW_nn := (kernel_convex_bounds (s := s) (i₀ := i₀) (y := y) hα0 hα1 t).1
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs_sub hs_add) hs_half) hP_pos.le) hW_nn

/-- **Lemma 3** (`arXiv:1404.6338`): for any right `b`-trough `K_{r,b}` (Definition 2),
`∫_{-π}^π K_{r,b}(t) sin((t - b) / 2) sin((t + b) / 2) Π(t) *`
`(α_b J_N(t - d^*) + (1 - α_b) J_N(t + d^*)) dt > 0`. -/
theorem integral_rightTrough_pos {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b α t = 0)
    {K : ℝ → ℝ} (hK : IsRightTrough s i₀ y b K) :
    0 < ∫ t in (-Real.pi)..Real.pi, K t * troughIntegrand s i₀ y b α t := by
  set Mbar : ℝ := gridMbar s i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set mT : ℝ := gridKernelMin s i₀ y
  set MT : ℝ := gridKernelMax s i₀ y
  set F : ℝ → ℝ := troughIntegrand s i₀ y b α
  rcases hK with ⟨hK_per, hK_cd, hK_bnd, hK_zero, hK_one⟩
  have hF_per : Function.Periodic F (2 * Real.pi) := troughIntegrand_periodic s i₀ y b α
  have hF_cont : Continuous F := continuous_troughIntegrand s i₀ y b α
  have hK_cont : Continuous K := hK_cd.continuous
  have hint_pi : ∫ t in (-Real.pi)..Real.pi, F t = 0 :=
    (intervalIntegral_neg_pi_pi_eq_zero_two_pi hF_per hF_cont).trans hint0
  have hrew : ∫ t in (-Real.pi)..Real.pi, K t * F t =
      ∫ t in (-Real.pi)..Real.pi, (K t - 1) * F t := by
    have hsub : ∫ t in (-Real.pi)..Real.pi, (K t * F t - F t) =
        (∫ t in (-Real.pi)..Real.pi, K t * F t) - ∫ t in (-Real.pi)..Real.pi, F t :=
      intervalIntegral.integral_sub
        ((hK_cont.mul hF_cont).intervalIntegrable (-Real.pi) Real.pi)
        (hF_cont.intervalIntegrable (-Real.pi) Real.pi)
    rw [hint_pi, sub_zero] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hrew]
  have hMbar_gt := two_lt_gridMbar hy
  obtain ⟨hMb_lt, hMb_le_d⟩ := gridMbar_mul_bounds hy hb_lt
  have hMb_lt_pi : Mbar * b < Real.pi := lt_trans hMb_lt (half_lt_self Real.pi_pos)
  have h2b_lt_pi : 2 * b < Real.pi := by nlinarith
  set G : ℝ → ℝ := fun t ↦ (K t - 1) * F t
  have hG_int : Continuous G := ((hK_cont.sub continuous_const).mul hF_cont)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (-(Mbar * b)))
    (hG_int.intervalIntegrable (-(Mbar * b)) (-(Mbar * b / 2)))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (-(Mbar * b / 2)))
    (hG_int.intervalIntegrable (-(Mbar * b / 2)) (-b))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (-b))
    (hG_int.intervalIntegrable (-b) (2 * b))
  have hs4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (2 * b))
    (hG_int.intervalIntegrable (2 * b) Real.pi)
  have hI_L : ∫ t in (-Real.pi)..(-(Mbar * b)), G t = 0 := by
    have hcongr : ∫ t in (-Real.pi)..(-(Mbar * b)), G t =
        ∫ _ in (-Real.pi)..(-(Mbar * b)), (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [G]
        rw [hK_one t (Or.inl ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hI_R : ∫ t in (2 * b)..Real.pi, G t = 0 := by
    have hcongr : ∫ t in (2 * b)..Real.pi, G t =
        ∫ _ in (2 * b)..Real.pi, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [G]
        rw [hK_one t (Or.inr ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hI_midL : 0 ≤ ∫ t in (-(Mbar * b))..(-(Mbar * b / 2)), G t := by
    have hMb_pos : 0 < Mbar * b := mul_pos (by linarith) hb_pos
    have h2b_lt_Mb : 2 * b < Mbar * b := mul_lt_mul_of_pos_right hMbar_gt hb_pos
    refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
    have hK_le : K t - 1 ≤ 0 := sub_nonpos.mpr (hK_bnd t).2
    have hF_le : F t ≤ 0 := troughIntegrand_nonpos_left hy hb_pos hb_lt hα0.le hα1.le
      ht.1 (by linarith [ht.2])
    exact mul_nonneg_of_nonpos_of_nonpos hK_le hF_le
  have hI_main :
      2 * m * mT * (1 - Mbar / 2) ^ 2 * b ^ 4 / Real.pi ^ 3 <
        ∫ t in (-(Mbar * b / 2))..(-b), G t := by
    have hlt_ab : -(Mbar * b / 2) < -b := by nlinarith
    have hG_eq : Set.EqOn G (fun t ↦ -F t) (Set.Icc (-(Mbar * b / 2)) (-b)) := by
      intro t ht
      dsimp only [G]
      rw [hK_zero t ⟨ht.1, by linarith [ht.2]⟩]
      ring
    have hint_eq : ∫ t in (-(Mbar * b / 2))..(-b), (-F t) =
        ∫ t in (-(Mbar * b / 2))..(-b), G t := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [Set.uIoc_of_le hlt_ab.le] at ht
      exact (hG_eq ⟨ht.1.le, ht.2⟩).symm
    set c : ℝ := 2 * m * mT * b ^ 2 / Real.pi
    have hc_pos : 0 < c := by
      have hm_pos := gridPuncturedMin_pos hy
      have hmT_pos := gridKernelMin_pos hy
      positivity
    have hpt : ∀ t ∈ Set.Icc (-(Mbar * b / 2)) (-b),
        c * (-Real.sin ((t + b) / 2)) ≤ -F t := by
      intro t ht
      dsimp only [F]
      rw [troughIntegrand_eq_punctured hy b α t]
      have harg_sub_pos : 0 < (b - t) / 2 := by linarith [ht.2]
      have harg_sub_lt : (b - t) / 2 < Real.pi / 2 := by linarith [ht.1]
      have hs_sub : 2 * b / Real.pi ≤ -Real.sin ((t - b) / 2) := by
        rw [← Real.sin_neg, show -((t - b) / 2) = (b - t) / 2 by ring]
        have hmon : Real.sin b ≤ Real.sin ((b - t) / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
        have hj0 := (Real.mul_lt_sin hb_pos (by linarith)).le
        rw [show 2 / Real.pi * b = 2 * b / Real.pi by ring] at hj0
        linarith
      have hs_half : b / Real.pi ≤ -Real.sin (t / 2) := by
        rw [← Real.sin_neg, show -(t / 2) = -t / 2 by ring]
        have hj := (Real.mul_lt_sin (by linarith [ht.2] : 0 < -t / 2) (by linarith [ht.1])).le
        rw [show 2 / Real.pi * (-t / 2) = -t / Real.pi by ring] at hj
        have hbt : b / Real.pi ≤ -t / Real.pi :=
          div_le_div_of_nonneg_right (by linarith [ht.2]) Real.pi_pos.le
        linarith
      have hsin_add_nn : 0 ≤ -Real.sin ((t + b) / 2) := by
        rw [← Real.sin_neg, show -((t + b) / 2) = -(t + b) / 2 by ring]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
      have hP : m ≤ prodSinHalfPunctured s i₀ y t :=
        gridPuncturedMin_le hy ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hW : Real.pi * mT ≤
          α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
          (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) :=
        kernel_convex_lower_on hy hα0.le hα1.le (by linarith [ht.1]) (by linarith [ht.2]) hb_lt
      have hm_pos := gridPuncturedMin_pos hy
      have hmT_pos := gridKernelMin_pos hy
      have ha1 : 0 ≤ (2 * b / Real.pi) * (-Real.sin ((t + b) / 2)) :=
        mul_nonneg (by positivity) hsin_add_nn
      have hprod1 : (2 * b / Real.pi) * (-Real.sin ((t + b) / 2)) ≤
          (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) :=
        mul_le_mul_of_nonneg_right hs_sub hsin_add_nn
      have hb1 : 0 ≤ (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) := ha1.trans hprod1
      have hprod2 : (2 * b / Real.pi) * (-Real.sin ((t + b) / 2)) * (b / Real.pi) ≤
          (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) * (-Real.sin (t / 2)) :=
        mul_le_mul hprod1 hs_half (by positivity) hb1
      have hb2 : 0 ≤ (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) *
          (-Real.sin (t / 2)) :=
        (mul_nonneg ha1 (by positivity)).trans hprod2
      have hprod3 :
          (2 * b / Real.pi) * (-Real.sin ((t + b) / 2)) * (b / Real.pi) * m ≤
          (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) * (-Real.sin (t / 2)) *
            prodSinHalfPunctured s i₀ y t :=
        mul_le_mul hprod2 hP hm_pos.le hb2
      have hb3 : 0 ≤ (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) *
          (-Real.sin (t / 2)) * prodSinHalfPunctured s i₀ y t :=
        (mul_nonneg (mul_nonneg ha1 (by positivity)) hm_pos.le).trans hprod3
      have hprod4 :
          (2 * b / Real.pi) * (-Real.sin ((t + b) / 2)) * (b / Real.pi) * m * (Real.pi * mT) ≤
          (-Real.sin ((t - b) / 2)) * (-Real.sin ((t + b) / 2)) * (-Real.sin (t / 2)) *
            prodSinHalfPunctured s i₀ y t *
            (α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
             (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
        mul_le_mul hprod3 hW (by positivity) hb3
      refine le_trans ?_ (hprod4.trans_eq (by ring))
      apply le_of_eq
      dsimp only [c]
      field_simp [Real.pi_ne_zero]
    have hint_mono :
        ∫ t in (-(Mbar * b / 2))..(-b), c * (-Real.sin ((t + b) / 2)) ≤
          ∫ t in (-(Mbar * b / 2))..(-b), (-F t) :=
      intervalIntegral.integral_mono_on hlt_ab.le
        ((continuous_const.mul (Real.continuous_sin.comp
          ((continuous_id.add continuous_const).div_const 2)).neg).intervalIntegrable _ _)
        (hF_cont.neg.intervalIntegrable _ _) hpt
    have hftc :
        ∫ t in (-(Mbar * b / 2))..(-b), (-Real.sin ((t + b) / 2)) =
          4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2 := by
      have hhas : ∀ t ∈ Set.uIcc (-(Mbar * b / 2)) (-b),
          HasDerivAt (fun u : ℝ ↦ 2 * Real.cos ((u + b) / 2)) (-Real.sin ((t + b) / 2)) t := by
        intro t _
        have hd := (Real.hasDerivAt_cos ((t + b) / 2)).comp t
          (((hasDerivAt_id t).add_const b).div_const 2)
        simpa [mul_comm, neg_mul] using hd.const_mul 2
      have hcont_sin : Continuous (fun t : ℝ ↦ -Real.sin ((t + b) / 2)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas (hcont_sin.intervalIntegrable _ _)]
      have h0 : (-b + b) / 2 = 0 := by ring
      have harg : (-(Mbar * b / 2) + b) / 2 = 2 * ((1 - Mbar / 2) * b / 4) := by ring
      rw [h0, Real.cos_zero, harg, Real.cos_two_mul']
      linear_combination -2 * Real.cos_sq_add_sin_sq ((1 - Mbar / 2) * b / 4)
    rw [intervalIntegral.integral_const_mul, hftc] at hint_mono
    set θ : ℝ := -((1 - Mbar / 2) * b / 4)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      rw [show -((1 - Mbar / 2) * b / 4) = (Mbar / 2 - 1) * b / 4 by ring]
      have : 0 < Mbar / 2 - 1 := by linarith
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ]
      linarith
    have hj_lt : 2 / Real.pi * θ < Real.sin θ := Real.mul_lt_sin hθ_pos hθ_lt
    have hsin_sq : 4 * (2 / Real.pi * θ) ^ 2 < 4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2 := by
      rw [show (1 - Mbar / 2) * b / 4 = -θ by dsimp only [θ]; ring, Real.sin_neg, neg_sq]
      gcongr
    have hlhs_eq : c * (4 * (2 / Real.pi * θ) ^ 2) =
        2 * m * mT * (1 - Mbar / 2) ^ 2 * b ^ 4 / Real.pi ^ 3 := by
      dsimp only [c, θ]
      field_simp [Real.pi_ne_zero]
      ring
    have hcmul : c * (4 * (2 / Real.pi * θ) ^ 2) <
        c * (4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2) :=
      mul_lt_mul_of_pos_left hsin_sq hc_pos
    linarith
  have hM_nn : 0 ≤ M := (gridPuncturedMin_pos hy).le.trans (gridPuncturedMin_le_max hy)
  have hMT_nn : 0 ≤ MT := (gridKernelMin_pos hy).le.trans (gridKernelMin_le_max hy)
  have hI_small : |∫ t in (-b)..(2 * b), G t| ≤ 9 * Real.pi * M * MT * b ^ 4 / 2 := by
    have hle_ab : -b ≤ 2 * b := by linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans ?_
    have hpt : ∀ t ∈ Set.Icc (-b) (2 * b), |G t| ≤ 3 / 2 * Real.pi * M * MT * b ^ 3 := by
      intro t ht
      dsimp only [G, F]
      rw [abs_mul, troughIntegrand_eq_punctured hy b α t, abs_mul, abs_mul, abs_mul, abs_mul]
      have hK1 : |K t - 1| ≤ 1 := by
        rw [abs_sub_le_iff]; constructor <;> linarith [(hK_bnd t).1, (hK_bnd t).2]
      have hs1 : |Real.sin ((t - b) / 2)| ≤ b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hs2 : |Real.sin ((t + b) / 2)| ≤ 3 / 2 * b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hs3 : |Real.sin (t / 2)| ≤ b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hP : |prodSinHalfPunctured s i₀ y t| ≤ M := abs_prodSinHalfPunctured_le hy t
      have hW_bnd := kernel_convex_bounds (s := s) (i₀ := i₀) (y := y) hα0.le hα1.le t
      have hW : |α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
          (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)| ≤
          Real.pi * MT := (abs_of_nonneg hW_bnd.1).trans_le hW_bnd.2
      have h12 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| ≤ b * (3 / 2 * b) :=
        mul_le_mul hs1 hs2 (abs_nonneg _) hb_pos.le
      have h123 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| ≤
          b * (3 / 2 * b) * b :=
        mul_le_mul h12 hs3 (abs_nonneg _) (by positivity)
      have h1234 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured s i₀ y t| ≤
          b * (3 / 2 * b) * b * M :=
        mul_le_mul h123 hP (abs_nonneg _) (by positivity)
      have h12345 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured s i₀ y t| *
            |α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
             (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)| ≤
          b * (3 / 2 * b) * b * M * (Real.pi * MT) :=
        mul_le_mul h1234 hW (abs_nonneg _) (by positivity)
      have hfull := mul_le_mul hK1 h12345 (by positivity) zero_le_one
      refine hfull.trans_eq ?_
      ring
    have hint_c : ∫ t in (-b)..(2 * b), |G t| ≤
        ∫ _ in (-b)..(2 * b), (3 / 2 * Real.pi * M * MT * b ^ 3) :=
      intervalIntegral.integral_mono_on hle_ab (hG_int.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_c
    refine hint_c.trans_eq ?_
    ring
  have hcmp := mbar_compare_ineq hy hb_pos
  have hsmall_gt := (abs_le.mp hI_small).1
  change 0 < ∫ t in (-Real.pi)..Real.pi, G t
  linarith

/-- **Lemma 4** (`arXiv:1404.6338`, corrected `[M̄ b, π]`): for any left `b`-trough `K_{l,b}`,
`∫_{-π}^π K_{l,b}(t) sin((t - b) / 2) sin((t + b) / 2) Π(t) *`
`(α_b J_N(t - d^*) + (1 - α_b) J_N(t + d^*)) dt < 0`. -/
theorem integral_leftTrough_neg {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b α t = 0)
    {K : ℝ → ℝ} (hK : IsLeftTrough s i₀ y b K) :
    ∫ t in (-Real.pi)..Real.pi, K t * troughIntegrand s i₀ y b α t < 0 := by
  set Mbar : ℝ := gridMbar s i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set mT : ℝ := gridKernelMin s i₀ y
  set MT : ℝ := gridKernelMax s i₀ y
  set F : ℝ → ℝ := troughIntegrand s i₀ y b α
  rcases hK with ⟨hK_per, hK_cd, hK_bnd, hK_zero, hK_one⟩
  have hF_per : Function.Periodic F (2 * Real.pi) := troughIntegrand_periodic s i₀ y b α
  have hF_cont : Continuous F := continuous_troughIntegrand s i₀ y b α
  have hK_cont : Continuous K := hK_cd.continuous
  have hint_pi : ∫ t in (-Real.pi)..Real.pi, F t = 0 :=
    (intervalIntegral_neg_pi_pi_eq_zero_two_pi hF_per hF_cont).trans hint0
  have hrew : ∫ t in (-Real.pi)..Real.pi, K t * F t =
      ∫ t in (-Real.pi)..Real.pi, (K t - 1) * F t := by
    have hsub : ∫ t in (-Real.pi)..Real.pi, (K t * F t - F t) =
        (∫ t in (-Real.pi)..Real.pi, K t * F t) - ∫ t in (-Real.pi)..Real.pi, F t :=
      intervalIntegral.integral_sub
        ((hK_cont.mul hF_cont).intervalIntegrable (-Real.pi) Real.pi)
        (hF_cont.intervalIntegrable (-Real.pi) Real.pi)
    rw [hint_pi, sub_zero] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hrew]
  have hMbar_gt := two_lt_gridMbar hy
  obtain ⟨hMb_lt, hMb_le_d⟩ := gridMbar_mul_bounds hy hb_lt
  have hMb_lt_pi : Mbar * b < Real.pi := lt_trans hMb_lt (half_lt_self Real.pi_pos)
  have h2b_lt_pi : 2 * b < Real.pi := by nlinarith
  set G : ℝ → ℝ := fun t ↦ (K t - 1) * F t
  have hG_int : Continuous G := ((hK_cont.sub continuous_const).mul hF_cont)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (-2 * b))
    (hG_int.intervalIntegrable (-2 * b) b)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) b)
    (hG_int.intervalIntegrable b (Mbar * b / 2))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (Mbar * b / 2))
    (hG_int.intervalIntegrable (Mbar * b / 2) (Mbar * b))
  have hs4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG_int.intervalIntegrable (-Real.pi) (Mbar * b))
    (hG_int.intervalIntegrable (Mbar * b) Real.pi)
  have hI_L : ∫ t in (-Real.pi)..(-2 * b), G t = 0 := by
    have hcongr : ∫ t in (-Real.pi)..(-2 * b), G t =
        ∫ _ in (-Real.pi)..(-2 * b), (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [G]
        rw [hK_one t (Or.inl ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hI_R : ∫ t in (Mbar * b)..Real.pi, G t = 0 := by
    have hcongr : ∫ t in (Mbar * b)..Real.pi, G t =
        ∫ _ in (Mbar * b)..Real.pi, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [G]
        rw [hK_one t (Or.inr ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hI_midR : ∫ t in (Mbar * b / 2)..(Mbar * b), G t ≤ 0 := by
    have hMb_pos : 0 < Mbar * b := mul_pos (by linarith) hb_pos
    have h2b_lt_Mb : 2 * b < Mbar * b := mul_lt_mul_of_pos_right hMbar_gt hb_pos
    have hnn : 0 ≤ ∫ t in (Mbar * b / 2)..(Mbar * b), (-G t) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      have hK_le : K t - 1 ≤ 0 := sub_nonpos.mpr (hK_bnd t).2
      have hF_ge : 0 ≤ F t := troughIntegrand_nonneg_right hy hb_pos hb_lt hα0.le hα1.le
        (by linarith [ht.1]) ht.2
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hK_le hF_ge)
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  have hI_main :
      ∫ t in b..(Mbar * b / 2), G t <
        -(2 * m * mT * (1 - Mbar / 2) ^ 2 * b ^ 4 / Real.pi ^ 3) := by
    have hlt_ab : b < Mbar * b / 2 := by nlinarith
    have hG_eq : Set.EqOn G (fun t ↦ -F t) (Set.Icc b (Mbar * b / 2)) := by
      intro t ht
      dsimp only [G]
      rw [hK_zero t ⟨by linarith [ht.1], ht.2⟩]
      ring
    have hint_eq : ∫ t in b..(Mbar * b / 2), F t =
        -(∫ t in b..(Mbar * b / 2), G t) := by
      have h1 : ∫ t in b..(Mbar * b / 2), G t =
          ∫ t in b..(Mbar * b / 2), (-F t) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hlt_ab.le] at ht
        exact hG_eq ⟨ht.1.le, ht.2⟩
      have h2 : ∫ t in b..(Mbar * b / 2), (-F t) =
          -(∫ t in b..(Mbar * b / 2), F t) := intervalIntegral.integral_neg
      linarith
    set c : ℝ := 2 * m * mT * b ^ 2 / Real.pi
    have hc_pos : 0 < c := by
      have hm_pos := gridPuncturedMin_pos hy
      have hmT_pos := gridKernelMin_pos hy
      positivity
    have hpt : ∀ t ∈ Set.Icc b (Mbar * b / 2),
        c * Real.sin ((t - b) / 2) ≤ F t := by
      intro t ht
      dsimp only [F]
      rw [troughIntegrand_eq_punctured hy b α t]
      have harg_add_pos : 0 < (t + b) / 2 := by linarith [ht.1]
      have harg_add_lt : (t + b) / 2 < Real.pi / 2 := by linarith [ht.2]
      have hs_add : 2 * b / Real.pi ≤ Real.sin ((t + b) / 2) := by
        have hmon : Real.sin b ≤ Real.sin ((t + b) / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.1])
        have hj0 := (Real.mul_lt_sin hb_pos (by linarith)).le
        rw [show 2 / Real.pi * b = 2 * b / Real.pi by ring] at hj0
        linarith
      have hs_half : b / Real.pi ≤ Real.sin (t / 2) := by
        have hmon : Real.sin (b / 2) ≤ Real.sin (t / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.1])
        have hj0 := (Real.mul_lt_sin (by positivity : 0 < b / 2) (by linarith)).le
        rw [show 2 / Real.pi * (b / 2) = b / Real.pi by ring] at hj0
        linarith
      have hsin_sub_nn : 0 ≤ Real.sin ((t - b) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hP : m ≤ prodSinHalfPunctured s i₀ y t :=
        gridPuncturedMin_le hy ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hW : Real.pi * mT ≤
          α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
          (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) :=
        kernel_convex_lower_on hy hα0.le hα1.le (by linarith [ht.1]) (by linarith [ht.2]) hb_lt
      have hm_pos := gridPuncturedMin_pos hy
      have hmT_pos := gridKernelMin_pos hy
      have ha1 : 0 ≤ Real.sin ((t - b) / 2) * (2 * b / Real.pi) :=
        mul_nonneg hsin_sub_nn (by positivity)
      have hprod1 : Real.sin ((t - b) / 2) * (2 * b / Real.pi) ≤
          Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) :=
        mul_le_mul_of_nonneg_left hs_add hsin_sub_nn
      have hb1 : 0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) := ha1.trans hprod1
      have hprod2 : Real.sin ((t - b) / 2) * (2 * b / Real.pi) * (b / Real.pi) ≤
          Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) :=
        mul_le_mul hprod1 hs_half (by positivity) hb1
      have hb2 : 0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) :=
        (mul_nonneg ha1 (by positivity)).trans hprod2
      have hprod3 :
          Real.sin ((t - b) / 2) * (2 * b / Real.pi) * (b / Real.pi) * m ≤
          Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) *
            prodSinHalfPunctured s i₀ y t :=
        mul_le_mul hprod2 hP hm_pos.le hb2
      have hb3 : 0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) *
          prodSinHalfPunctured s i₀ y t :=
        (mul_nonneg (mul_nonneg ha1 (by positivity)) hm_pos.le).trans hprod3
      have hprod4 :
          Real.sin ((t - b) / 2) * (2 * b / Real.pi) * (b / Real.pi) * m * (Real.pi * mT) ≤
          Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * Real.sin (t / 2) *
            prodSinHalfPunctured s i₀ y t *
            (α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
             (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
        mul_le_mul hprod3 hW (by positivity) hb3
      refine le_trans ?_ hprod4
      apply le_of_eq
      dsimp only [c]
      field_simp [Real.pi_ne_zero]
    have hint_mono :
        ∫ t in b..(Mbar * b / 2), c * Real.sin ((t - b) / 2) ≤
          ∫ t in b..(Mbar * b / 2), F t :=
      intervalIntegral.integral_mono_on hlt_ab.le
        ((continuous_const.mul (Real.continuous_sin.comp
          ((continuous_id.sub continuous_const).div_const 2))).intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _) hpt
    have hftc :
        ∫ t in b..(Mbar * b / 2), Real.sin ((t - b) / 2) =
          4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2 := by
      have hhas : ∀ t ∈ Set.uIcc b (Mbar * b / 2),
          HasDerivAt (fun u : ℝ ↦ -2 * Real.cos ((u - b) / 2)) (Real.sin ((t - b) / 2)) t := by
        intro t _
        have hd := (Real.hasDerivAt_cos ((t - b) / 2)).comp t
          (((hasDerivAt_id t).sub_const b).div_const 2)
        simpa [mul_comm, neg_mul] using hd.const_mul (-2)
      have hcont_sin : Continuous (fun t : ℝ ↦ Real.sin ((t - b) / 2)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas (hcont_sin.intervalIntegrable _ _)]
      have h0 : (b - b) / 2 = 0 := by ring
      have harg : (Mbar * b / 2 - b) / 2 = -(2 * ((1 - Mbar / 2) * b / 4)) := by ring
      rw [h0, Real.cos_zero, harg, Real.cos_neg, Real.cos_two_mul']
      linear_combination -2 * Real.cos_sq_add_sin_sq ((1 - Mbar / 2) * b / 4)
    rw [intervalIntegral.integral_const_mul, hftc] at hint_mono
    set θ : ℝ := -((1 - Mbar / 2) * b / 4)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      rw [show -((1 - Mbar / 2) * b / 4) = (Mbar / 2 - 1) * b / 4 by ring]
      have : 0 < Mbar / 2 - 1 := by linarith
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ]
      linarith
    have hj_lt : 2 / Real.pi * θ < Real.sin θ := Real.mul_lt_sin hθ_pos hθ_lt
    have hsin_sq : 4 * (2 / Real.pi * θ) ^ 2 < 4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2 := by
      rw [show (1 - Mbar / 2) * b / 4 = -θ by dsimp only [θ]; ring, Real.sin_neg, neg_sq]
      gcongr
    have hlhs_eq : c * (4 * (2 / Real.pi * θ) ^ 2) =
        2 * m * mT * (1 - Mbar / 2) ^ 2 * b ^ 4 / Real.pi ^ 3 := by
      dsimp only [c, θ]
      field_simp [Real.pi_ne_zero]
      ring
    have hcmul : c * (4 * (2 / Real.pi * θ) ^ 2) <
        c * (4 * Real.sin ((1 - Mbar / 2) * b / 4) ^ 2) :=
      mul_lt_mul_of_pos_left hsin_sq hc_pos
    linarith
  have hM_nn : 0 ≤ M := (gridPuncturedMin_pos hy).le.trans (gridPuncturedMin_le_max hy)
  have hMT_nn : 0 ≤ MT := (gridKernelMin_pos hy).le.trans (gridKernelMin_le_max hy)
  have hI_small : |∫ t in (-2 * b)..b, G t| ≤ 9 * Real.pi * M * MT * b ^ 4 / 2 := by
    have hle_ab : -2 * b ≤ b := by linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans ?_
    have hpt : ∀ t ∈ Set.Icc (-2 * b) b, |G t| ≤ 3 / 2 * Real.pi * M * MT * b ^ 3 := by
      intro t ht
      dsimp only [G, F]
      rw [abs_mul, troughIntegrand_eq_punctured hy b α t, abs_mul, abs_mul, abs_mul, abs_mul]
      have hK1 : |K t - 1| ≤ 1 := by
        rw [abs_sub_le_iff]; constructor <;> linarith [(hK_bnd t).1, (hK_bnd t).2]
      have hs1 : |Real.sin ((t - b) / 2)| ≤ 3 / 2 * b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hs2 : |Real.sin ((t + b) / 2)| ≤ b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hs3 : |Real.sin (t / 2)| ≤ b := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hP : |prodSinHalfPunctured s i₀ y t| ≤ M := abs_prodSinHalfPunctured_le hy t
      have hW_bnd := kernel_convex_bounds (s := s) (i₀ := i₀) (y := y) hα0.le hα1.le t
      have hW : |α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
          (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)| ≤
          Real.pi * MT := (abs_of_nonneg hW_bnd.1).trans_le hW_bnd.2
      have h12 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| ≤ (3 / 2 * b) * b :=
        mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)
      have h123 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| ≤
          (3 / 2 * b) * b * b :=
        mul_le_mul h12 hs3 (abs_nonneg _) (by positivity)
      have h1234 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured s i₀ y t| ≤
          (3 / 2 * b) * b * b * M :=
        mul_le_mul h123 hP (abs_nonneg _) (by positivity)
      have h12345 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured s i₀ y t| *
            |α * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
             (1 - α) * jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)| ≤
          (3 / 2 * b) * b * b * M * (Real.pi * MT) :=
        mul_le_mul h1234 hW (abs_nonneg _) (by positivity)
      have hfull := mul_le_mul hK1 h12345 (by positivity) zero_le_one
      refine hfull.trans_eq ?_
      ring
    have hint_c : ∫ t in (-2 * b)..b, |G t| ≤
        ∫ _ in (-2 * b)..b, (3 / 2 * Real.pi * M * MT * b ^ 3) :=
      intervalIntegral.integral_mono_on hle_ab (hG_int.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_c
    refine hint_c.trans_eq ?_
    ring
  have hcmp := mbar_compare_ineq hy hb_pos
  have hsmall_lt := (abs_le.mp hI_small).2
  change ∫ t in (-Real.pi)..Real.pi, G t < 0
  linarith

end Lemma3And4

/-! ### 2. Lemma 5: Balanced Smooth Cutoff `K_b` -/

section Lemma5

/-- Weight `γ_b = -I_2 / (I_1 - I_2)` balancing the right and left troughs in Lemma 5. -/
def balancedCutoffWeight (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) : ℝ :=
  let α := gridAlpha s i₀ y b
  let i1 := (1 / Real.pi) *
    (∫ t in (-Real.pi)..Real.pi, rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t)
  let i2 := (1 / Real.pi) *
    (∫ t in (-Real.pi)..Real.pi, leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t)
  (-i2) / (i1 - i2)

/-- Canonical $2\pi$-periodic smooth balanced cutoff
`K_b(x) = γ_b K_{r,b}(x) + (1 - γ_b) K_{l,b}(x)` from Lemma 5 (eq. (13)). -/
def balancedCutoffFun (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) : ℝ → ℝ :=
  fun x ↦ balancedCutoffWeight s i₀ y b * rightTroughFun s i₀ y b x +
    (1 - balancedCutoffWeight s i₀ y b) * leftTroughFun s i₀ y b x

/-- `balancedCutoffFun s i₀ y b` is `2π`-periodic. -/
theorem balancedCutoffFun_periodic (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) :
    Function.Periodic (balancedCutoffFun s i₀ y b) (2 * Real.pi) := by
  intro x
  dsimp only [balancedCutoffFun]
  have hr : rightTroughFun s i₀ y b (x + 2 * Real.pi) = rightTroughFun s i₀ y b x :=
    PaperLib.PeriodicExtension.periodic_periodicExtend two_pi_pos_tc.ne' _ x
  have hl : leftTroughFun s i₀ y b (x + 2 * Real.pi) = leftTroughFun s i₀ y b x :=
    PaperLib.PeriodicExtension.periodic_periodicExtend two_pi_pos_tc.ne' _ x
  rw [hr, hl]

/-- Smoothness (`C^∞`) of `balancedCutoffFun s i₀ y b`. -/
theorem balancedCutoffFun_contDiff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ContDiff ℝ (⊤ : ℕ∞) (balancedCutoffFun s i₀ y b) :=
  (contDiff_const.mul (rightTroughFun_contDiff hy hb_pos hb_lt)).add
    (contDiff_const.mul (leftTroughFun_contDiff hy hb_pos hb_lt))

/-- Continuity of `balancedCutoffFun s i₀ y b`. -/
@[fun_prop] theorem continuous_balancedCutoffFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    Continuous (balancedCutoffFun s i₀ y b) :=
  (balancedCutoffFun_contDiff hy hb_pos hb_lt).continuous

/-- Bounds `0 ≤ K_b(x) ≤ 1` for `balancedCutoffFun`. -/
theorem balancedCutoffFun_bounds {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) (x : ℝ) :
    0 ≤ balancedCutoffFun s i₀ y b x ∧ balancedCutoffFun s i₀ y b x ≤ 1 := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  have hα0 := gridAlpha_pos hy hb_pos hb_lt
  have hα1 := gridAlpha_lt_one hy hb_pos hb_lt
  have hint0 := integral_troughIntegrand_gridAlpha s i₀ y b (sub_ne_zero.mpr (hql.trans hqr).ne')
  have hKr := isRightTrough_rightTroughFun hy hb_pos hb_lt
  have hKl := isLeftTrough_leftTroughFun hy hb_pos hb_lt
  have hi1 : 0 < (1 / Real.pi) * (∫ t in (-Real.pi)..Real.pi,
      rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) :=
    mul_pos (by positivity) (integral_rightTrough_pos hy hb_pos hb_lt hα0 hα1 hint0 hKr)
  have hi2 : (1 / Real.pi) * (∫ t in (-Real.pi)..Real.pi,
      leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (integral_leftTrough_neg hy hb_pos hb_lt hα0 hα1 hint0 hKl)
  have hγ0 : 0 ≤ balancedCutoffWeight s i₀ y b :=
    (div_pos (neg_pos.mpr hi2) (sub_pos.mpr (hi2.trans hi1))).le
  have hγ1 : balancedCutoffWeight s i₀ y b ≤ 1 := by
    dsimp only [balancedCutoffWeight]
    rw [div_le_one (sub_pos.mpr (hi2.trans hi1))]
    linarith
  have hr_bnd := hKr.2.2.1 x
  have hl_bnd := hKl.2.2.1 x
  dsimp only [balancedCutoffFun]
  refine ⟨add_nonneg (mul_nonneg hγ0 hr_bnd.1) (mul_nonneg (sub_nonneg.mpr hγ1) hl_bnd.1), ?_⟩
  calc balancedCutoffWeight s i₀ y b * rightTroughFun s i₀ y b x +
      (1 - balancedCutoffWeight s i₀ y b) * leftTroughFun s i₀ y b x
      ≤ balancedCutoffWeight s i₀ y b * 1 + (1 - balancedCutoffWeight s i₀ y b) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hr_bnd.2 hγ0)
          (mul_le_mul_of_nonneg_left hl_bnd.2 (sub_nonneg.mpr hγ1))
    _ = 1 := by ring

/-- Vanishing `K_b(x) = 0` for `|x| ≤ b`. -/
theorem balancedCutoffFun_eq_zero {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {x : ℝ} (hx : |x| ≤ b) :
    balancedCutoffFun s i₀ y b x = 0 := by
  have hMbar_gt := two_lt_gridMbar hy
  have hx_le : -b ≤ x ∧ x ≤ b := abs_le.mp hx
  have hr : rightTroughFun s i₀ y b x = 0 :=
    (isRightTrough_rightTroughFun hy hb_pos hb_lt).2.2.2.1 x ⟨by nlinarith [hx_le.1], hx_le.2⟩
  have hl : leftTroughFun s i₀ y b x = 0 :=
    (isLeftTrough_leftTroughFun hy hb_pos hb_lt).2.2.2.1 x ⟨hx_le.1, by nlinarith [hx_le.2]⟩
  simp [balancedCutoffFun, hr, hl]

/-- Saturation `K_b(x) = 1` for `M̄ b ≤ |x| ≤ π`. -/
theorem balancedCutoffFun_eq_one {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {x : ℝ} (hx1 : gridMbar s i₀ y * b ≤ |x|) (hx2 : |x| ≤ Real.pi) :
    balancedCutoffFun s i₀ y b x = 1 := by
  have hMbar_gt := two_lt_gridMbar hy
  have hr : rightTroughFun s i₀ y b x = 1 := by
    refine (isRightTrough_rightTroughFun hy hb_pos hb_lt).2.2.2.2 x ?_
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx1 hx2
      exact Or.inr ⟨by nlinarith, hx2⟩
    · rw [abs_of_neg hx0] at hx1 hx2
      exact Or.inl ⟨by linarith, by linarith⟩
  have hl : leftTroughFun s i₀ y b x = 1 := by
    refine (isLeftTrough_leftTroughFun hy hb_pos hb_lt).2.2.2.2 x ?_
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx1 hx2
      exact Or.inr ⟨hx1, hx2⟩
    · rw [abs_of_neg hx0] at hx1 hx2
      exact Or.inl ⟨by linarith, by nlinarith⟩
  simp only [balancedCutoffFun, hr, hl, mul_one]
  ring

/-- Balancing integral identity (eq. (13)) for `balancedCutoffFun`:
`∫_0^{2π} K_b(t) troughIntegrand s i₀ y b α_b t dt = 0`. -/
theorem integral_balancedCutoffFun_eq_zero {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      balancedCutoffFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t = 0 := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  have hα0 := gridAlpha_pos hy hb_pos hb_lt
  have hα1 := gridAlpha_lt_one hy hb_pos hb_lt
  have hint0 := integral_troughIntegrand_gridAlpha s i₀ y b (sub_ne_zero.mpr (hql.trans hqr).ne')
  have hKr := isRightTrough_rightTroughFun hy hb_pos hb_lt
  have hKl := isLeftTrough_leftTroughFun hy hb_pos hb_lt
  have hi1 := integral_rightTrough_pos hy hb_pos hb_lt hα0 hα1 hint0 hKr
  have hi2 := integral_leftTrough_neg hy hb_pos hb_lt hα0 hα1 hint0 hKl
  have hper : Function.Periodic
      (balancedCutoffFun s i₀ y b * troughIntegrand s i₀ y b (gridAlpha s i₀ y b))
      (2 * Real.pi) :=
    (balancedCutoffFun_periodic s i₀ y b).mul (troughIntegrand_periodic s i₀ y b _)
  have hcont : Continuous
      (balancedCutoffFun s i₀ y b * troughIntegrand s i₀ y b (gridAlpha s i₀ y b)) :=
    (continuous_balancedCutoffFun hy hb_pos hb_lt).mul (continuous_troughIntegrand s i₀ y b _)
  change ∫ t in (0 : ℝ)..(2 * Real.pi),
    (balancedCutoffFun s i₀ y b * troughIntegrand s i₀ y b (gridAlpha s i₀ y b)) t = 0
  rw [← intervalIntegral_neg_pi_pi_eq_zero_two_pi hper hcont]
  have hr_int : IntervalIntegrable
      (fun t ↦ rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t)
      volume (-Real.pi) Real.pi :=
    (hKr.2.1.continuous.mul (continuous_troughIntegrand s i₀ y b _)).intervalIntegrable _ _
  have hl_int : IntervalIntegrable
      (fun t ↦ leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t)
      volume (-Real.pi) Real.pi :=
    (hKl.2.1.continuous.mul (continuous_troughIntegrand s i₀ y b _)).intervalIntegrable _ _
  have hfun :
      (balancedCutoffFun s i₀ y b * troughIntegrand s i₀ y b (gridAlpha s i₀ y b)) =
      fun t ↦ balancedCutoffWeight s i₀ y b *
          (rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) +
        (1 - balancedCutoffWeight s i₀ y b) *
          (leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) := by
    ext t; dsimp only [Pi.mul_apply, balancedCutoffFun]; ring
  rw [hfun, intervalIntegral.integral_add (hr_int.const_mul _) (hl_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set Jr : ℝ := ∫ t in (-Real.pi)..Real.pi,
    rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t
  set Jl : ℝ := ∫ t in (-Real.pi)..Real.pi,
    leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t
  have hden : Jr - Jl ≠ 0 := (sub_pos.mpr (hi2.trans hi1)).ne'
  have hγ_eq : balancedCutoffWeight s i₀ y b = (-Jl) / (Jr - Jl) := by
    dsimp only [balancedCutoffWeight, Jr, Jl]
    field_simp [Real.pi_ne_zero, hden]
  rw [hγ_eq]
  field_simp [hden]
  ring

/-- **Lemma 5** (`arXiv:1404.6338`, eq. (13)): for every `b` in regime (9) and `α_b ∈ (0, 1)`
satisfying eq. (11), there exists a $2\pi$-periodic $C^{(4)}$ function `K_b` with
`0 ≤ K_b(x) ≤ 1`, `K_b(x) = 0` for `|x| < b`, `K_b(x) = 1` for `M̄ b < |x| ≤ π`, and
`∫_0^{2π} K_b(t) sin((t - b) / 2) sin((t + b) / 2) Π(t) *`
`(α_b J_N(t - d^*) + (1 - α_b) J_N(t + d^*)) dt = 0`. -/
theorem exists_balancedCutoff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b α t = 0) :
    ∃ K : ℝ → ℝ,
      Function.Periodic K (2 * Real.pi) ∧
      ContDiff ℝ 4 K ∧
      (∀ x : ℝ, 0 ≤ K x ∧ K x ≤ 1) ∧
      (∀ x : ℝ, |x| < b → K x = 0) ∧
      (∀ x : ℝ, gridMbar s i₀ y * b < |x| → |x| ≤ Real.pi → K x = 1) ∧
      ∫ t in (0 : ℝ)..(2 * Real.pi), K t * troughIntegrand s i₀ y b α t = 0 := by
  have hKr := isRightTrough_rightTroughFun hy hb_pos hb_lt
  have hKl := isLeftTrough_leftTroughFun hy hb_pos hb_lt
  have hi1 := integral_rightTrough_pos hy hb_pos hb_lt hα0 hα1 hint0 hKr
  have hi2 := integral_leftTrough_neg hy hb_pos hb_lt hα0 hα1 hint0 hKl
  set Jr : ℝ := ∫ t in (-Real.pi)..Real.pi,
    rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t
  set Jl : ℝ := ∫ t in (-Real.pi)..Real.pi,
    leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t
  set γ : ℝ := (-Jl) / (Jr - Jl)
  have hγ0 : 0 ≤ γ := (div_pos (neg_pos.mpr hi2) (sub_pos.mpr (hi2.trans hi1))).le
  have hγ1 : γ ≤ 1 := (div_lt_one (sub_pos.mpr (hi2.trans hi1))).mpr (by linarith) |>.le
  set K : ℝ → ℝ := fun x ↦ γ * rightTroughFun s i₀ y b x + (1 - γ) * leftTroughFun s i₀ y b x
  have hK_per : Function.Periodic K (2 * Real.pi) := fun x ↦ by
    dsimp only [K]; rw [hKr.1 x, hKl.1 x]
  have hK_cd : ContDiff ℝ 4 K :=
    (contDiff_const.mul hKr.2.1).add (contDiff_const.mul hKl.2.1)
  refine ⟨K, hK_per, hK_cd, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx1 hx2 ↦ ?_, ?_⟩
  · have hr_bnd := hKr.2.2.1 x
    have hl_bnd := hKl.2.2.1 x
    refine ⟨add_nonneg (mul_nonneg hγ0 hr_bnd.1) (mul_nonneg (sub_nonneg.mpr hγ1) hl_bnd.1), ?_⟩
    calc γ * rightTroughFun s i₀ y b x + (1 - γ) * leftTroughFun s i₀ y b x
        ≤ γ * 1 + (1 - γ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hr_bnd.2 hγ0)
            (mul_le_mul_of_nonneg_left hl_bnd.2 (sub_nonneg.mpr hγ1))
      _ = 1 := by ring
  · have hMbar_gt := two_lt_gridMbar hy
    have hx_le := abs_le.mp hx.le
    have hr := hKr.2.2.2.1 x ⟨by nlinarith [hx_le.1], hx_le.2⟩
    have hl := hKl.2.2.2.1 x ⟨hx_le.1, by nlinarith [hx_le.2]⟩
    simp [K, hr, hl]
  · have hMbar_gt := two_lt_gridMbar hy
    have hr : rightTroughFun s i₀ y b x = 1 := by
      refine hKr.2.2.2.2 x ?_
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx1 hx2
        exact Or.inr ⟨by nlinarith, hx2⟩
      · rw [abs_of_neg hx0] at hx1 hx2
        exact Or.inl ⟨by linarith, by linarith⟩
    have hl : leftTroughFun s i₀ y b x = 1 := by
      refine hKl.2.2.2.2 x ?_
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx1 hx2
        exact Or.inr ⟨hx1.le, hx2⟩
      · rw [abs_of_neg hx0] at hx1 hx2
        exact Or.inl ⟨by linarith, by nlinarith⟩
    simp only [K, hr, hl, mul_one]
    ring
  · have hF_per : Function.Periodic (troughIntegrand s i₀ y b α) (2 * Real.pi) :=
      troughIntegrand_periodic s i₀ y b α
    have hF_cont : Continuous (troughIntegrand s i₀ y b α) :=
      continuous_troughIntegrand s i₀ y b α
    change ∫ t in (0 : ℝ)..(2 * Real.pi), (K * troughIntegrand s i₀ y b α) t = 0
    rw [← intervalIntegral_neg_pi_pi_eq_zero_two_pi (hK_per.mul hF_per)
      (hK_cd.continuous.mul hF_cont)]
    have hr_int : IntervalIntegrable
        (fun t ↦ rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t)
        volume (-Real.pi) Real.pi :=
      (hKr.2.1.continuous.mul hF_cont).intervalIntegrable _ _
    have hl_int : IntervalIntegrable
        (fun t ↦ leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t)
        volume (-Real.pi) Real.pi :=
      (hKl.2.1.continuous.mul hF_cont).intervalIntegrable _ _
    have hfun : (K * troughIntegrand s i₀ y b α) =
        fun t ↦ γ * (rightTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t) +
          (1 - γ) * (leftTroughFun s i₀ y b t * troughIntegrand s i₀ y b α t) := by
      ext t; dsimp only [Pi.mul_apply, K]; ring
    rw [hfun, intervalIntegral.integral_add (hr_int.const_mul γ) (hl_int.const_mul (1 - γ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hden : Jr - Jl ≠ 0 := (sub_pos.mpr (hi2.trans hi1)).ne'
    have hcomb : γ * Jr + (1 - γ) * Jl = 0 := by
      dsimp only [γ]
      field_simp [hden]
      ring
    exact hcomb

end Lemma5

end Papers.arxiv_1404_6338
