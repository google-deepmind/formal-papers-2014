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

public import Papers.arxiv_1404_6338.CounterexampleBounds
public import Papers.arxiv_1404_6338.Definition2Erratum

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Counterexample to Comonotone Trigonometric Approximation (Equations (21)–(23))

This module completes the formalization of M. G. Pleshakov's counterexample
(`arXiv:1404.6338`) showing that Jackson–Stechkin-type uniform comonotone approximation
estimates in terms of higher-order moduli of smoothness `ω_k(f'; 1/n)` fail for every order
`k > 3`:

* **Modulus-of-smoothness estimate (`modulusOfSmoothness_deriv_counterexampleFun_le`, eq. (21))**:
  for every `k ≥ 3`, there exists a $b$-independent constant `M_k > 0` such that
  `ω_k(g_b'; t) ≤ 2^k ‖g_b' - Q_b'‖ + t^k ‖Q_b^{(k+1)}‖ ≤ 2^{k-3} M̄^3 M̃ b^3 + t^k M_k`.
* **Comonotone polynomial lower bound (`comonotone_poly_error_lower`, eq. (23))**:
  for every `n > s + 2N - 1` and every `τ ∈ 𝕋_n ∩ △^{(1)}(Y)`,
  `‖g_b - τ‖ ≥ m_* (b^2 / n^2) - M̄^4 M̃ b^4 / 8 = m_* (b^2 / n^2) (1 - M̄^4 M̃ b^2 n^2 / (8 m_*))`,
  where `m_* = m m̃ / (2 π^2 M)`.
* **Strict positivity for `n = 0` (`zero_lt_bestComonotoneError_counterexampleFun`)**:
  `0 < E_0^{(1)}(g_b; Y)`.
* **Main counterexample (`example_comonotone_counterexample`, Example / Example 2, eq. (22))**:
  for every alternation grid `Y ∈ 𝕐_{2s}` and every integer `k > 3`, there exists `B_Y > 0`
  depending only on `s`, `Y`, and `k` such that for all `n ∈ ℕ` there exists
  `f₂ ∈ △^{(1)}(Y) ∩ C^{(1)}` with
  `E_n^{(1)}(f₂; Y) > B_Y n^{k/3 - 1} (1/n) ω_k(f₂'; 1/n)`.
* **Non-vacuity on `erratumGrid` (`example_comonotone_counterexample_on_erratumGrid`)**:
  explicit instantiation of `example_comonotone_counterexample` on the 4-node alternation grid
  `erratumGrid ∈ 𝕐_4`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Real Topology

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos_ce : 0 < 2 * Real.pi := by positivity

/-! ### 1. Modulus-of-Smoothness Upper Bound for `g_b'` (Equation (21)) -/

section ModulusUpperBound

/-- Two-term modulus-of-smoothness splitting for `g_b'`:
`ω_k(g_b'; t) ≤ 2^k ‖g_b' - Q_b'‖ + t^k ‖Q_b^{(k+1)}‖` for `0 ≤ t`. -/
theorem modulusOfSmoothness_deriv_counterexampleFun_le_split {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (k : ℕ) {b t : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    (ht : 0 ≤ t) :
    modulusOfSmoothness k (deriv (counterexampleFun s i₀ y b)) t ≤
      (2 : ℝ) ^ k * supNormPeriodic
          (fun x ↦ deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x) +
        t ^ k * supNormPeriodic (iteratedDeriv (k + 1) (counterexamplePoly s i₀ y b)) := by
  set f : ℝ → ℝ := fun x ↦
    deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x
  set g : ℝ → ℝ := deriv (counterexamplePoly s i₀ y b)
  have hsum : deriv (counterexampleFun s i₀ y b) = fun x ↦ f x + g x := by
    ext x; dsimp only [f, g]; ring
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    dsimp only [f]
    rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    exact (counterexampleIntegrand_periodic hy b).sub (counterexamplePolyIntegrand_periodic hy b)
  have hf_cont : Continuous f := by
    dsimp only [f]
    rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    exact (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous.sub
      (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    dsimp only [g]
    rw [deriv_counterexamplePoly]
    exact counterexamplePolyIntegrand_periodic hy b
  have hg_cd : ContDiff ℝ k g := by
    dsimp only [g]
    rw [deriv_counterexamplePoly]
    exact (counterexamplePolyIntegrand_contDiff s i₀ y b).of_le (by simp)
  have hg_cont : Continuous g := hg_cd.continuous
  rw [hsum]
  have hadd := modulusOfSmoothness_add_le k hf_per hf_cont hg_per hg_cont t
  have h1 := modulusOfSmoothness_le_two_pow_mul_supNorm k hf_per hf_cont t
  have h2 := modulusOfSmoothness_le_pow_mul_supNorm_iteratedDeriv k hg_per hg_cd ht
  have hk1 : iteratedDeriv k g = iteratedDeriv (k + 1) (counterexamplePoly s i₀ y b) := by
    dsimp only [g]; rw [← iteratedDeriv_succ']
  rw [hk1] at h2
  exact hadd.trans (add_le_add h1 h2)

/-- **Equation (21)**: for every `k ≥ 3`, there exists a constant `M_k > 0` independent of `b`
such that for all `b` in regime (9) and `0 ≤ t`,
`ω_k(g_b'; t) ≤ 2^{k-3} M̄^3 M̃ b^3 + t^k M_k`. -/
theorem modulusOfSmoothness_deriv_counterexampleFun_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (k : ℕ) (hk : 3 ≤ k) :
    ∃ Mk : ℝ, 0 < Mk ∧ ∀ {b t : ℝ}, 0 < b →
      b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) →
      0 ≤ t →
      modulusOfSmoothness k (deriv (counterexampleFun s i₀ y b)) t ≤
        (2 : ℝ) ^ (k - 3) * gridMbar s i₀ y ^ 3 * gridKernelMax s i₀ y * b ^ 3 +
          t ^ k * Mk := by
  obtain ⟨Mk, hMk_pos, hMk⟩ := exists_uniform_iteratedDeriv_bound hy k
  refine ⟨Mk, hMk_pos, fun {b t} hb_pos hb_lt ht ↦ ?_⟩
  have hsplit := modulusOfSmoothness_deriv_counterexampleFun_le_split hy k hb_pos hb_lt ht
  have hder := supNormPeriodic_deriv_sub_le hy hb_pos hb_lt
  have hder_le : supNormPeriodic (fun x ↦
      deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x) ≤
      gridKernelMax s i₀ y * gridMbar s i₀ y ^ 3 * b ^ 3 / 8 :=
    hder.1.trans hder.2
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 3) * 8 := by
    rw [← Nat.sub_add_cancel hk, pow_add]
    norm_num
  have hterm1 : (2 : ℝ) ^ k * supNormPeriodic (fun x ↦
      deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x) ≤
      (2 : ℝ) ^ (k - 3) * gridMbar s i₀ y ^ 3 * gridKernelMax s i₀ y * b ^ 3 := by
    calc (2 : ℝ) ^ k * supNormPeriodic (fun x ↦
            deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x)
        ≤ (2 : ℝ) ^ k * (gridKernelMax s i₀ y * gridMbar s i₀ y ^ 3 * b ^ 3 / 8) :=
          mul_le_mul_of_nonneg_left hder_le (by positivity)
      _ = (2 : ℝ) ^ (k - 3) * gridMbar s i₀ y ^ 3 * gridKernelMax s i₀ y * b ^ 3 := by
          rw [h2k]; ring
  have hterm2 :
      t ^ k * supNormPeriodic (iteratedDeriv (k + 1) (counterexamplePoly s i₀ y b)) ≤
      t ^ k * Mk :=
    mul_le_mul_of_nonneg_left (hMk hb_pos hb_lt).le (pow_nonneg ht k)
  exact hsplit.trans (add_le_add hterm1 hterm2)

end ModulusUpperBound

/-! ### 2. Lower Bound for Comonotone Trigonometric Approximants (Equation (23)) -/

section ComonotoneLowerBound

/-- **Equation (23)**: for `0 < b < π / (2 N M̄)`, `n > s + 2N - 1`, and any
`τ ∈ 𝕋_n ∩ △^{(1)}(Y)`,
`‖g_b - τ‖ ≥ m_* (b^2 / n^2) - M̄^4 M̃ b^4 / 8 = m_* (b^2 / n^2) (1 - M̄^4 M̃ b^2 n^2 / (8 m_*))`,
where `m_* = (m m̃) / (2 π^2 M)`. -/
theorem comonotone_poly_error_lower {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {n : ℕ} (hn : s + 2 * gridJacksonDegree s i₀ y - 1 < n)
    {τ : ℝ → ℝ} (hτ_poly : IsTrigPoly n τ) (hτ_com : IsComonotone y τ) :
    let mstar :=
      (gridPuncturedMin s i₀ y * gridKernelMin s i₀ y) /
        (2 * Real.pi ^ 2 * gridPuncturedMax s i₀ y)
    mstar * (b ^ 2 / (n : ℝ) ^ 2) -
        gridMbar s i₀ y ^ 4 * gridKernelMax s i₀ y * b ^ 4 / 8 ≤
      supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - τ x) ∧
    mstar * (b ^ 2 / (n : ℝ) ^ 2) -
        gridMbar s i₀ y ^ 4 * gridKernelMax s i₀ y * b ^ 4 / 8 =
      mstar * (b ^ 2 / (n : ℝ) ^ 2) *
        (1 - (gridMbar s i₀ y ^ 4 * gridKernelMax s i₀ y * b ^ 2 * (n : ℝ) ^ 2) /
          (8 * mstar)) := by
  intro mstar
  have hm_pos : 0 < gridPuncturedMin s i₀ y := gridPuncturedMin_pos hy
  have hM_pos : 0 < gridPuncturedMax s i₀ y := hm_pos.trans_le (gridPuncturedMin_le_max hy)
  have hmT_pos : 0 < gridKernelMin s i₀ y := gridKernelMin_pos hy
  have hmstar_pos : 0 < mstar := by dsimp only [mstar]; positivity
  have hN1 : 1 ≤ gridJacksonDegree s i₀ y := one_le_gridJacksonDegree hy
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨?_, ?_⟩
  · set R : ℝ → ℝ := fun x ↦ τ x - counterexamplePoly s i₀ y b x
    have hdeg : 2 * gridJacksonDegree s i₀ y + s - 1 ≤ n := by omega
    have hR_poly : IsTrigPoly n R :=
      hτ_poly.sub ((isTrigPoly_counterexamplePoly hy hb_pos hb_lt).mono hdeg)
    have hτ_cd2 : ContDiffAt ℝ 2 τ 0 := (hτ_poly.contDiff 2).contDiffAt
    have hQ_cd2 : ContDiffAt ℝ 2 (counterexamplePoly s i₀ y b) 0 :=
      ((counterexamplePoly_contDiff s i₀ y b).of_le (by simp)).contDiffAt
    have hR2 : iteratedDeriv 2 R 0 =
        iteratedDeriv 2 τ 0 - iteratedDeriv 2 (counterexamplePoly s i₀ y b) 0 := by
      have hR_eq : R = τ - counterexamplePoly s i₀ y b := rfl
      rw [hR_eq, iteratedDeriv_sub hτ_cd2 hQ_cd2]
    have hτ2_nn : 0 ≤ iteratedDeriv 2 τ 0 :=
      iteratedDeriv_two_zero_nonneg_of_isComonotone hy (hτ_poly.contDiff 2) hτ_com
    have hQ2_lt : iteratedDeriv 2 (counterexamplePoly s i₀ y b) 0 < -(mstar * b ^ 2) := by
      have h20 := (iteratedDeriv_two_counterexamplePoly_zero hy hb_pos hb_lt).2
      have heq : -(1 / (2 * Real.pi ^ 2)) *
          ((gridPuncturedMin s i₀ y * gridKernelMin s i₀ y) / gridPuncturedMax s i₀ y) * b ^ 2 =
          -(mstar * b ^ 2) := by
        dsimp only [mstar]; ring
      rwa [heq] at h20
    have hR2_ge : mstar * b ^ 2 ≤ iteratedDeriv 2 R 0 := by linarith
    have hbern : iteratedDeriv 2 R 0 ≤ (n : ℝ) ^ 2 * supNormPeriodic R :=
      (le_abs_self _).trans (abs_iteratedDeriv_two_le_of_isTrigPoly hR_poly 0)
    have hR_norm : mstar * (b ^ 2 / (n : ℝ) ^ 2) ≤ supNormPeriodic R := by
      rw [show mstar * (b ^ 2 / (n : ℝ) ^ 2) = (mstar * b ^ 2) / (n : ℝ) ^ 2 by ring,
        div_le_iff₀ (pow_pos hn_pos 2)]
      linarith
    have htri : supNormPeriodic R ≤
        supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - τ x) +
          supNormPeriodic
            (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) := by
      have hg_per := counterexampleFun_periodic hy hb_pos hb_lt
      have hg_cont := (counterexampleFun_contDiff hy hb_pos hb_lt).continuous
      have hQ_per := counterexamplePoly_periodic hy hb_pos hb_lt
      have hQ_cont := (counterexamplePoly_contDiff s i₀ y b).continuous
      have h1_per : Function.Periodic (fun x ↦ -(counterexampleFun s i₀ y b x - τ x))
          (2 * Real.pi) := fun x ↦ by
        dsimp only
        rw [hg_per x, hτ_poly.periodic x]
      have h1_cont : Continuous (fun x ↦ -(counterexampleFun s i₀ y b x - τ x)) :=
        (hg_cont.sub (hτ_poly.contDiff 0).continuous).neg
      have h2_per : Function.Periodic
          (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) (2 * Real.pi) :=
        hg_per.sub hQ_per
      have h2_cont : Continuous
          (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) :=
        hg_cont.sub hQ_cont
      have hR_split : R = fun x ↦ -(counterexampleFun s i₀ y b x - τ x) +
          (counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) := by
        ext x; dsimp only [R]; ring
      rw [hR_split]
      have hadd := supNormPeriodic_add_le h1_per h1_cont h2_per h2_cont
      rwa [supNormPeriodic_neg] at hadd
    have hgQ := supNormPeriodic_sub_le_mbar_mul hy hb_pos hb_lt
    have hgQ_le :
        supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) ≤
          gridMbar s i₀ y ^ 4 * gridKernelMax s i₀ y * b ^ 4 / 8 := by
      have h1 : gridKernelMax s i₀ y * gridMbar s i₀ y ^ 4 * b ^ 4 / 8 =
          gridMbar s i₀ y ^ 4 * gridKernelMax s i₀ y * b ^ 4 / 8 := by ring
      exact (hgQ.1.trans hgQ.2).trans_eq h1
    linarith
  · field_simp [hmstar_pos.ne', hn_pos.ne']

end ComonotoneLowerBound

/-! ### 3. Base Case `n = 0` and Main Counterexample (Example / Equation (22)) -/

section MainCounterexample

/-- Strict positivity of `E_0^{(1)}(g_b; Y)` for any normalized grid `Y` and `0 < b < π / (2 N M̄)`.
Used to handle degree `n = 0` in `example_comonotone_counterexample`. -/
theorem zero_lt_bestComonotoneError_counterexampleFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    0 < bestComonotoneError 0 (counterexampleFun s i₀ y b) y := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  set d : ℝ := gridHalfNearestDist i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set Mbar : ℝ := gridMbar s i₀ y
  set α : ℝ := gridAlpha s i₀ y b
  have hN1 : 1 ≤ N := one_le_gridJacksonDegree hy
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hMbar_gt : 2 < Mbar := two_lt_gridMbar hy
  have hd_pos : 0 < d := gridHalfNearestDist_pos hy
  have hd_le_pi2 : d ≤ Real.pi / 2 := gridHalfNearestDist_le_pi_div_two hy
  have hdStar_pos : 0 < dStar := gridTargetDist_pos hy
  have hdStar_le_d : dStar ≤ d := gridTargetDist_le hy
  have hMb_lt_dStar : Mbar * b < dStar := by
    have hb_mul : Mbar * b < Real.pi / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)] at hb_lt
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hpiN_le : Real.pi / (N : ℝ) ≤ dStar := by
      dsimp only [dStar, N]
      rw [gridTargetDist_def]
      have hj_nn : (0 : ℝ) ≤ (gridNodeMult s i₀ y : ℝ) * (2 * Real.pi / (N : ℝ)) := by positivity
      linarith
    have hhalf_piN : Real.pi / (2 * (N : ℝ)) < Real.pi / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hN_pos]
      nlinarith [Real.pi_pos]
    exact hb_mul.trans (hhalf_piN.trans_le hpiN_le)
  have hb_lt_dStar : b < dStar := by
    have hb_le_Mb : b ≤ Mbar * b := le_mul_of_one_le_left hb_pos.le (by linarith)
    linarith
  have hdStar_lt_pi : dStar < Real.pi := by linarith [Real.pi_pos]
  have hdStar_lt_2pi_sub_b : dStar < 2 * Real.pi - b := by linarith [Real.pi_pos]
  have hderiv_dStar_pos : 0 < deriv (counterexampleFun s i₀ y b) dStar := by
    rw [deriv_counterexampleFun hy hb_pos hb_lt]
    rw [counterexampleIntegrand_def, counterexampleKernelFactor_def]
    have hK1 : balancedCutoffFun s i₀ y b dStar = 1 :=
      balancedCutoffFun_eq_one hy hb_pos hb_lt
        (by rw [abs_of_pos hdStar_pos]; exact hMb_lt_dStar.le)
        (by rw [abs_of_pos hdStar_pos]; exact hdStar_lt_pi.le)
    have hPi_pos : 0 < prodSinHalfPunctured s i₀ y dStar :=
      prodSinHalfPunctured_pos_of_mem_Ioo hy ⟨by linarith, by linarith⟩
    have hM_pos : 0 < M := (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
    have hs1 : 0 < Real.sin ((dStar - b) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hs2 : 0 < Real.sin ((dStar + b) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin (dStar / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hJ0 : 0 < jacksonKernel N (dStar - dStar) := by
      rw [sub_self, jacksonKernel_zero hN1]
      positivity
    have hJ2 : 0 ≤ jacksonKernel N (dStar + dStar) := jacksonKernel_nonneg N _
    have hα0 : 0 < α := gridAlpha_pos hy hb_pos hb_lt
    have hα1 : α < 1 := gridAlpha_lt_one hy hb_pos hb_lt
    have hW_pos : 0 < α * jacksonKernel N (dStar - dStar) +
        (1 - α) * jacksonKernel N (dStar + dStar) :=
      add_pos_of_pos_of_nonneg (mul_pos hα0 hJ0) (mul_nonneg (sub_nonneg.mpr hα1.le) hJ2)
    rw [hK1]
    change 0 < (1 / Real.pi) *
      (Real.sin ((dStar - b) / 2) * Real.sin ((dStar + b) / 2) * Real.sin (dStar / 2) * 1 *
        (prodSinHalfPunctured s i₀ y dStar / M) *
        (α * jacksonKernel N (dStar - dStar) + (1 - α) * jacksonKernel N (dStar + dStar)))
    positivity
  set c : ℝ := deriv (counterexampleFun s i₀ y b) dStar / 2
  have hc_pos : 0 < c := half_pos hderiv_dStar_pos
  have hf_cd := counterexampleFun_contDiff hy hb_pos hb_lt
  have hderiv_cont : Continuous (deriv (counterexampleFun s i₀ y b)) :=
    hf_cd.continuous_deriv (by decide)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hderiv_cont.continuousAt (x := dStar)) c hc_pos
  set δ : ℝ := min (dStar / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hdStar_pos) (half_pos hr_pos)
  set a₀ : ℝ := dStar - δ
  have ha₀_pos : 0 < a₀ := by
    have h1 : δ ≤ dStar / 2 := min_le_left _ _
    dsimp only [a₀]
    linarith
  have ha₀_lt : a₀ < dStar := sub_lt_self dStar hδ_pos
  have hdStar_le_y : dStar ≤ y (i₀ - 1) := by
    have h2d : 2 * d ≤ y (i₀ - 1) := by
      dsimp only [d]
      rw [gridHalfNearestDist_def]
      linarith [min_le_left (y (i₀ - 1)) (-y (i₀ + 1))]
    linarith
  have hy0 : y i₀ = 0 := hy.2.2.2.2.1
  have hmon : MonotoneOn (counterexampleFun s i₀ y b) (Set.Icc (y i₀) (y (i₀ - 1))) :=
    ((isComonotone_counterexampleFun hy hb_pos hb_lt).2.2 i₀).1 hy.2.2.2.1
  have ha₀_val_nn : 0 ≤ counterexampleFun s i₀ y b a₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (y i₀) (y (i₀ - 1)) := ⟨by linarith, by linarith⟩
    have ha_mem : a₀ ∈ Set.Icc (y i₀) (y (i₀ - 1)) := ⟨by linarith, by linarith⟩
    have h0_val : counterexampleFun s i₀ y b 0 = 0 :=
      counterexampleFun_eq_zero_of_abs_le hy hb_pos hb_lt (by rw [abs_zero]; exact hb_pos.le)
    linarith [hmon h0_mem ha_mem ha₀_pos.le]
  have hftc : counterexampleFun s i₀ y b dStar - counterexampleFun s i₀ y b a₀ =
      ∫ t in a₀..dStar, deriv (counterexampleFun s i₀ y b) t := by
    have hhas : ∀ t ∈ Set.uIcc a₀ dStar,
        HasDerivAt (counterexampleFun s i₀ y b) (deriv (counterexampleFun s i₀ y b) t) t :=
      fun t _ ↦ (hf_cd.differentiable (by decide) t).hasDerivAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
      (hderiv_cont.intervalIntegrable a₀ dStar)).symm
  have hint_ge : δ * c ≤ ∫ t in a₀..dStar, deriv (counterexampleFun s i₀ y b) t := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ c) ha₀_lt.le
      (continuous_const.intervalIntegrable a₀ dStar) (hderiv_cont.intervalIntegrable a₀ dStar)
      fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul,
          show dStar - a₀ = δ by dsimp only [a₀]; ring] at hmono
      exact hmono
    · have hdist : dist t dStar < r := by
        rw [Real.dist_eq]
        exact (abs_le.mpr ⟨by dsimp only [a₀] at ht; linarith [ht.1], by linarith [ht.2]⟩).trans_lt
          ((min_le_right (dStar / 2) (r / 2)).trans_lt (half_lt_self hr_pos))
      have hdiff := hr hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      have h2c : deriv (counterexampleFun s i₀ y b) dStar = 2 * c := by dsimp only [c]; ring
      linarith [hdiff.2, h2c]
  set v : ℝ := counterexampleFun s i₀ y b dStar
  have hv_pos : 0 < v := by dsimp only [v]; linarith [mul_pos hδ_pos hc_pos]
  refine lt_of_lt_of_le (half_pos hv_pos) (le_bestComonotoneError fun τ hτ_poly _hτ_com ↦ ?_)
  have hper_sub : Function.Periodic (fun x ↦ counterexampleFun s i₀ y b x - τ x) (2 * Real.pi) :=
    (counterexampleFun_periodic hy hb_pos hb_lt).sub hτ_poly.periodic
  have hcont_sub : Continuous (fun x ↦ counterexampleFun s i₀ y b x - τ x) :=
    hf_cd.continuous.sub (hτ_poly.contDiff 0).continuous
  obtain ⟨a, _, _, hrep⟩ := hτ_poly
  have hτ_const : ∀ x : ℝ, τ x = a := fun x ↦ by
    rw [hrep x, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty, add_zero]
  have h0_bound : |a| ≤ supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - τ x) := by
    have h0 := abs_le_supNormPeriodic hper_sub hcont_sub 0
    have hval0 : counterexampleFun s i₀ y b 0 = 0 :=
      counterexampleFun_eq_zero_of_abs_le hy hb_pos hb_lt (by rw [abs_zero]; exact hb_pos.le)
    rwa [hval0, hτ_const 0, zero_sub, abs_neg] at h0
  have hd_bound : |v - a| ≤ supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - τ x) := by
    have hd := abs_le_supNormPeriodic hper_sub hcont_sub dStar
    rwa [hτ_const dStar] at hd
  have hv_le : v ≤ |v - a| + |a| := by linarith [le_abs_self (v - a), le_abs_self a]
  linarith

private lemma rpow_neg_two_thirds_add_two_eq {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (q ^ (-((k : ℝ) / 3))) ^ 2 / q ^ 2 = q ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
  rw [show (q ^ (-((k : ℝ) / 3))) ^ 2 = (q ^ (-((k : ℝ) / 3))) ^ ((2 : ℕ) : ℝ) from
      (Real.rpow_natCast _ 2).symm,
    ← Real.rpow_mul hq.le,
    show q ^ 2 = q ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast q 2).symm,
    div_eq_mul_inv (q ^ (-((k : ℝ) / 3) * ((2 : ℕ) : ℝ))) (q ^ ((2 : ℕ) : ℝ)),
    ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
  congr 1
  push_cast
  ring

private lemma rpow_neg_two_thirds_mul_sq {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (q ^ (-((k : ℝ) / 3))) ^ 2 * q ^ 2 = (q ^ ((2 * (k : ℝ)) / 3 - 2))⁻¹ := by
  rw [show (q ^ (-((k : ℝ) / 3))) ^ 2 = (q ^ (-((k : ℝ) / 3))) ^ ((2 : ℕ) : ℝ) from
      (Real.rpow_natCast _ 2).symm,
    ← Real.rpow_mul hq.le,
    show q ^ 2 = q ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast q 2).symm,
    ← Real.rpow_add hq, ← Real.rpow_neg hq.le]
  congr 1
  push_cast
  ring

private lemma regime_bestComonotoneError_ge {s : ℕ} {y : ℤ → ℝ}
    (hy_norm : IsNormalizedGrid s 1 y) {k : ℕ} (hk : 3 < k)
    {R K₀ q : ℕ} (hR1 : 1 ≤ R)
    (hR_gt : (gridKernelMax s 1 y * gridMbar s 1 y ^ 4) /
        (4 * ((gridPuncturedMin s 1 y * gridKernelMin s 1 y) /
          (2 * Real.pi ^ 2 * gridPuncturedMax s 1 y))) < (R : ℝ))
    (hK₀_gt : 2 * (gridJacksonDegree s 1 y : ℝ) * gridMbar s 1 y < (K₀ : ℝ))
    (hq_deg : s + 2 * gridJacksonDegree s 1 y - 1 < q)
    (hq_K₀ : K₀ ≤ q) (hq_R : R ^ 3 ≤ q) :
    let mstar : ℝ := (gridPuncturedMin s 1 y * gridKernelMin s 1 y) /
      (2 * Real.pi ^ 2 * gridPuncturedMax s 1 y)
    let b : ℝ := (q : ℝ) ^ (-((k : ℝ) / 3))
    (0 < b ∧ b < Real.pi / (2 * (gridJacksonDegree s 1 y : ℝ) * gridMbar s 1 y)) ∧
      (mstar / 2) * (q : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) ≤
        bestComonotoneError q (counterexampleFun s 1 y b) y := by
  intro mstar b
  set N : ℕ := gridJacksonDegree s 1 y
  set MT : ℝ := gridKernelMax s 1 y
  set Mbar : ℝ := gridMbar s 1 y
  have hN1 : 1 ≤ N := one_le_gridJacksonDegree hy_norm
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm_pos : 0 < gridPuncturedMin s 1 y := gridPuncturedMin_pos hy_norm
  have hM_pos : 0 < gridPuncturedMax s 1 y := hm_pos.trans_le (gridPuncturedMin_le_max hy_norm)
  have hmT_pos : 0 < gridKernelMin s 1 y := gridKernelMin_pos hy_norm
  have hMT_pos : 0 < MT := hmT_pos.trans_le (gridKernelMin_le_max hy_norm)
  have hMbar_gt : 2 < Mbar := two_lt_gridMbar hy_norm
  have hmstar_pos : 0 < mstar := by dsimp only [mstar]; positivity
  have hq1 : 1 ≤ q := (one_le_pow₀ hR1).trans hq_R
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hq_pos _
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hb_lt : b < Real.pi / (2 * (N : ℝ) * Mbar) := by
    have hb_le_inv : b ≤ (q : ℝ)⁻¹ := by
      calc b = (q : ℝ) ^ (-((k : ℝ) / 3)) := rfl
        _ ≤ (q : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge_one (by linarith)
        _ = (q : ℝ)⁻¹ := Real.rpow_neg_one (q : ℝ)
    have h2NM_lt_q : 2 * (N : ℝ) * Mbar < (q : ℝ) :=
      hK₀_gt.trans_le (by exact_mod_cast hq_K₀)
    have hinv_lt : (q : ℝ)⁻¹ < (2 * (N : ℝ) * Mbar)⁻¹ :=
      (inv_lt_inv₀ hq_pos (by positivity)).mpr h2NM_lt_q
    have h1_lt_pi : (2 * (N : ℝ) * Mbar)⁻¹ < Real.pi / (2 * (N : ℝ) * Mbar) := by
      rw [← one_div (2 * (N : ℝ) * Mbar)]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) (by positivity)
    exact hb_le_inv.trans_lt (hinv_lt.trans h1_lt_pi)
  refine ⟨⟨hb_pos, hb_lt⟩, le_bestComonotoneError fun τ hτ_poly hτ_com ↦ ?_⟩
  have h23 := comonotone_poly_error_lower hy_norm hb_pos hb_lt hq_deg hτ_poly hτ_com
  dsimp only at h23
  change mstar * (b ^ 2 / (q : ℝ) ^ 2) - Mbar ^ 4 * MT * b ^ 4 / 8 ≤ _ ∧
    mstar * (b ^ 2 / (q : ℝ) ^ 2) - Mbar ^ 4 * MT * b ^ 4 / 8 =
      mstar * (b ^ 2 / (q : ℝ) ^ 2) * (1 - (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar))
    at h23
  have hprod_le : b ^ 2 * (q : ℝ) ^ 2 ≤ 1 / (R : ℝ) ^ 2 := by
    have hprod_eq : b ^ 2 * (q : ℝ) ^ 2 = ((q : ℝ) ^ ((2 * (k : ℝ)) / 3 - 2))⁻¹ :=
      rpow_neg_two_thirds_mul_sq hq_pos k
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
    have hR2_le : (R : ℝ) ^ 2 ≤ (q : ℝ) ^ ((2 * (k : ℝ)) / 3 - 2) := by
      have hR3_eq : ((R : ℝ) ^ 3) ^ (2 / 3 : ℝ) = (R : ℝ) ^ 2 := by
        rw [show (R : ℝ) ^ 3 = (R : ℝ) ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast _ 3).symm,
          ← Real.rpow_mul hR_pos.le]
        norm_num
      have hR3_q : ((R : ℝ) ^ 3) ^ (2 / 3 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq_R) (by positivity)
      have hq_exp : (q : ℝ) ^ (2 / 3 : ℝ) ≤ (q : ℝ) ^ ((2 * (k : ℝ)) / 3 - 2) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge_one (by linarith)
      linarith
    rw [hprod_eq, one_div]
    exact inv_anti₀ (pow_pos hR_pos 2) hR2_le
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hR_ge_one : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hfrac_lt : (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar) < 1 / 2 := by
    have h1 : (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar) ≤
        (Mbar ^ 4 * MT) / (8 * mstar * (R : ℝ) ^ 2) := by
      have hnum : Mbar ^ 4 * MT * (b ^ 2 * (q : ℝ) ^ 2) ≤ (Mbar ^ 4 * MT) * (1 / (R : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      rw [show Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2 = Mbar ^ 4 * MT * (b ^ 2 * (q : ℝ) ^ 2) by ring]
      rw [show (Mbar ^ 4 * MT) / (8 * mstar * (R : ℝ) ^ 2) =
        ((Mbar ^ 4 * MT) * (1 / (R : ℝ) ^ 2)) / (8 * mstar) by ring]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : (Mbar ^ 4 * MT) / (8 * mstar * (R : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hR_gt' : MT * Mbar ^ 4 < (R : ℝ) * (4 * mstar) := by
        dsimp only [mstar]
        exact (div_lt_iff₀ (by positivity)).mp hR_gt
      have hR_le_sq : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact h1.trans_lt h2
  have hbase_pos : 0 < mstar * (b ^ 2 / (q : ℝ) ^ 2) := by positivity
  have hlower : (mstar / 2) * (b ^ 2 / (q : ℝ) ^ 2) ≤
      mstar * (b ^ 2 / (q : ℝ) ^ 2) *
        (1 - (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar)) := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar) := by
      linarith
    calc (mstar / 2) * (b ^ 2 / (q : ℝ) ^ 2)
        = (mstar * (b ^ 2 / (q : ℝ) ^ 2)) * (1 / 2) := by ring
      _ ≤ (mstar * (b ^ 2 / (q : ℝ) ^ 2)) *
            (1 - (Mbar ^ 4 * MT * b ^ 2 * (q : ℝ) ^ 2) / (8 * mstar)) :=
          mul_le_mul_of_nonneg_left h12 hbase_pos.le
  dsimp only [b] at hlower h23 ⊢
  rw [rpow_neg_two_thirds_add_two_eq hq_pos k] at hlower h23
  exact hlower.trans (h23.2.symm.trans_le h23.1)

/-- **Main Theorem (Example / Example 2, Equation (22) of `arXiv:1404.6338`)**:
for any alternation grid `Y ∈ 𝕐_{2s}` and any integer `k > 3`, there exists a constant `B_Y > 0`
depending only on `s`, `Y`, and `k` such that for every `n ∈ ℕ`, there exists
`f₂ ∈ △^{(1)}(Y) ∩ C^{(1)}` satisfying
`E_n^{(1)}(f₂; Y) > B_Y n^{k/3 - 1} (1/n) ω_k(f₂'; 1/n)`. -/
theorem example_comonotone_counterexample (s : ℕ) (y : ℤ → ℝ)
    (hy : IsAlternationGrid s y) (k : ℕ) (hk : 3 < k) :
    ∃ B_Y : ℝ, 0 < B_Y ∧ ∀ n : ℕ,
      ∃ f₂ : ℝ → ℝ, ContDiff ℝ 1 f₂ ∧ IsComonotone y f₂ ∧
        B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
          modulusOfSmoothness k (deriv f₂) (1 / (n : ℝ)) <
          bestComonotoneError n f₂ y := by
  set ytilde : ℤ → ℝ := fun i ↦ y i - y 1
  have hy_norm : IsNormalizedGrid s 1 ytilde := isNormalizedGrid_shift_one hy
  set N : ℕ := gridJacksonDegree s 1 ytilde
  set m : ℝ := gridPuncturedMin s 1 ytilde
  set M : ℝ := gridPuncturedMax s 1 ytilde
  set mT : ℝ := gridKernelMin s 1 ytilde
  set MT : ℝ := gridKernelMax s 1 ytilde
  set Mbar : ℝ := gridMbar s 1 ytilde
  set mstar : ℝ := (m * mT) / (2 * Real.pi ^ 2 * M)
  have hN1 : 1 ≤ N := one_le_gridJacksonDegree hy_norm
  have hm_pos : 0 < m := gridPuncturedMin_pos hy_norm
  have hM_pos : 0 < M := hm_pos.trans_le (gridPuncturedMin_le_max hy_norm)
  have hmT_pos : 0 < mT := gridKernelMin_pos hy_norm
  have hMT_pos : 0 < MT := hmT_pos.trans_le (gridKernelMin_le_max hy_norm)
  have hMbar_gt : 2 < Mbar := two_lt_gridMbar hy_norm
  have hmstar_pos : 0 < mstar := by dsimp only [mstar]; positivity
  obtain ⟨Mk, hMk_pos, hMk_spec⟩ :=
    modulusOfSmoothness_deriv_counterexampleFun_le hy_norm k (by omega)
  set Ck : ℝ := (2 : ℝ) ^ (k - 3) * Mbar ^ 3 * MT + Mk
  have hCk_pos : 0 < Ck := by dsimp only [Ck]; positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ((MT * Mbar ^ 4) / (4 * mstar))
  set R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_gt : (MT * Mbar ^ 4) / (4 * mstar) < (R : ℝ) :=
    hR₀.trans_le (by exact_mod_cast le_max_left R₀ 1)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (N : ℝ) * Mbar)
  set N₀ : ℕ := max (s + 2 * N) (max K₀ (R ^ 3))
  have hN₀_deg : s + 2 * N - 1 < N₀ := by
    have h1 : s + 2 * N - 1 < s + 2 * N := by omega
    exact h1.trans_le (le_max_left _ _)
  have hN₀_K₀ : K₀ ≤ N₀ := (le_max_left K₀ (R ^ 3)).trans (le_max_right _ _)
  have hN₀_R : R ^ 3 ≤ N₀ := (le_max_right K₀ (R ^ 3)).trans (le_max_right _ _)
  have hN₀_ge_one : 1 ≤ N₀ := (one_le_pow₀ hR1).trans hN₀_R
  have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀_ge_one
  set B_Y : ℝ := (mstar / (4 * Ck)) * (N₀ : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2))
  have hB_Y_pos : 0 < B_Y := by
    dsimp only [B_Y]
    exact mul_pos (div_pos hmstar_pos (by positivity)) (Real.rpow_pos_of_pos hN₀_pos _)
  refine ⟨B_Y, hB_Y_pos, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos_nat
  · set b : ℝ := (N₀ : ℝ) ^ (-((k : ℝ) / 3))
    have hreg := regime_bestComonotoneError_ge hy_norm hk hR1 hR_gt hK₀
      hN₀_deg hN₀_K₀ hN₀_R
    dsimp only at hreg
    rcases hreg with ⟨⟨hb_pos, hb_lt⟩, _⟩
    set f₂ : ℝ → ℝ := fun x ↦ counterexampleFun s 1 ytilde b (x - y 1)
    have hf₂_cd : ContDiff ℝ 1 f₂ :=
      ((counterexampleFun_contDiff hy_norm hb_pos hb_lt).of_le
        (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))).comp
        (contDiff_id.sub contDiff_const)
    have hf₂_com : IsComonotone y f₂ :=
      (isComonotone_shift_iff y (y 1) (counterexampleFun s 1 ytilde b)).mpr
        (isComonotone_counterexampleFun hy_norm hb_pos hb_lt)
    refine ⟨f₂, hf₂_cd, hf₂_com, ?_⟩
    simp only [CharP.cast_eq_zero, div_zero, mul_zero, zero_mul]
    have herr0 : 0 < bestComonotoneError 0 (counterexampleFun s 1 ytilde b) ytilde :=
      zero_lt_bestComonotoneError_counterexampleFun hy_norm hb_pos hb_lt
    rwa [bestComonotoneError_translate 0 (counterexampleFun s 1 ytilde b) y (y 1)]
  · set q : ℕ := max n N₀
    have hnq : n ≤ q := le_max_left n N₀
    have hN₀q : N₀ ≤ q := le_max_right n N₀
    have hq_deg : s + 2 * N - 1 < q := hN₀_deg.trans_le hN₀q
    have hq_K₀ : K₀ ≤ q := hN₀_K₀.trans hN₀q
    have hq_R : R ^ 3 ≤ q := hN₀_R.trans hN₀q
    set b : ℝ := (q : ℝ) ^ (-((k : ℝ) / 3))
    have hreg := regime_bestComonotoneError_ge hy_norm hk hR1 hR_gt hK₀ hq_deg hq_K₀ hq_R
    dsimp only at hreg
    rcases hreg with ⟨⟨hb_pos, hb_lt⟩, hEq_ge⟩
    set f₂ : ℝ → ℝ := fun x ↦ counterexampleFun s 1 ytilde b (x - y 1)
    have hf₂_cd : ContDiff ℝ 1 f₂ :=
      ((counterexampleFun_contDiff hy_norm hb_pos hb_lt).of_le
        (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))).comp
        (contDiff_id.sub contDiff_const)
    have hf₂_com : IsComonotone y f₂ :=
      (isComonotone_shift_iff y (y 1) (counterexampleFun s 1 ytilde b)).mpr
        (isComonotone_counterexampleFun hy_norm hb_pos hb_lt)
    refine ⟨f₂, hf₂_cd, hf₂_com, ?_⟩
    have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos_nat
    have hn_pos : (0 : ℝ) < n := by positivity
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hderiv_f₂ : deriv f₂ = fun x ↦ deriv (counterexampleFun s 1 ytilde b) (x + -y 1) := by
      ext x
      have hg_cd1 : ContDiff ℝ 1 (counterexampleFun s 1 ytilde b) :=
        (counterexampleFun_contDiff hy_norm hb_pos hb_lt).of_le
          (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))
      have hd := (hg_cd1.differentiable (by decide) (x + -y 1)).hasDerivAt.comp_add_const x (-y 1)
      simpa only [f₂, sub_eq_add_neg] using hd.deriv
    have hmod_le : modulusOfSmoothness k (deriv f₂) (1 / (n : ℝ)) ≤ Ck * (n : ℝ) ^ (-(k : ℝ)) := by
      rw [hderiv_f₂, modulusOfSmoothness_translate]
      have h21 := hMk_spec hb_pos hb_lt (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hb_le_nk : b ≤ (n : ℝ) ^ (-((k : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast hnq)
          (by linarith [hk_pos])
      have hb3_le : b ^ 3 ≤ (n : ℝ) ^ (-(k : ℝ)) := by
        have h1 : b ^ 3 ≤ ((n : ℝ) ^ (-((k : ℝ) / 3))) ^ 3 :=
          pow_le_pow_left₀ hb_pos.le hb_le_nk 3
        have h2 : ((n : ℝ) ^ (-((k : ℝ) / 3))) ^ 3 = (n : ℝ) ^ (-(k : ℝ)) := by
          rw [show ((n : ℝ) ^ (-((k : ℝ) / 3))) ^ 3 =
              ((n : ℝ) ^ (-((k : ℝ) / 3))) ^ ((3 : ℕ) : ℝ) from
              (Real.rpow_natCast _ 3).symm,
            ← Real.rpow_mul hn_pos.le]
          congr 1
          push_cast
          ring
        exact h1.trans_eq h2
      have hnk_eq : (1 / (n : ℝ)) ^ k = (n : ℝ) ^ (-(k : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast ((n : ℝ)⁻¹) k, Real.inv_rpow hn_pos.le,
          ← Real.rpow_neg hn_pos.le]
      have hterm1 : (2 : ℝ) ^ (k - 3) * Mbar ^ 3 * MT * b ^ 3 ≤
          (2 : ℝ) ^ (k - 3) * Mbar ^ 3 * MT * (n : ℝ) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hb3_le (by positivity)
      have hterm2 : (1 / (n : ℝ)) ^ k * Mk = (n : ℝ) ^ (-(k : ℝ)) * Mk := by rw [hnk_eq]
      calc modulusOfSmoothness k (deriv (counterexampleFun s 1 ytilde b)) (1 / (n : ℝ))
          ≤ (2 : ℝ) ^ (k - 3) * Mbar ^ 3 * MT * b ^ 3 + (1 / (n : ℝ)) ^ k * Mk := h21
        _ ≤ (2 : ℝ) ^ (k - 3) * Mbar ^ 3 * MT * (n : ℝ) ^ (-(k : ℝ)) +
              (n : ℝ) ^ (-(k : ℝ)) * Mk := add_le_add hterm1 hterm2.le
        _ = Ck * (n : ℝ) ^ (-(k : ℝ)) := by dsimp only [Ck]; ring
    have hlhs_le : B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
        modulusOfSmoothness k (deriv f₂) (1 / (n : ℝ)) ≤
        (mstar / 4) * (q : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
      have hpre_nn : 0 ≤ B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) := by positivity
      have h1 : B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
          modulusOfSmoothness k (deriv f₂) (1 / (n : ℝ)) ≤
          B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) * (Ck * (n : ℝ) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hmod_le hpre_nn
      have hn_pow : (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ)) =
          (n : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
        rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        ring
      have hprod_eq : B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
          (Ck * (n : ℝ) ^ (-(k : ℝ))) =
          (mstar / 4) * ((N₀ : ℝ) * (n : ℝ)) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
        calc B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) * (Ck * (n : ℝ) ^ (-(k : ℝ)))
            = (B_Y * Ck) * ((n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
                (n : ℝ) ^ (-(k : ℝ))) := by ring
          _ = ((mstar / 4) * (N₀ : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2))) *
                (n : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
              dsimp only [B_Y]
              rw [hn_pow]
              field_simp [hCk_pos.ne']
          _ = (mstar / 4) * ((N₀ : ℝ) * (n : ℝ)) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
              rw [mul_assoc, Real.mul_rpow hN₀_pos.le hn_pos.le]
      have hq_pos : (0 : ℝ) < q := by positivity
      have hq_le_prod : q ≤ N₀ * n := by
        dsimp only [q]
        exact max_le (by nlinarith) (by nlinarith)
      have hrpow_le : ((N₀ : ℝ) * (n : ℝ)) ^ (-((2 * (k : ℝ)) / 3 + 2)) ≤
          (q : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) :=
        Real.rpow_le_rpow_of_nonpos hq_pos (by exact_mod_cast hq_le_prod)
          (by linarith [hk_pos])
      exact h1.trans (hprod_eq.trans_le (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
    have hstrict : (mstar / 4) * (q : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) <
        (mstar / 2) * (q : ℝ) ^ (-((2 * (k : ℝ)) / 3 + 2)) := by
      have hq_pos : (0 : ℝ) < q := by positivity
      exact mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hq_pos _)
    have hrhs_le : bestComonotoneError q (counterexampleFun s 1 ytilde b) ytilde ≤
        bestComonotoneError n f₂ y := by
      dsimp only [f₂]
      rw [bestComonotoneError_translate n (counterexampleFun s 1 ytilde b) y (y 1)]
      exact bestComonotoneError_anti hnq (counterexampleFun s 1 ytilde b) ytilde
    exact hlhs_le.trans_lt (hstrict.trans_le (hEq_ge.trans hrhs_le))

end MainCounterexample

/-! ### 4. Joint Intended-Domain Non-Vacuity on `erratumGrid` -/

section NonVacuity

/-- Verification that `erratumGrid` belongs to `IsAlternationGrid 2` ($\mathbb{Y}_4$). -/
theorem isAlternationGrid_erratumGrid : IsAlternationGrid 2 erratumGrid := by
  rcases isNormalizedGrid_erratumGrid with ⟨hs, _, _, _, _, _, _, _, hdec, hper⟩
  have h4 : erratumGrid (2 * ((2 : ℕ) : ℤ)) = -(Real.pi / 2) := by
    rw [erratumGrid_def]
    norm_num
  have h1 : erratumGrid 1 = Real.pi / 2 := by
    rw [erratumGrid_def]
    norm_num
  exact ⟨hs, by rw [h4]; linarith [Real.pi_pos], hdec, by rw [h1]; linarith [Real.pi_pos], hper⟩

/-- Concrete non-vacuity instantiation of `example_comonotone_counterexample` on the
4-node alternation grid `erratumGrid ∈ 𝕐_4`. -/
theorem example_comonotone_counterexample_on_erratumGrid (k : ℕ) (hk : 3 < k) :
    ∃ B_Y : ℝ, 0 < B_Y ∧ ∀ n : ℕ,
      ∃ f₂ : ℝ → ℝ, ContDiff ℝ 1 f₂ ∧ IsComonotone erratumGrid f₂ ∧
        B_Y * (n : ℝ) ^ (((k : ℝ) / 3) - 1) * (1 / (n : ℝ)) *
          modulusOfSmoothness k (deriv f₂) (1 / (n : ℝ)) <
          bestComonotoneError n f₂ erratumGrid :=
  example_comonotone_counterexample 2 erratumGrid isAlternationGrid_erratumGrid k hk

end NonVacuity

end Papers.arxiv_1404_6338
