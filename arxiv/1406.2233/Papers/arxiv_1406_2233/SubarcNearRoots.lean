module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1406_2233.RootDiscrepancy
public import Papers.arxiv_1406_2233.SinLogKernel
public import Papers.arxiv_1406_2233.SubarcNodes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Near-Root Subarc Quadrature Excess Estimates (Lemma 3.6)

This module defines the per-root subarc quadrature excess functionals `subarcRootExcess`
(`subarcRootExcess_def`) and `subarcRootExcessIcc1` (`subarcRootExcessIcc1_def`), proves their
reduction to the $2\pi$-periodic kernel `sinLogKernel`, establishes the one-sided rectangle tail
estimates `leftRect_sinLogKernel_le` and `rightRect_sinLogKernel_le`, and proves the uniform
near-root bound `O(δ)` (`subarcRootExcess_le_const_mul_delta` and
`subarcRootExcessIcc1_le_const_mul_delta`) used in Lemma 3.6 of Tamás Erdélyi,
*The Mahler measure of the Rudin-Shapiro polynomials* (`main.tex`,
`arXiv:1406.2233v1`, lines 298–312).
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

/-- Per-root quadrature excess functional for the `0..μ` subarc quadrature sum over `[θ₀, ω₂]`. -/
noncomputable def subarcRootExcess (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (r : ℂ) : ℝ :=
  (∑ j ∈ Finset.Icc 0 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
          Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) -
    ∫ t in (θExt ω₁ ω₂ θ μ 0)..(θ μ), Real.log ‖unitExp t - r‖) +
  ((ω₂ - θ μ) * Real.log ‖unitExp (θ μ) - r‖ - ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖)

/-- Unfolding equation for `subarcRootExcess`. -/
theorem subarcRootExcess_def (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (r : ℂ) :
    subarcRootExcess ω₁ ω₂ θ μ r =
      (∑ j ∈ Finset.Icc 0 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
              Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) -
        ∫ t in (θExt ω₁ ω₂ θ μ 0)..(θ μ), Real.log ‖unitExp t - r‖) +
      ((ω₂ - θ μ) * Real.log ‖unitExp (θ μ) - r‖ -
        ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖) := by
  rfl

/-- Per-root quadrature excess functional for the interior `1..μ` subarc sum over `[ω₁, ω₂]`. -/
noncomputable def subarcRootExcessIcc1 (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (r : ℂ) : ℝ :=
  ((θ 1 - ω₁) * Real.log ‖unitExp (θ 1) - r‖ - ∫ t in ω₁..(θ 1), Real.log ‖unitExp t - r‖) +
  (∑ j ∈ Finset.Icc 1 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
          Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) -
    ∫ t in (θ 1)..(θ μ), Real.log ‖unitExp t - r‖) +
  ((ω₂ - θ μ) * Real.log ‖unitExp (θ μ) - r‖ - ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖)

/-- Unfolding equation for `subarcRootExcessIcc1`. -/
theorem subarcRootExcessIcc1_def (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (r : ℂ) :
    subarcRootExcessIcc1 ω₁ ω₂ θ μ r =
      ((θ 1 - ω₁) * Real.log ‖unitExp (θ 1) - r‖ - ∫ t in ω₁..(θ 1), Real.log ‖unitExp t - r‖) +
      (∑ j ∈ Finset.Icc 1 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
              Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) -
        ∫ t in (θ 1)..(θ μ), Real.log ‖unitExp t - r‖) +
      ((ω₂ - θ μ) * Real.log ‖unitExp (θ μ) - r‖ -
        ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖) := by
  rfl

private lemma cos_eq_one_sub_two_sin_sq (u : ℝ) :
    Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h1
  linarith [Real.sin_sq_add_cos_sq (u / 2)]

private lemma sin_eq_two_sin_cos (u : ℝ) :
    Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (u / 2)

/-- Continuity of `sinLogKernelSecondDeriv a` on any set where `a + sin(t / 2)^2 > 0`. -/
theorem sinLogKernelSecondDeriv_continuousOn {a : ℝ} {s : Set ℝ}
    (hpos : ∀ t ∈ s, 0 < a + Real.sin (t / 2) ^ 2) :
    ContinuousOn (sinLogKernelSecondDeriv a) s := by
  have hs : Continuous fun t : ℝ ↦ Real.sin (t / 2) :=
    Real.continuous_sin.comp (continuous_id.div_const 2)
  have hf : ContinuousOn (fun t ↦ a * Real.cos t - Real.sin (t / 2) ^ 2) s :=
    ((continuous_const.mul Real.continuous_cos).sub (hs.pow 2)).continuousOn
  have hg : ContinuousOn (fun t ↦ 4 * (a + Real.sin (t / 2) ^ 2) ^ 2) s :=
    (continuous_const.mul ((continuous_const.add (hs.pow 2)).pow 2)).continuousOn
  exact (hf.div hg fun t ht ↦ by have := hpos t ht; positivity).congr
    fun t _ ↦ sinLogKernelSecondDeriv_def a t

private lemma log_norm_unitExp_sub_eq_sinLogKernel (r : ℂ) (hr0 : r ≠ 0) {t : ℝ}
    (ht : unitExp t ≠ r) : Real.log ‖unitExp t - r‖ =
      (1 / 2) * Real.log (4 * ‖r‖) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (t - r.arg) := by
  set ρ : ℝ := ‖r‖; set φ : ℝ := r.arg; set a : ℝ := (1 - ρ) ^ 2 / (4 * ρ)
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hr0
  have hpos_norm : 0 < ‖unitExp t - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  have hsq : ‖unitExp t - r‖ ^ 2 = 4 * ρ * (a + Real.sin ((t - φ) / 2) ^ 2) := by
    have hr_polar : r = unitExp φ * (ρ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I r
      rw [mul_comm (r.arg : ℂ) Complex.I, mul_comm] at h
      rw [unitExp_def]; exact h.symm
    have hdiff : unitExp t - r = unitExp φ * (unitExp (t - φ) - (ρ : ℂ)) := by
      rw [hr_polar, unitExp_def, unitExp_def, unitExp_def, mul_sub, ← Complex.exp_add,
        show Complex.I * (φ : ℂ) + Complex.I * ((t - φ : ℝ) : ℂ) = Complex.I * (t : ℂ) by
          push_cast; ring]
    rw [hdiff, norm_mul, mul_pow, norm_unitExp, one_pow, one_mul, Complex.sq_norm,
      Complex.normSq_apply, unitExp_def, mul_comm Complex.I ((t - φ : ℝ) : ℂ)]
    simp only [sub_re, exp_ofReal_mul_I_re, ofReal_re, sub_im, exp_ofReal_mul_I_im, ofReal_im,
      sub_zero]
    rw [cos_eq_one_sub_two_sin_sq (t - φ), sin_eq_two_sin_cos (t - φ)]; dsimp [a]
    field_simp [hρ_pos.ne']
    linear_combination 4 * Real.sin ((t - φ) / 2) ^ 2 * Real.sin_sq_add_cos_sq ((t - φ) / 2)
  have hpos_rhs : 0 < a + Real.sin ((t - φ) / 2) ^ 2 := by
    have : 0 < 4 * ρ * (a + Real.sin ((t - φ) / 2) ^ 2) := hsq ▸ sq_pos_of_pos hpos_norm
    nlinarith
  have h2log : (2 : ℝ) * Real.log ‖unitExp t - r‖ =
      Real.log (4 * ρ) + Real.log (a + Real.sin ((t - φ) / 2) ^ 2) := by
    rw [← Real.log_rpow hpos_norm (2 : ℝ), show ‖unitExp t - r‖ ^ (2 : ℝ) =
      ‖unitExp t - r‖ ^ (2 : ℕ) from Real.rpow_two _, hsq,
      Real.log_mul (by positivity) hpos_rhs.ne']
  rw [sinLogKernel_def]; linarith

private lemma intervalIntegral_log_norm_unitExp_sub (r : ℂ) (hr0 : r ≠ 0) (c d : ℝ) :
    ∫ t in c..d, Real.log ‖unitExp t - r‖ =
      (d - c) * ((1 / 2) * Real.log (4 * ‖r‖)) +
        ∫ u in (c - r.arg)..(d - r.arg), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u := by
  have ha_nn : 0 ≤ (1 - ‖r‖) ^ 2 / (4 * ‖r‖) := by positivity
  have hcnt : Set.Countable {t : ℝ | unitExp t = r} := by
    have hsub : {t : ℝ | unitExp t = r} ⊆ ⋃ k : ℤ, {r.arg + (k : ℝ) * (2 * Real.pi)} := by
      intro t hexp
      have hnorm1 : ‖r‖ = 1 := by
        have hn := congrArg norm hexp; rwa [norm_unitExp, eq_comm] at hn
      have harg_eq : Complex.exp (Complex.I * t) = Complex.exp (Complex.I * r.arg) := by
        have h := Complex.norm_mul_exp_arg_mul_I r
        rw [hnorm1, ofReal_one, one_mul, mul_comm (r.arg : ℂ) Complex.I] at h
        rw [← unitExp_def]; exact hexp.trans h.symm
      rcases Complex.exp_eq_exp_iff_exists_int.mp harg_eq with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr
        ⟨k, Set.mem_singleton_iff.mpr (by simpa using congrArg Complex.im hk)⟩
    exact (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).mono hsub
  have hae : ∫ t in c..d, Real.log ‖unitExp t - r‖ =
      ∫ t in c..d, ((1 / 2) * Real.log (4 * ‖r‖) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (t - r.arg)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (hcnt.measure_zero volume)] with t ht _
    exact log_norm_unitExp_sub_eq_sinLogKernel r hr0 ht
  have hsin_i : IntervalIntegrable
      (fun t : ℝ ↦ sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (t - r.arg)) volume c d := by
    simpa [sub_eq_add_neg] using
      (intervalIntegrable_sinLogKernel ha_nn (c - r.arg) (d - r.arg)).comp_sub_right r.arg
  rw [hae, intervalIntegral.integral_add intervalIntegrable_const hsin_i,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖))) r.arg]

/-- Expressing `subarcRootExcess` in terms of `sinLogKernel`. -/
theorem subarcRootExcess_eq_sinLogKernel {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    {r : ℂ} (hr0 : r ≠ 0) (hne : ∀ j ∈ Finset.Icc 0 μ, unitExp (θExt ω₁ ω₂ θ μ j) ≠ r) :
    subarcRootExcess ω₁ ω₂ θ μ r =
      (∑ j ∈ Finset.Icc 0 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θExt ω₁ ω₂ θ μ j - r.arg) +
              sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖))
                (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) -
        ∫ u in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ μ - r.arg),
          sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u) +
      ((ω₂ - θ μ) * sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θ μ - r.arg) -
        ∫ u in (θ μ - r.arg)..(ω₂ - r.arg), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u) := by
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); set c₀ : ℝ := (1 / 2) * Real.log (4 * ‖r‖)
  have htel : ∑ j ∈ Finset.Icc 0 (μ - 1),
      (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) = θ μ - θExt ω₁ ω₂ θ μ 0 := by
    have h1 : ∀ k : ℕ, ∑ j ∈ Finset.Icc 0 k,
        (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) =
        θExt ω₁ ω₂ θ μ (k + 1) - θExt ω₁ ω₂ θ μ 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih]; ring
    rw [h1 (μ - 1), Nat.sub_add_cancel hμ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]
  have hsum_eq : ∑ j ∈ Finset.Icc 0 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
          Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) =
      (θ μ - θExt ω₁ ω₂ θ μ 0) * c₀ + ∑ j ∈ Finset.Icc 0 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
            sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) := by
    have hterm : ∀ j ∈ Finset.Icc 0 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
            Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) =
        (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) * c₀ +
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
              sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) := fun j hj ↦ by
      have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [log_norm_unitExp_sub_eq_sinLogKernel r hr0
          (hne j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)),
        log_norm_unitExp_sub_eq_sinLogKernel r hr0
          (hne (j + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩))]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htel]
  have hne_μ := hne μ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hne_μ
  rw [subarcRootExcess_def, hsum_eq, intervalIntegral_log_norm_unitExp_sub r hr0,
    log_norm_unitExp_sub_eq_sinLogKernel r hr0 hne_μ,
    intervalIntegral_log_norm_unitExp_sub r hr0]
  dsimp [a, c₀]; ring

/-- Expressing `subarcRootExcessIcc1` in terms of `sinLogKernel`. -/
theorem subarcRootExcessIcc1_eq_sinLogKernel {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    {r : ℂ} (hr0 : r ≠ 0) (hne : ∀ j ∈ Finset.Icc 1 μ, unitExp (θ j) ≠ r) :
    subarcRootExcessIcc1 ω₁ ω₂ θ μ r =
      ((θ 1 - ω₁) * sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θ 1 - r.arg) -
        ∫ u in (ω₁ - r.arg)..(θ 1 - r.arg), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u) +
      (∑ j ∈ Finset.Icc 1 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θExt ω₁ ω₂ θ μ j - r.arg) +
              sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖))
                (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) -
        ∫ u in (θ 1 - r.arg)..(θ μ - r.arg),
          sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u) +
      ((ω₂ - θ μ) * sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θ μ - r.arg) -
        ∫ u in (θ μ - r.arg)..(ω₂ - r.arg), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) u) := by
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); set c₀ : ℝ := (1 / 2) * Real.log (4 * ‖r‖)
  have htel : ∑ j ∈ Finset.Icc 1 (μ - 1),
      (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) = θ μ - θ 1 := by
    rcases eq_or_lt_of_le hμ with rfl | hμ2
    · simp
    · have h1 : ∀ k ≥ 1, ∑ j ∈ Finset.Icc 1 k,
          (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) =
          θExt ω₁ ω₂ θ μ (k + 1) - θExt ω₁ ω₂ θ μ 1 := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ d hd ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
      rw [h1 (μ - 1) (by omega), Nat.sub_add_cancel hμ,
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩),
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
          Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) =
      (θ μ - θ 1) * c₀ + ∑ j ∈ Finset.Icc 1 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
            sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
            Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖) =
        (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) * c₀ +
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
              sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) := fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj_le : j + 1 ≤ μ := by
        have := (Finset.mem_Icc.mp hj).2; omega
      rw [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hj1, by omega⟩),
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩),
        log_norm_unitExp_sub_eq_sinLogKernel r hr0 (hne j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)),
        log_norm_unitExp_sub_eq_sinLogKernel r hr0
          (hne (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩))]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htel]
  have hne_1 := hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)
  have hne_μ := hne μ (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)
  rw [subarcRootExcessIcc1_def, hsum_eq,
    log_norm_unitExp_sub_eq_sinLogKernel r hr0 hne_1,
    log_norm_unitExp_sub_eq_sinLogKernel r hr0 hne_μ,
    intervalIntegral_log_norm_unitExp_sub r hr0 ω₁ (θ 1),
    intervalIntegral_log_norm_unitExp_sub r hr0 (θ 1) (θ μ),
    intervalIntegral_log_norm_unitExp_sub r hr0 (θ μ) ω₂]
  dsimp [a, c₀]; ring

private lemma intervalIntegrable_log_div_pi_loc (a b : ℝ) :
    IntervalIntegrable (fun u ↦ Real.log (u / Real.pi)) volume a b := by
  refine (intervalIntegral.intervalIntegrable_log'.sub
    (intervalIntegrable_const (c := Real.log Real.pi))).congr_ae
    (MeasureTheory.ae_restrict_of_ae ?_)
  filter_upwards
    [compl_mem_ae_iff.mpr ((Set.countable_singleton (0 : ℝ)).measure_zero volume)]
    with u hu; exact (Real.log_div hu Real.pi_ne_zero).symm

private lemma integral_zero_log_div_pi_loc {c : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..c, Real.log (t / Real.pi) = c * Real.log (c / (Real.pi * Real.exp 1)) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.log (t / (Real.pi * Real.exp 1))
  have hcont : ContinuousOn F (Set.Icc 0 c) :=
    ((continuous_const (y := Real.pi * Real.exp 1)).mul (Real.continuous_mul_log.comp
      (continuous_id.div_const (Real.pi * Real.exp 1)))).continuousOn.congr fun t _ ↦ by
      dsimp [F]; field_simp [(by positivity : Real.pi * Real.exp 1 ≠ 0)]
  have hderiv : ∀ t ∈ Set.Ioo 0 c, HasDerivAt F (Real.log (t / Real.pi)) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    refine ((hasDerivAt_id t).mul ((Real.hasDerivAt_log
      (by positivity : t / (Real.pi * Real.exp 1) ≠ 0)).comp t
      ((hasDerivAt_id t).div_const (Real.pi * Real.exp 1)))).congr_deriv ?_
    simp only [id_eq, Function.comp_apply,
      show t / (Real.pi * Real.exp 1) = (t / Real.pi) / Real.exp 1 by ring,
      Real.log_div (by positivity : t / Real.pi ≠ 0) (by positivity : Real.exp 1 ≠ 0),
      Real.log_exp]
    field_simp [ht_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le hcont hderiv
    (intervalIntegrable_log_div_pi_loc 0 c)]
  dsimp [F]; simp

private lemma integral_sinLogKernel_ge_sqrt_loc {a c d : ℝ} (ha : 0 < a) (hcd : c ≤ d) :
    (d - c) * Real.log (Real.sqrt a) ≤ ∫ t in c..d, sinLogKernel a t := by
  have h1 := intervalIntegral.integral_mono_on hcd
    (intervalIntegrable_const (c := Real.log (Real.sqrt a)))
    (intervalIntegrable_sinLogKernel ha.le c d) fun t _ ↦ by
      rw [sinLogKernel_def]
      have h2 := Real.log_le_log (sq_pos_of_pos (Real.sqrt_pos.mpr ha))
        (show Real.sqrt a ^ 2 ≤ a + Real.sin (t / 2) ^ 2 by
          linarith [Real.sq_sqrt ha.le, sq_nonneg (Real.sin (t / 2))])
      rw [Real.log_pow, Nat.cast_ofNat] at h2; linarith
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h1

private lemma log_pi_exp_div_sqrt_two_lt_loc :
    Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) < 9 / 5 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsqrt2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have hpoly := Real.sum_le_exp_of_nonneg (x := (9 / 20 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpoly
  have hexp_pow : Real.exp (9 / 5) = (Real.exp (9 / 20)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow_ge : (1.5681 : ℝ) ^ 4 ≤ (Real.exp (9 / 20)) ^ 4 := pow_le_pow_left₀ (by norm_num)
    (by linarith [(by norm_num : (1.5681 : ℝ) ≤ 200742383 / 128000000)]) 4
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Real.exp_pos 1]

private lemma sinLogKernel_le_log_sqrt_add_two_of_gt_loc {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx0 : 0 < x) (hxpi : x ≤ Real.pi) (hb : (x / Real.pi) ^ 2 < a) :
    sinLogKernel a x ≤ Real.log (Real.sqrt a) + 9 / 5 := by
  have ha_pos : 0 < a := by
    by_contra ha_le; rw [le_antisymm (not_lt.mp ha_le) ha0] at hb
    linarith [sq_nonneg (x / Real.pi)]
  set b : ℝ := Real.sqrt a; have hb_sq : b ^ 2 = a := Real.sq_sqrt ha0
  have hb_le1 : b ≤ 1 := Real.sqrt_le_one.mpr ha1.le
  have hpib_le_pi : Real.pi * b ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hx_lt_pib : x < Real.pi * b := by
    have hlt : x / Real.pi < b := by
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (Real.sqrt_nonneg a) hge 2; linarith
    rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at hlt
  have hx_upper : sinLogKernel a x ≤ Real.log (Real.pi * b / Real.sqrt 2) :=
    (sinLogKernel_monotoneOn_Ioc_zero_pi ha0 ⟨hx0, hxpi⟩ ⟨by positivity, hpib_le_pi⟩
      hx_lt_pib.le).trans (sinLogKernel_le_log_div_sqrt_two ha0 (by positivity) hpib_le_pi
        (by rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, hb_sq]))
  have hsub_le : Real.log (Real.pi * b / Real.sqrt 2) - Real.log b ≤ 9 / 5 := by
    have hb_pos : 0 < b := Real.sqrt_pos.mpr ha_pos
    rw [← Real.log_div (by positivity) hb_pos.ne',
      show (Real.pi * b / Real.sqrt 2) / b = Real.pi / Real.sqrt 2 by field_simp [hb_pos.ne']]
    have hle_exp : Real.log (Real.pi / Real.sqrt 2) ≤
        Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos, Real.one_le_exp zero_le_one]) (by positivity))
    linarith [log_pi_exp_div_sqrt_two_lt_loc]
  linarith

private lemma leftRect_sinLogKernel_le {a c d : ℝ} (ha0 : 0 ≤ a) (hcd : c ≤ d)
    (hlen : d - c ≤ Real.pi / 2) (hc_ne : a = 0 → Real.sin (c / 2) ≠ 0) :
    (d - c) * sinLogKernel a c - ∫ t in c..d, sinLogKernel a t ≤ 4 * (d - c) := by
  rcases eq_or_lt_of_le hcd with rfl | hlt; · simp
  have hpos : 0 < d - c := sub_pos.mpr hlt
  by_cases ha1 : 1 ≤ a
  · have hpt : sinLogKernel a c ≤ (1 / 2) * Real.log (a + 1) := by
      rw [sinLogKernel_def]; gcongr; linarith [Real.sin_sq_le_one (c / 2)]
    have hint : (d - c) * ((1 / 2) * Real.log a) ≤ ∫ t in c..d, sinLogKernel a t := by
      have h1 := intervalIntegral.integral_mono_on hcd
        (intervalIntegrable_const (c := (1 / 2) * Real.log a))
        (intervalIntegrable_sinLogKernel ha0 c d) fun t _ ↦ by
        rw [sinLogKernel_def]; gcongr; linarith [sq_nonneg (Real.sin (t / 2))]
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hld : Real.log (a + 1) - Real.log a ≤ Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    nlinarith
  · push Not at ha1
    let k₀ : ℤ := ⌊(c + Real.pi) / (2 * Real.pi)⌋
    let u₀ : ℝ := c - (k₀ : ℝ) * (2 * Real.pi)
    let l : ℝ := d - c
    have hu₀_lo : -Real.pi ≤ u₀ := by
      dsimp [u₀]; have := Int.floor_le ((c + Real.pi) / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at this; linarith
    have hu₀_hi : u₀ < Real.pi := by
      dsimp [u₀]; have := Int.lt_floor_add_one ((c + Real.pi) / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos] at this; linarith
    have hc_int : ∫ t in c..d, sinLogKernel a t = ∫ u in u₀..(u₀ + l), sinLogKernel a u := by
      have hc := intervalIntegral.integral_comp_sub_right (sinLogKernel a)
        ((k₀ : ℝ) * (2 * Real.pi)) (a := c) (b := d)
      simp_rw [sinLogKernel_sub_int_mul_two_pi] at hc
      have hd_eq : d - (k₀ : ℝ) * (2 * Real.pi) = u₀ + l := by dsimp [u₀, l]; ring
      rw [← hd_eq]; exact hc
    have hc_pt : sinLogKernel a c = sinLogKernel a u₀ := by
      dsimp [u₀]; exact (sinLogKernel_sub_int_mul_two_pi a k₀ c).symm
    rw [hc_int, hc_pt]; change l * sinLogKernel a u₀ - ∫ u in u₀..(u₀ + l), sinLogKernel a u ≤ 4 * l
    by_cases hu₀_nn : 0 ≤ u₀
    · by_cases hpi : u₀ + l ≤ Real.pi
      · have hint_mono : l * sinLogKernel a u₀ ≤ ∫ u in u₀..(u₀ + l), sinLogKernel a u := by
          have h1 := intervalIntegral.integral_mono_on (by linarith : u₀ ≤ u₀ + l)
            (intervalIntegrable_const (c := sinLogKernel a u₀))
            (intervalIntegrable_sinLogKernel ha0 u₀ (u₀ + l)) fun t ht ↦ by
            rcases eq_or_lt_of_le hu₀_nn with hu0 | hu0_pos
            · have ha_pos : 0 < a := by
                by_contra ha_le; have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_le) ha0
                apply hc_ne ha_eq
                have hc_eq : c = (k₀ : ℝ) * (2 * Real.pi) := by dsimp [u₀] at hu0; linarith
                rw [hc_eq]
                have hsin0 : Real.sin (((k₀ : ℝ) * (2 * Real.pi)) / 2) =
                    Real.sin ((k₀ : ℤ) * Real.pi) := by ring_nf
                rw [hsin0, Real.sin_int_mul_pi]
              rw [← hu0, sinLogKernel_def, sinLogKernel_def, zero_div, Real.sin_zero,
                zero_pow two_ne_zero, add_zero]
              gcongr; linarith [sq_nonneg (Real.sin (t / 2))]
            · exact sinLogKernel_monotoneOn_Ioc_zero_pi ha0 ⟨hu0_pos, hu₀_hi.le⟩
                ⟨hu0_pos.trans_le ht.1, ht.2.trans hpi⟩ ht.1
          rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
        linarith
      · push Not at hpi
        have hpt_le : sinLogKernel a u₀ ≤ Real.log 2 := by
          rw [sinLogKernel_def]
          by_cases hz : a + Real.sin (u₀ / 2) ^ 2 = 0
          · rw [hz, Real.log_zero, mul_zero]; exact (Real.log_pos one_lt_two).le
          · have hpos_sum : 0 < a + Real.sin (u₀ / 2) ^ 2 :=
              lt_of_le_of_ne (add_nonneg ha0 (sq_nonneg _)) (Ne.symm hz)
            have h1 := Real.log_le_log hpos_sum
              (show a + Real.sin (u₀ / 2) ^ 2 ≤ 2 ^ 2 by nlinarith [Real.sin_sq_le_one (u₀ / 2)])
            rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
        have hint_ge : l * Real.log (1 / 2) ≤ ∫ u in u₀..(u₀ + l), sinLogKernel a u := by
          have h1 := intervalIntegral.integral_mono_on (by linarith : u₀ ≤ u₀ + l)
            (intervalIntegrable_const (c := Real.log (1 / 2)))
            (intervalIntegrable_sinLogKernel ha0 u₀ (u₀ + l)) fun u hu ↦ by
              have hsin_ge : 1 / 2 ≤ Real.sin (u / 2) :=
                sin_half_ge_of_mem_Icc_pi_mul (b := 1 / 2) (by norm_num)
                  (by linarith [hu.1, Real.pi_pos, hlen]) (by linarith [hu.2, Real.pi_pos, hlen])
              rw [sinLogKernel_def]
              have hsq : (1 / 2 : ℝ) ^ 2 ≤ a + Real.sin (u / 2) ^ 2 := by
                have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsin_ge 2
                linarith
              have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < (1 / 2) ^ 2) hsq
              rw [Real.log_pow, Nat.cast_ofNat] at h2
              have hhalf : Real.log (1 / 2 : ℝ) = (1 / 2 : ℝ) * (2 * Real.log (1 / 2 : ℝ)) := by
                ring
              linarith
          rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
        have hlog4 : Real.log 2 - Real.log (1 / 2) ≤ 4 := by
          rw [← Real.log_div (by norm_num) (by norm_num), show (2 : ℝ) / (1 / 2) = 4 by norm_num,
            Real.log_le_iff_le_exp (by norm_num)]
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h2]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1 4; linarith
        have hmul := mul_le_mul_of_nonneg_left (show sinLogKernel a u₀ - Real.log (1 / 2) ≤ 4 by
          linarith) hpos.le
        linarith
    · push Not at hu₀_nn
      by_cases hud_np : u₀ + l ≤ 0
      · set x : ℝ := -u₀
        have hx_pos : 0 < x := neg_pos.mpr hu₀_nn
        have hl_le_x : l ≤ x := by dsimp [x]; linarith
        have hx_pi : x ≤ Real.pi := by dsimp [x]; linarith
        have hc2 : ∫ u in u₀..(u₀ + l), sinLogKernel a u =
            ∫ t in (x - l)..x, sinLogKernel a t := by
          have hc := intervalIntegral.integral_comp_neg (sinLogKernel a) (a := u₀) (b := u₀ + l)
          simp_rw [sinLogKernel_neg] at hc
          simpa [x, show -(u₀ + l) = x - l by dsimp [x]; ring] using hc
        rw [hc2, show sinLogKernel a u₀ = sinLogKernel a x by dsimp [x]; rw [sinLogKernel_neg]]
        by_cases hbx : a ≤ (x / Real.pi) ^ 2
        · have hpt_x : sinLogKernel a x ≤ Real.log (x / Real.sqrt 2) :=
            sinLogKernel_le_log_div_sqrt_two ha0 hx_pos hx_pi hbx
          have hint_log : ∫ t in (x - l)..x, Real.log (t / Real.pi) ≤
              ∫ t in (x - l)..x, sinLogKernel a t := by
            rw [intervalIntegral.integral_of_le (by linarith),
              intervalIntegral.integral_of_le (by linarith)]
            refine MeasureTheory.integral_mono_ae (intervalIntegrable_log_div_pi_loc _ _).1
              (intervalIntegrable_sinLogKernel ha0 _ _).1
              ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_)
            filter_upwards with t ht
            exact sinLogKernel_ge_log_div_pi ha0 (by linarith [ht.1, hl_le_x]) (ht.2.trans hx_pi)
          have hint_x : l * Real.log (x / (Real.pi * Real.exp 1)) ≤
              ∫ t in (x - l)..x, Real.log (t / Real.pi) := by
            rcases eq_or_lt_of_le hl_le_x with hl_eq_x | hl_lt_x
            · rw [hl_eq_x, sub_self]; exact (integral_zero_log_div_pi_loc hx_pos).ge
            · have h0x := integral_zero_log_div_pi_loc hx_pos
              have h0xl := integral_zero_log_div_pi_loc (sub_pos.mpr hl_lt_x)
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_log_div_pi_loc 0 (x - l))
                (intervalIntegrable_log_div_pi_loc (x - l) x)] at h0x
              have hnn : 0 ≤ (x - l) * Real.log (x / (x - l)) := mul_nonneg (by linarith)
                (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
              have hld : Real.log (x / (Real.pi * Real.exp 1)) -
                  Real.log ((x - l) / (Real.pi * Real.exp 1)) = Real.log (x / (x - l)) := by
                rw [← Real.log_div (by positivity) (by positivity)]
                congr 1; field_simp [hx_pos.ne', (sub_pos.mpr hl_lt_x).ne',
                  Real.pi_ne_zero, (Real.exp_pos 1).ne']
              nlinarith
          have hdiff : Real.log (x / Real.sqrt 2) - Real.log (x / (Real.pi * Real.exp 1)) =
              Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [hx_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne',
              (Real.sqrt_pos.mpr zero_lt_two).ne']
          have h95 := log_pi_exp_div_sqrt_two_lt_loc
          have hmul := mul_le_mul_of_nonneg_left (show sinLogKernel a x -
              Real.log (x / (Real.pi * Real.exp 1)) ≤ 4 by linarith) hpos.le
          nlinarith
        · push Not at hbx
          have ha_pos : 0 < a := by
            by_contra ha_le; rw [le_antisymm (not_lt.mp ha_le) ha0] at hbx
            linarith [sq_nonneg (x / Real.pi)]
          have hpt_x := sinLogKernel_le_log_sqrt_add_two_of_gt_loc ha0 ha1 hx_pos hx_pi hbx
          have hint_sq := integral_sinLogKernel_ge_sqrt_loc ha_pos (c := x - l) (d := x)
            (by linarith)
          rw [show x - (x - l) = l by ring] at hint_sq
          have hmul := mul_le_mul_of_nonneg_left hpt_x hpos.le
          nlinarith
      · push Not at hud_np
        set p : ℝ := -u₀; set w : ℝ := u₀ + l
        have hp_pos : 0 < p := neg_pos.mpr hu₀_nn
        have hl_eq : l = p + w := by dsimp [p, w]; ring
        have hl_pi : l ≤ Real.pi := by linarith [Real.pi_pos]
        have hint_pw : ∫ u in u₀..(u₀ + l), sinLogKernel a u =
            (∫ t in (0 : ℝ)..p, sinLogKernel a t) + ∫ t in (0 : ℝ)..w, sinLogKernel a t := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_sinLogKernel ha0 u₀ 0)
            (intervalIntegrable_sinLogKernel ha0 0 (u₀ + l)),
            show ∫ t in u₀..0, sinLogKernel a t = ∫ t in (0 : ℝ)..p, sinLogKernel a t by
              simpa [sinLogKernel_neg, p] using
                intervalIntegral.integral_comp_neg (sinLogKernel a) (a := u₀) (b := 0)]
        have hpt_l : sinLogKernel a u₀ ≤ sinLogKernel a l := by
          rw [show sinLogKernel a u₀ = sinLogKernel a p by dsimp [p]; rw [sinLogKernel_neg]]
          exact sinLogKernel_monotoneOn_Ioc_zero_pi ha0 ⟨hp_pos, by linarith⟩ ⟨hpos, hl_pi⟩
            (by linarith)
        rw [hint_pw]
        by_cases hbl : a ≤ (l / Real.pi) ^ 2
        · have hpt_ll := (hpt_l).trans (sinLogKernel_le_log_div_sqrt_two ha0 hpos hl_pi hbl)
          have hint_p : p * Real.log (p / (Real.pi * Real.exp 1)) ≤
              ∫ t in (0 : ℝ)..p, sinLogKernel a t := by
            have h1 : ∫ t in (0 : ℝ)..p, Real.log (t / Real.pi) ≤
                ∫ t in (0 : ℝ)..p, sinLogKernel a t := by
              rw [intervalIntegral.integral_of_le hp_pos.le,
                intervalIntegral.integral_of_le hp_pos.le]
              refine MeasureTheory.integral_mono_ae (intervalIntegrable_log_div_pi_loc 0 p).1
                (intervalIntegrable_sinLogKernel ha0 0 p).1
                ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_)
              filter_upwards with t ht
              exact sinLogKernel_ge_log_div_pi ha0 ht.1 (ht.2.trans (by linarith))
            rwa [integral_zero_log_div_pi_loc hp_pos] at h1
          have hint_w : w * Real.log (w / (Real.pi * Real.exp 1)) ≤
              ∫ t in (0 : ℝ)..w, sinLogKernel a t := by
            have h1 : ∫ t in (0 : ℝ)..w, Real.log (t / Real.pi) ≤
                ∫ t in (0 : ℝ)..w, sinLogKernel a t := by
              rw [intervalIntegral.integral_of_le hud_np.le,
                intervalIntegral.integral_of_le hud_np.le]
              refine MeasureTheory.integral_mono_ae (intervalIntegrable_log_div_pi_loc 0 w).1
                (intervalIntegrable_sinLogKernel ha0 0 w).1
                ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_)
              filter_upwards with t ht
              exact sinLogKernel_ge_log_div_pi ha0 ht.1 (ht.2.trans (by linarith))
            rwa [integral_zero_log_div_pi_loc hud_np] at h1
          have hlog_step : ∀ c1 d1 : ℝ, 0 < c1 → 0 < d1 →
              c1 * (Real.log ((c1 + d1) / (2 * Real.pi * Real.exp 1)) -
                Real.log (c1 / (Real.pi * Real.exp 1))) ≤ (d1 - c1) / 2 := fun c1 d1 hc1 hd1 ↦ by
            have h1 : Real.log ((c1 + d1) / (2 * Real.pi * Real.exp 1)) -
                Real.log (c1 / (Real.pi * Real.exp 1)) ≤ (d1 - c1) / (2 * c1) := by
              rw [← Real.log_div (by positivity) (by positivity),
                show ((c1 + d1) / (2 * Real.pi * Real.exp 1)) / (c1 / (Real.pi * Real.exp 1)) =
                  (c1 + d1) / (2 * c1) by
                    field_simp [hc1.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']]
              linarith [Real.log_le_sub_one_of_pos (show 0 < (c1 + d1) / (2 * c1) by positivity),
                show (c1 + d1) / (2 * c1) - 1 = (d1 - c1) / (2 * c1) by
                  field_simp [hc1.ne']; ring]
            exact (mul_le_mul_of_nonneg_left h1 hc1.le).trans_eq (by field_simp [hc1.ne'])
          have hst1 := hlog_step p w hp_pos hud_np
          have hst2 := hlog_step w p hud_np hp_pos
          rw [add_comm w p] at hst2
          have hlog_conv : l * Real.log (l / (2 * Real.pi * Real.exp 1)) ≤
              p * Real.log (p / (Real.pi * Real.exp 1)) +
                w * Real.log (w / (Real.pi * Real.exp 1)) := by
            rw [hl_eq]; linarith
          have hdiff : Real.log (l / Real.sqrt 2) - Real.log (l / (2 * Real.pi * Real.exp 1)) =
              Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) + Real.log 2 := by
            have hl_ne : l ≠ 0 := hpos.ne'
            rw [← Real.log_div (by positivity) (by positivity),
              ← Real.log_mul (by positivity) two_ne_zero]
            congr 1; field_simp [hl_ne, Real.pi_ne_zero, (Real.exp_pos 1).ne',
              (Real.sqrt_pos.mpr zero_lt_two).ne']
          have hlog2 : Real.log 2 < 1 :=
            (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
          have h95 := log_pi_exp_div_sqrt_two_lt_loc
          have hmul := mul_le_mul_of_nonneg_left (show sinLogKernel a u₀ -
              Real.log (l / (2 * Real.pi * Real.exp 1)) ≤ 4 by linarith) hpos.le
          nlinarith
        · push Not at hbl
          have ha_pos : 0 < a := by
            by_contra ha_le; rw [le_antisymm (not_lt.mp ha_le) ha0] at hbl
            linarith [sq_nonneg (l / Real.pi)]
          have hpt_l' :=
            hpt_l.trans (sinLogKernel_le_log_sqrt_add_two_of_gt_loc ha0 ha1 hpos hl_pi hbl)
          have hint_p := integral_sinLogKernel_ge_sqrt_loc ha_pos hp_pos.le
          have hint_w := integral_sinLogKernel_ge_sqrt_loc ha_pos hud_np.le
          rw [sub_zero] at hint_p hint_w
          have hmul := mul_le_mul_of_nonneg_left hpt_l' hpos.le
          have hl_sqrt : l * Real.log (Real.sqrt a) =
              p * Real.log (Real.sqrt a) + w * Real.log (Real.sqrt a) := by
            rw [hl_eq]; ring
          linarith

private lemma rightRect_sinLogKernel_le {a c d : ℝ} (ha0 : 0 ≤ a) (hcd : c ≤ d)
    (hlen : d - c ≤ Real.pi / 2) (hd_ne : a = 0 → Real.sin (d / 2) ≠ 0) :
    (d - c) * sinLogKernel a d - ∫ t in c..d, sinLogKernel a t ≤ 4 * (d - c) := by
  have hint : ∫ u in (-d)..(-c), sinLogKernel a u = ∫ t in c..d, sinLogKernel a t := by
    have h := intervalIntegral.integral_comp_neg (sinLogKernel a) (a := -d) (b := -c)
    simp_rw [sinLogKernel_neg, neg_neg] at h; exact h
  have hleft := leftRect_sinLogKernel_le (c := -d) (d := -c) ha0 (neg_le_neg hcd) (by linarith)
    fun ha ↦ by rw [neg_div, Real.sin_neg, neg_ne_zero]; exact hd_ne ha
  rw [sinLogKernel_neg, hint] at hleft
  linarith [show -c - -d = d - c by ring]

private lemma sinLogKernel_trap_le_three_mul {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hxpi : -Real.pi ≤ x) (hxy : x ≤ y) (hypi : y ≤ 3 * Real.pi)
    (hlen : y - x ≤ Real.pi / 2)
    (hne0 : a = 0 → Real.sin (x / 2) ≠ 0 ∧ Real.sin (y / 2) ≠ 0) :
    ((y - x) / 2) * (sinLogKernel a x + sinLogKernel a y) - ∫ t in x..y, sinLogKernel a t ≤
      3 * (y - x) := by
  have hbase : ∀ x' y' : ℝ, -Real.pi ≤ x' → x' ≤ y' → y' ≤ Real.pi → y' - x' ≤ Real.pi / 2 →
      (a = 0 → Real.sin (x' / 2) ≠ 0 ∧ Real.sin (y' / 2) ≠ 0) →
      ((y' - x') / 2) * (sinLogKernel a x' + sinLogKernel a y') -
        ∫ t in x'..y', sinLogKernel a t ≤ 3 * (y' - x') := by
    intro x' y' hx' hx'y' hy' hlen' hne'
    by_cases hy0 : y' ≤ 0
    · have hpos_y : 0 < a ∨ y' < 0 := by
        rcases eq_or_lt_of_le ha0 with rfl | ha_pos
        · right; refine lt_of_le_of_ne hy0 fun hy_eq ↦ (hne' rfl).2 ?_
          rw [hy_eq, zero_div, Real.sin_zero]
        · exact Or.inl ha_pos
      linarith [trapezoidal_sinLogKernel_le_of_subset_Ico_neg_pi_zero ha0 hpos_y hx' hx'y' hy0]
    · push Not at hy0; by_cases hx0 : 0 ≤ x'
      · have hpos_x : 0 < a ∨ 0 < x' := by
          rcases eq_or_lt_of_le ha0 with rfl | ha_pos
          · right; refine lt_of_le_of_ne hx0 fun hx_eq ↦ (hne' rfl).1 ?_
            rw [← hx_eq, zero_div, Real.sin_zero]
          · exact Or.inl ha_pos
        linarith [trapezoidal_sinLogKernel_le_of_subset_Ioc_zero_pi ha0 hpos_x hx0 hx'y' hy']
      · push Not at hx0
        exact trapezoidal_sinLogKernel_le_of_straddling_zero ha0 ha1.le hx0 hy0
          (by linarith [Real.pi_pos])
  by_cases hyp : y ≤ Real.pi
  · exact hbase x y hxpi hxy hyp hlen hne0
  · push Not at hyp
    by_cases hxp : Real.pi ≤ x
    · have h1 := hbase (x - 2 * Real.pi) (y - 2 * Real.pi) (by linarith) (by linarith)
        (by linarith) (by linarith) fun ha ↦ by
          have ⟨hx0, hy0⟩ := hne0 ha
          have hsin_sh : ∀ t : ℝ, Real.sin ((t - 2 * Real.pi) / 2) = -Real.sin (t / 2) := fun t ↦ by
            rw [show (t - 2 * Real.pi) / 2 = t / 2 - Real.pi by ring, Real.sin_sub_pi]
          simp [hsin_sh, hx0, hy0]
      have hint : ∫ t in (x - 2 * Real.pi)..(y - 2 * Real.pi), sinLogKernel a t =
          ∫ t in x..y, sinLogKernel a t := by
        have hc := intervalIntegral.integral_comp_sub_right (sinLogKernel a) (2 * Real.pi)
          (a := x) (b := y)
        simp_rw [sinLogKernel_sub_two_pi] at hc; exact hc.symm
      rw [sinLogKernel_sub_two_pi, sinLogKernel_sub_two_pi, hint] at h1
      linarith [show y - 2 * Real.pi - (x - 2 * Real.pi) = y - x by ring]
    · push Not at hxp
      have hsin_ge : ∀ t ∈ Set.Icc x y, 1 / 4 ≤ Real.sin (t / 2) ^ 2 := fun t ht ↦ by
        have h1 : 1 / 2 ≤ Real.sin (t / 2) :=
          sin_half_ge_of_mem_Icc_pi_mul (b := 1 / 2) (by norm_num)
            (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 2]
      have hpos_v : ∀ t ∈ Set.Icc x y, 0 < a + Real.sin (t / 2) ^ 2 := fun t ht ↦ by
        linarith [hsin_ge t ht]
      have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := 1) hxy
        (fun t ht ↦ hasDerivAt_sinLogKernel (hpos_v t ht))
        (fun t ht ↦ hasDerivAt_sinLogKernelDeriv (hpos_v t ht))
        (sinLogKernelSecondDeriv_continuousOn hpos_v) fun t ht ↦ by
          have hden : 1 / 4 ≤ a + Real.sin (t / 2) ^ 2 := by linarith [hsin_ge t ht]
          rw [sinLogKernelSecondDeriv_def, div_le_one (by positivity)]
          nlinarith [Real.cos_le_one t, sq_nonneg (Real.sin (t / 2))]
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq_len : (y - x) ^ 2 ≤ (Real.pi / 2) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hxy) hlen 2
      have hcube : (y - x) ^ 3 ≤ (Real.pi / 2) ^ 2 * (y - x) := by
        nlinarith [sub_nonneg.mpr hxy]
      nlinarith [sub_nonneg.mpr hxy, Real.pi_pos]

private lemma sin_sub_int_mul_two_pi_half_ne_zero {t : ℝ} {k : ℤ}
    (ht : Real.sin (t / 2) ≠ 0) : Real.sin ((t - (k : ℝ) * (2 * Real.pi)) / 2) ≠ 0 := by
  intro h0; apply ht
  have h1 : t / 2 = (t - (k : ℝ) * (2 * Real.pi)) / 2 + (k : ℤ) * Real.pi := by ring
  rw [h1]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show ((2 * m : ℤ) : ℝ) * Real.pi = (m : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]; exact h0
  · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℤ) * (2 * Real.pi) + Real.pi by
        push_cast; ring,
      ← add_assoc, Real.sin_add_pi, Real.sin_add_int_mul_two_pi, h0, neg_zero]

private lemma single_trap_sinLogKernel_le {a φ c d : ℝ} (ha0 : 0 ≤ a) (hcd : c ≤ d)
    (hlen : d - c ≤ Real.pi / 2)
    (hne0 : a = 0 → Real.sin ((c - φ) / 2) ≠ 0 ∧ Real.sin ((d - φ) / 2) ≠ 0) :
    ((d - c) / 2) * (sinLogKernel a (c - φ) + sinLogKernel a (d - φ)) -
      ∫ t in (c - φ)..(d - φ), sinLogKernel a t ≤ 3 * (d - c) := by
  by_cases ha1 : 1 ≤ a
  · have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := 1 / 4)
      (a := c - φ) (b := d - φ) (by linarith)
      (fun t _ ↦ hasDerivAt_sinLogKernel (by positivity))
      (fun t _ ↦ hasDerivAt_sinLogKernelDeriv (by positivity))
      (sinLogKernelSecondDeriv_continuousOn fun t _ ↦ by positivity)
      (fun t _ ↦ (sinLogKernelSecondDeriv_le_of_pos (by linarith)).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith)))
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq_len : (d - c) ^ 2 ≤ (Real.pi / 2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hcd) hlen 2
    have hcube : (d - c) ^ 3 ≤ (Real.pi / 2) ^ 2 * (d - c) := by
      nlinarith [sub_nonneg.mpr hcd]
    rw [show d - φ - (c - φ) = d - c by ring] at htrap; nlinarith [sub_nonneg.mpr hcd, Real.pi_pos]
  · push Not at ha1
    let k₀ : ℤ := ⌊(c - φ + Real.pi) / (2 * Real.pi)⌋
    let x₀ : ℝ := (c - φ) - (k₀ : ℝ) * (2 * Real.pi)
    let y₀ : ℝ := (d - φ) - (k₀ : ℝ) * (2 * Real.pi)
    have hx_lo : -Real.pi ≤ x₀ := by
      dsimp [x₀]; have := Int.floor_le ((c - φ + Real.pi) / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at this; linarith
    have hx_lt : x₀ < Real.pi := by
      dsimp [x₀]; have := Int.lt_floor_add_one ((c - φ + Real.pi) / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos] at this; linarith
    have hy_hi : y₀ ≤ 3 * Real.pi := by dsimp [x₀, y₀]; linarith [Real.pi_pos]
    have htrap := sinLogKernel_trap_le_three_mul ha0 ha1 hx_lo (by dsimp [x₀, y₀]; linarith) hy_hi
      (by dsimp [x₀, y₀]; linarith) fun ha ↦
        ⟨sin_sub_int_mul_two_pi_half_ne_zero (hne0 ha).1,
         sin_sub_int_mul_two_pi_half_ne_zero (hne0 ha).2⟩
    have hint : ∫ t in x₀..y₀, sinLogKernel a t = ∫ t in (c - φ)..(d - φ), sinLogKernel a t := by
      have hc := intervalIntegral.integral_comp_sub_right (sinLogKernel a)
        ((k₀ : ℝ) * (2 * Real.pi)) (a := c - φ) (b := d - φ)
      simp_rw [sinLogKernel_sub_int_mul_two_pi] at hc; exact hc.symm
    dsimp [x₀, y₀] at htrap
    rw [sinLogKernel_sub_int_mul_two_pi, sinLogKernel_sub_int_mul_two_pi] at htrap
    have htrap2 : ((d - c) / 2) * (sinLogKernel a (c - φ) + sinLogKernel a (d - φ)) -
        ∫ t in x₀..y₀, sinLogKernel a t ≤ 3 * (d - c) := by
      convert htrap using 2 <;> ring
    linarith

/-- Period-shifted node sequence `u j := θExt ω₁ ω₂ θ μ j - φ - 2π k₀` normalized so
`u 1 ∈ [-π, π)` and `u μ ≤ u 1 + 2π`. -/
theorem shifted_nodes_aux {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) (a φ : ℝ) (ha0 : 0 ≤ a) :
    ∃ (k₀ : ℤ) (u : ℕ → ℝ),
      (∀ j, u j = θExt ω₁ ω₂ θ μ j - φ - (k₀ : ℝ) * (2 * Real.pi)) ∧
      -Real.pi ≤ u 1 ∧ u 1 < Real.pi ∧ u μ ≤ u 1 + 2 * Real.pi ∧
      (∀ j, u (j + 1) - u j = θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) ∧
      MonotoneOn u (Set.Icc 0 μ) ∧
      (∫ v in (θ 1 - φ)..(θ μ - φ), sinLogKernel a v =
        ∑ j ∈ Finset.Icc 1 (μ - 1), ∫ v in (u j)..(u (j + 1)), sinLogKernel a v) := by
  let k₀ : ℤ := ⌊(θ 1 - φ + Real.pi) / (2 * Real.pi)⌋
  let u : ℕ → ℝ := fun j ↦ θExt ω₁ ω₂ θ μ j - φ - (k₀ : ℝ) * (2 * Real.pi)
  have hu1_eq : u 1 = θ 1 - φ - (k₀ : ℝ) * (2 * Real.pi) := by
    dsimp [u]; rw [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
  refine ⟨k₀, u, fun _ ↦ rfl, ?_, ?_, ?_, fun _ ↦ by dsimp [u]; ring, ?_, ?_⟩
  · rw [hu1_eq]; have := Int.floor_le ((θ 1 - φ + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at this; linarith
  · rw [hu1_eq]; have := Int.lt_floor_add_one ((θ 1 - φ + Real.pi) / (2 * Real.pi))
    rw [div_lt_iff₀ Real.two_pi_pos] at this; linarith
  · dsimp [u]
    rw [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩),
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
    linarith
  · intro i hi j hj hij; dsimp [u]
    have hmon := monotoneOn_θExt hμ hθ hθ_lo hθ_hi
      ⟨hi.1, hi.2.trans (Nat.le_succ μ)⟩ ⟨hj.1, hj.2.trans (Nat.le_succ μ)⟩ hij
    linarith
  · have hc := intervalIntegral.integral_comp_sub_right (sinLogKernel a)
      ((k₀ : ℝ) * (2 * Real.pi)) (a := θ 1 - φ) (b := θ μ - φ)
    simp_rw [sinLogKernel_sub_int_mul_two_pi] at hc; rw [hc]
    rcases eq_or_lt_of_le hμ with rfl | hμ2
    · simp
    · have hsum_i : ∀ k ≥ 1, ∑ j ∈ Finset.Icc 1 k, ∫ v in (u j)..(u (j + 1)), sinLogKernel a v =
          ∫ v in (u 1)..(u (k + 1)), sinLogKernel a v := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ d hd ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih,
            intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_sinLogKernel ha0 _ _) (intervalIntegrable_sinLogKernel ha0 _ _)]
      rw [hsum_i (μ - 1) (by omega)]; congr 1
      · exact hu1_eq.symm
      · dsimp [u]; rw [Nat.sub_add_cancel hμ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]

private lemma sum_sinLogKernel_trap_le_25_delta {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    {δ a : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ)
    {u : ℕ → ℝ} (hu1_ge : -Real.pi ≤ u 1) (hu1_lt : u 1 < Real.pi)
    (hlen_sub : u μ ≤ u 1 + 2 * Real.pi)
    (hu_step : ∀ j, u (j + 1) - u j = θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j)
    (hu_mono : MonotoneOn u (Set.Icc 0 μ))
    (hno_zero : a = 0 → ∀ i ∈ Finset.Icc 1 μ, Real.sin (u i / 2) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 (μ - 1),
        (((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
          ∫ v in (u j)..(u (j + 1)), sinLogKernel a v) ≤ 25 * δ := by
  by_cases h1_le : 1 ≤ μ - 1
  · have hsum_Icc_sub : ∀ (S_lo S_hi : ℕ), 1 ≤ S_lo → S_lo ≤ S_hi → S_hi ≤ μ - 1 →
        ∑ j ∈ Finset.Icc S_lo S_hi, (u (j + 1) - u j) = u (S_hi + 1) - u S_lo :=
      fun a0 b0 _ hab _ ↦ by
        have h1 : ∀ k ≥ a0, ∑ j ∈ Finset.Icc a0 k, (u (j + 1) - u j) = u (k + 1) - u a0 :=
          fun k hk ↦ by
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ d hd ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
        exact h1 b0 hab
    by_cases ha1 : 1 ≤ a
    · have hterm : ∀ j ∈ Finset.Icc 1 (μ - 1),
          ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
            ∫ v in (u j)..(u (j + 1)), sinLogKernel a v ≤
            (δ ^ 2 / 48) * (u (j + 1) - u j) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
        have hab : u j ≤ u (j + 1) :=
          hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
        have hmesh_j : u (j + 1) - u j ≤ δ := by
          rw [hu_step]
          exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hmesh
        have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := 1 / 4) hab
          (fun t _ ↦ hasDerivAt_sinLogKernel (by positivity))
          (fun t _ ↦ hasDerivAt_sinLogKernelDeriv (by positivity))
          (sinLogKernelSecondDeriv_continuousOn fun t _ ↦ by positivity)
          (fun t _ ↦ (sinLogKernelSecondDeriv_le_of_pos (by linarith)).trans
            (one_div_le_one_div_of_le (by norm_num) (by linarith)))
        have hsq_j : (u (j + 1) - u j) ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hab) hmesh_j 2
        have hcube : (u (j + 1) - u j) ^ 3 ≤ δ ^ 2 * (u (j + 1) - u j) := by
          nlinarith [sub_nonneg.mpr hab]
        exact htrap.trans (by linarith)
      have h1 := (Finset.sum_le_sum hterm).trans_eq (by
        rw [← Finset.mul_sum, hsum_Icc_sub 1 (μ - 1) le_rfl h1_le le_rfl,
          Nat.sub_add_cancel hμ])
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hle_2pi : u μ - u 1 ≤ 2 * Real.pi := by linarith
      have hsq_le : δ ^ 2 / 48 ≤ δ := by nlinarith [Real.pi_pos, hδ0.le]
      have hprod : (δ ^ 2 / 48) * (u μ - u 1) ≤ δ * (2 * Real.pi) :=
        mul_le_mul hsq_le hle_2pi (sub_nonneg.mpr
          (hu_mono ⟨Nat.zero_le _, hμ⟩ ⟨Nat.zero_le _, le_rfl⟩ hμ)) hδ0.le
      have h2pi7 : δ * (2 * Real.pi) ≤ 7 * δ := by nlinarith [hδ0.le]
      linarith
    · push Not at ha1
      set b : ℝ := max (Real.sqrt a) (δ / Real.pi)
      have hb_pos : 0 < b := lt_of_lt_of_le (div_pos hδ0 Real.pi_pos) (le_max_right _ _)
      have hb_le : b ≤ 1 := by
        refine max_le (Real.sqrt_le_one.mpr ha1.le) ?_
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_pos]
      let isFar : ℕ → Prop := fun j ↦
        (u (j + 1) ≤ -Real.pi * b) ∨ (Real.pi * b ≤ u j ∧ u (j + 1) ≤ 2 * Real.pi - Real.pi * b) ∨
        (2 * Real.pi + Real.pi * b ≤ u j)
      classical
      have hsin_sq_ge : ∀ j ∈ Finset.Icc 1 (μ - 1), isFar j →
          ∀ v ∈ Set.Icc (u j) (u (j + 1)), b ^ 2 ≤ Real.sin (v / 2) ^ 2 := by
        intro j hj hfar v hv
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
        have hu_lo_j : -Real.pi ≤ u j := hu1_ge.trans
          (hu_mono (a := 1) (b := j) ⟨Nat.zero_le _, hμ⟩ ⟨Nat.zero_le _, by omega⟩ hj1)
        have hu_hi_j : u (j + 1) ≤ 3 * Real.pi := by
          have hjm : u (j + 1) ≤ u μ :=
            hu_mono (a := j + 1) (b := μ) ⟨Nat.zero_le _, hj_le⟩ ⟨Nat.zero_le _, le_rfl⟩ hj_le
          linarith [hlen_sub, hu1_lt]
        have hsin_b : b ≤ |Real.sin (v / 2)| := by
          rcases hfar with h1 | ⟨h2a, h2b⟩ | h3
          · rw [show Real.sin (v / 2) = -Real.sin ((-v) / 2) by
              rw [neg_div, Real.sin_neg]; ring, abs_neg]
            exact (sin_half_ge_of_mem_Icc_pi_mul hb_pos.le (by linarith [hv.2])
              (by nlinarith [hv.1, Real.pi_pos, hu_lo_j, hb_le])).trans (le_abs_self _)
          · exact (sin_half_ge_of_mem_Icc_pi_mul hb_pos.le (h2a.trans hv.1)
              (hv.2.trans h2b)).trans (le_abs_self _)
          · rw [show Real.sin (v / 2) = -Real.sin ((v - 2 * Real.pi) / 2) by
                rw [show v / 2 = (v - 2 * Real.pi) / 2 + Real.pi by ring, Real.sin_add_pi],
              abs_neg]
            exact (sin_half_ge_of_mem_Icc_pi_mul hb_pos.le (by linarith [hv.1])
              (by nlinarith [hv.2, Real.pi_pos, hu_hi_j, hb_le])).trans (le_abs_self _)
        simpa [sq_abs] using pow_le_pow_left₀ hb_pos.le hsin_b 2
      have hsq_b : a ≤ b ^ 2 := (Real.sq_sqrt ha0).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg a) (le_max_left _ _) 2)
      have hfar_le : ∀ j ∈ Finset.Icc 1 (μ - 1), isFar j →
          ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
            ∫ v in (u j)..(u (j + 1)), sinLogKernel a v ≤ 0 := by
        intro j hj hfar
        have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
        have hab : u j ≤ u (j + 1) :=
          hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
        have hpos_v : ∀ v ∈ Set.Icc (u j) (u (j + 1)), 0 < a + Real.sin (v / 2) ^ 2 := fun v hv ↦ by
          have := hsin_sq_ge j hj hfar v hv; have := sq_pos_of_pos hb_pos; linarith
        exact trapezoidal_sub_integral_le_of_second_deriv_nonpos hab
          (fun v hv ↦ hasDerivAt_sinLogKernel (hpos_v v hv))
          (fun v hv ↦ hasDerivAt_sinLogKernelDeriv (hpos_v v hv))
          (sinLogKernelSecondDeriv_continuousOn hpos_v)
          (fun v hv ↦ sinLogKernelSecondDeriv_nonpos_of_sq_le ha0
            (hsq_b.trans (hsin_sq_ge j hj hfar v hv)))
      let B := (Finset.Icc 1 (μ - 1)).filter (fun j ↦ ¬ isFar j)
      have hbad_len : ∑ j ∈ B, (u (j + 1) - u j) ≤ 8 * Real.pi * b := by
        rw [← Finset.sum_filter_add_sum_filter_not B (fun j ↦ u j < Real.pi * b)]
        have hwin : ∀ (S : Finset ℕ) (L R : ℝ), S ⊆ Finset.Icc 1 (μ - 1) → L ≤ R →
            (∀ j ∈ S, L ≤ u j ∧ u (j + 1) ≤ R) → ∑ j ∈ S, (u (j + 1) - u j) ≤ R - L := by
          intro S L R hS hLR hw; by_cases hneS : S.Nonempty
          · obtain ⟨jmin, hjmin, hjmin_le⟩ := S.exists_min_image id hneS
            obtain ⟨jmax, hjmax, hjmax_le⟩ := S.exists_max_image id hneS
            have hjmin1 : 1 ≤ jmin := (Finset.mem_Icc.mp (hS hjmin)).1
            have hjmax_m : jmax ≤ μ - 1 := (Finset.mem_Icc.mp (hS hjmax)).2
            have hsub_icc : S ⊆ Finset.Icc jmin jmax :=
              fun j hj ↦ Finset.mem_Icc.mpr ⟨hjmin_le j hj, hjmax_le j hj⟩
            have hsum1 : ∑ i ∈ S, (u (i + 1) - u i) ≤
                ∑ i ∈ Finset.Icc jmin jmax, (u (i + 1) - u i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun j hj _ ↦ by
                rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
                have hab : u j ≤ u (j + 1) := hu_mono (a := j) (b := j + 1)
                  ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
                exact sub_nonneg.mpr hab
            rw [hsum_Icc_sub jmin jmax hjmin1 (hjmin_le jmax hjmax) hjmax_m] at hsum1
            linarith [(hw jmin hjmin).1, (hw jmax hjmax).2]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hneS]; simp [hLR]
        have h1 := hwin (B.filter fun j ↦ u j < Real.pi * b) (-2 * Real.pi * b) (2 * Real.pi * b)
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (by nlinarith [Real.pi_pos, hb_pos]) fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hjB, hlt⟩
            rcases Finset.mem_filter.mp hjB with ⟨hj_icc, hnf⟩
            have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj_icc).2; omega
            have hmesh_j : u (j + 1) - u j ≤ δ := by
              rw [hu_step]
              exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hmesh
            have hδ_le_pib : δ ≤ Real.pi * b := by
              have h := (div_le_iff₀ Real.pi_pos).mp (le_max_right (Real.sqrt a) (δ / Real.pi))
              linarith
            dsimp [isFar] at hnf; push Not at hnf; exact ⟨by linarith [hnf.1], by linarith⟩
        have h2 := hwin (B.filter fun j ↦ ¬ u j < Real.pi * b)
          (2 * Real.pi - 2 * Real.pi * b) (2 * Real.pi + 2 * Real.pi * b)
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (by nlinarith [Real.pi_pos, hb_pos]) fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hjB, hnlt⟩
            rcases Finset.mem_filter.mp hjB with ⟨hj_icc, hnf⟩
            have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj_icc).2; omega
            have hmesh_j : u (j + 1) - u j ≤ δ := by
              rw [hu_step]
              exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hmesh
            have hδ_le_pib : δ ≤ Real.pi * b := by
              have h := (div_le_iff₀ Real.pi_pos).mp (le_max_right (Real.sqrt a) (δ / Real.pi))
              linarith
            dsimp [isFar] at hnf; push Not at hnf; push Not at hnlt
            exact ⟨by linarith [hnf.2.1 hnlt], by linarith [hnf.2.2]⟩
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (μ - 1)) isFar]
      have hgood_sum := Finset.sum_nonpos fun j hj ↦
        hfar_le j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      have hbad_sum : ∑ j ∈ B,
          (((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
            ∫ v in (u j)..(u (j + 1)), sinLogKernel a v) ≤ 24 * δ := by
        by_cases hcase : Real.sqrt a ≤ δ / Real.pi
        · have hb_eq : b = δ / Real.pi := max_eq_right hcase
          have hterm3 : ∀ j ∈ B,
              ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
                ∫ v in (u j)..(u (j + 1)), sinLogKernel a v ≤ 3 * (u (j + 1) - u j) := by
            intro j hj; have hj_icc := (Finset.mem_filter.mp hj).1
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_icc).1
            have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj_icc).2; omega
            have hab : u j ≤ u (j + 1) := hu_mono (a := j) (b := j + 1)
              ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
            have hu_lo_j : -Real.pi ≤ u j := hu1_ge.trans
              (hu_mono (a := 1) (b := j) ⟨Nat.zero_le _, hμ⟩ ⟨Nat.zero_le _, by omega⟩ hj1)
            have hu_hi_j : u (j + 1) ≤ 3 * Real.pi := by
              have hjm : u (j + 1) ≤ u μ := hu_mono (a := j + 1) (b := μ)
                ⟨Nat.zero_le _, hj_le⟩ ⟨Nat.zero_le _, le_rfl⟩ hj_le
              linarith [hlen_sub, hu1_lt]
            have hmesh_j : u (j + 1) - u j ≤ δ := by
              rw [hu_step]
              exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hmesh
            exact sinLogKernel_trap_le_three_mul ha0 ha1 hu_lo_j hab hu_hi_j (hmesh_j.trans hδ_pi)
              fun ha_eq ↦
                ⟨hno_zero ha_eq j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩),
                 hno_zero ha_eq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩)⟩
          have h1 := (Finset.sum_le_sum hterm3).trans ((Finset.mul_sum _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_left hbad_len (by norm_num)))
          rw [hb_eq, show 8 * Real.pi * (δ / Real.pi) = 8 * δ by field_simp [Real.pi_ne_zero]] at h1
          linarith
        · push Not at hcase; have hb_eq : b = Real.sqrt a := max_eq_left hcase.le
          have ha_pos : 0 < a := by
            by_contra ha_le; rw [le_antisymm (not_lt.mp ha_le) ha0, Real.sqrt_zero] at hcase
            linarith [div_pos hδ0 Real.pi_pos]
          have hterm_d2 : ∀ j ∈ B,
              ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
                ∫ v in (u j)..(u (j + 1)), sinLogKernel a v ≤
                (δ ^ 2 / (48 * a)) * (u (j + 1) - u j) := by
            intro j hj; have hj_icc := (Finset.mem_filter.mp hj).1
            have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj_icc).2; omega
            have hab : u j ≤ u (j + 1) := hu_mono (a := j) (b := j + 1)
              ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
            have hmesh_j : u (j + 1) - u j ≤ δ := by
              rw [hu_step]
              exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hmesh
            have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := 1 / (4 * a)) hab
              (fun t _ ↦ hasDerivAt_sinLogKernel (by positivity))
              (fun t _ ↦ hasDerivAt_sinLogKernelDeriv (by positivity))
              (sinLogKernelSecondDeriv_continuousOn fun t _ ↦ by positivity)
              (fun t _ ↦ sinLogKernelSecondDeriv_le_of_pos ha_pos)
            have hsq_j : (u (j + 1) - u j) ^ 2 ≤ δ ^ 2 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hab) hmesh_j 2
            have hcube : (u (j + 1) - u j) ^ 3 ≤ δ ^ 2 * (u (j + 1) - u j) := by
              nlinarith [sub_nonneg.mpr hab]
            exact htrap.trans (by
              rw [show 1 / (4 * a) * (u (j + 1) - u j) ^ 3 / 12 =
                  (u (j + 1) - u j) ^ 3 / (48 * a) by ring,
                show δ ^ 2 / (48 * a) * (u (j + 1) - u j) =
                  (δ ^ 2 * (u (j + 1) - u j)) / (48 * a) by ring]
              exact div_le_div_of_nonneg_right hcube (by positivity))
          have h1 := (Finset.sum_le_sum hterm_d2).trans ((Finset.mul_sum _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_left hbad_len (by positivity)))
          rw [hb_eq] at h1
          have hid : (δ ^ 2 / (48 * a)) * (8 * Real.pi * Real.sqrt a) =
              (Real.pi / 6) * (δ / Real.sqrt a) * δ := by
            nth_rw 1 [← Real.sq_sqrt ha0]
            field_simp [(Real.sqrt_pos.mpr ha_pos).ne']; ring
          have hdb : δ / Real.sqrt a < Real.pi := by
            rw [div_lt_iff₀ Real.pi_pos] at hcase
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr ha_pos)]; linarith
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          have hstep1 : (Real.pi / 6) * (δ / Real.sqrt a) ≤ (Real.pi / 6) * Real.pi :=
            mul_le_mul_of_nonneg_left hdb.le (by positivity)
          have hstep2 : (Real.pi / 6) * Real.pi ≤ 24 := by nlinarith [Real.pi_pos]
          have hstep3 : (Real.pi / 6) * (δ / Real.sqrt a) * δ ≤ 24 * δ :=
            mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hδ0.le
          rw [hid] at h1; linarith
      linarith
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp h1_le), Finset.sum_empty]; positivity

private lemma no_zero_sin_pt {t : ℝ} {r : ℂ} (hr0 : r ≠ 0) (hne : unitExp t ≠ r)
    (ha_eq : (1 - ‖r‖) ^ 2 / (4 * ‖r‖) = 0) : Real.sin ((t - r.arg) / 2) ≠ 0 := by
  have hnorm1 : ‖r‖ = 1 := by
    have h1 : (1 - ‖r‖) ^ 2 = ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) * (4 * ‖r‖) := by
      field_simp [(norm_pos_iff.mpr hr0).ne']
    rw [ha_eq, zero_mul] at h1; linarith [sq_eq_zero_iff.mp h1]
  intro hs0; rcases Real.sin_eq_zero_iff.mp hs0 with ⟨m, hm⟩
  apply hne
  have h1 := Complex.norm_mul_exp_arg_mul_I r
  rw [hnorm1, ofReal_one, one_mul, mul_comm (r.arg : ℂ) Complex.I] at h1
  rw [unitExp_def, ← h1, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have hm' : t - r.arg = (m : ℝ) * (2 * Real.pi) := by linarith
  calc Complex.I * (t : ℂ)
    _ = Complex.I * (r.arg : ℂ) + ((t - r.arg : ℝ) : ℂ) * Complex.I := by push_cast; ring
    _ = Complex.I * (r.arg : ℂ) + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      congr 2; exact_mod_cast hm'
    _ = Complex.I * (r.arg : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring

private lemma no_zero_sin_Icc1 {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} {r : ℂ} (hr0 : r ≠ 0)
    (k₀ : ℤ) {u : ℕ → ℝ} (hu_def : ∀ j, u j = θExt ω₁ ω₂ θ μ j - r.arg - (k₀ : ℝ) * (2 * Real.pi))
    (hne : ∀ j ∈ Finset.Icc 1 μ, unitExp (θ j) ≠ r)
    (ha_eq : (1 - ‖r‖) ^ 2 / (4 * ‖r‖) = 0) :
    ∀ i ∈ Finset.Icc 1 μ, Real.sin (u i / 2) ≠ 0 := by
  intro i hi
  rw [hu_def i, θExt_of_mem_Icc hi]
  exact sin_sub_int_mul_two_pi_half_ne_zero (no_zero_sin_pt hr0 (hne i hi) ha_eq)

/-- Uniform `O(δ)` near-root bound for `subarcRootExcess`. -/
theorem subarcRootExcess_le_const_mul_delta {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_pi : δ ≤ Real.pi / 2) (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ) (r : ℂ)
    (hne : ∀ j ∈ Finset.Icc 0 μ, unitExp (θExt ω₁ ω₂ θ μ j) ≠ r) :
    subarcRootExcess ω₁ ω₂ θ μ r ≤ 30 * δ := by
  by_cases hr0 : r = 0
  · subst hr0; rw [subarcRootExcess_def]
    simp only [sub_zero, norm_unitExp, Real.log_one, mul_zero, add_zero, Finset.sum_const_zero,
      intervalIntegral.integral_zero, sub_self]; positivity
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); have ha_nonneg : 0 ≤ a := by positivity
  have h1_sub_0 : 0 ≤ θ 1 - θExt ω₁ ω₂ θ μ 0 ∧ θ 1 - θExt ω₁ ω₂ θ μ 0 ≤ δ := by
    have hlo : 0 ≤ θ 1 - θExt ω₁ ω₂ θ μ 0 := by rw [θExt_zero]; linarith
    have hhi : θ 1 - θExt ω₁ ω₂ θ μ 0 ≤ δ := by
      have hstep0 :=
        (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
      rwa [Nat.sub_self, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    exact ⟨hlo, hhi⟩
  have hω2_sub_μ : 0 ≤ ω₂ - θ μ ∧ ω₂ - θ μ ≤ δ / 2 := by
    have hstep_last :=
      (sub_le_meshSubarc hμ (j := μ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hmesh
    rw [Nat.add_sub_cancel, θExt_succ_self,
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hstep_last
    exact ⟨by linarith, by linarith⟩
  have h0_trap := single_trap_sinLogKernel_le (a := a) (φ := r.arg)
    (c := θExt ω₁ ω₂ θ μ 0) (d := θ 1) ha_nonneg (by linarith [h1_sub_0.1])
    (by linarith [h1_sub_0.2, hδ_pi]) fun ha_eq ↦
      ⟨no_zero_sin_pt hr0 (hne 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le μ⟩)) ha_eq,
       no_zero_sin_pt hr0 (by
         have h := hne 1 (Finset.mem_Icc.mpr ⟨Nat.zero_le 1, hμ⟩)
         rwa [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at h) ha_eq⟩
  have htail := leftRect_sinLogKernel_le (a := a) (c := θ μ - r.arg) (d := ω₂ - r.arg)
    ha_nonneg (by linarith [hω2_sub_μ.1]) (by linarith [hω2_sub_μ.2, hδ_pi]) fun ha_eq ↦
      no_zero_sin_pt hr0 (by
        have h := hne μ (Finset.mem_Icc.mpr ⟨Nat.zero_le μ, le_rfl⟩)
        rwa [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at h) ha_eq
  obtain ⟨k₀, u, hu_def, hu1_ge, hu1_lt, hlen_sub, hu_step, hu_mono, hint_u⟩ :=
    shifted_nodes_aux hμ hω₂ hθ hθ_lo hθ_hi a r.arg ha_nonneg
  have hne1 : ∀ j ∈ Finset.Icc 1 μ, unitExp (θ j) ≠ r := fun j hj ↦ by
    have h := hne j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩)
    rwa [θExt_of_mem_Icc hj] at h
  have htrap_u := sum_sinLogKernel_trap_le_25_delta hμ ha_nonneg hδ0 hδ_pi hmesh
    hu1_ge hu1_lt hlen_sub hu_step hu_mono (no_zero_sin_Icc1 hr0 k₀ hu_def hne1)
  have hsum_split : ∑ j ∈ Finset.Icc 0 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
          sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) =
      ((θ 1 - θExt ω₁ ω₂ θ μ 0) / 2) *
        (sinLogKernel a (θExt ω₁ ω₂ θ μ 0 - r.arg) + sinLogKernel a (θ 1 - r.arg)) +
      ∑ j ∈ Finset.Icc 1 (μ - 1),
        ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) := by
    have hsplit0 : ∀ (f : ℕ → ℝ) (k : ℕ),
        ∑ j ∈ Finset.Icc 0 k, f j = f 0 + ∑ j ∈ Finset.Icc 1 k, f j := fun f k ↦ by
      induction k with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_Icc_succ_top (Nat.zero_le _),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ih, add_assoc]
    rw [hsplit0]
    congr 1
    · rw [zero_add, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hu_step j, hu_def j, hu_def (j + 1),
        sinLogKernel_sub_int_mul_two_pi, sinLogKernel_sub_int_mul_two_pi]
  have hint_split : ∫ v in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ μ - r.arg), sinLogKernel a v =
      (∫ v in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ 1 - r.arg), sinLogKernel a v) +
      ∑ j ∈ Finset.Icc 1 (μ - 1), ∫ v in (u j)..(u (j + 1)), sinLogKernel a v := by
    rw [← hint_u, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sinLogKernel ha_nonneg _ _)
      (intervalIntegrable_sinLogKernel ha_nonneg _ _)]
  rw [subarcRootExcess_eq_sinLogKernel hμ hr0 hne]
  dsimp [a] at h0_trap htail htrap_u hsum_split hint_split ⊢
  rw [hsum_split, hint_split]
  have hsub_u := Finset.sum_sub_distrib (s := Finset.Icc 1 (μ - 1))
    (f := fun j ↦ ((u (j + 1) - u j) / 2) *
      (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u (j + 1))))
    (g := fun j ↦ ∫ v in (u j)..(u (j + 1)), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) v)
  linarith

/-- Uniform `O(δ)` near-root bound for `subarcRootExcessIcc1` (`1..μ`). -/
theorem subarcRootExcessIcc1_le_const_mul_delta {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_pi : δ ≤ Real.pi / 2) (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ) (r : ℂ)
    (hne : ∀ j ∈ Finset.Icc 1 μ, unitExp (θ j) ≠ r) :
    subarcRootExcessIcc1 ω₁ ω₂ θ μ r ≤ 30 * δ := by
  by_cases hr0 : r = 0
  · subst hr0; rw [subarcRootExcessIcc1_def]
    simp only [sub_zero, norm_unitExp, Real.log_one, mul_zero, add_zero, Finset.sum_const_zero,
      intervalIntegral.integral_zero, sub_self]; positivity
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); have ha_nonneg : 0 ≤ a := by positivity
  have h1_sub_ω1 : 0 ≤ θ 1 - ω₁ ∧ θ 1 - ω₁ ≤ δ / 2 := by
    have hstep0 :=
      (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
    rw [Nat.sub_self, θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    exact ⟨by linarith, by linarith⟩
  have hω2_sub_μ : 0 ≤ ω₂ - θ μ ∧ ω₂ - θ μ ≤ δ / 2 := by
    have hstep_last :=
      (sub_le_meshSubarc hμ (j := μ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hmesh
    rw [Nat.add_sub_cancel, θExt_succ_self,
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hstep_last
    exact ⟨by linarith, by linarith⟩
  have hleft_tail := rightRect_sinLogKernel_le (a := a) (c := ω₁ - r.arg) (d := θ 1 - r.arg)
    ha_nonneg (by linarith [h1_sub_ω1.1]) (by linarith [h1_sub_ω1.2, hδ_pi]) fun ha_eq ↦
      no_zero_sin_pt hr0 (hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)) ha_eq
  have hright_tail := leftRect_sinLogKernel_le (a := a) (c := θ μ - r.arg) (d := ω₂ - r.arg)
    ha_nonneg (by linarith [hω2_sub_μ.1]) (by linarith [hω2_sub_μ.2, hδ_pi]) fun ha_eq ↦
      no_zero_sin_pt hr0 (hne μ (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)) ha_eq
  obtain ⟨k₀, u, hu_def, hu1_ge, hu1_lt, hlen_sub, hu_step, hu_mono, hint_u⟩ :=
    shifted_nodes_aux hμ hω₂ hθ hθ_lo hθ_hi a r.arg ha_nonneg
  have htrap_u := sum_sinLogKernel_trap_le_25_delta hμ ha_nonneg hδ0 hδ_pi hmesh
    hu1_ge hu1_lt hlen_sub hu_step hu_mono (no_zero_sin_Icc1 hr0 k₀ hu_def hne)
  rw [subarcRootExcessIcc1_eq_sinLogKernel hμ hr0 hne]
  dsimp [a] at hleft_tail hright_tail hint_u htrap_u ⊢
  rw [hint_u]; simp_rw [← hu_step]
  have hper_u : ∀ j, sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) =
      sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θExt ω₁ ω₂ θ μ j - r.arg) := fun j ↦ by
    rw [hu_def j]; exact sinLogKernel_sub_int_mul_two_pi _ _ _
  simp_rw [← hper_u]
  have hsub_u := Finset.sum_sub_distrib (s := Finset.Icc 1 (μ - 1))
    (f := fun j ↦ ((u (j + 1) - u j) / 2) *
      (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u (j + 1))))
    (g := fun j ↦ ∫ v in (u j)..(u (j + 1)), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) v)
  linarith

end Papers.arxiv_1406_2233
