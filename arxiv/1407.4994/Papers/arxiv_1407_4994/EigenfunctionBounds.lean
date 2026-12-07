module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.EigenfunctionFourier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1407_4994.EigenfunctionTailSums
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Eigenfunction Bounds, Remainders, and Eq. (2.3) (`arXiv:1407.4994v2`)

This module proves the uniform `L^∞` eigenfunction bound `‖y‖_∞ ≤ 5` for high-frequency
normalized twisted Hill eigenpairs, `L²` and `L^∞` estimates for the orthogonal remainder
`eigenRemainder` (Eq. (2.11), Eq. (2.12), Eq. (2.13)), and the potential inner-product
bound Eq. (2.3), under standard Lean axioms.

## Main declarations

- `norm_eigenpair_le`: uniform `‖y x‖ ≤ 5` bound on `[0, a]` for large `|N|`.
- `norm_innerOn_potential_mul_le`, `norm_eigenCoeff_sub_le`, `tsum_sq_eigenCoeff_ne_le`,
  `tsum_norm_eigenCoeff_ne_le`: non-resonant coefficient and tail bounds Eq. (2.12).
- `eigenRemainder`, `eigenRemainder_innerOn_pos_eq_zero`,
  `eigenRemainder_innerOn_neg_eq_zero`, `eigenRemainder_l2_le`, `hasSum_ite_ne_zero_ne`,
  `eigenRemainder_sup_le`, `norm_sq_eigenCoeff_add_sq_sub_one_le`: remainder estimates
  Eq. (2.11), Eq. (2.12), Eq. (2.13).
- `norm_innerOn_potential_mul_le_five_halves_sup`,
  `norm_innerOn_potential_mul_lt_three_mul_sup`: Eq. (2.3) bounds `(5/2) M` and `< 3 M`.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Section 2 (Eq. (2.3), Eq. (2.11),
  Eq. (2.12), Eq. (2.13)).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### Uniform `L^∞` Bound, Remainder Estimates, and Eq. (2.3) -/

section LInfAndRemainder

private lemma complex_inner_energy_identity {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (lam : ℝ) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    (hnorm : innerOn a y y = 1) :
    a⁻¹ * ∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2 = lam - a⁻¹ * ∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2 := by
  obtain ⟨_, hsol, hbc_y, hbc_y'⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hf_ac : AbsolutelyContinuousOnInterval (fun t ↦ y' t * star (y t)) 0 a := by
    simpa only [smul_eq_mul] using (hsol.absolutelyContinuousOnInterval_deriv hq).fun_smul
      (hsol.conj.absolutelyContinuousOnInterval hq)
  have hf_d : ∀ᵐ t, t ∈ uIoc 0 a → HasDerivAt (fun s ↦ y' s * star (y s))
      (((q t - lam) * ‖y t‖ ^ 2 + ‖y' t‖ ^ 2 : ℝ) : ℂ) t := by
    filter_upwards [ae_Icc_to_uIoc ha.le (hsol.ae_hasDerivAt_deriv hq),
      ae_Icc_to_uIoc ha.le (hsol.conj.ae_hasDerivAt hq)] with t ht' ht hmem
    refine ((ht' hmem).mul (ht hmem)).congr_deriv ?_
    have hy2 : y t * star (y t) = ((‖y t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hy'2 : y' t * star (y' t) = ((‖y' t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_assoc, hy2, hy'2]; push_cast; ring
  have hftc := hf_ac.integral_eq_sub_of_ae_hasDerivAt hf_d
  have hbc : y' a * star (y a) - y' 0 * star (y 0) = 0 := by
    rw [hbc_y', hbc_y, star_mul, star_neg_one_zpow]
    calc (-1 : ℂ) ^ N * y' 0 * (star (y 0) * (-1 : ℂ) ^ N) - y' 0 * star (y 0)
        = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (y' 0 * star (y 0)) - y' 0 * star (y 0) := by ring
      _ = 0 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
            show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, sub_self]
  rw [hbc, intervalIntegral.integral_ofReal] at hftc
  have hint0 : ∫ t in (0 : ℝ)..a, ((q t - lam) * ‖y t‖ ^ 2 + ‖y' t‖ ^ 2) = 0 :=
    Complex.ofReal_eq_zero.mp hftc
  have hy_norm : ∫ t in (0 : ℝ)..a, ‖y t‖ ^ 2 = a := by
    have hre := congrArg Complex.re hnorm; rw [Complex.one_re, innerOn_self_re] at hre
    field_simp [ha.ne'] at hre ⊢; linarith
  have hi1 : IntervalIntegrable (fun t ↦ q t * ‖y t‖ ^ 2) volume 0 a :=
    hq.mul_continuousOn (by rw [uIcc_of_le ha.le]; exact hsol.continuousOn.norm.pow 2)
  have hi2 : IntervalIntegrable (fun t ↦ lam * ‖y t‖ ^ 2) volume 0 a :=
    (continuousOn_const.mul (hsol.continuousOn.norm.pow 2)).intervalIntegrable_of_Icc ha.le
  have hi3 : IntervalIntegrable (fun t ↦ ‖y' t‖ ^ 2) volume 0 a :=
    (hsol.continuousOn_deriv.norm.pow 2).intervalIntegrable_of_Icc ha.le
  rw [show (fun t ↦ (q t - lam) * ‖y t‖ ^ 2 + ‖y' t‖ ^ 2) =
    fun t ↦ (q t * ‖y t‖ ^ 2 - lam * ‖y t‖ ^ 2) + ‖y' t‖ ^ 2 by ext t; ring,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, hy_norm] at hint0
  have hint_y' : ∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2 = lam * a - ∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2 :=
    by linarith
  rw [hint_y']; field_simp [ha.ne']

private lemma complex_hill_voc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {s : ℝ} {y y' : ℝ → ℂ}
    (hsol : ODE.IsHillSolOn q ((s ^ 2 : ℝ) : ℂ) y y' 0 a) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Icc 0 a) (hx : x ∈ Icc 0 a) :
    (s : ℂ) * y x = y' x₀ * ((Real.sin (s * (x - x₀)) : ℝ) : ℂ) +
      (s : ℂ) * y x₀ * ((Real.cos (s * (x - x₀)) : ℝ) : ℂ) +
      ∫ τ in x₀..x, (q τ : ℂ) * y τ * ((Real.sin (s * (x - τ)) : ℝ) : ℂ) := by
  have hsub : uIcc x₀ x ⊆ uIcc 0 a := by rw [uIcc_of_le ha.le]; exact uIcc_subset_Icc hx₀ hx
  have hl : ∀ τ, HasDerivAt (fun t ↦ s * (x - t)) (-s) τ := fun τ ↦ by
    simpa using ((hasDerivAt_const τ x).sub (hasDerivAt_id τ)).const_mul s
  have hsin_d : ∀ τ, HasDerivAt (fun t ↦ ((Real.sin (s * (x - t)) : ℝ) : ℂ))
      ((-s * Real.cos (s * (x - τ)) : ℝ) : ℂ) τ := fun τ ↦
    (Complex.ofRealCLM.hasDerivAt.scomp τ (hl τ).sin).congr_deriv
      (by simp [Complex.real_smul]; ring)
  have hcos_d : ∀ τ, HasDerivAt (fun t ↦ ((s * Real.cos (s * (x - t)) : ℝ) : ℂ))
      ((s ^ 2 * Real.sin (s * (x - τ)) : ℝ) : ℂ) τ := fun τ ↦
    (Complex.ofRealCLM.hasDerivAt.scomp τ ((hl τ).cos.const_mul s)).congr_deriv
      (by simp [Complex.real_smul]; ring)
  have hsin_c : Continuous (fun t ↦ ((Real.sin (s * (x - t)) : ℝ) : ℂ)) := by fun_prop
  have hcos_c : Continuous (fun t ↦ ((s * Real.cos (s * (x - t)) : ℝ) : ℂ)) := by fun_prop
  have hsin_dc : Continuous (fun τ ↦ ((-s * Real.cos (s * (x - τ)) : ℝ) : ℂ)) := by fun_prop
  have hcos_dc : Continuous (fun τ ↦ ((s ^ 2 * Real.sin (s * (x - τ)) : ℝ) : ℂ)) := by fun_prop
  have hsin_ac :
      AbsolutelyContinuousOnInterval (fun t ↦ ((Real.sin (s * (x - t)) : ℝ) : ℂ)) x₀ x :=
    hsin_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun τ _ ↦ hsin_d τ) (hsin_dc.intervalIntegrable x₀ x)
  have hcos_ac :
      AbsolutelyContinuousOnInterval (fun t ↦ ((s * Real.cos (s * (x - t)) : ℝ) : ℂ)) x₀ x :=
    hcos_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun τ _ ↦ hcos_d τ) (hcos_dc.intervalIntegrable x₀ x)
  have hΦ_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ y' τ * ((Real.sin (s * (x - τ)) : ℝ) : ℂ) +
        y τ * ((s * Real.cos (s * (x - τ)) : ℝ) : ℂ)) x₀ x :=
    (((hsol.absolutelyContinuousOnInterval_deriv hq).mono hsub).fun_smul hsin_ac).add
      (((hsol.absolutelyContinuousOnInterval hq).mono hsub).fun_smul hcos_ac)
  have hΦ_d : ∀ᵐ τ, τ ∈ uIoc x₀ x → HasDerivAt
      (fun t ↦ y' t * ((Real.sin (s * (x - t)) : ℝ) : ℂ) +
        y t * ((s * Real.cos (s * (x - t)) : ℝ) : ℂ))
      ((q τ : ℂ) * y τ * ((Real.sin (s * (x - τ)) : ℝ) : ℂ)) τ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt hq),
      (ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_deriv hq)] with τ hτ hτ' hmem
    have hτa : τ ∈ Icc 0 a := uIcc_of_le ha.le ▸ hsub (uIoc_subset_uIcc hmem)
    refine (((hτ' hτa).mul (hsin_d τ)).add ((hτ hτa).mul (hcos_d τ))).congr_deriv ?_
    push_cast; ring
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_d
  simp only [sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_add,
    Real.cos_zero, mul_one, Complex.ofReal_mul] at hftc
  linear_combination -hftc

/-- Uniform high-frequency `L^∞` bound: normalized twisted Hill eigenfunctions satisfy
`‖y x‖ ≤ 5` on `[0, a]` for sufficiently large `|N|`. -/
theorem norm_eigenpair_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ∀ x ∈ Icc 0 a, ‖y x‖ ≤ 5 := by
  let Q₁ : ℝ := ∫ t in (0 : ℝ)..a, |q t|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (max (8 * a * Q₁ / Real.pi) (16 * a * Q₁ / Real.pi ^ 2))
  refine ⟨max 3 K, le_max_left _ _, fun {N lam y y'} hN hlam hy hnorm ↦ ?_⟩
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hN3 : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast le_trans (le_max_left 3 K) hN
  have hN1 : (1 : ℝ) ≤ N.natAbs := by linarith
  have hK_lt : max (8 * a * Q₁ / Real.pi) (16 * a * Q₁ / Real.pi ^ 2) < N.natAbs :=
    hK.trans_le (by exact_mod_cast le_trans (le_max_right 3 K) hN)
  let k₀ : ℝ := (N.natAbs : ℝ) * Real.pi / a
  have hk₀_pos : 0 < k₀ := by positivity
  have hN_sq : ((N : ℝ) * Real.pi / a) ^ 2 = k₀ ^ 2 := by
    have : (N : ℝ) ^ 2 = (N.natAbs : ℝ) ^ 2 := by
      rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
    dsimp only [k₀]; rw [div_pow, mul_pow, this, div_pow, mul_pow]
  rw [hN_sq] at hlam
  have hlam_lo : (3 / 4 : ℝ) * k₀ ^ 2 ≤ lam := by
    have h1 : (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 ≤ k₀ ^ 2 / 4 := by
      have : (N.natAbs : ℝ) - 1 ≤ (N.natAbs : ℝ) ^ 2 := by nlinarith
      calc (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4
          ≤ (Real.pi / a) ^ 2 * (N.natAbs : ℝ) ^ 2 / 4 := by gcongr
        _ = k₀ ^ 2 / 4 := by dsimp only [k₀]; ring
    linarith [(abs_le.mp hlam).1]
  let s : ℝ := Real.sqrt lam
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hk₀_pos])
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt (by nlinarith [sq_pos_of_pos hk₀_pos])
  have hk₀_s : (k₀ / 2) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith [sq_pos_of_pos hk₀_pos]
  have hs_lo : k₀ / 2 < s := (Real.lt_sqrt (by positivity)).2 (by rwa [hs_sq] at hk₀_s)
  have hQ₁_s : Q₁ / s ≤ 1 / 4 := by
    have hmul := (div_lt_iff₀ Real.pi_pos).mp ((le_max_left _ _).trans_lt hK_lt)
    have h2 : 4 * Q₁ < k₀ / 2 := by
      dsimp only [k₀]; rw [lt_div_iff₀ zero_lt_two, lt_div_iff₀ ha]; linarith
    exact (div_le_iff₀ hs_pos).mpr (by linarith)
  have hQ₁_s2 : a⁻¹ * Q₁ / s ^ 2 ≤ 1 / 4 := by
    have hmul := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp ((le_max_right _ _).trans_lt hK_lt)
    have h2 : (N.natAbs : ℝ) * Real.pi ^ 2 ≤ (N.natAbs : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg Real.pi)
    have h3 : 4 * (a⁻¹ * Q₁) < (k₀ / 2) ^ 2 := by
      have h4 := hmul.trans_le h2; dsimp only [k₀]; field_simp [ha.ne'] at h4 ⊢; linarith
    exact (div_le_iff₀ (sq_pos_of_pos hs_pos)).mpr (by linarith)
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ha.le⟩
    hsol.continuousOn.norm
  let My : ℝ := ‖y xm‖
  have hMy_nn : 0 ≤ My := norm_nonneg _
  let E : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2 + ‖y' t‖ ^ 2 / s ^ 2
  have hE_cont : ContinuousOn E (Icc 0 a) :=
    (hsol.continuousOn.norm.pow 2).add ((hsol.continuousOn_deriv.norm.pow 2).div_const _)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr ha.le⟩ hE_cont
  have hE_le : E x₀ ≤ 2 + (1 / 4 : ℝ) * My ^ 2 := by
    have h_energy := complex_inner_energy_identity ha hq N lam hy hnorm
    have hi_qy2 : IntervalIntegrable (fun t ↦ q t * ‖y t‖ ^ 2) volume 0 a :=
      hq.mul_continuousOn (by rw [uIcc_of_le ha.le]; exact hsol.continuousOn.norm.pow 2)
    have hqy_bd : -∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2 ≤ Q₁ * My ^ 2 := by
      calc -∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2
          ≤ |∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2| := neg_le_abs _
        _ ≤ ∫ t in (0 : ℝ)..a, |q t * ‖y t‖ ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs ha.le
        _ ≤ ∫ t in (0 : ℝ)..a, |q t| * My ^ 2 :=
            intervalIntegral.integral_mono_on ha.le hi_qy2.abs (hq.abs.mul_const _) fun t ht ↦ by
              rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y t‖)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax ht) 2)
                (abs_nonneg _)
        _ = Q₁ * My ^ 2 := intervalIntegral.integral_mul_const _ _
    have hy'_bd : a⁻¹ * ∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2 ≤ s ^ 2 + a⁻¹ * Q₁ * My ^ 2 := by
      rw [h_energy, hs_sq]
      have hmul := mul_le_mul_of_nonneg_left hqy_bd (inv_nonneg.mpr ha.le)
      linarith [show a⁻¹ * -∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2 =
        -(a⁻¹ * ∫ t in (0 : ℝ)..a, q t * ‖y t‖ ^ 2) by ring,
        show a⁻¹ * (Q₁ * My ^ 2) = a⁻¹ * Q₁ * My ^ 2 by ring]
    have hE_inv : E x₀ ≤ a⁻¹ * ∫ t in (0 : ℝ)..a, E t :=
      (le_inv_mul_iff₀ ha).mpr <| by
        calc a * E x₀ = ∫ _ in (0 : ℝ)..a, E x₀ := by simp
          _ ≤ ∫ t in (0 : ℝ)..a, E t := intervalIntegral.integral_mono_on ha.le
              intervalIntegrable_const (hE_cont.intervalIntegrable_of_Icc ha.le)
              fun t ht ↦ hmin ht
    have hi_y2 : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2) volume 0 a :=
      (hsol.continuousOn.norm.pow 2).intervalIntegrable_of_Icc ha.le
    have hi_y'2 : IntervalIntegrable (fun t ↦ ‖y' t‖ ^ 2 / s ^ 2) volume 0 a :=
      ((hsol.continuousOn_deriv.norm.pow 2).intervalIntegrable_of_Icc ha.le).div_const _
    have hE_split : ∫ t in (0 : ℝ)..a, E t =
        (∫ t in (0 : ℝ)..a, ‖y t‖ ^ 2) + (∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2) / s ^ 2 := by
      dsimp only [E]
      rw [intervalIntegral.integral_add hi_y2 hi_y'2, intervalIntegral.integral_div]
    have hy_int : a⁻¹ * ∫ t in (0 : ℝ)..a, ‖y t‖ ^ 2 = 1 := by
      have := congrArg Complex.re hnorm; rwa [Complex.one_re, innerOn_self_re] at this
    rw [hE_split, mul_add, hy_int] at hE_inv
    have hy'_div : a⁻¹ * ((∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2) / s ^ 2) ≤ 1 + (1 / 4 : ℝ) * My ^ 2 := by
      calc a⁻¹ * ((∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2) / s ^ 2)
          = (a⁻¹ * ∫ t in (0 : ℝ)..a, ‖y' t‖ ^ 2) / s ^ 2 := by ring
        _ ≤ (s ^ 2 + a⁻¹ * Q₁ * My ^ 2) / s ^ 2 :=
            div_le_div_of_nonneg_right hy'_bd (sq_nonneg s)
        _ = 1 + (a⁻¹ * Q₁ / s ^ 2) * My ^ 2 := by field_simp [hs_pos.ne']
        _ ≤ 1 + (1 / 4 : ℝ) * My ^ 2 := by gcongr
    linarith
  have hvoc_div : y xm =
      (y x₀ * ((Real.cos (s * (xm - x₀)) : ℝ) : ℂ) +
        (y' x₀ / (s : ℂ)) * ((Real.sin (s * (xm - x₀)) : ℝ) : ℂ)) +
      (s : ℂ)⁻¹ * ∫ τ in x₀..xm, (q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ) := by
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have h := congrArg (fun z : ℂ ↦ (s : ℂ)⁻¹ * z)
      (complex_hill_voc ha hq (hs_sq.symm ▸ hsol) hx₀ hxm)
    field_simp [hs_c] at h ⊢; linear_combination h
  have h1_bd : ‖y x₀ * ((Real.cos (s * (xm - x₀)) : ℝ) : ℂ) +
      (y' x₀ / (s : ℂ)) * ((Real.sin (s * (xm - x₀)) : ℝ) : ℂ)‖ ≤ Real.sqrt (E x₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    have htri : ‖y x₀ * ((Real.cos (s * (xm - x₀)) : ℝ) : ℂ) +
        (y' x₀ / (s : ℂ)) * ((Real.sin (s * (xm - x₀)) : ℝ) : ℂ)‖ ≤
        ‖y x₀‖ * |Real.cos (s * (xm - x₀))| + (‖y' x₀‖ / s) * |Real.sin (s * (xm - x₀))| :=
      (norm_add_le _ _).trans_eq (by
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos])
    have hid := Real.cos_sq_add_sin_sq (s * (xm - x₀))
    have hsq : 0 ≤ (‖y x₀‖ * |Real.sin (s * (xm - x₀))| -
        (‖y' x₀‖ / s) * |Real.cos (s * (xm - x₀))|) ^ 2 := sq_nonneg _
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    dsimp only [E]; rw [← div_pow]
    nlinarith [sq_abs (Real.cos (s * (xm - x₀))), sq_abs (Real.sin (s * (xm - x₀)))]
  have h2_bd : ‖(s : ℂ)⁻¹ * ∫ τ in x₀..xm, (q τ : ℂ) * y τ *
      ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)‖ ≤ (Q₁ / s) * My := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hi_g : ∀ u v, u ∈ Icc 0 a → v ∈ Icc 0 a → u ≤ v →
        ‖∫ τ in u..v, (q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)‖ ≤ Q₁ * My :=
      fun u v hu hv huv ↦ by
        have hsub : uIcc u v ⊆ uIcc 0 a := by rw [uIcc_of_le ha.le]; exact uIcc_subset_Icc hu hv
        have hsc : Continuous (fun τ ↦ ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)) := by fun_prop
        have hmul_c : ContinuousOn (fun τ ↦ y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ))
            (uIcc u v) :=
          (hsol.continuousOn.mul hsc.continuousOn).mono
            (by rw [uIcc_of_le ha.le] at hsub; exact hsub)
        have hi : IntervalIntegrable
            (fun τ ↦ (q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)) volume u v :=
          (((intervalIntegrable_ofReal_pot hq).mono_set hsub).mul_continuousOn hmul_c).congr
            fun _ _ ↦ by ring
        calc ‖∫ τ in u..v, (q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)‖
            ≤ ∫ τ in u..v, ‖(q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm huv
          _ ≤ ∫ τ in u..v, |q τ| * My :=
              intervalIntegral.integral_mono_on huv hi.norm ((hq.abs.mono_set hsub).mul_const My)
                fun τ hτ ↦ by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  have := mul_le_mul_of_nonneg_left (hmax ⟨hu.1.trans hτ.1, hτ.2.trans hv.2⟩)
                    (abs_nonneg (q τ))
                  have := mul_le_mul this (Real.abs_sin_le_one (s * (xm - τ)))
                    (abs_nonneg _) (by positivity)
                  simpa [mul_assoc] using this
          _ = (∫ τ in u..v, |q τ|) * My := intervalIntegral.integral_mul_const _ _
          _ ≤ Q₁ * My := mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval
              hu.1 huv hv.2 (Eventually.of_forall fun _ ↦ abs_nonneg _) hq.abs) hMy_nn
    have hint_le : ‖∫ τ in x₀..xm, (q τ : ℂ) * y τ * ((Real.sin (s * (xm - τ)) : ℝ) : ℂ)‖ ≤
        Q₁ * My := by
      rcases le_total x₀ xm with hle | hle
      · exact hi_g x₀ xm hx₀ hxm hle
      · rw [intervalIntegral.integral_symm, norm_neg]; exact hi_g xm x₀ hxm hx₀ hle
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hs_pos.le)).trans_eq (by ring)
  have hMy_le : (3 / 4 : ℝ) * My ≤ Real.sqrt (2 + (1 / 4 : ℝ) * My ^ 2) := by
    have htri : My ≤ Real.sqrt (E x₀) + (Q₁ / s) * My := by
      change ‖y xm‖ ≤ _; rw [hvoc_div]; exact (norm_add_le _ _).trans (add_le_add h1_bd h2_bd)
    have hsqrt_le := Real.sqrt_le_sqrt hE_le
    nlinarith [mul_le_mul_of_nonneg_right hQ₁_s hMy_nn]
  have hsq : ((3 / 4 : ℝ) * My) ^ 2 ≤ 2 + (1 / 4 : ℝ) * My ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hMy_le 2).trans_eq
      (by rw [Real.sq_sqrt (by positivity)])
  have hMy5 : My ≤ 5 := by nlinarith
  exact fun x hx ↦ (hmax hx).trans hMy5

/-- Potential inner product bound: `‖innerOn a (q * y) (halfModeOn a M)‖ ≤ B * (a⁻¹ ∫₀ᵃ |q|)`. -/
theorem norm_innerOn_potential_mul_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 a))
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) (M : ℤ) :
    ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a M)‖ ≤
      B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) := by
  rw [innerOn_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hc : ContinuousOn (fun x ↦ y x * star (halfModeOn a M x)) (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    exact hy.mul (continuous_star.comp (continuous_halfModeOn a M)).continuousOn
  have hi : IntervalIntegrable (fun x ↦ (q x : ℂ) * y x * star (halfModeOn a M x)) volume 0 a :=
    ((intervalIntegrable_ofReal_pot hq).mul_continuousOn hc).congr fun _ _ ↦ by ring
  calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, (q x : ℂ) * y x * star (halfModeOn a M x)‖
      ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, ‖(q x : ℂ) * y x * star (halfModeOn a M x)‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.le)
          (inv_nonneg.mpr ha.le)
    _ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, |q x| * B := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le hi.norm
          (hq.abs.mul_const B) fun x hx ↦ ?_) (inv_nonneg.mpr ha.le)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
          norm_halfModeOn, mul_one]
        exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)
    _ = B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) := by rw [intervalIntegral.integral_mul_const]; ring

/-- Non-resonant eigenfunction Fourier coefficient bound: for `k ≠ 0, N`,
`‖eigenCoeff a y N k‖ ≤ (a^2 / π^2 * (B * (a⁻¹ ∫₀ᵃ |q|))) * |k * (N - k)|⁻¹`. -/
theorem norm_eigenCoeff_sub_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    ‖eigenCoeff a y N k‖ ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) *
        |(k : ℝ) * ((N : ℝ) - k)|⁻¹ := by
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hm1 := eigDiff_mul_eigenCoeff ha hq N lam hy k
  have hne := eigDiff_sub_ne_zero ha hN hc hlam hc_bd hk0 hkN
  have heq : eigenCoeff a y N k =
      innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * k)) /
        eigDiff a lam (N - 2 * k) := by rw [← hm1, mul_div_cancel_left₀ _ hne]
  rw [heq]
  have h1 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hk0 hkN
    (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * k)))
  have h2 := norm_innerOn_potential_mul_le ha hq hsol.continuousOn hB (N - 2 * k)
  exact h1.trans <| by
    rw [show (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) *
      |(k : ℝ) * ((N : ℝ) - k)|⁻¹ = (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|)) *
      (a ^ 2 / Real.pi ^ 2) * |(k : ℝ) * ((N : ℝ) - k)|⁻¹ by ring]
    gcongr

/-- Square-sum tail estimate Eq. (2.12):
`∑'_{k ≠ 0, N} ‖eigenCoeff a y N k‖^2 ≤ C_sq / |N|^2`. -/
theorem tsum_sq_eigenCoeff_ne_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) :
    (∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ ^ 2 else 0) ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) ^ 2 *
        Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  let K : ℝ := a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))
  have hsum_inv_sq : Summable (fun k : ℤ ↦ (if k ≠ 0 ∧ k ≠ N then
      |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0) ^ 2) :=
    (summable_inv_mul_sub_sq hN).congr fun k ↦ by split_ifs <;> simp
  have hsum_sq := hsum_inv_sq.mul_left (K ^ 2)
  have hle : ∀ k : ℤ, (if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ ^ 2 else 0) ≤
      K ^ 2 * (if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0) ^ 2 := fun k ↦ by
    split_ifs with hk
    · rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_eigenCoeff_sub_le ha hq hN hc hlam hc_bd hy hB hk.1 hk.2) 2
    · positivity
  have hts := (hsum_sq.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle).tsum_le_tsum
    hle hsum_sq
  rw [hsum_inv_sq.tsum_mul_left] at hts
  have hbd_sq := sum_inv_mul_sub_sq_le hN
  have heq : (∑' k : ℤ, (if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0) ^ 2) =
      ∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ ^ 2 else 0 :=
    tsum_congr fun k ↦ by split_ifs <;> simp
  rw [heq] at hts
  exact hts.trans ((mul_le_mul_of_nonneg_left hbd_sq (sq_nonneg K)).trans_eq (by ring))

/-- `ℓ¹` tail estimate Eq. (2.12): `∑'_{k ≠ 0, N} ‖eigenCoeff a y N k‖ ≤ C * ln|N| / |N|`. -/
theorem tsum_norm_eigenCoeff_ne_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : 3 ≤ N.natAbs) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) :
    (∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ else 0) ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) *
        (8 * Real.log N.natAbs / N.natAbs) := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let K : ℝ := a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))
  have hK_nn : 0 ≤ K := by
    have hB0 : 0 ≤ B := (norm_nonneg (y 0)).trans (hB 0 (left_mem_Icc.mpr ha.le))
    have hq0 : 0 ≤ ∫ x in (0 : ℝ)..a, |q x| :=
      intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
    dsimp only [K]; positivity
  have hsum_inv := (summable_inv_mul_sub hN0).mul_left K
  have hle : ∀ k : ℤ, (if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ else 0) ≤
      K * (if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0) := fun k ↦ by
    split_ifs with hk
    · exact norm_eigenCoeff_sub_le ha hq hN0 hc hlam hc_bd hy hB hk.1 hk.2
    · simp only [mul_zero, le_refl]
  have hts := (hsum_inv.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle).tsum_le_tsum
    hle hsum_inv
  rw [(summable_inv_mul_sub hN0).tsum_mul_left] at hts
  exact hts.trans (mul_le_mul_of_nonneg_left (sum_inv_mul_sub_le hN) hK_nn)

/-- Orthogonal remainder `h(x) = y(x) - u e^{iπNx/a} - v e^{-iπNx/a}` (Eq. (2.11)). -/
noncomputable def eigenRemainder (a : ℝ) (y : ℝ → ℂ) (N : ℤ) (x : ℝ) : ℂ :=
  y x - eigenCoeff a y N 0 * halfModeOn a N x - eigenCoeff a y N N * halfModeOn a (-N) x

/-- Definitional unfolding of `eigenRemainder a y N`. -/
theorem eigenRemainder_def (a : ℝ) (y : ℝ → ℂ) (N : ℤ) :
    eigenRemainder a y N = fun x ↦
      y x - eigenCoeff a y N 0 * halfModeOn a N x - eigenCoeff a y N N * halfModeOn a (-N) x := by
  funext x; rw [eigenRemainder]

/-- Pointwise evaluation formula for `eigenRemainder`. -/
@[simp]
theorem eigenRemainder_apply (a : ℝ) (y : ℝ → ℂ) (N : ℤ) (x : ℝ) :
    eigenRemainder a y N x =
      y x - eigenCoeff a y N 0 * halfModeOn a N x - eigenCoeff a y N N * halfModeOn a (-N) x := by
  rw [eigenRemainder]

private lemma intervalIntegrable_mul_halfModeOn {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 a)) (M : ℤ) :
    IntervalIntegrable (fun x ↦ f x * star (halfModeOn a M x)) volume 0 a :=
  (hf.mul (continuous_star.comp (continuous_halfModeOn a M)).continuousOn).intervalIntegrable_of_Icc
    ha.le

private lemma innerOn_eigenRemainder_halfModeOn {a : ℝ} (ha : 0 < a) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Icc 0 a)) {N : ℤ} (hN : N ≠ 0) (k : ℤ) :
    innerOn a (eigenRemainder a y N) (halfModeOn a (N - 2 * k)) =
      if k ≠ 0 ∧ k ≠ N then eigenCoeff a y N k else 0 := by
  have hy_sub : ContinuousOn (fun x ↦ y x - eigenCoeff a y N 0 * halfModeOn a N x) (Icc 0 a) :=
    hy.sub (continuousOn_const.mul (continuous_halfModeOn a N).continuousOn)
  have hc0 : ContinuousOn (fun x ↦ eigenCoeff a y N 0 * halfModeOn a N x) (Icc 0 a) :=
    continuousOn_const.mul (continuous_halfModeOn a N).continuousOn
  have hcN : ContinuousOn (fun x ↦ eigenCoeff a y N N * halfModeOn a (-N) x) (Icc 0 a) :=
    continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn
  have h1 := innerOn_sub_left (intervalIntegrable_mul_halfModeOn ha hy_sub (N - 2 * k))
    (intervalIntegrable_mul_halfModeOn ha hcN (N - 2 * k))
  have h2 := innerOn_sub_left (intervalIntegrable_mul_halfModeOn ha hy (N - 2 * k))
    (intervalIntegrable_mul_halfModeOn ha hc0 (N - 2 * k))
  have h_eq : innerOn a (eigenRemainder a y N) (halfModeOn a (N - 2 * k)) =
      eigenCoeff a y N k -
        eigenCoeff a y N 0 * innerOn a (halfModeOn a N) (halfModeOn a (N - 2 * k)) -
        eigenCoeff a y N N * innerOn a (halfModeOn a (-N)) (halfModeOn a (N - 2 * k)) := by
    rw [eigenRemainder_def, h1, h2, innerOn_const_mul_left, innerOn_const_mul_left]
    simp only [eigenCoeff_def]
  have o1 := innerOn_halfModeOn_sub_two_mul ha N 0 k
  have o2 := innerOn_halfModeOn_sub_two_mul ha N N k
  simp only [mul_zero, sub_zero, show N - 2 * N = -N by ring] at o1 o2
  rw [h_eq, o1, o2]; split_ifs with h0 hN' <;> simp_all [Ne.symm]

/-- Orthogonality `(h, e^{iπNx/a}) = 0` (Eq. (2.12)). -/
theorem eigenRemainder_innerOn_pos_eq_zero {a : ℝ} (ha : 0 < a) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Icc 0 a)) {N : ℤ} (hN : N ≠ 0) :
    innerOn a (eigenRemainder a y N) (halfModeOn a N) = 0 := by
  simpa using innerOn_eigenRemainder_halfModeOn ha hy hN 0

/-- Orthogonality `(h, e^{-iπNx/a}) = 0` (Eq. (2.12)). -/
theorem eigenRemainder_innerOn_neg_eq_zero {a : ℝ} (ha : 0 < a) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Icc 0 a)) {N : ℤ} (hN : N ≠ 0) :
    innerOn a (eigenRemainder a y N) (halfModeOn a (-N)) = 0 := by
  simpa [show N - 2 * N = -N by ring] using innerOn_eigenRemainder_halfModeOn ha hy hN N

/-- `L²` remainder bound Eq. (2.12): `(innerOn a h h).re ≤ C_sq / |N|^2`. -/
theorem eigenRemainder_l2_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) :
    (innerOn a (eigenRemainder a y N) (eigenRemainder a y N)).re ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) ^ 2 *
        Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hcont : ContinuousOn (eigenRemainder a y N) (Icc 0 a) := by
    rw [eigenRemainder_def]
    exact (hsol.continuousOn.sub (continuousOn_const.mul
      (continuous_halfModeOn a N).continuousOn)).sub
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hp := hasSum_sq_eigenCoeff ha hcont N
  have h_eq : (fun k : ℤ ↦ ‖eigenCoeff a (eigenRemainder a y N) N k‖ ^ 2) =
      fun k : ℤ ↦ if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ ^ 2 else 0 := by
    ext k; rw [eigenCoeff_def, innerOn_eigenRemainder_halfModeOn ha hsol.continuousOn hN k]
    split_ifs <;> simp
  rw [h_eq] at hp; rw [← hp.tsum_eq]
  exact tsum_sq_eigenCoeff_ne_le ha hq hN hc hlam hc_bd hy hB

/-- Subtracting the `0`-th and `N`-th terms (`N ≠ 0`) from an integer-indexed `HasSum`. -/
theorem hasSum_ite_ne_zero_ne {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ℤ → α} {s : α} (hf : HasSum f s) {N : ℤ} (hN : N ≠ 0) :
    HasSum (fun k : ℤ ↦ if k ≠ 0 ∧ k ≠ N then f k else 0) (s - f 0 - f N) := by
  have h1 := hasSum_ite_sub_hasSum (hasSum_ite_sub_hasSum hf 0) N
  have hifN : (if N = (0 : ℤ) then (0 : α) else f N) = f N := by
    split_ifs with h
    · exact absurd h hN
    · rfl
  rw [hifN] at h1
  refine h1.congr_fun fun k ↦ ?_
  split_ifs <;> first | exfalso; omega | rfl

/-- Uniform `L^∞` remainder bound Eq. (2.12): `‖h(x)‖ ≤ C * ln|N| / |N|` on `[0, a]`. -/
theorem eigenRemainder_sup_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : 3 ≤ N.natAbs) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) :
    ∀ x ∈ Icc 0 a, ‖eigenRemainder a y N x‖ ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) *
        (8 * Real.log N.natAbs / N.natAbs) := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hsum_c := summable_norm_eigenCoeff ha hq N lam hy
  intro x hx
  have h_has := hasSum_ite_ne_zero_ne (hasSum_eigenCoeff_mul_halfModeOn ha hq N lam hy x hx) hN0
  have hval : y x - eigenCoeff a y N 0 * halfModeOn a (N - 2 * 0) x -
      eigenCoeff a y N N * halfModeOn a (N - 2 * N) x = eigenRemainder a y N x := by
    simp [eigenRemainder_apply, show N - 2 * N = -N by ring]
  rw [hval] at h_has
  have hsum_norm_ne : Summable (fun k : ℤ ↦
      if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ else 0) :=
    hsum_c.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _
  have hnorm_ts : ‖eigenRemainder a y N x‖ ≤
      ∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ else 0 := by
    rw [← h_has.tsum_eq]
    refine (norm_tsum_le_tsum_norm (hsum_norm_ne.congr fun k ↦ ?_)).trans_eq (tsum_congr fun k ↦ ?_)
    · split_ifs <;> simp [norm_halfModeOn]
    · split_ifs <;> simp [norm_halfModeOn]
  exact hnorm_ts.trans (tsum_norm_eigenCoeff_ne_le ha hq hN hc hlam hc_bd hy hB)

/-- Normalization identity Eq. (2.13): `| |u|^2 + |v|^2 - 1 | ≤ C_sq / |N|^2`. -/
theorem norm_sq_eigenCoeff_add_sq_sub_one_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    (hnorm : innerOn a y y = 1) {B : ℝ} (hB : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ B) :
    |‖eigenCoeff a y N 0‖ ^ 2 + ‖eigenCoeff a y N N‖ ^ 2 - 1| ≤
      (a ^ 2 / Real.pi ^ 2 * (B * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|))) ^ 2 *
        Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hp := hasSum_sq_eigenCoeff ha hsol.continuousOn N
  rw [hnorm, Complex.one_re] at hp
  have h_has := hasSum_ite_ne_zero_ne hp hN
  have hdiff : ‖eigenCoeff a y N 0‖ ^ 2 + ‖eigenCoeff a y N N‖ ^ 2 - 1 =
      -(∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ ^ 2 else 0) := by
    rw [h_has.tsum_eq]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)]
  exact tsum_sq_eigenCoeff_ne_le ha hq hN hc hlam hc_bd hy hB

/-- Unconditional Eq. (2.3) bound: `‖innerOn a (q * y) (halfModeOn a (N - 2r))‖ ≤ (5/2) M`. -/
theorem norm_innerOn_potential_mul_le_five_halves_sup {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ∀ r : ℤ, ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * r))‖ ≤
        (5 / 2 : ℝ) * supFourierCoeffQ a q := by
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  let Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  let C : ℝ := a ^ 2 / Real.pi ^ 2 * (5 * (a⁻¹ * Q₁))
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨max N₁ (Nat.ceil ((16 * C) ^ 2) + 1), le_trans hN₁ (le_max_left _ _),
    fun {N lam y y'} hN hlam hy hnorm r ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N.natAbs := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N.natAbs := le_trans hN₁ hN_N₁
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hN1_nn : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by
    have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
    linarith
  have hlam_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by positivity
  have htail := tsum_norm_eigenCoeff_ne_le ha hq hN3 hlam_nn hlam (by linarith) hy
    (hy_bd hN_N₁ hlam hy hnorm)
  have htail_le_one : (∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then ‖eigenCoeff a y N k‖ else 0) ≤ 1 := by
    have hnat_lt : Nat.ceil ((16 * C) ^ 2) < N.natAbs :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hN)
    have hN_gt : (16 * C) ^ 2 < N.natAbs := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hnat_lt)
    have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
    have h16C : 16 * C ≤ Real.sqrt N.natAbs := Real.le_sqrt_of_sq_le hN_gt.le
    have hlog_le : Real.log N.natAbs ≤ 2 * Real.sqrt N.natAbs := by
      have hsr_pos : 0 < Real.sqrt N.natAbs := Real.sqrt_pos.mpr hN_pos
      have hlog1 : Real.log (Real.sqrt N.natAbs) ≤ Real.sqrt N.natAbs := by
        have := Real.add_one_le_exp (Real.log (Real.sqrt N.natAbs))
        rw [Real.exp_log hsr_pos] at this; linarith
      calc Real.log N.natAbs = Real.log (Real.sqrt N.natAbs ^ 2) := by
            rw [Real.sq_sqrt hN_pos.le]
        _ = 2 * Real.log (Real.sqrt N.natAbs) := by rw [Real.log_pow]; ring
        _ ≤ 2 * Real.sqrt N.natAbs := by linarith
    have h8log : C * (8 * Real.log N.natAbs / N.natAbs) ≤ 1 := by
      calc C * (8 * Real.log N.natAbs / N.natAbs)
          ≤ C * (8 * (2 * Real.sqrt N.natAbs) / N.natAbs) := by gcongr
        _ = (16 * C) * Real.sqrt N.natAbs / N.natAbs := by ring
        _ ≤ Real.sqrt N.natAbs * Real.sqrt N.natAbs / N.natAbs := by gcongr
        _ = 1 := by rw [Real.mul_self_sqrt hN_pos.le, div_self hN_pos.ne']
    exact htail.trans h8log
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hp := hasSum_sq_eigenCoeff ha hsol.continuousOn N
  rw [hnorm, Complex.one_re] at hp
  have huv_sq : ‖eigenCoeff a y N 0‖ ^ 2 + ‖eigenCoeff a y N N‖ ^ 2 ≤ 1 := by
    have hsum_s := hp.summable.sum_le_tsum ({0, N} : Finset ℤ) fun _ _ ↦ sq_nonneg _
    rwa [Finset.sum_pair hN0.symm, hp.tsum_eq] at hsum_s
  have huv_le : ‖eigenCoeff a y N 0‖ + ‖eigenCoeff a y N N‖ ≤ 3 / 2 := by
    have h2 : 0 ≤ (‖eigenCoeff a y N 0‖ - ‖eigenCoeff a y N N‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (eigenCoeff a y N 0), norm_nonneg (eigenCoeff a y N N)]
  have hsum_c := summable_norm_eigenCoeff ha hq N lam hy
  have hsum_k : (∑' k : ℤ, ‖eigenCoeff a y N k‖) ≤ 5 / 2 := by
    linarith [(hasSum_ite_ne_zero_ne hsum_c.hasSum hN0).tsum_eq, htail_le_one, huv_le]
  have hm2 : HasSum (fun k : ℤ ↦ fourierCoeffQ a q (k - r) * eigenCoeff a y N k)
      (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * r))) :=
    ((Equiv.subRight r).hasSum_iff.mpr (innerOn_potential_mul_eq_tsum ha hq N lam hy r)).congr_fun
      fun k ↦ by simp [Function.comp_apply, add_sub_cancel]
  have hbd_term : ∀ k : ℤ, ‖fourierCoeffQ a q (k - r) * eigenCoeff a y N k‖ ≤
      supFourierCoeffQ a q * ‖eigenCoeff a y N k‖ := fun k ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeffQ_le_sup ha q (k - r)) (norm_nonneg _)
  have hsum_maj := hsum_c.mul_left (supFourierCoeffQ a q)
  have hsum_lhs := hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_term
  have hm2_norm : ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * r))‖ ≤
      supFourierCoeffQ a q * ∑' k : ℤ, ‖eigenCoeff a y N k‖ := by
    rw [← hm2.tsum_eq, ← hsum_c.tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hsum_lhs).trans (hsum_lhs.tsum_le_tsum hbd_term hsum_maj)
  exact hm2_norm.trans ((mul_le_mul_of_nonneg_left hsum_k
    (supFourierCoeffQ_nonneg a q)).trans_eq (mul_comm _ _))

/-- Strict Eq. (2.3) bound: when `0 < M`,
`‖innerOn a (q * y) (halfModeOn a (N - 2r))‖ < 3 * supFourierCoeffQ a q` for large `|N|`. -/
theorem norm_innerOn_potential_mul_lt_three_mul_sup {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq_sup : 0 < supFourierCoeffQ a q) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ∀ r : ℤ, ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * r))‖ <
        3 * supFourierCoeffQ a q := by
  obtain ⟨N₀, hN₀, hbd⟩ := norm_innerOn_potential_mul_le_five_halves_sup ha hq
  exact ⟨N₀, hN₀, fun hN hlam hy hnorm r ↦ (hbd hN hlam hy hnorm r).trans_lt (by linarith)⟩

end LInfAndRemainder

end Papers.arxiv_1407_4994
