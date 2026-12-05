module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Erdelyi, "The Mahler measure of the
   Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_2233.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_1406_2233.RudinShapiroRoots
import Papers.arxiv_1406_2233.SubarcNodes
import Papers.arxiv_1406_2233.SubarcSieve

/-!
# Subarc Mahler Measure Lower Bound for Rudin–Shapiro Polynomials

This module proves the numerical estimates and short-subarc (`β - α ≤ π`) lower bound required for
Theorem 2.3 of Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, lines 360–393):

- `sin_sq_pi_div_eight_ge_one_sixteenth`: elementary lower bound `1 / 16 ≤ sin(π / 8)^2`.
- `seven_le_of_thirty_two_pi_div_le`: the subarc hypothesis `32π / 2^n ≤ (log(2^n))^{3/2} / 2^{n/2}`
  forces `7 ≤ n`.
- `log_pow_three_halves_div_sqrt_le_pi_div_two`: upper bound `(log(2^n))^{3/2} / 2^{n/2} ≤ π / 2`
  for all `n ≥ 7`.
- `subarc_rudinShapiroP_ge_of_le_pi`: explicit subarc Mahler measure lower bound
  `exp(-1890002) √(2^n) ≤ M_0(P_n, [α, β])` whenever `n ≥ 7` and
  `(log(2^n))^{3/2} / 2^{n/2} ≤ β - α ≤ π`.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

/-- Elementary lower bound `1 / 16 ≤ sin(π / 8)^2`. -/
theorem sin_sq_pi_div_eight_ge_one_sixteenth :
    (1 / 16 : ℝ) ≤ Real.sin (Real.pi / 8) ^ 2 := by
  have hjor : (2 / Real.pi) * (Real.pi / 8) ≤ Real.sin (Real.pi / 8) :=
    Real.mul_le_sin (by positivity) (by linarith [Real.pi_pos])
  have hquarter : (1 / 4 : ℝ) ≤ Real.sin (Real.pi / 8) := by
    have hsimp : (2 / Real.pi) * (Real.pi / 8) = 1 / 4 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  nlinarith

private lemma log_two_pow_eq (n : ℕ) :
    Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- Identity `x^(3/2) = x * √x` for `0 ≤ x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]

/-- The hypothesis `32π / 2^n ≤ (log(2^n))^{3/2} / (2^n)^{1/2}` implies `7 ≤ n`. -/
theorem seven_le_of_thirty_two_pi_div_le {n : ℕ}
    (h : 32 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :
    7 ≤ n := by
  by_contra hlt; push Not at hlt
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, Nat.cast_one, div_one, Real.log_one] at h
    have hz : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
    rw [hz] at h
    linarith [Real.pi_pos]
  · set N : ℝ := ((2 ^ n : ℕ) : ℝ)
    set logN : ℝ := Real.log N
    have hN_pos : 0 < N := by positivity
    have hN_le : N ≤ 64 := by
      have hp : 2 ^ n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp [N]; exact_mod_cast hp.trans (by norm_num)
    have hsqrtN_le : Real.sqrt N ≤ 8 := by
      calc Real.sqrt N ≤ Real.sqrt 64 := Real.sqrt_le_sqrt hN_le
        _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlogN_nn : 0 ≤ logN := Real.log_nonneg (by
      dsimp [N]; exact_mod_cast (Nat.one_le_two_pow (n := n)))
    have hlogN_le : logN ≤ 4.2 := by
      have hn_le : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
      have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      dsimp [logN, N]; rw [log_two_pow_eq]
      nlinarith [Real.log_two_gt_d9]
    have hsqrt_logN_le : Real.sqrt logN ≤ 2.1 := by
      calc Real.sqrt logN ≤ Real.sqrt 4.2 := Real.sqrt_le_sqrt hlogN_le
        _ ≤ Real.sqrt (2.1 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2.1 := Real.sqrt_sq (by norm_num)
    have hrpow : logN ^ ((3 : ℝ) / 2) = logN * Real.sqrt logN :=
      rpow_three_halves_eq_mul_sqrt hlogN_nn
    have hNhalf : N ^ ((1 : ℝ) / 2) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
    change 32 * Real.pi / N ≤ logN ^ ((3 : ℝ) / 2) / N ^ ((1 : ℝ) / 2) at h
    rw [hrpow, hNhalf] at h
    have hmul := mul_le_mul_of_nonneg_right h hN_pos.le
    rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul
    have hN_sq : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
    have h32 : 32 * Real.pi ≤ Real.sqrt N * (logN * Real.sqrt logN) := by
      have hdiv_eq : logN * Real.sqrt logN / Real.sqrt N * N =
          Real.sqrt N * (logN * Real.sqrt logN) := by
        nth_rw 2 [hN_sq]
        have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        field_simp [hsq_pos.ne']
      linarith
    have hrhs_le : Real.sqrt N * (logN * Real.sqrt logN) ≤ 70.56 := by
      have hprod : logN * Real.sqrt logN ≤ 4.2 * 2.1 :=
        mul_le_mul hlogN_le hsqrt_logN_le (Real.sqrt_nonneg _) (by norm_num)
      calc Real.sqrt N * (logN * Real.sqrt logN)
        _ ≤ 8 * (4.2 * 2.1) :=
            mul_le_mul hsqrtN_le hprod (mul_nonneg hlogN_nn (Real.sqrt_nonneg _)) (by norm_num)
        _ = 70.56 := by norm_num
    linarith [Real.pi_gt_three]

private lemma nat_poly_le_two_pow {n : ℕ} (hn : 7 ≤ n) :
    343 * n ^ 3 ≤ 2250 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hid :
        (m + 7 + 1) ^ 3 + (m ^ 3 + 18 * m ^ 2 + 102 * m + 174) = 2 * (m + 7) ^ 3 := by ring
    have hstep : (m + 7 + 1) ^ 3 ≤ 2 * (m + 7) ^ 3 := by omega
    calc 343 * (m + 7 + 1) ^ 3
      _ ≤ 2 * (343 * (m + 7) ^ 3) := by omega
      _ ≤ 2 * (2250 * 2 ^ (m + 7)) := by omega
      _ = 2250 * 2 ^ (m + 7 + 1) := by rw [pow_succ']; ring

/-- For `n ≥ 7`, `(log(2^n))^{3/2} / (2^n)^{1/2} ≤ π / 2`. -/
theorem log_pow_three_halves_div_sqrt_le_pi_div_two {n : ℕ} (hn : 7 ≤ n) :
    (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.pi / 2 := by
  set N : ℝ := ((2 ^ n : ℕ) : ℝ)
  set logN : ℝ := Real.log N
  have hN_pos : 0 < N := by positivity
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (by
    dsimp [N]; exact_mod_cast (Nat.one_le_two_pow (n := n)))
  have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog_cube : logN ^ 3 ≤ (Real.pi / 2) ^ 2 * N := by
    have h1 : logN ≤ 0.7 * (n : ℝ) := by
      dsimp [logN, N]; rw [log_two_pow_eq]; nlinarith
    have h2 : logN ^ 3 ≤ (0.7 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ hlogN_nn h1 3
    have h3 : (343 : ℝ) * (n : ℝ) ^ 3 ≤ 2250 * N := by
      dsimp [N]; exact_mod_cast nat_poly_le_two_pow hn
    have hpi : (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
    calc logN ^ 3 ≤ (0.7 * (n : ℝ)) ^ 3 := h2
      _ = (343 * (n : ℝ) ^ 3) / 1000 := by ring
      _ ≤ (2250 * N) / 1000 := div_le_div_of_nonneg_right h3 (by norm_num)
      _ = (9 / 4 : ℝ) * N := by ring
      _ ≤ (Real.pi / 2) ^ 2 * N := mul_le_mul_of_nonneg_right hpi hN_pos.le
  have hsq : (logN * Real.sqrt logN) ^ 2 ≤ (Real.pi / 2 * Real.sqrt N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlogN_nn, mul_pow, Real.sq_sqrt hN_pos.le]
    nlinarith
  have hmul_le : logN * Real.sqrt logN ≤ Real.pi / 2 * Real.sqrt N := by
    have ha : 0 ≤ logN * Real.sqrt logN := mul_nonneg hlogN_nn (Real.sqrt_nonneg logN)
    have hb : 0 ≤ Real.pi / 2 * Real.sqrt N :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg N)
    exact (pow_le_pow_iff_left₀ ha hb (by norm_num : 2 ≠ 0)).mp hsq
  rw [rpow_three_halves_eq_mul_sqrt hlogN_nn, ← Real.sqrt_eq_rpow]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)).mpr hmul_le

private lemma eight_pi_div_le_half_sin {n : ℕ} (hn : 7 ≤ n) {L : ℝ}
    (hL_lo :
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ L)
    (hL_hi : L ≤ Real.pi) :
    8 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤ (1 / 2) * Real.sin (L / 2) := by
  set N : ℝ := ((2 ^ n : ℕ) : ℝ)
  set logN : ℝ := Real.log N
  have hN_pos : 0 < N := by positivity
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (by
    dsimp [N]; exact_mod_cast (Nat.one_le_two_pow (n := n)))
  have hL_pos : 0 < L := by
    have hlog_pos : 0 < logN := by
      dsimp [logN, N]; rw [log_two_pow_eq]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith [Real.log_two_gt_d9])
    have hnum_pos : 0 < logN ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog_pos _
    have hden_pos : 0 < N ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
    exact lt_of_lt_of_le (div_pos hnum_pos hden_pos) hL_lo
  rcases eq_or_lt_of_le hn with rfl | hn8
  · have hL_ge94 : (0.94 : ℝ) ≤ L := by
      have hlog7 : (4.851 : ℝ) ≤ Real.log ((2 ^ 7 : ℕ) : ℝ) := by
        rw [log_two_pow_eq]; linarith [Real.log_two_gt_d9]
      have hcube : (0.94 : ℝ) ^ 2 * 128 ≤ (Real.log ((2 ^ 7 : ℕ) : ℝ)) ^ 3 := by
        have hp : (4.851 : ℝ) ^ 3 ≤ (Real.log ((2 ^ 7 : ℕ) : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hlog7 3
        linarith
      have hsq : (0.94 * Real.sqrt 128) ^ 2 ≤
          (Real.log ((2 ^ 7 : ℕ) : ℝ) * Real.sqrt (Real.log ((2 ^ 7 : ℕ) : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
        linarith
      have hmul_le : 0.94 * Real.sqrt 128 ≤
          Real.log ((2 ^ 7 : ℕ) : ℝ) * Real.sqrt (Real.log ((2 ^ 7 : ℕ) : ℝ)) := by
        have ha : 0 ≤ (0.94 : ℝ) * Real.sqrt 128 := by positivity
        have hb : 0 ≤ Real.log ((2 ^ 7 : ℕ) : ℝ) * Real.sqrt (Real.log ((2 ^ 7 : ℕ) : ℝ)) := by
          have : 0 ≤ Real.log ((2 ^ 7 : ℕ) : ℝ) := by linarith
          positivity
        exact (pow_le_pow_iff_left₀ ha hb (by norm_num : 2 ≠ 0)).mp hsq
      have h128 : ((2 ^ 7 : ℕ) : ℝ) = 128 := by norm_num
      dsimp [logN, N] at hL_lo
      rw [rpow_three_halves_eq_mul_sqrt (Real.log_nonneg (by norm_num)),
        ← Real.sqrt_eq_rpow] at hL_lo
      have h94_le : 0.94 ≤
          Real.log ((2 ^ 7 : ℕ) : ℝ) * Real.sqrt (Real.log ((2 ^ 7 : ℕ) : ℝ)) / Real.sqrt 128 :=
        (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hmul_le
      rw [h128] at h94_le
      linarith
    have h8pi_lt : 8 * Real.pi / ((2 ^ 7 : ℕ) : ℝ) ≤ 0.2 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [show ((2 ^ 7 : ℕ) : ℝ) = 128 by norm_num]
      linarith
    by_cases h6 : Real.pi / 6 ≤ L / 2
    · have hsin_ge : 1 / 2 ≤ Real.sin (L / 2) := by
        have hm := Real.monotoneOn_sin
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
            Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
          ⟨by linarith [Real.pi_pos], by linarith⟩ h6
        rwa [Real.sin_pi_div_six] at hm
      linarith
    · push Not at h6
      have hlip := Real.abs_sin_sub_sin_le (Real.pi / 6) (L / 2)
      rw [Real.sin_pi_div_six] at hlip
      have hdiff : Real.pi / 6 - L / 2 ≤ 0.055 := by linarith [Real.pi_lt_d2]
      have hsin_ge : 0.445 ≤ Real.sin (L / 2) := by
        have h1 : 1 / 2 - Real.sin (L / 2) ≤ |1 / 2 - Real.sin (L / 2)| := le_abs_self _
        have h2 : |Real.pi / 6 - L / 2| = Real.pi / 6 - L / 2 := abs_of_nonneg (by linarith)
        linarith
      linarith
  · have hn_ge8 : 8 ≤ n := by omega
    have hlog2_gt : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow2 : (256 : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast (by norm_num : 256 = 2 ^ 8).symm ▸ Nat.pow_le_pow_right (by norm_num) hn_ge8
    have hn_r : (8 : ℝ) ≤ n := by exact_mod_cast hn_ge8
    have h160_sq : (160 : ℝ) ^ 2 ≤ N * logN ^ 3 := by
      have h1 : (256 : ℝ) * 8 ^ 3 * 0.69 ^ 3 ≤ N * (n : ℝ) ^ 3 * (Real.log 2) ^ 3 := by
        have ha : (256 : ℝ) * 8 ^ 3 ≤ N * (n : ℝ) ^ 3 :=
          mul_le_mul hpow2 (pow_le_pow_left₀ (by norm_num) hn_r 3) (by positivity) (by positivity)
        exact mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hlog2_gt 3) (by positivity)
          (by positivity)
      have h2 : N * logN ^ 3 = N * (n : ℝ) ^ 3 * (Real.log 2) ^ 3 := by
        dsimp [logN, N]; rw [log_two_pow_eq]; ring
      linarith
    have hNL : 160 ≤ N * L := by
      have hsq : (160 : ℝ) ^ 2 ≤ (Real.sqrt N * (logN * Real.sqrt logN)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt hlogN_nn]
        nlinarith
      have h160_mul : 160 ≤ Real.sqrt N * (logN * Real.sqrt logN) := by
        have ha : 0 ≤ Real.sqrt N * (logN * Real.sqrt logN) :=
          mul_nonneg (Real.sqrt_nonneg N) (mul_nonneg hlogN_nn (Real.sqrt_nonneg logN))
        exact (pow_le_pow_iff_left₀ (by norm_num) ha (by norm_num : 2 ≠ 0)).mp hsq
      rw [rpow_three_halves_eq_mul_sqrt hlogN_nn, ← Real.sqrt_eq_rpow] at hL_lo
      have hmul := mul_le_mul_of_nonneg_left hL_lo hN_pos.le
      have hN_sq : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
      have hid : N * (logN * Real.sqrt logN / Real.sqrt N) =
          Real.sqrt N * (logN * Real.sqrt logN) := by
        nth_rw 1 [hN_sq]
        have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        field_simp [hsq_pos.ne']
      linarith
    have hjor : L / (2 * Real.pi) ≤ (1 / 2) * Real.sin (L / 2) := by
      have h1 := Real.mul_le_sin (x := L / 2) (by linarith) (by linarith)
      linarith [show (1 / 2 : ℝ) * (2 / Real.pi * (L / 2)) = L / (2 * Real.pi) by
        field_simp [Real.pi_ne_zero]]
    have hpi_sq : 16 * Real.pi ^ 2 ≤ N * L := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hdiv_le : 8 * Real.pi / N ≤ L / (2 * Real.pi) := by
      rw [div_le_div_iff₀ hN_pos Real.two_pi_pos]
      linarith
    exact hdiv_le.trans hjor

private lemma negMulLog_monotoneOn_Icc_exp_neg_one :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · refine Real.differentiableOn_negMulLog.mono fun x hx ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hx
    exact hx.1.ne'
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    rw [Real.deriv_negMulLog hx.1.ne']
    have hlog : Real.log x ≤ -1 := by
      rw [Real.log_le_iff_le_exp hx.1]
      exact hx.2.le
    linarith

private lemma negMulLog_eq_mul_log_one_div (x : ℝ) :
    Real.negMulLog x = x * Real.log (1 / x) := by
  rw [Real.negMulLog_def, one_div, Real.log_inv]
  ring

private lemma sixty_four_pi_sq_le_640 : 64 * Real.pi ^ 2 ≤ 640 := by
  nlinarith only [Real.pi_lt_d2, Real.pi_pos]

private lemma eight_pi_le_26 : 8 * Real.pi ≤ 26 := by
  linarith only [Real.pi_lt_d2]

/-- Short-subarc case (`β - α ≤ π`) of **Theorem 2.3** (`main.tex`, lines 360–393): for every
`n ≥ 7` and interval `[α, β]` with `(log(2^n))^{3/2} / (2^n)^{1/2} ≤ β - α ≤ π`,
`exp (-1890002) √(2^n) ≤ M_0(P_n, [α, β])`. -/
theorem subarc_rudinShapiroP_ge_of_le_pi {n : ℕ} (hn : 7 ≤ n) {α β : ℝ}
    (hL_lo :
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ β - α)
    (hL_hi : β - α ≤ Real.pi) :
    Real.exp (-1890002) * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
      arcMahlerMeasure (rudinShapiroP n) α β := by
  set N : ℕ := 2 ^ n
  set N_deg : ℕ := N - 1
  set L : ℝ := β - α
  have hN128 : 128 ≤ N := by
    have h1 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact (by norm_num : 128 = 2 ^ 7).symm ▸ h1
  have hN_deg_pos : 1 ≤ N_deg := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNdeg_le : (N_deg : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hlogN_ge : 4.8 ≤ Real.log (N : ℝ) := by
    have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]; rw [log_two_pow_eq]
    nlinarith only [hn7, Real.log_two_gt_d9]
  have hL_pos : 0 < L := by
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge]
    have hnum_pos : 0 < Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog_pos _
    have hden_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
    exact lt_of_lt_of_le (div_pos hnum_pos hden_pos) hL_lo
  have hαβ : α < β := sub_pos.mp hL_pos
  have hβ_le : β ≤ α + 2 * Real.pi := by
    have hpi := Real.pi_pos
    change β - α ≤ Real.pi at hL_hi
    linarith only [hL_hi, hpi]
  have hsin_mesh : 8 * Real.pi / (N : ℝ) ≤ (1 / 2) * Real.sin (L / 2) :=
    eight_pi_div_le_half_sin hn hL_lo hL_hi
  have hlen : 8 * Real.pi / (N : ℝ) ≤ L := by
    have hsin_le : Real.sin (L / 2) ≤ L / 2 := Real.sin_le (by linarith only [hL_pos])
    linarith only [hsin_mesh, hsin_le, hL_pos]
  obtain ⟨μ, θ, hμ, hθ, hθ1, hθμ, hmesh_le, hgood⟩ := exists_subarc_rudinShapiro_nodes n hlen
  have hmesh_sin : meshSubarc α β θ μ ≤ (1 / 2) * Real.sin (L / 2) := hmesh_le.trans hsin_mesh
  have hdeg : (rudinShapiroP n).natDegree ≤ N_deg := (natDegree_rudinShapiroP n).le
  have hcoeff0 : ‖(rudinShapiroP n).coeff 0‖ = 1 := by
    rcases coeff_rudinShapiroP_eq_one_or_neg_one (n := n) (k := 0) (by omega) with h | h <;>
      simp [h]
  have hcoeffN : ‖(rudinShapiroP n).coeff N_deg‖ = 1 := by
    rcases coeff_rudinShapiroP_eq_one_or_neg_one (n := n) (k := N_deg) (by omega) with h | h <;>
      simp [h]
  have hcoeff : (rudinShapiroP n).coeff 0 * (rudinShapiroP n).coeff N_deg ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, hcoeff0, hcoeffN, mul_one]; exact one_ne_zero
  have hγ_pos : 0 < Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) := by
    have := sin_sq_pi_div_eight_ge_one_sixteenth; positivity
  have hne : ∀ j ∈ Finset.Icc 1 μ,
      (rudinShapiroP n).eval (Complex.exp (Complex.I * θ j)) ≠ 0 := fun j hj ↦ by
    have hgj := hgood j hj
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hgj
    linarith only [hγ_pos, hgj]
  obtain ⟨hR_ge1, hquad⟩ := subarc_log_quadrature_bound_Icc_one hN_deg_pos hμ hαβ hβ_le
    hθ hθ1 hθμ hmesh_sin (rudinShapiroP n) hdeg hcoeff hne
  set δ : ℝ := meshSubarc α β θ μ
  set R : ℝ :=
    ‖(rudinShapiroP n).coeff 0 * (rudinShapiroP n).coeff N_deg‖ ^ (-(1 / 2 : ℝ)) *
      (rudinShapiroP n).circleSupNorm
  obtain ⟨hδ0, _, _⟩ := meshSubarc_pos_and_le hμ hαβ hθ hθ1 hθμ hmesh_sin
  have hR_le_N : R ≤ (N : ℝ) := by
    have hsup := supNorm_ratio_le_sum_norm_coeff (rudinShapiroP n) hdeg
    have hnorm_sum : ∑ j ∈ Finset.range (N_deg + 1), ‖(rudinShapiroP n).coeff j‖ = (N : ℝ) := by
      have hterm : ∀ j ∈ Finset.range (N_deg + 1), ‖(rudinShapiroP n).coeff j‖ = 1 :=
        fun j hj ↦ by
          rcases coeff_rudinShapiroP_eq_one_or_neg_one (n := n) (k := j)
              (by have := Finset.mem_range.mp hj; omega) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        show N_deg + 1 = N by omega, nsmul_eq_mul, mul_one]
    have h1 : ‖(rudinShapiroP n).coeff 0 * (rudinShapiroP n).coeff N_deg‖ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [norm_mul, hcoeff0, hcoeffN, mul_one, Real.one_rpow]
    change R ≤ (N : ℝ)
    dsimp [R]
    calc ‖(rudinShapiroP n).coeff 0 * (rudinShapiroP n).coeff N_deg‖ ^ (-(1 / 2 : ℝ)) *
          (rudinShapiroP n).circleSupNorm
      _ ≤ ‖(rudinShapiroP n).coeff 0 * (rudinShapiroP n).coeff N_deg‖ ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ Finset.range (N_deg + 1), ‖(rudinShapiroP n).coeff j‖ := hsup
      _ = (N : ℝ) := by rw [h1, one_mul, hnorm_sum]
  have hlogR_le : Real.log R ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith only [hR_ge1]) hR_le_N
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
  have h8piN_le_exp : 8 * Real.pi / (N : ℝ) ≤ Real.exp (-1) := by
    have hexp_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
    have hN_r : (128 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN128
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h8pi : 8 * Real.pi / (N : ℝ) ≤ 8 * 3.15 / 128 := by
      calc 8 * Real.pi / (N : ℝ) ≤ 8 * 3.15 / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hpi]) hN_pos.le
        _ ≤ 8 * 3.15 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_r
    linarith only [h8pi, hexp_inv]
  have hδ_log_le : δ * Real.log (1 / δ) ≤ (8 * Real.pi / (N : ℝ)) * Real.log (N : ℝ) := by
    have hmono := negMulLog_monotoneOn_Icc_exp_neg_one
      ⟨hδ0.le, (hmesh_le.trans h8piN_le_exp)⟩
      ⟨by positivity, h8piN_le_exp⟩ hmesh_le
    rw [negMulLog_eq_mul_log_one_div, negMulLog_eq_mul_log_one_div] at hmono
    have hlog_div : Real.log (1 / (8 * Real.pi / (N : ℝ))) ≤ Real.log (N : ℝ) := by
      rw [one_div_div]
      refine Real.log_le_log (by positivity) ?_
      exact div_le_self hN_pos.le (by linarith only [Real.pi_gt_three])
    exact hmono.trans (mul_le_mul_of_nonneg_left hlog_div (by positivity))
  have hlogN_N_le_L : Real.log (N : ℝ) / (N : ℝ) ≤ L := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogN_ge])
    have h2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      rw [Real.sqrt_le_iff]
      refine ⟨hN_pos.le, ?_⟩
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 hN_pos.le
        _ = (N : ℝ) ^ 2 := (sq _).symm
    have h3 : Real.log (N : ℝ) / (N : ℝ) ≤
        Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ) := by
      have hnum : Real.log (N : ℝ) ≤ Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) :=
        le_mul_of_one_le_right (by linarith only [hlogN_ge]) h1
      exact div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr hN_pos) h2
    rw [rpow_three_halves_eq_mul_sqrt (by linarith only [hlogN_ge]), ← Real.sqrt_eq_rpow] at hL_lo
    exact h3.trans hL_lo
  have hterm1 : L * (N_deg : ℝ) * δ ≤ 26 * L := by
    have h1 : (N_deg : ℝ) * δ ≤ 8 * Real.pi := by
      calc (N_deg : ℝ) * δ ≤ (N : ℝ) * (8 * Real.pi / (N : ℝ)) :=
            mul_le_mul hNdeg_le hmesh_le hδ0.le hN_pos.le
        _ = 8 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    calc L * (N_deg : ℝ) * δ = L * ((N_deg : ℝ) * δ) := mul_assoc _ _ _
      _ ≤ L * 26 := mul_le_mul_of_nonneg_left (h1.trans eight_pi_le_26) hL_pos.le
      _ = 26 * L := mul_comm _ _
  have hterm2 : (N_deg : ℝ) * δ ^ 2 * Real.log (1 / δ) ≤ 640 * L := by
    have h1 : (N_deg : ℝ) * δ ≤ 8 * Real.pi := by
      calc (N_deg : ℝ) * δ ≤ (N : ℝ) * (8 * Real.pi / (N : ℝ)) :=
            mul_le_mul hNdeg_le hmesh_le hδ0.le hN_pos.le
        _ = 8 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    have h2 : (N_deg : ℝ) * δ ^ 2 * Real.log (1 / δ) =
        ((N_deg : ℝ) * δ) * (δ * Real.log (1 / δ)) := by ring
    have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h3 : 0 ≤ δ * Real.log (1 / δ) := by
      have hinv : 1 ≤ 1 / δ :=
        (one_le_div hδ0).mpr (by linarith only [hmesh_le, h8piN_le_exp, hexp_le1])
      exact mul_nonneg hδ0.le (Real.log_nonneg hinv)
    have h4 : (8 * Real.pi) * ((8 * Real.pi / (N : ℝ)) * Real.log (N : ℝ)) =
        (64 * Real.pi ^ 2) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
    calc (N_deg : ℝ) * δ ^ 2 * Real.log (1 / δ)
      _ = ((N_deg : ℝ) * δ) * (δ * Real.log (1 / δ)) := h2
      _ ≤ (8 * Real.pi) * ((8 * Real.pi / (N : ℝ)) * Real.log (N : ℝ)) :=
          mul_le_mul h1 hδ_log_le h3 (by positivity)
      _ = (64 * Real.pi ^ 2) * (Real.log (N : ℝ) / (N : ℝ)) := h4
      _ ≤ 640 * L :=
          mul_le_mul sixty_four_pi_sq_le_640 hlogN_N_le_L (by positivity) (by norm_num)
  have hterm3 : Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) ≤ 26 * L := by
    have hsq_le : Real.sqrt ((N_deg : ℝ) * Real.log R) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul hNdeg_le hlogR_le hlogR_nn hN_pos.le)
    have hprod_eq : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
          ((8 * Real.pi / (N : ℝ)) * Real.log (N : ℝ)) =
        (8 * Real.pi) *
          (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) := by
      have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        (Real.mul_self_sqrt hN_pos.le).symm
      rw [Real.sqrt_mul hN_pos.le]
      nth_rw 3 [hN_sq]
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      field_simp [hsq_pos.ne']
    rw [rpow_three_halves_eq_mul_sqrt (by linarith only [hlogN_ge]),
      ← Real.sqrt_eq_rpow] at hL_lo
    have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hinv_ge : 1 ≤ 1 / δ :=
      (one_le_div hδ0).mpr (by linarith only [hmesh_le, h8piN_le_exp, hexp_le1])
    have hnn_log : 0 ≤ δ * Real.log (1 / δ) := mul_nonneg hδ0.le (Real.log_nonneg hinv_ge)
    calc Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ * Real.log (1 / δ))
      _ ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
            ((8 * Real.pi / (N : ℝ)) * Real.log (N : ℝ)) :=
          mul_le_mul hsq_le hδ_log_le hnn_log (Real.sqrt_nonneg _)
      _ = (8 * Real.pi) *
            (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) := hprod_eq
      _ ≤ 26 * L := mul_le_mul eight_pi_le_26 hL_lo (by positivity) (by norm_num)
  have hterm4 : Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ ^ 2 / L) ≤ 640 * L := by
    have hsq_le : Real.sqrt ((N_deg : ℝ) * Real.log R) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul hNdeg_le hlogR_le hlogR_nn hN_pos.le)
    have hL2_ge : Real.log (N : ℝ) ^ 3 / (N : ℝ) ≤ L ^ 2 := by
      rw [rpow_three_halves_eq_mul_sqrt (by linarith only [hlogN_ge]),
        ← Real.sqrt_eq_rpow] at hL_lo
      have hsq : (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) ^ 2 ≤
          L ^ 2 := pow_le_pow_left₀ (by positivity) hL_lo 2
      have hsq_eq : (Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) ^ 2 =
          Real.log (N : ℝ) ^ 3 / (N : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith only [hlogN_ge]),
          Real.sq_sqrt hN_pos.le]; ring
      rwa [← hsq_eq]
    have hL4_ge : Real.log (N : ℝ) ^ 6 / (N : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hL2_ge 2
      rwa [div_pow, show (Real.log (N : ℝ) ^ 3) ^ 2 = Real.log (N : ℝ) ^ 6 by ring] at h1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge]
    have hratio : Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤ Real.log (N : ℝ) ^ 6 / (N : ℝ) ^ 2 := by
      have hnum : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 6 :=
        le_self_pow₀ hlog_ge1 (by norm_num)
      have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN_ge1 (by norm_num)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hsq_rad : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ 2 ≤ L ^ 2 := by
      have hsq : (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ 2) ^ 2 ≤ (L ^ 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        have hid : (N : ℝ) * Real.log (N : ℝ) / ((N : ℝ) ^ 2) ^ 2 =
            Real.log (N : ℝ) / (N : ℝ) ^ 3 := by
          field_simp [hN_pos.ne']
        rw [hid]
        exact hratio.trans hL4_ge
      have ha : 0 ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by positivity
      exact (pow_le_pow_iff_left₀ ha (sq_nonneg L) (by norm_num : 2 ≠ 0)).mp hsq
    have hδ_sq : δ ^ 2 ≤ (64 * Real.pi ^ 2) / (N : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hδ0.le hmesh_le 2
      rwa [div_pow, mul_pow, show (8 : ℝ) ^ 2 * Real.pi ^ 2 = 64 * Real.pi ^ 2 by ring] at h1
    have hnum_le : Real.sqrt ((N_deg : ℝ) * Real.log R) * δ ^ 2 ≤ 640 * L ^ 2 := by
      calc Real.sqrt ((N_deg : ℝ) * Real.log R) * δ ^ 2
        _ ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * ((64 * Real.pi ^ 2) / (N : ℝ) ^ 2) :=
            mul_le_mul hsq_le hδ_sq (sq_nonneg δ) (Real.sqrt_nonneg _)
        _ = (64 * Real.pi ^ 2) * (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ 2) := by ring
        _ ≤ 640 * L ^ 2 :=
            mul_le_mul sixty_four_pi_sq_le_640 hsq_rad (by positivity) (by norm_num)
    calc Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ ^ 2 / L)
      _ = (Real.sqrt ((N_deg : ℝ) * Real.log R) * δ ^ 2) / L := by ring
      _ ≤ (640 * L ^ 2) / L := div_le_div_of_nonneg_right hnum_le hL_pos.le
      _ = 640 * L := by field_simp [hL_pos.ne']
  have hE_le : subarcSieveError N_deg δ α β R ≤ 1350 * L := by
    rw [subarcSieveError_def]
    have h34 : Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ * Real.log (1 / δ) + δ ^ 2 / L) =
        Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) +
          Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ ^ 2 / L) := by ring
    change L * (N_deg : ℝ) * δ + (N_deg : ℝ) * δ ^ 2 * Real.log (1 / δ) +
        Real.sqrt ((N_deg : ℝ) * Real.log R) * (δ * Real.log (1 / δ) + δ ^ 2 / L) ≤ 1350 * L
    linarith only [hterm1, hterm2, hterm3, hterm4, h34, hL_pos]
  have hlog_node : ∀ j ∈ Finset.Icc 1 μ,
      (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) ≤
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ := fun j hj ↦ by
    have hgj := hgood j hj
    have hn_pos : 0 < ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ :=
      norm_pos_iff.mpr (hne j hj)
    have hlog := Real.log_le_log hγ_pos hgj
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]
  have hw_nn : ∀ j ∈ Finset.Icc 1 μ,
      0 ≤ (θExt α β θ μ (j + 1) - θExt α β θ μ (j - 1)) / 2 := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ⟩
    have hle := monotoneOn_θExt hμ hθ hθ1 hθμ (a := j - 1) (b := j + 1)
      ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
    linarith only [hle]
  have hlhs_ge : L * ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1))) ≤
      ∑ j ∈ Finset.Icc 1 μ, ((θExt α β θ μ (j + 1) - θExt α β θ μ (j - 1)) / 2) *
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ := by
    calc L * ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)))
      _ = ∑ j ∈ Finset.Icc 1 μ, ((θExt α β θ μ (j + 1) - θExt α β θ μ (j - 1)) / 2) *
            ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1))) := by
          rw [← Finset.sum_mul, sum_subarcWeight_Icc_one_eq hμ]
      _ ≤ ∑ j ∈ Finset.Icc 1 μ, ((θExt α β θ μ (j + 1) - θExt α β θ μ (j - 1)) / 2) *
            Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hlog_node j hj) (hw_nn j hj)
  have hint_ge : (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) -
        1890000 ≤
      L⁻¹ * ∫ t in α..β, Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
    have hE' : 1400 * subarcSieveError N_deg δ α β R ≤ 1890000 * L := by linarith only [hE_le]
    have hquad' : ∑ j ∈ Finset.Icc 1 μ,
        ((θExt α β θ μ (j + 1) - θExt α β θ μ (j - 1)) / 2) *
          Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ ≤
        (∫ t in α..β, Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖) +
          1890000 * L :=
      hquad.trans (add_le_add le_rfl hE')
    have h1 : L * ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) -
        1890000) ≤
        ∫ t in α..β, Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
      linarith only [hlhs_ge, hquad']
    rw [mul_comm L⁻¹, le_mul_inv_iff₀ hL_pos]
    rw [mul_comm] at h1
    exact h1
  have hlog_N : (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) =
      (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2) + (1 / 2 : ℝ) * Real.log 2 +
        Real.log (Real.sqrt (N : ℝ)) := by
    have hN_eq : (2 : ℝ) ^ (n + 1) = 2 * (N : ℝ) := by
      dsimp [N]; push_cast; ring
    have hsin_pos : 0 < Real.sin (Real.pi / 8) ^ 2 := by
      linarith only [sin_sq_pi_div_eight_ge_one_sixteenth]
    rw [hN_eq, Real.log_mul hsin_pos.ne' (by positivity),
      Real.log_mul (by norm_num) hN_pos.ne', Real.sqrt_eq_rpow,
      Real.log_rpow hN_pos]
    ring
  have hlog_sin : -4 * Real.log 2 ≤ Real.log (Real.sin (Real.pi / 8) ^ 2) := by
    have h1 : Real.log (1 / 16 : ℝ) ≤ Real.log (Real.sin (Real.pi / 8) ^ 2) :=
      Real.log_le_log (by norm_num) sin_sq_pi_div_eight_ge_one_sixteenth
    have h16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith only [h1, h16]
  have hexp_ge : -1890002 + Real.log (Real.sqrt (N : ℝ)) ≤
      L⁻¹ * ∫ t in α..β, Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
    have hlog2_lt : Real.log 2 < 0.7 := by linarith only [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [hint_ge, hlog_N, hlog_sin, hlog2_lt, hlog2_pos]
  rw [arcMahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero n) hαβ]
  calc Real.exp (-1890002) * Real.sqrt (N : ℝ)
    _ = Real.exp (-1890002 + Real.log (Real.sqrt (N : ℝ))) := by
        rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hN_pos)]
    _ ≤ Real.exp (L⁻¹ * ∫ t in α..β,
          Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖) :=
        Real.exp_le_exp.mpr hexp_ge

end Papers.arxiv_1406_2233
