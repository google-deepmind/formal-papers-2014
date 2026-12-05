module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8366.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Analytic, Combinatorial, and Summability Bounds (Appendices B, C, D)

This module proves the deterministic combinatorial, binary-entropy, Stirling, Chernoff, and
two-range union-bound summability inequalities from Appendices B, C, and D and Sections II–III of
Sedaghat, Müller, and Marvasti (`arXiv:1410.8366v1`).

## Main declarations

* `binEntropyBits`: base-`2` binary entropy `h(t) = Real.binEntropy t / Real.log 2` (Eq. (17)).
* `choose_le_two_rpow_binEntropyBits`: Appendix C bound `C(m, r) ≤ 2^(m h(r / m))`
  (Eqs. (16), (88)–(89)).
* `binEntropyBits_add_self_le_small`: small-`t` bound `h(t) + t ≤ -t (log₂ t - log₂(2e))`
  (Eq. (22)).
* `binEntropyBits_add_self_le_log_three`: global maximum `h(t) + t ≤ h(2/3) + 2/3 = log₂ 3`
  (Eq. (29)).
* `centralBinomProb`: central binomial probability `p(j) = C(2j, j) 2^(-2j)` (Eq. (14)).
* `centralBinomProb_succ_div`, `centralBinomProb_le_half`,
  `floor_half_le_floor_mul_one_sub_centralBinomProb`: Appendix B monotonicity and mode bounds
  (Eqs. (85)–(87)).
* `robbins_stirling_bounds`, `centralBinomProb_le_exp_div_pi_sqrt`: Appendix D Robbins–Stirling
  inequalities and `p(j) ≤ e / (π √(2j))` (Eqs. (30), (90)–(91)).
* `binomial_lower_tail_le`: Chernoff lower-tail bound for `Binomial(N, 1 - p)` below `N γ / 4`
  (used in Eqs. (18) and (37)).
* `summable_two_range_union_bound`: unified low/high Hamming-weight summability engine for
  Theorems 1, 2, 3, and 4.
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open Filter Real

/-! ### Elementary logarithm growth helpers -/

/-- Elementary sub-polynomial upper bound `Real.log x ≤ x ^ r / r` for `x > 0` and `r > 0`. -/
theorem log_le_rpow_div {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / r := by
  have hxr : 0 < x ^ r := Real.rpow_pos_of_pos hx r
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos hxr
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr, mul_comm]
  linarith

private theorem linear_log_dom {A B c y : ℝ} (hc : 0 < c)
    (hy1 : 1 ≤ y)
    (hysq : (4 * |A| + 2 * |B|) / c ≤ Real.sqrt y) :
    A * Real.log y + B ≤ c * y := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlogy_le : Real.log y ≤ 2 * Real.sqrt y := by
    have h := log_le_rpow_div hy0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hsy1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy1
  have hsy_pos : 0 < Real.sqrt y := lt_of_lt_of_le zero_lt_one hsy1
  have hmul : 4 * |A| + 2 * |B| ≤ c * Real.sqrt y := by
    have h := (div_le_iff₀ hc).mp hysq
    linarith
  have hmul2 : (4 * |A| + 2 * |B|) * Real.sqrt y ≤ c * y := by
    have h := mul_le_mul_of_nonneg_right hmul hsy_pos.le
    rwa [mul_assoc, Real.mul_self_sqrt hy0.le] at h
  have hA : A * Real.log y ≤ 2 * |A| * Real.sqrt y := by
    calc
      A * Real.log y ≤ |A| * Real.log y :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hlogy_nonneg
      _ ≤ |A| * (2 * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hlogy_le (abs_nonneg A)
      _ = 2 * |A| * Real.sqrt y := by ring
  have hB : B ≤ 2 * |B| * Real.sqrt y := by
    have h1 : B ≤ |B| := le_abs_self B
    have h2 : |B| * 1 ≤ |B| * Real.sqrt y :=
      mul_le_mul_of_nonneg_left hsy1 (abs_nonneg B)
    have h3 : 0 ≤ |B| * Real.sqrt y := by positivity
    linarith
  have hA_nonneg : 0 ≤ |A| * Real.sqrt y := by positivity
  linarith

private theorem log_cube_dom {C x : ℝ} (hx1 : 1 ≤ x)
    (hx_big : 216 * max 1 C ≤ Real.sqrt x) :
    C * (Real.log x) ^ 3 ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
    have h := log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 6)
    linarith
  have hcube : (Real.log x) ^ 3 ≤ 216 * Real.sqrt x := by
    have hp := pow_le_pow_left₀ hlog_nonneg hlog_le 3
    have hrp : (6 * x ^ (1 / 6 : ℝ)) ^ 3 = 216 * Real.sqrt x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hx0.le]
      norm_num
      rw [Real.sqrt_eq_rpow]
    linarith
  have hC_le : C ≤ max 1 C := le_max_right 1 C
  have hmax_pos : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left 1 C)
  rcases le_or_gt C 0 with hC0 | hC_pos
  · have hnonpos : C * (Real.log x) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (pow_nonneg hlog_nonneg 3)
    linarith
  · calc
      C * (Real.log x) ^ 3 ≤ (max 1 C) * (Real.log x) ^ 3 :=
        mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlog_nonneg 3)
      _ ≤ (max 1 C) * (216 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hcube hmax_pos
      _ = (216 * max 1 C) * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hx_big (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx0.le

/-! ### Base-2 binary entropy and Appendix C bounds -/

/-- Binary entropy in bits `h(t) = -t log₂ t - (1 - t) log₂(1 - t)` (Eq. (17)). -/
noncomputable def binEntropyBits (t : ℝ) : ℝ :=
  Real.binEntropy t / Real.log 2

theorem binEntropyBits_def (t : ℝ) :
    binEntropyBits t = Real.binEntropy t / Real.log 2 := rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [binEntropyBits, Real.binEntropy_two_inv, div_self hlog2]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  rw [one_div, binEntropyBits_two_inv]

theorem binEntropyBits_one_sub (t : ℝ) : binEntropyBits (1 - t) = binEntropyBits t := by
  simp [binEntropyBits, Real.binEntropy_one_sub]

theorem binEntropyBits_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ binEntropyBits t :=
  div_nonneg (Real.binEntropy_nonneg ht0 ht1) (Real.log_nonneg (by norm_num))

theorem binEntropyBits_lt_one_of_ne_half {t : ℝ} (ht : t ≠ 1 / 2) :
    binEntropyBits t < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_lt_one hlog2, Real.binEntropy_lt_log_two]
  simpa [one_div] using ht

theorem binEntropyBits_eq_formula {t : ℝ} :
    binEntropyBits t =
      (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  ring

/-- Appendix C (Eqs. (16), (88)–(89)): `C(m, r) ≤ 2^(m h(r / m))` for `0 ≤ r ≤ m`. -/
theorem choose_le_two_rpow_binEntropyBits {m r : ℕ} (hr : r ≤ m) :
    (m.choose r : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropyBits ((r : ℝ) / (m : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
  · simp
  rcases eq_or_lt_of_le hr with rfl | hrm
  · have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    simp [div_self hr_ne]
  have hm_pos : 0 < m := lt_trans hr_pos hrm
  let q : ℝ := (r : ℝ) / (m : ℝ)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hrm)
  have h1q0 : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : (m.choose r : ℝ) * q ^ r * (1 - q) ^ (m - r) ≤ 1 := by
    have h1 : (q + (1 - q)) ^ m = 1 := by ring
    rw [add_pow] at h1
    have hmem : r ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    have hle := Finset.single_le_sum
      (f := fun k ↦ q ^ k * (1 - q) ^ (m - k) * (m.choose k : ℝ))
      (fun k _ ↦ by positivity) hmem
    linarith
  have hpow_pos : 0 < q ^ r * (1 - q) ^ (m - r) := by positivity
  have hle : (m.choose r : ℝ) ≤ (q ^ r * (1 - q) ^ (m - r))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpow_pos]
    simpa [mul_assoc] using hsum
  refine hle.trans (le_of_eq ?_)
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropyBits_eq_formula]
  have hexp :
      Real.log 2 * ((m : ℝ) * ((-q * Real.log q - (1 - q) * Real.log (1 - q)) / Real.log 2)) =
        -(Real.log q * (r : ℝ)) + -(Real.log (1 - q) * ((m - r : ℕ) : ℝ)) := by
    have hsub : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [hsub]
    dsimp [q]
    field_simp [hlog2, hm_ne]
    ring
  rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_neg,
    ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos h1q0,
    Real.rpow_natCast, Real.rpow_natCast, mul_inv]

/-- Weighted binomial bound `C(K, j) 2^j ≤ 2^(K (h(j / K) + j / K))`. -/
theorem choose_mul_two_pow_le_two_rpow {K j : ℕ} (hj : j ≤ K) :
    (K.choose j : ℝ) * (2 : ℝ) ^ j ≤
      (2 : ℝ) ^ ((K : ℝ) * (binEntropyBits ((j : ℝ) / (K : ℝ)) + (j : ℝ) / (K : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
  · interval_cases j
    simp
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
  have h1 := choose_le_two_rpow_binEntropyBits hj
  have hmul :
      (K.choose j : ℝ) * (2 : ℝ) ^ j ≤
        (2 : ℝ) ^ ((K : ℝ) * binEntropyBits ((j : ℝ) / (K : ℝ))) * (2 : ℝ) ^ (j : ℝ) := by
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine hmul.trans (le_of_eq ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  field_simp [hK_ne]

/-- Elementary combinatorial bound `C(K, j) 2^j ≤ 3^K`. -/
theorem choose_mul_two_pow_le_three_pow {K j : ℕ} (hj : j ≤ K) :
    (K.choose j : ℝ) * (2 : ℝ) ^ j ≤ (3 : ℝ) ^ K := by
  have h1 : ((2 : ℝ) + 1) ^ K = (3 : ℝ) ^ K := by norm_num
  rw [← h1, add_pow]
  have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle := Finset.single_le_sum
    (f := fun m ↦ (2 : ℝ) ^ m * (1 : ℝ) ^ (K - m) * (K.choose m : ℝ))
    (fun m _ ↦ by positivity) hmem
  simpa [mul_comm] using hle

/-- Eq. (22): `h(t) + t ≤ -t (log₂ t - log₂(2e))` for `t ∈ (0, 1]`. -/
theorem binEntropyBits_add_self_le_small {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    binEntropyBits t + t ≤
      -t * (Real.log t / Real.log 2 - Real.log (2 * Real.exp 1) / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2e : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [binEntropyBits_one, zero_add, Real.log_one, zero_div, zero_sub, hlog2e]
    rw [neg_one_mul, neg_neg, add_div, div_self hlog2_pos.ne']
    have hpos : 0 ≤ 1 / Real.log 2 := by positivity
    linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  have hterm : -t ≤ (1 - t) * Real.log (1 - t) := by
    have hlog_inv : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
      simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    have hmul : (1 - t) * (-Real.log (1 - t)) ≤ (1 - t) * ((1 - t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog_inv h1t.le
    have hrhs : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      rw [mul_sub, mul_inv_cancel₀ h1t.ne', mul_one]
      ring
    have hlhs : (1 - t) * (-Real.log (1 - t)) = -((1 - t) * Real.log (1 - t)) := by ring
    linarith
  rw [binEntropyBits_eq_formula, hlog2e, div_add' _ _ _ hlog2_pos.ne']
  have hnum :
      (-t * Real.log t - (1 - t) * Real.log (1 - t) + t * Real.log 2) / Real.log 2 ≤
        (-t * Real.log t + t + t * Real.log 2) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2_pos.le
    linarith
  refine hnum.trans (le_of_eq ?_)
  field_simp [hlog2_pos.ne']
  ring

/-- Monotonicity of `-t * (log t - log(2e))` on `(0, 1]` (used in Eq. (23)). -/
theorem small_entropy_rhs_mono {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    -s * (Real.log s - Real.log (2 * Real.exp 1)) ≤
      -t * (Real.log t - Real.log (2 * Real.exp 1)) := by
  have hts_pos : 0 < t / s := div_pos (lt_of_lt_of_le hs0 hst) hs0
  have hlog_ts : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos hts_pos
  rw [Real.log_div (lt_of_lt_of_le hs0 hst).ne' hs0.ne'] at hlog_ts
  have hmul : s * (Real.log t - Real.log s) ≤ t - s := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ts hs0.le
    have h2 : s * (t / s - 1) = t - s := by
      field_simp [hs0.ne']
    linarith
  have hlog2e : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hs0 hst).le ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlog2e]
  have hprod : (t - s) * (Real.log t - Real.log 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) (by linarith)
  nlinarith

/-- Eq. (29): `h(2/3) + 2/3 = log₂ 3`. -/
theorem binEntropyBits_two_thirds_add_eq :
    binEntropyBits (2 / 3) + 2 / 3 = Real.log 3 / Real.log 2 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [binEntropyBits_eq_formula]
  have h1 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  field_simp [hlog2]
  ring

/-- Eq. (29): `h(t) + t ≤ log₂ 3` for all `t ∈ [0, 1]`. -/
theorem binEntropyBits_add_self_le_log_three {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binEntropyBits t + t ≤ Real.log 3 / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp only [binEntropyBits_zero, zero_add]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [binEntropyBits_one, zero_add, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  have hu1 : Real.log (2 / (3 * t)) ≤ 2 / (3 * t) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hu2 : Real.log (1 / (3 * (1 - t))) ≤ 1 / (3 * (1 - t)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : t * Real.log (2 / (3 * t)) ≤ 2 / 3 - t := by
    have h := mul_le_mul_of_nonneg_left hu1 ht0'.le
    have hr : t * (2 / (3 * t) - 1) = 2 / 3 - t := by
      field_simp [ht0'.ne']
    linarith
  have hm2 : (1 - t) * Real.log (1 / (3 * (1 - t))) ≤ 1 / 3 - (1 - t) := by
    have h := mul_le_mul_of_nonneg_left hu2 h1t.le
    have hr : (1 - t) * (1 / (3 * (1 - t)) - 1) = 1 / 3 - (1 - t) := by
      field_simp [h1t.ne']
    linarith
  rw [Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by norm_num) ht0'.ne'] at hm1
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by norm_num) h1t.ne'] at hm2
  rw [binEntropyBits_eq_formula, div_add' _ _ _ hlog2_pos.ne',
    div_le_div_iff_of_pos_right hlog2_pos]
  linarith

/-! ### Central binomial probability `p(j)` and Appendices B & D -/

/-- Central binomial probability `p(j) = C(2j, j) 2^(-2j)` (Eq. (14)). -/
noncomputable def centralBinomProb (j : ℕ) : ℝ :=
  ((2 * j).choose j : ℝ) / (2 : ℝ) ^ (2 * j)

theorem centralBinomProb_def (j : ℕ) :
    centralBinomProb j = ((2 * j).choose j : ℝ) / (2 : ℝ) ^ (2 * j) := rfl

@[simp]
theorem centralBinomProb_zero : centralBinomProb 0 = 1 := by
  simp [centralBinomProb]

@[simp]
theorem centralBinomProb_one : centralBinomProb 1 = 1 / 2 := by
  norm_num [centralBinomProb]

theorem centralBinomProb_pos (j : ℕ) : 0 < centralBinomProb j := by
  rw [centralBinomProb]
  have hch : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
  positivity

/-- Appendix B (Eq. (85)): `p(j + 1) / p(j) = (2j + 1) / (2j + 2)`. -/
theorem centralBinomProb_succ_div (j : ℕ) :
    centralBinomProb (j + 1) / centralBinomProb j =
      (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2) := by
  have hnat : (j + 1) * (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
    simpa [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ j
  have hreal :
      ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
        2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
    exact_mod_cast hnat
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2j2 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hch : ((2 * j).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ 2 * j)).ne'
  have hpow : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
  have hpow_succ : (2 : ℝ) ^ (2 * (j + 1)) = 4 * (2 : ℝ) ^ (2 * j) := by
    rw [Nat.mul_add, pow_add]
    norm_num
    ring
  rw [centralBinomProb, centralBinomProb, hpow_succ]
  field_simp [hj1, h2j2, hch, hpow]
  linarith

theorem strictAnti_centralBinomProb : StrictAnti centralBinomProb := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  have hp : 0 < centralBinomProb j := centralBinomProb_pos j
  rw [← div_lt_one hp, centralBinomProb_succ_div]
  rw [div_lt_one (by positivity)]
  linarith

/-- Appendix B (Eq. (86)): `p(j) ≤ 1 / 2` for all `j ≥ 1`. -/
theorem centralBinomProb_le_half {j : ℕ} (hj : 1 ≤ j) :
    centralBinomProb j ≤ 1 / 2 := by
  rw [← centralBinomProb_one]
  exact strictAnti_centralBinomProb.antitone hj

/-- Appendix B (Eq. (87)): `⌊N / 2⌋₊ ≤ ⌊N (1 - p(j))⌋₊` for all `j ≥ 1`. -/
theorem floor_half_le_floor_mul_one_sub_centralBinomProb (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ⌊(N : ℝ) / 2⌋₊ ≤ ⌊(N : ℝ) * (1 - centralBinomProb j)⌋₊ := by
  apply Nat.floor_mono
  have hp := centralBinomProb_le_half hj
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Appendix D (Eq. (90), Robbins–Stirling inequalities):
`√(2π) n^(n + 1/2) e^(-n) ≤ n! ≤ e n^(n + 1/2) e^(-n)` for all `n ≥ 1`. -/
theorem robbins_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) ≤
        (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤
        Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hident :
      Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n =
        (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      Real.exp_neg, mul_div_assoc', div_eq_mul_inv, ← Real.rpow_add hn_pos]
    ring_nf
  constructor
  · have hlow := Stirling.le_factorial_stirling n
    have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by positivity) (n : ℝ)
    rw [hsq, mul_assoc, hident, ← mul_assoc] at hlow
    exact hlow
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hant : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hant
    have hden_pos :
        0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      positivity
    rw [div_le_iff₀ hden_pos] at hant
    have hsq2 :
        Real.exp 1 / Real.sqrt 2 *
            (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
          Real.exp 1 * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2]
    rw [hsq2, hident, ← mul_assoc] at hant
    exact hant

/-- Appendix D (Eqs. (30), (91)): `p(j) ≤ e / (π √(2j))` for all `j ≥ 1`. -/
theorem centralBinomProb_le_exp_div_pi_sqrt {j : ℕ} (hj : 1 ≤ j) :
    centralBinomProb j ≤ Real.exp 1 / (Real.pi * Real.sqrt (2 * (j : ℝ))) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have h2j : 1 ≤ 2 * j := by omega
  have h_upper := (robbins_stirling_bounds h2j).2
  have h_lower := (robbins_stirling_bounds hj).1
  have hfact :
      ((2 * j).choose j : ℝ) = ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at hnat
    have hreal :
        ((2 * j).choose j : ℝ) * (j.factorial : ℝ) * (j.factorial : ℝ) =
          ((2 * j).factorial : ℝ) := by
      exact_mod_cast hnat
    have hfnz : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfnz]
    linarith
  have hsq_lower :
      2 * Real.pi * (j : ℝ) ^ (2 * (j : ℝ) + 1) * Real.exp (-2 * (j : ℝ)) ≤
        (j.factorial : ℝ) ^ 2 := by
    have hposL :
        0 ≤ Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ)) := by
      positivity
    have hsq := mul_self_le_mul_self hposL h_lower
    have h1 :
        (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
            (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) =
          2 * Real.pi * (j : ℝ) ^ (2 * (j : ℝ) + 1) * Real.exp (-2 * (j : ℝ)) := by
      have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hrp :
          (j : ℝ) ^ ((j : ℝ) + 1 / 2) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) =
            (j : ℝ) ^ (2 * (j : ℝ) + 1) := by
        rw [← Real.rpow_add hj_pos]
        ring_nf
      have hex : Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) = Real.exp (-2 * (j : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) *
            (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(j : ℝ))) =
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              ((j : ℝ) ^ ((j : ℝ) + 1 / 2) * (j : ℝ) ^ ((j : ℝ) + 1 / 2)) *
              (Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ))) := by ring
        _ = 2 * Real.pi * (j : ℝ) ^ (2 * (j : ℝ) + 1) * Real.exp (-2 * (j : ℝ)) := by
          rw [hpi, hrp, hex]
    rw [h1] at hsq
    simpa [sq] using hsq
  rw [centralBinomProb, hfact, div_div]
  have hden_pos :
      0 < (2 * Real.pi * (j : ℝ) ^ (2 * (j : ℝ) + 1) * Real.exp (-2 * (j : ℝ))) *
        (2 : ℝ) ^ (2 * j) := by
    positivity
  have hfrac :
      ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * j)) ≤
        (Real.exp 1 * ((2 * j : ℕ) : ℝ) ^ (((2 * j : ℕ) : ℝ) + 1 / 2) *
            Real.exp (-((2 * j : ℕ) : ℝ))) /
          ((2 * Real.pi * (j : ℝ) ^ (2 * (j : ℝ) + 1) * Real.exp (-2 * (j : ℝ))) *
            (2 : ℝ) ^ (2 * j)) := by
    refine div_le_div₀ (by positivity) h_upper hden_pos ?_
    exact mul_le_mul_of_nonneg_right hsq_lower (by positivity)
  refine hfrac.trans (le_of_eq ?_)
  push_cast
  have h2j_rpow :
      (2 * (j : ℝ)) ^ (2 * (j : ℝ) + 1 / 2) =
        (2 : ℝ) ^ (2 * j) * Real.sqrt 2 *
          ((j : ℝ) ^ (2 * (j : ℝ) + 1) / Real.sqrt (j : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hj_pos.le]
    have h2 :
        (2 : ℝ) ^ (2 * (j : ℝ) + 1 / 2) = (2 : ℝ) ^ (2 * j) * Real.sqrt 2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
      congr 1
      exact_mod_cast Real.rpow_natCast (2 : ℝ) (2 * j)
    have hjr :
        (j : ℝ) ^ (2 * (j : ℝ) + 1 / 2) =
          (j : ℝ) ^ (2 * (j : ℝ) + 1) / Real.sqrt (j : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hj_pos]
      ring_nf
    rw [h2, hjr]
  rw [h2j_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsj : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
  have hjpow : (j : ℝ) ^ (2 * (j : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
  have hexp_nz : Real.exp (-2 * (j : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have h2pow : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
  have hpi_nz : Real.pi ≠ 0 := Real.pi_ne_zero
  have hneg2 : -(2 * (j : ℝ)) = -2 * (j : ℝ) := by ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hneg2]
  field_simp [hs2, hsj, hjpow, hexp_nz, h2pow, hpi_nz]
  exact hsq2

/-- Uniform central-binomial bound `p(j) ≤ 1 / √(2j + 1)` for all `j : ℕ`. -/
theorem centralBinomProb_le_inv_sqrt_two_mul_add_one (j : ℕ) :
    centralBinomProb j ≤ 1 / Real.sqrt (2 * (j : ℝ) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp_pos : 0 < centralBinomProb j := centralBinomProb_pos j
    have hrec :
        centralBinomProb (j + 1) =
          centralBinomProb j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) := by
      rw [← centralBinomProb_succ_div, mul_div_cancel₀ _ hp_pos.ne']
    rw [hrec]
    have hmul :
        centralBinomProb j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) ≤
          (1 / Real.sqrt (2 * (j : ℝ) + 1)) * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    refine hmul.trans ?_
    have h1 : 0 < 2 * (j : ℝ) + 1 := by positivity
    have h2 : 0 < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
    have h3 : 0 < 2 * (j : ℝ) + 2 := by positivity
    rw [one_div_mul_eq_div, div_div,
      div_le_div_iff₀ (mul_pos h3 (Real.sqrt_pos.mpr h1)) (Real.sqrt_pos.mpr h2), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    push_cast
    nlinarith

/-- Uniform point bound `C(m, k) / 2^m ≤ 1 / √(m + 1)` for all `m, k : ℕ`
(used in the combinatorial Littlewood–Offord proof of Alishahi et al. Lemma 3). -/
theorem choose_div_two_pow_le_inv_sqrt_succ (m k : ℕ) :
    (m.choose k : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hmid : (m.choose k : ℝ) ≤ (m.choose (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k m
  have hle1 : (m.choose k : ℝ) / (2 : ℝ) ^ m ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right hmid (by positivity)
  refine hle1.trans ?_
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hm2 : 2 * j / 2 = j := by omega
    rw [hm2]
    push_cast
    exact centralBinomProb_le_inv_sqrt_two_mul_add_one j
  · have hm2 : (2 * j + 1) / 2 = j := by omega
    rw [hm2]
    have hpascal : 2 * (2 * j + 1).choose j = (2 * (j + 1)).choose (j + 1) := by
      have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
        have hcs := Nat.choose_symm (by omega : j + 1 ≤ 2 * j + 1)
        have hsub : 2 * j + 1 - (j + 1) = j := by omega
        rw [hsub] at hcs
        exact hcs.symm
      have hp : (2 * (j + 1)).choose (j + 1) =
          (2 * j + 1).choose j + (2 * j + 1).choose (j + 1) := by
        simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * j + 1) j
      omega
    have hreal : 2 * ((2 * j + 1).choose j : ℝ) = ((2 * (j + 1)).choose (j + 1) : ℝ) := by
      exact_mod_cast hpascal
    have heq :
        ((2 * j + 1).choose j : ℝ) / (2 : ℝ) ^ (2 * j + 1) = centralBinomProb (j + 1) := by
      rw [centralBinomProb]
      have hp2 : (2 : ℝ) ^ (2 * (j + 1)) = 2 * (2 : ℝ) ^ (2 * j + 1) := by
        have hex : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [hex, pow_succ]
        ring
      rw [hp2, ← hreal]
      have hpow : (2 : ℝ) ^ (2 * j + 1) ≠ 0 := by positivity
      field_simp [hpow]
    rw [heq]
    refine (centralBinomProb_le_inv_sqrt_two_mul_add_one (j + 1)).trans ?_
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    push_cast
    linarith

/-! ### Binomial lower-tail Chernoff bound and `x^(4 - γ) (1 - x)^γ` bound -/

/-- Monotonicity bound `x^(4 - γ) (1 - x)^γ ≤ 2^(-4)` on `[0, 1/2]` for `γ ∈ (0, 1]`
(used in Eqs. (24) and (42)). -/
theorem rpow_four_sub_mul_one_sub_rpow_le {x γ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    x ^ (4 - γ) * (1 - x) ^ γ ≤ (1 / 16 : ℝ) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · rw [Real.zero_rpow (by linarith)]
    norm_num
  have h1x : 0 < 1 - x := by linarith
  have hlog1 : (4 - γ) * Real.log (2 * x) ≤ (4 - γ) * (2 * x - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have hlog2 : γ * Real.log (2 * (1 - x)) ≤ γ * (2 * (1 - x) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hγ0.le
  have hsum : (4 - γ) * Real.log (2 * x) + γ * Real.log (2 * (1 - x)) ≤ 0 := by
    have hprod : (4 - 2 * γ) * (2 * x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hexp := Real.exp_le_one_iff.mpr hsum
  rw [Real.exp_add, mul_comm (4 - γ), mul_comm γ,
    ← Real.rpow_def_of_pos (by positivity : 0 < 2 * x),
    ← Real.rpow_def_of_pos (by positivity : 0 < 2 * (1 - x)),
    Real.mul_rpow (by norm_num) hx0'.le,
    Real.mul_rpow (by norm_num) h1x.le] at hexp
  have h16 : (2 : ℝ) ^ (4 - γ) * (2 : ℝ) ^ γ = 16 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h4 : 4 - γ + γ = (4 : ℝ) := by ring
    rw [h4]
    norm_num
  have hrew :
      (2 : ℝ) ^ (4 - γ) * x ^ (4 - γ) * ((2 : ℝ) ^ γ * (1 - x) ^ γ) =
        16 * (x ^ (4 - γ) * (1 - x) ^ γ) := by
    calc
      (2 : ℝ) ^ (4 - γ) * x ^ (4 - γ) * ((2 : ℝ) ^ γ * (1 - x) ^ γ) =
          ((2 : ℝ) ^ (4 - γ) * (2 : ℝ) ^ γ) * (x ^ (4 - γ) * (1 - x) ^ γ) := by ring
      _ = 16 * (x ^ (4 - γ) * (1 - x) ^ γ) := by rw [h16]
  rw [hrew] at hexp
  linarith

/-- Chernoff lower-tail bound for `Binomial(N, 1 - p)` below `N γ / 4` when `p ∈ (0, 1/2]`
and `γ ∈ (0, 1]` (used in Eqs. (18) and (37)). -/
theorem binomial_lower_tail_le (N : ℕ) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
        (N.choose i : ℝ) * p ^ (N - i) * (1 - p) ^ i) ≤
      ((2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * p ^ (4 - γ) * (1 - p) ^ γ) ^
        ((N : ℝ) / 4) := by
  let θ : ℝ := γ / 4
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ14 : θ ≤ 1 / 4 := by dsimp [θ]; linarith
  have h1θ : 0 < 1 - θ := by linarith
  have h1p : 0 < 1 - p := by linarith
  let t : ℝ := θ * p / ((1 - θ) * (1 - p))
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    nlinarith
  have hterm :
      ∀ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
        (N.choose i : ℝ) * p ^ (N - i) * (1 - p) ^ i ≤
          t ^ (-(N : ℝ) * θ) * (((1 - p) * t) ^ i * p ^ (N - i) * (N.choose i : ℝ)) := by
    intro i hi
    have hlt : (i : ℝ) < (N : ℝ) * θ := by
      simpa [θ, mul_div_assoc] using (Finset.mem_filter.mp hi).2
    have hind : 1 ≤ t ^ ((i : ℝ) - (N : ℝ) * θ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
    have hrpow :
        t ^ ((i : ℝ) - (N : ℝ) * θ) = t ^ (-(N : ℝ) * θ) * t ^ i := by
      have hsub : (i : ℝ) - (N : ℝ) * θ = -(N : ℝ) * θ + (i : ℝ) := by ring
      rw [hsub, Real.rpow_add ht0, Real.rpow_natCast]
    rw [hrpow] at hind
    have hbase : 0 ≤ (N.choose i : ℝ) * p ^ (N - i) * (1 - p) ^ i := by positivity
    have hmul := mul_le_mul_of_nonneg_left hind hbase
    rw [mul_one] at hmul
    refine hmul.trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  have hsum1 :
      (∑ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
          (N.choose i : ℝ) * p ^ (N - i) * (1 - p) ^ i) ≤
        ∑ i ∈ Finset.range (N + 1),
          t ^ (-(N : ℝ) * θ) * (((1 - p) * t) ^ i * p ^ (N - i) * (N.choose i : ℝ)) := by
    calc
      (∑ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
          (N.choose i : ℝ) * p ^ (N - i) * (1 - p) ^ i) ≤
          ∑ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
            t ^ (-(N : ℝ) * θ) * (((1 - p) * t) ^ i * p ^ (N - i) * (N.choose i : ℝ)) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (N + 1),
            t ^ (-(N : ℝ) * θ) * (((1 - p) * t) ^ i * p ^ (N - i) * (N.choose i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  rw [← Finset.mul_sum, ← add_pow] at hsum1
  have hpt : (1 - p) * t + p = p / (1 - θ) := by
    dsimp [t]
    field_simp [h1θ.ne', h1p.ne']
    ring
  rw [hpt] at hsum1
  refine hsum1.trans (le_of_eq ?_)
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlhs_pos : 0 < t ^ (-(N : ℝ) * θ) * (p / (1 - θ)) ^ N := by positivity
  have hrhs_pos :
      0 < ((2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * p ^ (4 - γ) * (1 - p) ^ γ) ^
        ((N : ℝ) / 4) := by positivity
  rw [← Real.log_injOn_pos (Set.mem_Ioi.mpr hlhs_pos) (Set.mem_Ioi.mpr hrhs_pos)]
  have hb_pos : 0 < (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * p ^ (4 - γ) * (1 - p) ^ γ := by
    positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ht0, Real.log_pow,
    Real.log_div hp0.ne' h1θ.ne', Real.log_rpow hb_pos,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hp0, Real.log_rpow h1p]
  have hlt :
      Real.log t = Real.log θ + Real.log p - Real.log (1 - θ) - Real.log (1 - p) := by
    dsimp [t]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hθ0.ne' hp0.ne',
      Real.log_mul h1θ.ne' h1p.ne']
    ring
  rw [hlt, show γ / 4 = θ from rfl, binEntropyBits_eq_formula]
  have h4 : 4 - γ = 4 * (1 - θ) := by dsimp [θ]; ring
  have hγ : γ = 4 * θ := by dsimp [θ]; ring
  rw [h4, hγ]
  field_simp [hlog2]
  ring

/-! ### Master two-range union-bound summability theorem -/

private theorem mul_exp_neg_three_log {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * Real.exp (-3 * Real.log K) = ((K : ℝ) ^ (2 : ℝ))⁻¹ := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [show -3 * Real.log K = -(Real.log K * 3) by ring, Real.exp_neg,
    ← Real.rpow_def_of_pos hK_pos, show (3 : ℝ) = 1 + 2 by norm_num,
    Real.rpow_add hK_pos, Real.rpow_one, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hK_pos.ne', one_mul]

private theorem low_weight_term_le {K NK m : ℕ} {B ρ₂ r₂ δ₂ ζ₀ α C₂ : ℝ}
    (hK : 9 ≤ K) (hB : 0 ≤ B) (hC₂ : 0 < C₂)
    (hρ₂0 : 0 ≤ ρ₂) (hr₂_pos : 0 < r₂) (hρ₂_le : ρ₂ ≤ r₂)
    (hδ₂_eq : δ₂ = -Real.log r₂) (hζ₀ : 0 < ζ₀)
    (hlogK2 : 2 ≤ Real.log K)
    (hKlog3 : (K : ℝ) * Real.log 3 ≤ ζ₀ * (NK : ℝ) * Real.log K)
    (hdom1 : 2 * Real.log (Real.log K) + Real.log (2 * Real.exp 1) ≤
      (δ₂ * Real.log 3 / (2 * ζ₀)) * Real.log K)
    (hδ₂N : 3 * Real.log K ≤ (δ₂ / 2) * (NK : ℝ))
    (hmK : m ≤ K) (hm_pos_nat : 1 ≤ m)
    (hmLow : (m : ℝ) ≤ (K : ℝ) / (Real.log K) ^ 2) :
    (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
        min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
      B * Real.exp (-3 * Real.log K) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log K := by linarith
  have hδ₂ : 0 < δ₂ := by
    have hpos : 0 < 3 * Real.log K := by positivity
    have hNnn : (0 : ℝ) ≤ NK := Nat.cast_nonneg NK
    nlinarith
  let s : ℝ := (m : ℝ) / (K : ℝ)
  let t : ℝ := 1 / (Real.log K) ^ 2
  have hs0 : 0 < s := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
    exact div_pos hm_pos hK_pos
  have hst : s ≤ t := by
    dsimp [s, t]
    rw [div_le_iff₀ hK_pos]
    have heq : 1 / (Real.log K) ^ 2 * (K : ℝ) = (K : ℝ) / (Real.log K) ^ 2 := by ring
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    nlinarith
  have hch_exp :
      (K.choose m : ℝ) * (2 : ℝ) ^ m ≤
        Real.exp ((K : ℝ) * (-t * (Real.log t - Real.log (2 * Real.exp 1)))) := by
    have h1 := choose_mul_two_pow_le_two_rpow hmK
    have h2 := binEntropyBits_add_self_le_small hs0 (hst.trans ht1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 :
        (2 : ℝ) ^ ((K : ℝ) * (binEntropyBits s + s)) ≤
          (2 : ℝ) ^ ((K : ℝ) * (-s * (Real.log s / Real.log 2 -
            Real.log (2 * Real.exp 1) / Real.log 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left h2 hK_pos.le)
    refine (h1.trans h3).trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hrew :
        Real.log 2 * ((K : ℝ) * (-s * (Real.log s / Real.log 2 -
            Real.log (2 * Real.exp 1) / Real.log 2))) =
          (K : ℝ) * (-s * (Real.log s - Real.log (2 * Real.exp 1))) := by
      field_simp [hlog2_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (small_entropy_rhs_mono hs0 hst ht1) hK_pos.le
  have ht_eval :
      (K : ℝ) * (-t * (Real.log t - Real.log (2 * Real.exp 1))) =
        (K : ℝ) * (2 * Real.log (Real.log K) + Real.log (2 * Real.exp 1)) /
          (Real.log K) ^ 2 := by
    have hlogt : Real.log t = -2 * Real.log (Real.log K) := by
      dsimp [t]
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
      ring
    rw [hlogt]
    dsimp [t]
    ring
  have hexp_half :
      (K : ℝ) * (-t * (Real.log t - Real.log (2 * Real.exp 1))) ≤
        (δ₂ / 2) * (NK : ℝ) := by
    rw [ht_eval]
    have h1 :
        (K : ℝ) * (2 * Real.log (Real.log K) + Real.log (2 * Real.exp 1)) /
            (Real.log K) ^ 2 ≤
          (K : ℝ) * ((δ₂ * Real.log 3 / (2 * ζ₀)) * Real.log K) / (Real.log K) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hdom1 hK_pos.le
    have h2 :
        (K : ℝ) * ((δ₂ * Real.log 3 / (2 * ζ₀)) * Real.log K) / (Real.log K) ^ 2 =
          (δ₂ / 2) * ((K : ℝ) * Real.log 3 / (ζ₀ * Real.log K)) := by
      field_simp [hlogK_pos.ne', hζ₀.ne']
    have h3 : (K : ℝ) * Real.log 3 / (ζ₀ * Real.log K) ≤ (NK : ℝ) := by
      rw [div_le_iff₀ (mul_pos hζ₀ hlogK_pos)]
      linarith
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  have hmin_r2 :
      min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
        Real.exp (-δ₂ * (NK : ℝ)) := by
    calc
      min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤ ρ₂ ^ NK := min_le_left _ _
      _ ≤ r₂ ^ NK := pow_le_pow_left₀ hρ₂0 hρ₂_le NK
      _ = Real.exp (-δ₂ * (NK : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr₂_pos, hδ₂_eq]
        ring_nf
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmin_nn : 0 ≤ min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) :=
    le_min (pow_nonneg hρ₂0 _) (pow_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hm_nn _)) _)
  calc
    (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
        min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
        Real.exp ((δ₂ / 2) * (NK : ℝ)) * B * Real.exp (-δ₂ * (NK : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right
        (hch_exp.trans (Real.exp_le_exp.mpr hexp_half)) hB
      exact mul_le_mul ha hmin_r2 hmin_nn (by positivity)
    _ = B * Real.exp (-(δ₂ / 2) * (NK : ℝ)) := by
      rw [mul_right_comm _ B _, ← Real.exp_add]
      ring_nf
    _ ≤ B * Real.exp (-3 * Real.log K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB

private theorem high_weight_term_le {K NK m : ℕ} {B ρ₂ ζ₀ α ε C₂ : ℝ}
    (hK : 9 ≤ K) (hB : 0 ≤ B) (hρ₂0 : 0 ≤ ρ₂) (hC₂ : 0 < C₂)
    (hα : 0 < α) (hε_eq : ε = (α / 2 - ζ₀) / 2)
    (hlogK2 : 2 ≤ Real.log K)
    (hεN : 3 ≤ ε * (NK : ℝ))
    (hKlog3 : (K : ℝ) * Real.log 3 ≤ ζ₀ * (NK : ℝ) * Real.log K)
    (hdom2 : α * Real.log (Real.log K) + Real.log C₂ ≤ ε * Real.log K)
    (hmK : m ≤ K) (hm_pos_nat : 1 ≤ m)
    (hmHigh : (K : ℝ) / (Real.log K) ^ 2 < (m : ℝ)) :
    (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
        min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
      B * Real.exp (-3 * Real.log K) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
  have hNK_nn : (0 : ℝ) ≤ NK := Nat.cast_nonneg NK
  have hlogK_pos : 0 < Real.log K := by linarith
  have h3pow : (K.choose m : ℝ) * (2 : ℝ) ^ m ≤ Real.exp (ζ₀ * (NK : ℝ) * Real.log K) := by
    calc
      (K.choose m : ℝ) * (2 : ℝ) ^ m ≤ (3 : ℝ) ^ K := choose_mul_two_pow_le_three_pow hmK
      _ = Real.exp ((K : ℝ) * Real.log 3) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
      _ ≤ Real.exp (ζ₀ * (NK : ℝ) * Real.log K) := Real.exp_le_exp.mpr hKlog3
  have hrpow_m :
      (m : ℝ) ^ (-(α / 2)) ≤ ((K : ℝ) / (Real.log K) ^ 2) ^ (-(α / 2)) := by
    rw [Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hmHigh.le (by positivity))
  have hmin_high :
      min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
        Real.exp ((NK : ℝ) * (-(α / 2) * Real.log K + ε * Real.log K)) := by
    calc
      min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
          (C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK := min_le_right _ _
      _ ≤ (C₂ * ((K : ℝ) / (Real.log K) ^ 2) ^ (-(α / 2))) ^ NK := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left hrpow_m hC₂.le
      _ = Real.exp ((NK : ℝ) * (Real.log C₂ - (α / 2) * Real.log K +
          α * Real.log (Real.log K))) := by
        have hbase_pos : 0 < C₂ * ((K : ℝ) / (Real.log K) ^ 2) ^ (-(α / 2)) := by positivity
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos,
          Real.log_mul hC₂.ne' (by positivity),
          Real.log_rpow (by positivity : 0 < (K : ℝ) / (Real.log K) ^ 2),
          Real.log_div hK_pos.ne' (by positivity), Real.log_pow]
        push_cast
        ring_nf
      _ ≤ Real.exp ((NK : ℝ) * (-(α / 2) * Real.log K + ε * Real.log K)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (by linarith) hNK_nn
  have hmin_nn : 0 ≤ min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) :=
    le_min (pow_nonneg hρ₂0 _) (pow_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hm_pos.le _)) _)
  calc
    (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
        min (ρ₂ ^ NK) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ NK) ≤
        Real.exp (ζ₀ * (NK : ℝ) * Real.log K) * B *
          Real.exp ((NK : ℝ) * (-(α / 2) * Real.log K + ε * Real.log K)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h3pow hB) hmin_high hmin_nn (by positivity)
    _ = B * Real.exp (-(ε * (NK : ℝ)) * Real.log K) := by
      rw [mul_comm _ B, mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      rw [hε_eq]
      ring
    _ ≤ B * Real.exp (-3 * Real.log K) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Real.exp_le_exp.mpr
      nlinarith

private theorem eventually_le_sqrt_log_nat (M : ℝ) :
    ∀ᶠ (K : ℕ) in atTop, M ≤ Real.sqrt (Real.log (K : ℝ)) := by
  have hlog : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop ((max 0 M) ^ 2))] with K hK
  calc
    M ≤ max 0 M := le_max_right 0 M
    _ = Real.sqrt ((max 0 M) ^ 2) := (Real.sqrt_sq (le_max_left 0 M)).symm
    _ ≤ Real.sqrt (Real.log (K : ℝ)) := Real.sqrt_le_sqrt hK

private theorem eventually_le_sqrt_nat (M : ℝ) :
    ∀ᶠ (K : ℕ) in atTop, M ≤ Real.sqrt (K : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((max 0 M) ^ 2))] with K hK
  calc
    M ≤ max 0 M := le_max_right 0 M
    _ = Real.sqrt ((max 0 M) ^ 2) := (Real.sqrt_sq (le_max_left 0 M)).symm
    _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK

private theorem rate_mul_NK_ge_log {K NK : ℕ} {κ δ ζ₀ : ℝ}
    (hK1 : (1 : ℝ) ≤ K) (hlogK2 : 2 ≤ Real.log K)
    (hκ : 0 < κ) (hδ : 0 < δ) (hζ₀ : 0 < ζ₀)
    (hcd : 216 * max 1 (κ * ζ₀ / (δ * Real.log 3)) ≤ Real.sqrt (K : ℝ))
    (hKlog3 : (K : ℝ) * Real.log 3 ≤ ζ₀ * (NK : ℝ) * Real.log K) :
    κ * Real.log K ≤ δ * (NK : ℝ) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogK_pos : 0 < Real.log K := by linarith
  have hc := log_cube_dom hK1 hcd
  have hsq_cb : (Real.log K) ^ 2 ≤ (Real.log K) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 3)
  have h1 : (κ * ζ₀ / (δ * Real.log 3)) * (Real.log K) ^ 2 ≤ (K : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hsq_cb (by positivity)) hc
  have h2 : κ * ζ₀ * (Real.log K) ^ 2 ≤ δ * ((K : ℝ) * Real.log 3) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hδ hlog3_pos).le
    have hlhs :
        (δ * Real.log 3) * ((κ * ζ₀ / (δ * Real.log 3)) * (Real.log K) ^ 2) =
          κ * ζ₀ * (Real.log K) ^ 2 := by
      have hnz : δ * Real.log 3 ≠ 0 := (mul_pos hδ hlog3_pos).ne'
      field_simp [hnz]
    have hrhs : (δ * Real.log 3) * (K : ℝ) = δ * ((K : ℝ) * Real.log 3) := by ring
    linarith
  have h3 : κ * ζ₀ * (Real.log K) ^ 2 ≤ δ * (ζ₀ * (NK : ℝ) * Real.log K) :=
    le_trans h2 (mul_le_mul_of_nonneg_left hKlog3 hδ.le)
  have h4 : (ζ₀ * Real.log K) * (κ * Real.log K) ≤ (ζ₀ * Real.log K) * (δ * (NK : ℝ)) := by
    calc
      (ζ₀ * Real.log K) * (κ * Real.log K) = κ * ζ₀ * (Real.log K) ^ 2 := by ring
      _ ≤ δ * (ζ₀ * (NK : ℝ) * Real.log K) := h3
      _ = (ζ₀ * Real.log K) * (δ * (NK : ℝ)) := by ring
  exact le_of_mul_le_mul_left h4 (mul_pos hζ₀ hlogK_pos)

/-- Unified summability engine for the two-range split (`j ≤ K / (log K)^2` and
`j > K / (log K)^2`, corresponding to `u = 2 > 1`) used in Theorems 1, 2, 3, and 4. -/
theorem summable_two_range_union_bound
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {α : ℝ} (hζ : ∃ ζ₀ < α / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀)
    {U : ℕ → ℝ} (hU0 : ∀ K, 0 ≤ U K)
    {A₁ ρ₁ B ρ₂ C₂ : ℝ}
    (hA₁ : 0 ≤ A₁) (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1)
    (hB : 0 ≤ B) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) (hC₂ : 0 < C₂)
    (hU : ∀ᶠ K in atTop,
      U K ≤ A₁ * (K : ℝ) * ρ₁ ^ (N K) +
        ∑ m ∈ Finset.Icc 2 K,
          (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
            min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ (N K))) :
    Summable U := by
  rcases hζ with ⟨ζ₀, hζ₀_lt, hζ₀_ev⟩
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  have hK9 : ∀ᶠ K in atTop, 9 ≤ K := eventually_ge_atTop 9
  obtain ⟨K_wit, hKw9, hNw1, hζw⟩ := (hK9.and (hN1.and hζ₀_ev)).exists
  have hζ₀_pos : 0 < ζ₀ :=
    lt_of_lt_of_le (loadingFactorLog3_pos (by omega : 2 ≤ K_wit) hNw1) hζw
  have hα_pos : 0 < α := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨r₁, hr₁_eq, hr₁_pos, hr₁_lt⟩ :
      ∃ r₁ : ℝ, r₁ = max ρ₁ (1 / 2) ∧ 0 < r₁ ∧ r₁ < 1 :=
    ⟨max ρ₁ (1 / 2), rfl, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt hρ₁1 (by norm_num)⟩
  obtain ⟨r₂, hr₂_eq, hr₂_pos, hr₂_lt⟩ :
      ∃ r₂ : ℝ, r₂ = max ρ₂ (1 / 2) ∧ 0 < r₂ ∧ r₂ < 1 :=
    ⟨max ρ₂ (1 / 2), rfl, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt hρ₂1 (by norm_num)⟩
  obtain ⟨δ₁, hδ₁_eq, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = -Real.log r₁ ∧ 0 < δ₁ :=
    ⟨-Real.log r₁, rfl, neg_pos.mpr (Real.log_neg hr₁_pos hr₁_lt)⟩
  obtain ⟨δ₂, hδ₂_eq, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = -Real.log r₂ ∧ 0 < δ₂ :=
    ⟨-Real.log r₂, rfl, neg_pos.mpr (Real.log_neg hr₂_pos hr₂_lt)⟩
  obtain ⟨ε, hε_eq, hε⟩ : ∃ ε : ℝ, ε = (α / 2 - ζ₀) / 2 ∧ 0 < ε :=
    ⟨(α / 2 - ζ₀) / 2, rfl, by linarith⟩
  have hρ₁_le : ρ₁ ≤ r₁ := hr₁_eq ▸ le_max_left _ _
  have hρ₂_le : ρ₂ ≤ r₂ := hr₂_eq ▸ le_max_left _ _
  have hlog_atTop : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc_low : 0 < δ₂ * Real.log 3 / (2 * ζ₀) := by positivity
  have hev_log2 : ∀ᶠ (K : ℕ) in atTop, 2 ≤ Real.log (K : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop 2)
  have hev_dom1 := eventually_le_sqrt_log_nat
    ((4 * |(2 : ℝ)| + 2 * |Real.log (2 * Real.exp 1)|) / (δ₂ * Real.log 3 / (2 * ζ₀)))
  have hev_dom2 := eventually_le_sqrt_log_nat
    ((4 * |α| + 2 * |Real.log C₂|) / ε)
  have hev_cd1 := eventually_le_sqrt_nat (216 * max 1 (3 * ζ₀ / (δ₁ * Real.log 3)))
  have hev_cd2 := eventually_le_sqrt_nat (216 * max 1 (6 * ζ₀ / (δ₂ * Real.log 3)))
  have hev_NK : ∀ᶠ (K : ℕ) in atTop, 3 / ε ≤ (N K : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_ge_atTop (3 / ε))
  have hp_sum : Summable (fun K : ℕ ↦ (A₁ + 2 * B) * ((K : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (A₁ + 2 * B)
  refine Summable.of_norm_bounded_eventually_nat hp_sum ?_
  filter_upwards [hK9, hN1, hζ₀_ev, hU, hev_log2, hev_dom1, hev_dom2, hev_cd1, hev_cd2, hev_NK]
    with K hK9' hNK1 hζK hUK hlogK2 hdom1_sq hdom2_sq hcd1 hcd2 hNK_eps
  rw [Real.norm_of_nonneg (hU0 K)]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNK_pos : (0 : ℝ) < N K := by exact_mod_cast hNK1
  have hlogK_pos : 0 < Real.log K := by linarith
  have hεN : 3 ≤ ε * (N K : ℝ) := by
    have h := (div_le_iff₀ hε).mp hNK_eps
    linarith
  have hKlog3_le : (K : ℝ) * Real.log 3 ≤ ζ₀ * (N K : ℝ) * Real.log K := by
    rw [loadingFactorLog3_eq_mul_log_three] at hζK
    have h := (div_le_iff₀ (mul_pos hNK_pos hlogK_pos)).mp hζK
    linarith
  have hexp_m3 : (K : ℝ) * Real.exp (-3 * Real.log K) = ((K : ℝ) ^ (2 : ℝ))⁻¹ :=
    mul_exp_neg_three_log (by omega : 1 ≤ K)
  -- (I) Weight-1 term
  have hδ₁N : 3 * Real.log K ≤ δ₁ * (N K : ℝ) :=
    rate_mul_NK_ge_log hK1 hlogK2 (by norm_num) hδ₁ hζ₀_pos hcd1 hKlog3_le
  have hTerm1 : A₁ * (K : ℝ) * ρ₁ ^ (N K) ≤ A₁ * ((K : ℝ) ^ (2 : ℝ))⁻¹ := by
    have hr1_pow : ρ₁ ^ (N K) ≤ Real.exp (-3 * Real.log K) := by
      calc
        ρ₁ ^ (N K) ≤ r₁ ^ (N K) := pow_le_pow_left₀ hρ₁0 hρ₁_le (N K)
        _ = Real.exp (-δ₁ * (N K : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr₁_pos, hδ₁_eq]
          ring_nf
        _ ≤ Real.exp (-3 * Real.log K) := Real.exp_le_exp.mpr (by linarith)
    calc
      A₁ * (K : ℝ) * ρ₁ ^ (N K) ≤ A₁ * ((K : ℝ) * Real.exp (-3 * Real.log K)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr1_pow hK_pos.le) hA₁
      _ = A₁ * ((K : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hexp_m3]
  -- (II) & (III) Low and high weight sums
  have hδ₂N : 3 * Real.log K ≤ (δ₂ / 2) * (N K : ℝ) := by
    have h6 := rate_mul_NK_ge_log hK1 hlogK2 (by norm_num : (0 : ℝ) < 6)
      hδ₂ hζ₀_pos hcd2 hKlog3_le
    linarith
  have hdom1 :
      2 * Real.log (Real.log K) + Real.log (2 * Real.exp 1) ≤
        (δ₂ * Real.log 3 / (2 * ζ₀)) * Real.log K :=
    linear_log_dom hc_low (by linarith) hdom1_sq
  have hdom2 : α * Real.log (Real.log K) + Real.log C₂ ≤ ε * Real.log K :=
    linear_log_dom hε (by linarith) hdom2_sq
  have hEach :
      ∀ m ∈ Finset.Icc 2 K,
        (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
            min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ (N K)) ≤
          2 * B * Real.exp (-3 * Real.log K) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmK⟩
    by_cases hmLow : (m : ℝ) ≤ (K : ℝ) / (Real.log K) ^ 2
    · have h1 := low_weight_term_le (α := α) hK9' hB hC₂ hρ₂0 hr₂_pos hρ₂_le hδ₂_eq hζ₀_pos
        hlogK2 hKlog3_le hdom1 hδ₂N hmK (by omega) hmLow
      have hnn : 0 ≤ B * Real.exp (-3 * Real.log K) := by positivity
      linarith
    · have h1 := high_weight_term_le hK9' hB hρ₂0 hC₂ hα_pos hε_eq
        hlogK2 hεN hKlog3_le hdom2 hmK (by omega) (not_le.mp hmLow)
      have hnn : 0 ≤ B * Real.exp (-3 * Real.log K) := by positivity
      linarith
  have hcard : ((Finset.Icc 2 K).card : ℝ) ≤ K := by
    have hc : (Finset.Icc 2 K).card ≤ K := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hc
  have hSum2 :
      ∑ m ∈ Finset.Icc 2 K,
          (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
            min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ (N K)) ≤
        2 * B * ((K : ℝ) ^ (2 : ℝ))⁻¹ := by
    calc
      ∑ m ∈ Finset.Icc 2 K,
          (K.choose m : ℝ) * (2 : ℝ) ^ m * B *
            min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(α / 2))) ^ (N K)) ≤
          ∑ _m ∈ Finset.Icc 2 K, 2 * B * Real.exp (-3 * Real.log K) :=
        Finset.sum_le_sum hEach
      _ = ((Finset.Icc 2 K).card : ℝ) * (2 * B * Real.exp (-3 * Real.log K)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 * B * Real.exp (-3 * Real.log K)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * B * ((K : ℝ) * Real.exp (-3 * Real.log K)) := by ring
      _ = 2 * B * ((K : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hexp_m3]
  linarith

end Papers.arxiv_1410_8366

