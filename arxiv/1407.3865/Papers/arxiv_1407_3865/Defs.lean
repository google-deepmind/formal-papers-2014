module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongmin Xu and Xu You, "Inequalities for
   Euler-Mascheroni constant", arXiv:1407.3865 (v1), https://arxiv.org/abs/1407.3865. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Tactic.IntervalCases

/-!
# Definitions, Continued-Fraction Expansions, and Rational Identities (`arXiv:1407.3865v1`)

Core definitions, recurrence identities, rational normal forms, and basic convergence results for
Hongmin Xu and Xu You, *"Inequalities for Euler-Mascheroni constant"* (`arXiv:1407.3865v1`,
https://arxiv.org/abs/1407.3865).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1407.3865»`:

- **Classical sequence**: `eulerMascheroniApprox`, `eulerMascheroniApprox_def`,
  `eulerMascheroniApprox_zero`, `eulerMascheroniApprox_one`, `eulerMascheroniApprox_sub_succ`,
  `tendsto_eulerMascheroniApprox`.
- **Continued-fraction remainder and sequence**: `eulerCFDenom`, `eulerCF`, `eulerCFSeq`,
  step identities (`eulerCFSeq_sub_succ`, `eulerCFSeq_succ_sub`), and general convergence
  (`tendsto_eulerCF_atTop_zero`, `tendsto_eulerCFSeq`).
- **Xu-You specializations**: `xuYouCoeff`, `xuYouCoeff_odd_eq_neg_even`, `xuYouConst`,
  `xuYouRem`, `xuYouSeq`.
- **Appendix rational identities**: `xuYouRat`, `eulerCFDenom_xuYouCoeff_pos_of_two_le`,
  `xuYouRem_eq_xuYouRat_of_two_le`, `xuYouRem_one_eq_xuYouRat_one`,
  `eulerCFDenom_xuYouCoeff_nat_ne_zero`, `xuYouRem_nat_eq_xuYouRat`,
  `eulerCFDenom_eight_param_pos`, `eulerCF_eight_param`, `tendsto_xuYouRat_atTop_zero`,
  `tendsto_xuYouRem_nat_atTop_zero`, `tendsto_xuYouSeq`.
- **Open problem predicates**: `IsOptimalEulerCFUpTo`, `IsOptimalEulerCF`,
  `EulerMascheroniCFAlternatingProblem`, with `_def` and `_iff` lemmas.

## Source correspondence

- `main.tex`, Eq. (1.1) (lines 57-59):
  `eulerMascheroniApprox`, `tendsto_eulerMascheroniApprox`.
- `main.tex`, Theorem 1 (lines 106-138), Eq. (2.6)-(2.7):
  `eulerCFDenom`, `eulerCF`, `eulerCFSeq`, `eulerCFSeq_sub_succ`, `xuYouCoeff`, `xuYouConst`,
  `xuYouRem`, `xuYouSeq`, `tendsto_xuYouSeq`.
- `main.tex`, Open problem (line 141):
  `IsOptimalEulerCFUpTo`, `IsOptimalEulerCF`, `EulerMascheroniCFAlternatingProblem`.
- `main.tex`, Eq. (2.9) (lines 240-245):
  `eulerCFDenom_eight_param_pos`, `eulerCF_eight_param`.
- `main.tex`, Appendix (lines 487-522):
  `xuYouRat`, `xuYouRem_eq_xuYouRat_of_two_le`, `xuYouRem_nat_eq_xuYouRat`.
-/

public section

open Filter
open Real (eulerMascheroniConstant)
open scoped Topology

namespace Papers.arxiv_1407_3865

/-! ### Classical Euler-Mascheroni Sequence -/

/-- The classical Euler-Mascheroni approximant `H_n - log n` at index `n`. -/
noncomputable def eulerMascheroniApprox (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n

/-- Definitional unfolding of `eulerMascheroniApprox`. -/
theorem eulerMascheroniApprox_def (n : ℕ) :
    eulerMascheroniApprox n = (harmonic n : ℝ) - Real.log n := by rfl

@[simp, grind =] theorem eulerMascheroniApprox_zero : eulerMascheroniApprox 0 = 0 := by
  simp [eulerMascheroniApprox_def]
@[simp, grind =] theorem eulerMascheroniApprox_one : eulerMascheroniApprox 1 = 1 := by
  simp [eulerMascheroniApprox_def]

/-- Consecutive backward difference of `eulerMascheroniApprox` for `n ≥ 1`. -/
theorem eulerMascheroniApprox_sub_succ {n : ℕ} (hn : 1 ≤ n) :
    eulerMascheroniApprox n - eulerMascheroniApprox (n + 1) =
      Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog : Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hn1_pos.ne' hn_pos.ne', add_div,
      div_self hn_pos.ne']
  rw [eulerMascheroniApprox_def, eulerMascheroniApprox_def, harmonic_succ, Rat.cast_add,
    Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_one] at hlog
  rw [← hlog, one_div]; ring

/-- The classical Euler-Mascheroni sequence converges to `Real.eulerMascheroniConstant`. -/
theorem tendsto_eulerMascheroniApprox :
    Tendsto eulerMascheroniApprox atTop (𝓝 eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log.congr fun n ↦ (eulerMascheroniApprox_def n).symm

/-! ### General Continued-Fraction Remainder and Sequence -/

/-- Recursive denominator fold for the finite continued fraction starting at coefficient `a j`
with `m` remaining nested levels and parameter `x`. -/
noncomputable def eulerCFDenom (a : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | j, 0 => x + a j
  | j, m + 1 => x + a j * x / eulerCFDenom a x (j + 1) m

/-- Finite continued-fraction correction term of depth `k` associated with coefficients `a` and
argument `x`. -/
noncomputable def eulerCF (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => a 1 / x
  | k + 2, x => a 1 / eulerCFDenom a x 2 k

/-- Continued-fraction accelerated Euler-Mascheroni sequence of depth `k` at index `n`. -/
noncomputable def eulerCFSeq (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - eulerCF a k n

@[simp, grind =] theorem eulerCFDenom_zero (a : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    eulerCFDenom a x j 0 = x + a j := by rfl
@[simp, grind =] theorem eulerCFDenom_succ (a : ℕ → ℝ) (x : ℝ) (j m : ℕ) :
    eulerCFDenom a x j (m + 1) = x + a j * x / eulerCFDenom a x (j + 1) m := by rfl

/-- `eulerCFDenom a x j m` depends only on `a i` for `j ≤ i ≤ j + m`. -/
theorem eulerCFDenom_congr {a b : ℕ → ℝ} {x : ℝ} {j m : ℕ}
    (h : ∀ i, j ≤ i → i ≤ j + m → a i = b i) :
    eulerCFDenom a x j m = eulerCFDenom b x j m := by
  induction m generalizing j with
  | zero => simp only [eulerCFDenom_zero, h j le_rfl (by omega)]
  | succ m ih =>
    simp only [eulerCFDenom_succ]
    rw [h j le_rfl (by omega), ih (fun i hi1 hi2 ↦ h i (by omega) (by omega))]

@[simp, grind =] theorem eulerCF_zero (a : ℕ → ℝ) (x : ℝ) : eulerCF a 0 x = 0 := by rfl
@[simp, grind =] theorem eulerCF_one (a : ℕ → ℝ) (x : ℝ) : eulerCF a 1 x = a 1 / x := by rfl
@[simp, grind =] theorem eulerCF_add_two (a : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    eulerCF a (k + 2) x = a 1 / eulerCFDenom a x 2 k := by rfl

/-- Closed form of `eulerCF` at depth `2`. -/
theorem eulerCF_two (a : ℕ → ℝ) (x : ℝ) : eulerCF a 2 x = a 1 / (x + a 2) := by simp

/-- `eulerCF a k x` depends only on `a i` for `1 ≤ i ≤ k`. -/
theorem eulerCF_congr {a b : ℕ → ℝ} {k : ℕ} {x : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ k → a i = b i) :
    eulerCF a k x = eulerCF b k x := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [h 1 le_rfl le_rfl]
    | succ k =>
      simp only [eulerCF_add_two]
      rw [h 1 (by omega) (by omega),
        eulerCFDenom_congr (fun i hi1 hi2 ↦ h i (by omega) (by omega))]

/-- Definitional unfolding of `eulerCFSeq`. -/
theorem eulerCFSeq_def (a : ℕ → ℝ) (k n : ℕ) :
    eulerCFSeq a k n = (harmonic n : ℝ) - Real.log n - eulerCF a k n := by rfl

@[simp, grind =] theorem eulerCFSeq_zero (a : ℕ → ℝ) (n : ℕ) :
    eulerCFSeq a 0 n = eulerMascheroniApprox n := by
  simp [eulerCFSeq_def, eulerMascheroniApprox_def]
@[simp, grind =] theorem eulerCFSeq_one (a : ℕ → ℝ) (n : ℕ) :
    eulerCFSeq a 1 n = (harmonic n : ℝ) - Real.log n - a 1 / (n : ℝ) := by
  simp [eulerCFSeq_def]

/-- `eulerCFSeq a k n` depends only on `a i` for `1 ≤ i ≤ k`. -/
theorem eulerCFSeq_congr {a b : ℕ → ℝ} {k n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ k → a i = b i) :
    eulerCFSeq a k n = eulerCFSeq b k n := by
  simp only [eulerCFSeq_def, eulerCF_congr h]

/-- Consecutive backward difference of `eulerCFSeq` for `n ≥ 1`. -/
theorem eulerCFSeq_sub_succ (a : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    eulerCFSeq a k n - eulerCFSeq a k (n + 1) =
      Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1) +
        eulerCF a k ((n : ℝ) + 1) - eulerCF a k n := by
  have hdiff := eulerMascheroniApprox_sub_succ hn
  rw [eulerMascheroniApprox_def, eulerMascheroniApprox_def, Nat.cast_add, Nat.cast_one] at hdiff
  rw [eulerCFSeq_def, eulerCFSeq_def, Nat.cast_add, Nat.cast_one]; linarith

/-- Consecutive forward difference of `eulerCFSeq` for `n ≥ 1`. -/
theorem eulerCFSeq_succ_sub (a : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    eulerCFSeq a k (n + 1) - eulerCFSeq a k n =
      1 / ((n : ℝ) + 1) - Real.log (1 + 1 / (n : ℝ)) -
        eulerCF a k ((n : ℝ) + 1) + eulerCF a k n := by
  linarith [eulerCFSeq_sub_succ a k hn]

private lemma tendsto_eulerCFDenom_div_self (a : ℕ → ℝ) (m j : ℕ) :
    Tendsto (fun x : ℝ ↦ eulerCFDenom a x j m / x) atTop (𝓝 1) := by
  induction m generalizing j with
  | zero =>
    have h1 : Tendsto (fun x : ℝ ↦ 1 + a j / x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with x hx
    simp only [eulerCFDenom_zero, add_div, div_self hx]
  | succ m ih =>
    have hd_atTop : Tendsto (fun x : ℝ ↦ eulerCFDenom a x (j + 1) m) atTop atTop :=
      (Tendsto.pos_mul_atTop zero_lt_one (ih (j + 1)) tendsto_id).congr'
        (by filter_upwards [eventually_ne_atTop 0] with x hx; exact div_mul_cancel₀ _ hx)
    have h1 : Tendsto (fun x : ℝ ↦ 1 + a j / eulerCFDenom a x (j + 1) m) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hd_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with x hx
    simp only [eulerCFDenom_succ]; field_simp

private lemma tendsto_eulerCFDenom_atTop (a : ℕ → ℝ) (m j : ℕ) :
    Tendsto (fun x : ℝ ↦ eulerCFDenom a x j m) atTop atTop :=
  (Tendsto.pos_mul_atTop zero_lt_one (tendsto_eulerCFDenom_div_self a m j) tendsto_id).congr'
    (by filter_upwards [eventually_ne_atTop 0] with x hx; exact div_mul_cancel₀ _ hx)

/-- For any coefficient sequence `a` and depth `k`, `eulerCF a k x` tends to `0` as
`x → +∞`. -/
theorem tendsto_eulerCF_atTop_zero (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (eulerCF a k) atTop (𝓝 0) := by
  cases k with
  | zero => exact tendsto_const_nhds.congr fun x ↦ (eulerCF_zero a x).symm
  | succ k => cases k with
    | zero => exact (tendsto_const_nhds.div_atTop tendsto_id).congr fun x ↦ (eulerCF_one a x).symm
    | succ k =>
      exact (tendsto_const_nhds.div_atTop (tendsto_eulerCFDenom_atTop a k 2)).congr
        fun x ↦ (eulerCF_add_two a k x).symm

/-- For any coefficient sequence `a` and depth `k`, `eulerCFSeq a k n` converges to
`Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_eulerCFSeq (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (eulerCFSeq a k) atTop (𝓝 eulerMascheroniConstant) := by
  have hrem : Tendsto (fun n : ℕ ↦ eulerCF a k (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_eulerCF_atTop_zero a k).comp tendsto_natCast_atTop_atTop
  have hlim := tendsto_eulerMascheroniApprox.sub hrem
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ by rw [eulerCFSeq_def, eulerMascheroniApprox_def]

/-! ### Xu-You Coefficients, Error Constants, and Specializations -/

/-- Exact rational continued-fraction coefficients `a_1, ..., a_{13}` (and `0` elsewhere). -/
def xuYouCoeff : ℕ → ℚ
  | 1 => 1 / 2 | 2 => 1 / 6 | 3 => -1 / 6 | 4 => 3 / 5 | 5 => -3 / 5
  | 6 => 79 / 126 | 7 => -79 / 126 | 8 => 7230 / 6241 | 9 => -7230 / 6241
  | 10 => 4146631 / 3833346 | 11 => -4146631 / 3833346
  | 12 => 306232774533 / 179081182865 | 13 => -306232774533 / 179081182865
  | _ => 0

@[simp, grind =] theorem xuYouCoeff_zero : xuYouCoeff 0 = 0 := by rfl
@[simp, grind =] theorem xuYouCoeff_one : xuYouCoeff 1 = 1 / 2 := by rfl
@[simp, grind =] theorem xuYouCoeff_two : xuYouCoeff 2 = 1 / 6 := by rfl
@[simp, grind =] theorem xuYouCoeff_three : xuYouCoeff 3 = -1 / 6 := by rfl
@[simp, grind =] theorem xuYouCoeff_four : xuYouCoeff 4 = 3 / 5 := by rfl
@[simp, grind =] theorem xuYouCoeff_five : xuYouCoeff 5 = -3 / 5 := by rfl
@[simp, grind =] theorem xuYouCoeff_six : xuYouCoeff 6 = 79 / 126 := by rfl
@[simp, grind =] theorem xuYouCoeff_seven : xuYouCoeff 7 = -79 / 126 := by rfl
@[simp, grind =] theorem xuYouCoeff_eight : xuYouCoeff 8 = 7230 / 6241 := by rfl
@[simp, grind =] theorem xuYouCoeff_nine : xuYouCoeff 9 = -7230 / 6241 := by rfl
@[simp, grind =] theorem xuYouCoeff_ten : xuYouCoeff 10 = 4146631 / 3833346 := by rfl
@[simp, grind =] theorem xuYouCoeff_eleven : xuYouCoeff 11 = -4146631 / 3833346 := by rfl
@[simp, grind =] theorem xuYouCoeff_twelve : xuYouCoeff 12 = 306232774533 / 179081182865 := by rfl
@[simp, grind =] theorem xuYouCoeff_thirteen :
    xuYouCoeff 13 = -306232774533 / 179081182865 := by rfl

/-- Alternating symmetry `a_{2k+1} = -a_{2k}` for `1 ≤ k ≤ 6`. -/
theorem xuYouCoeff_odd_eq_neg_even {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    xuYouCoeff (2 * k + 1) = -xuYouCoeff (2 * k) := by
  interval_cases k <;> norm_num

/-- Exact rational leading error constants `C_1, ..., C_{13}` (and `0` elsewhere). -/
def xuYouConst : ℕ → ℚ
  | 1 => -1 / 12 | 2 => -1 / 72 | 3 => 1 / 120 | 4 => 1 / 200 | 5 => -79 / 25200
  | 6 => -6241 / 3175200 | 7 => 241 / 105840 | 8 => 58081 / 22018248
  | 9 => -262445 / 91974960 | 10 => -2755095121 / 892586949408
  | 11 => 20169451 / 3821257440 | 12 => 406806753641401 / 45071152103463200
  | 13 => -71521421431 / 5152068292800
  | _ => 0

@[simp, grind =] theorem xuYouConst_zero : xuYouConst 0 = 0 := by rfl
@[simp, grind =] theorem xuYouConst_one : xuYouConst 1 = -1 / 12 := by rfl
@[simp, grind =] theorem xuYouConst_two : xuYouConst 2 = -1 / 72 := by rfl
@[simp, grind =] theorem xuYouConst_three : xuYouConst 3 = 1 / 120 := by rfl
@[simp, grind =] theorem xuYouConst_four : xuYouConst 4 = 1 / 200 := by rfl
@[simp, grind =] theorem xuYouConst_five : xuYouConst 5 = -79 / 25200 := by rfl
@[simp, grind =] theorem xuYouConst_six : xuYouConst 6 = -6241 / 3175200 := by rfl
@[simp, grind =] theorem xuYouConst_seven : xuYouConst 7 = 241 / 105840 := by rfl
@[simp, grind =] theorem xuYouConst_eight : xuYouConst 8 = 58081 / 22018248 := by rfl
@[simp, grind =] theorem xuYouConst_nine : xuYouConst 9 = -262445 / 91974960 := by rfl
@[simp, grind =] theorem xuYouConst_ten : xuYouConst 10 = -2755095121 / 892586949408 := by rfl
@[simp, grind =] theorem xuYouConst_eleven : xuYouConst 11 = 20169451 / 3821257440 := by rfl
@[simp, grind =] theorem xuYouConst_twelve :
    xuYouConst 12 = 406806753641401 / 45071152103463200 := by rfl
@[simp, grind =] theorem xuYouConst_thirteen :
    xuYouConst 13 = -71521421431 / 5152068292800 := by rfl

/-- Specialized continued-fraction remainder `R_k(x)` using `xuYouCoeff`. -/
noncomputable def xuYouRem (k : ℕ) (x : ℝ) : ℝ := eulerCF (fun j ↦ (xuYouCoeff j : ℝ)) k x

/-- Specialized continued-fraction sequence `r_k(n)` using `xuYouCoeff`. -/
noncomputable def xuYouSeq (k n : ℕ) : ℝ := eulerCFSeq (fun j ↦ (xuYouCoeff j : ℝ)) k n

/-- Definitional unfolding of `xuYouRem`. -/
theorem xuYouRem_def (k : ℕ) (x : ℝ) :
    xuYouRem k x = eulerCF (fun j ↦ (xuYouCoeff j : ℝ)) k x := by rfl

/-- Definitional unfolding of `xuYouSeq`. -/
theorem xuYouSeq_def (k n : ℕ) :
    xuYouSeq k n = eulerCFSeq (fun j ↦ (xuYouCoeff j : ℝ)) k n := by rfl

/-- Explicit decomposition of `xuYouSeq k n` as `H_n - log n - xuYouRem k n`. -/
theorem xuYouSeq_eq_sub (k n : ℕ) :
    xuYouSeq k n = (harmonic n : ℝ) - Real.log n - xuYouRem k n := by
  rw [xuYouSeq_def, eulerCFSeq_def, xuYouRem_def]

/-- Consecutive backward difference of `xuYouSeq` for `n ≥ 1`. -/
theorem xuYouSeq_sub_succ (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    xuYouSeq k n - xuYouSeq k (n + 1) = Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1) +
      xuYouRem k ((n : ℝ) + 1) - xuYouRem k n := by
  simpa only [xuYouSeq_def, xuYouRem_def] using
    eulerCFSeq_sub_succ (fun j ↦ (xuYouCoeff j : ℝ)) k hn

/-- Consecutive forward difference of `xuYouSeq` for `n ≥ 1`. -/
theorem xuYouSeq_succ_sub (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    xuYouSeq k (n + 1) - xuYouSeq k n = 1 / ((n : ℝ) + 1) - Real.log (1 + 1 / (n : ℝ)) -
      xuYouRem k ((n : ℝ) + 1) + xuYouRem k n := by
  simpa only [xuYouSeq_def, xuYouRem_def] using
    eulerCFSeq_succ_sub (fun j ↦ (xuYouCoeff j : ℝ)) k hn

/-! ### Explicit Rational Expressions and Denominator Positivity -/

/-- Minimal-denominator rational expressions matching `xuYouRem k x` for `1 ≤ k ≤ 13`. -/
noncomputable def xuYouRat : ℕ → ℝ → ℝ
  | 1, x => 1 / (2 * x)
  | 2, x => 3 / (6 * x + 1)
  | 3, x => 1 / (2 * x) - 1 / (12 * x ^ 2)
  | 4, x => (13 + 30 * x) / (6 * (1 + 6 * x + 10 * x ^ 2))
  | 5, x => 1 / (2 * x) - 5 / (6 * (1 + 10 * x ^ 2))
  | 6, x => (5 * (281 + 348 * x + 756 * x ^ 2)) / (6 * (79 + 600 * x + 790 * x ^ 2 + 1260 * x ^ 3))
  | 7, x => 1 / (2 * x) - 79 / (1200 * x ^ 2) - 147 / (400 * (10 + 21 * x ^ 2))
  | 8, x => (964337 + 2646000 * x + 2599730 * x ^ 2 + 2621220 * x ^ 3) /
      (20 * (19039 + 144600 * x + 315210 * x ^ 2 + 303660 * x ^ 3 + 262122 * x ^ 4))
  | 9, x => 1 / (2 * x) - (7 * (871 + 790 * x ^ 2)) / (20 * (241 + 3990 * x ^ 2 + 3318 * x ^ 4))
  | 10, x => (7 * (108237701 + 208886046 * x + 523341290 * x ^ 2 + 210464400 * x ^ 3 +
        230000760 * x ^ 4)) / (20 * (12649849 + 107768934 * x + 209431110 * x ^ 2 +
        395365320 * x ^ 3 + 174158502 * x ^ 4 + 161000532 * x ^ 5))
  | 11, x => 1 / (2 * x) - 52489 / (894348 * x ^ 2) -
      (1237227621 + 584280400 * x ^ 2) / (4471740 * (3549 + 13020 * x ^ 2 + 5302 * x ^ 4))
  | 12, x => (3604759235968501 + 11032319618513046 * x + 17366281558290420 * x ^ 2 +
        19958033982902400 * x ^ 3 + 7661417445218460 * x ^ 4 + 4964130389017800 * x ^ 5) /
      (1260 * (1058674313539 + 9019254081474 * x + 22801779033180 * x ^ 2 +
        33088387754520 * x ^ 3 + 33925126033722 * x ^ 4 + 13474242079452 * x ^ 5 +
        7879572046060 * x ^ 6))
  | 13, x => 1 / (2 * x) - (39577260671 + 66288226620 * x ^ 2 + 15762446700 * x ^ 4) /
      (1260 * (20169451 + 434410620 * x ^ 2 + 646328298 * x ^ 4 + 150118540 * x ^ 6))
  | _, _ => 0

@[simp, grind =] theorem xuYouRat_zero (x : ℝ) : xuYouRat 0 x = 0 := by rfl
@[simp, grind =] theorem xuYouRat_one (x : ℝ) : xuYouRat 1 x = 1 / (2 * x) := by rfl
@[simp, grind =] theorem xuYouRat_two (x : ℝ) : xuYouRat 2 x = 3 / (6 * x + 1) := by rfl
@[simp, grind =] theorem xuYouRat_three (x : ℝ) :
    xuYouRat 3 x = 1 / (2 * x) - 1 / (12 * x ^ 2) := by rfl
@[simp, grind =] theorem xuYouRat_four (x : ℝ) :
    xuYouRat 4 x = (13 + 30 * x) / (6 * (1 + 6 * x + 10 * x ^ 2)) := by rfl
@[simp, grind =] theorem xuYouRat_five (x : ℝ) :
    xuYouRat 5 x = 1 / (2 * x) - 5 / (6 * (1 + 10 * x ^ 2)) := by rfl
@[simp, grind =] theorem xuYouRat_six (x : ℝ) : xuYouRat 6 x =
    (5 * (281 + 348 * x + 756 * x ^ 2)) /
      (6 * (79 + 600 * x + 790 * x ^ 2 + 1260 * x ^ 3)) := by rfl
@[simp, grind =] theorem xuYouRat_seven (x : ℝ) :
    xuYouRat 7 x = 1 / (2 * x) - 79 / (1200 * x ^ 2) - 147 / (400 * (10 + 21 * x ^ 2)) := by rfl
@[simp, grind =] theorem xuYouRat_eight (x : ℝ) :
    xuYouRat 8 x = (964337 + 2646000 * x + 2599730 * x ^ 2 + 2621220 * x ^ 3) /
      (20 * (19039 + 144600 * x + 315210 * x ^ 2 + 303660 * x ^ 3 + 262122 * x ^ 4)) := by rfl
@[simp, grind =] theorem xuYouRat_nine (x : ℝ) : xuYouRat 9 x =
    1 / (2 * x) - (7 * (871 + 790 * x ^ 2)) / (20 * (241 + 3990 * x ^ 2 + 3318 * x ^ 4)) := by rfl
@[simp, grind =] theorem xuYouRat_ten (x : ℝ) :
    xuYouRat 10 x = (7 * (108237701 + 208886046 * x + 523341290 * x ^ 2 + 210464400 * x ^ 3 +
        230000760 * x ^ 4)) / (20 * (12649849 + 107768934 * x + 209431110 * x ^ 2 +
        395365320 * x ^ 3 + 174158502 * x ^ 4 + 161000532 * x ^ 5)) := by rfl
@[simp, grind =] theorem xuYouRat_eleven (x : ℝ) :
    xuYouRat 11 x = 1 / (2 * x) - 52489 / (894348 * x ^ 2) -
      (1237227621 + 584280400 * x ^ 2) / (4471740 * (3549 + 13020 * x ^ 2 + 5302 * x ^ 4)) := by rfl
@[simp, grind =] theorem xuYouRat_twelve (x : ℝ) :
    xuYouRat 12 x = (3604759235968501 + 11032319618513046 * x + 17366281558290420 * x ^ 2 +
        19958033982902400 * x ^ 3 + 7661417445218460 * x ^ 4 + 4964130389017800 * x ^ 5) /
      (1260 * (1058674313539 + 9019254081474 * x + 22801779033180 * x ^ 2 +
        33088387754520 * x ^ 3 + 33925126033722 * x ^ 4 + 13474242079452 * x ^ 5 +
        7879572046060 * x ^ 6)) := by rfl
@[simp, grind =] theorem xuYouRat_thirteen (x : ℝ) :
    xuYouRat 13 x = 1 / (2 * x) - (39577260671 + 66288226620 * x ^ 2 + 15762446700 * x ^ 4) /
      (1260 * (20169451 + 434410620 * x ^ 2 + 646328298 * x ^ 4 + 150118540 * x ^ 6)) := by rfl

private lemma xuYouCoeff_even_pos {j : ℕ} (hj2 : 2 ≤ j) (hj13 : j ≤ 13) (hje : Even j) :
    0 < xuYouCoeff j := by
  rcases hje with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := by omega
  interval_cases k <;> norm_num

private lemma xuYouCoeff_odd_bounds {j : ℕ} (hj2 : 2 ≤ j) (hj13 : j ≤ 13) (hjo : Odd j) :
    -2 < xuYouCoeff j ∧ xuYouCoeff j < 0 := by
  rcases hjo with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := by omega
  interval_cases k <;> norm_num

private lemma eulerCFDenom_xuYouCoeff_strong_of_two_le {j m : ℕ} (hj : 2 ≤ j) (hjm : j + m ≤ 13)
    {x : ℝ} (hx : 2 ≤ x) :
    (Even j → x < eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x j m) ∧
      (Odd j → x + (xuYouCoeff j : ℝ) ≤ eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x j m) := by
  induction m generalizing j with
  | zero =>
    refine ⟨fun he ↦ ?_, fun _ ↦ by simp⟩
    have hc : (0 : ℝ) < (xuYouCoeff j : ℝ) := by exact_mod_cast xuYouCoeff_even_pos hj hjm he
    simp only [eulerCFDenom_zero]; linarith
  | succ m ih =>
    have ih' := ih (j := j + 1) (by omega) (by omega)
    refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
    · have ho : Odd (j + 1) := he.add_one
      have hc_lo : (-2 : ℝ) < (xuYouCoeff (j + 1) : ℝ) := by
        exact_mod_cast (xuYouCoeff_odd_bounds (by omega) (by omega) ho).1
      have hden_pos : 0 < eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x (j + 1) m := by
        linarith [ih'.2 ho]
      have hc_pos : (0 : ℝ) < (xuYouCoeff j : ℝ) := by
        exact_mod_cast xuYouCoeff_even_pos hj (by omega) he
      simp only [eulerCFDenom_succ]
      exact lt_add_of_pos_right x (div_pos (mul_pos hc_pos (by linarith)) hden_pos)
    · have hsub := ih'.1 ho.add_one
      have hden_pos : 0 < eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x (j + 1) m :=
        lt_trans (by linarith) hsub
      have hrat : x / eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x (j + 1) m ≤ 1 :=
        (div_le_one hden_pos).mpr hsub.le
      have hc_neg : (xuYouCoeff j : ℝ) < 0 := by
        exact_mod_cast (xuYouCoeff_odd_bounds hj (by omega) ho).2
      have hmul := mul_le_mul_of_nonpos_left hrat hc_neg.le
      simp only [eulerCFDenom_succ, mul_div_assoc]; linarith

/-- For `x ≥ 2`, every intermediate denominator `eulerCFDenom` of the Xu-You continued fraction
up to depth `13` is strictly positive. -/
theorem eulerCFDenom_xuYouCoeff_pos_of_two_le {j m : ℕ} (hj : 2 ≤ j) (hjm : j + m ≤ 13)
    {x : ℝ} (hx : 2 ≤ x) :
    0 < eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x j m := by
  have h := eulerCFDenom_xuYouCoeff_strong_of_two_le hj hjm hx
  rcases Nat.even_or_odd j with he | ho
  · exact lt_trans (by linarith) (h.1 he)
  · have hc_lo : (-2 : ℝ) < (xuYouCoeff j : ℝ) := by
      exact_mod_cast (xuYouCoeff_odd_bounds hj (by omega) ho).1
    linarith [h.2 ho]

private def polyEval (p : List ℤ) (x : ℝ) : ℝ := p.foldr (fun c acc ↦ (c : ℝ) + x * acc) 0
private lemma polyEval_nil (x : ℝ) : polyEval [] x = 0 := by rfl
private lemma polyEval_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (c :: p) x = (c : ℝ) + x * polyEval p x := by rfl

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyScale (-1) q)

private def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: p => let tp := polyTrim p; if tp = [] ∧ a = 0 then [] else a :: tp

private lemma polyEval_polyAdd (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd, polyEval_nil]
  | cons a p ih => cases q with
    | nil => simp [polyAdd, polyEval_nil]
    | cons b q => simp only [polyAdd, polyEval_cons, Int.cast_add, ih]; ring

private lemma polyEval_polyScale (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyScale c p) x = (c : ℝ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval_nil]
  | cons a p ih => simp only [polyScale, polyEval_cons, Int.cast_mul, ih]; ring

private lemma polyEval_polyMul (p q : List ℤ) (x : ℝ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval_nil]
  | cons a p ih =>
    simp only [polyMul, polyEval_polyAdd, polyEval_polyScale, polyEval_cons, Int.cast_zero,
      zero_add, ih]; ring

private lemma polyEval_polySub (p q : List ℤ) (x : ℝ) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  simp only [polySub, polyEval_polyAdd, polyEval_polyScale, Int.cast_neg, Int.cast_one]; ring

private lemma polyEval_polyTrim (p : List ℤ) (x : ℝ) : polyEval (polyTrim p) x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]; split_ifs with h
    · rcases h with ⟨htp, rfl⟩
      rw [htp, polyEval_nil] at ih
      simp only [polyEval_cons, Int.cast_zero, ← ih, mul_zero, add_zero, polyEval_nil]
    · simp only [polyEval_cons, ih]

private lemma div_eq_div_of_polyTrim_sub {p1 q1 p2 q2 : List ℤ} {x : ℝ}
    (hq1 : polyEval q1 x ≠ 0) (hq2 : polyEval q2 x ≠ 0)
    (h : polyTrim (polySub (polyMul p1 q2) (polyMul p2 q1)) = []) :
    polyEval p1 x / polyEval q1 x = polyEval p2 x / polyEval q2 x := by
  have heq : polyEval (polyTrim (polySub (polyMul p1 q2) (polyMul p2 q1))) x = 0 := by
    rw [h, polyEval_nil]
  rw [polyEval_polyTrim, polyEval_polySub, polyEval_polyMul, polyEval_polyMul] at heq
  rw [div_eq_div_iff hq1 hq2]; linarith

private lemma polyEval_pos_of_nonneg_last {p : List ℤ} {x : ℝ} (hx : 0 < x)
    (hne : p ≠ []) (hnonneg : ∀ c ∈ p, 0 ≤ c) (hlast : 0 < p.getLast hne) :
    0 < polyEval p x := by
  induction p with
  | nil => contradiction
  | cons a p ih => cases p with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hlast
      simp only [polyEval_cons, polyEval_nil, mul_zero, add_zero, ha]
    | cons b p =>
      have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnonneg a List.mem_cons_self
      have hne' : b :: p ≠ [] := List.cons_ne_nil b p
      have hnonneg' : ∀ c ∈ b :: p, 0 ≤ c := fun c hc ↦ hnonneg c (List.mem_cons_of_mem a hc)
      have hlast' : 0 < (b :: p).getLast hne' := by
        simpa [List.getLast_cons hne'] using hlast
      have hmul : 0 < x * polyEval (b :: p) x := mul_pos hx (ih hne' hnonneg' hlast')
      rw [polyEval_cons]; linarith

private def xuYouNum : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 3 | 5 => -3 | 6 => 79 | 7 => -79
  | 8 => 7230 | 9 => -7230 | 10 => 4146631 | 11 => -4146631
  | 12 => 306232774533 | 13 => -306232774533 | _ => 0

private def xuYouDen : ℕ → ℤ
  | 1 => 2 | 2 => 6 | 3 => 6 | 4 => 5 | 5 => 5 | 6 => 126 | 7 => 126
  | 8 => 6241 | 9 => 6241 | 10 => 3833346 | 11 => 3833346
  | 12 => 179081182865 | 13 => 179081182865 | _ => 1

private lemma xuYouCoeff_eq_num_div_den {j : ℕ} (hj1 : 1 ≤ j) (hj13 : j ≤ 13) :
    (xuYouCoeff j : ℝ) = (xuYouNum j : ℝ) / (xuYouDen j : ℝ) := by
  interval_cases j <;> simp only [xuYouCoeff_one, xuYouCoeff_two, xuYouCoeff_three,
    xuYouCoeff_four, xuYouCoeff_five, xuYouCoeff_six, xuYouCoeff_seven, xuYouCoeff_eight,
    xuYouCoeff_nine, xuYouCoeff_ten, xuYouCoeff_eleven, xuYouCoeff_twelve, xuYouCoeff_thirteen,
    xuYouNum, xuYouDen] <;> norm_num

private lemma xuYouDen_pos {j : ℕ} : 0 < xuYouDen j := by
  rcases le_or_gt j 13 with hj13 | hj14
  · interval_cases j <;> simp [xuYouDen]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj14; simp [xuYouDen]

private def cfDenomPoly : ℕ → ℕ → List ℤ × List ℤ
  | j, 0 => ([xuYouNum j, xuYouDen j], [xuYouDen j])
  | j, m + 1 => let pq := cfDenomPoly (j + 1) m
    (0 :: polyAdd (polyScale (xuYouDen j) pq.1) (polyScale (xuYouNum j) pq.2),
      polyScale (xuYouDen j) pq.1)

private lemma eulerCFDenom_xuYou_eq_polyEval (x : ℝ) (j m : ℕ) (hj : 1 ≤ j) (hjm : j + m ≤ 13)
    (hden : ∀ r ≤ m, eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x (j + r) (m - r) ≠ 0) :
    let pq := cfDenomPoly j m
    polyEval pq.2 x ≠ 0 ∧
      eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x j m = polyEval pq.1 x / polyEval pq.2 x := by
  induction m generalizing j with
  | zero =>
    have hd_ne : (xuYouDen j : ℝ) ≠ 0 := by exact_mod_cast (xuYouDen_pos (j := j)).ne'
    refine ⟨by simpa [cfDenomPoly, polyEval_cons, polyEval_nil] using hd_ne, ?_⟩
    simp only [cfDenomPoly, eulerCFDenom_zero, xuYouCoeff_eq_num_div_den hj hjm,
      polyEval_cons, polyEval_nil, mul_zero, add_zero]
    field_simp; ring
  | succ m ih =>
    have hsub := ih (j + 1) (by omega) (by omega) fun r hr ↦ by
      have h0 := hden (r + 1) (by omega)
      rwa [show j + (r + 1) = j + 1 + r by omega, show m + 1 - (r + 1) = m - r by omega] at h0
    have hne : eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x (j + 1) m ≠ 0 := by
      simpa using hden 1 (Nat.succ_le_succ (Nat.zero_le m))
    rcases hsub with ⟨_, heq⟩
    have hp_ne : polyEval (cfDenomPoly (j + 1) m).1 x ≠ 0 := fun hp0 ↦
      hne (by rw [heq, hp0, zero_div])
    have hd_ne : (xuYouDen j : ℝ) ≠ 0 := by exact_mod_cast (xuYouDen_pos (j := j)).ne'
    refine ⟨by simp only [cfDenomPoly, polyEval_polyScale]; exact mul_ne_zero hd_ne hp_ne, ?_⟩
    simp only [cfDenomPoly, eulerCFDenom_succ, xuYouCoeff_eq_num_div_den hj (by omega), heq,
      polyEval_cons, Int.cast_zero, zero_add, polyEval_polyAdd, polyEval_polyScale]
    field_simp

private def xuYouRatND : ℕ → List ℤ × List ℤ
  | 1 => ([1], [0, 2])
  | 2 => ([3], [1, 6])
  | 3 => ([-1, 6], [0, 0, 12])
  | 4 => ([13, 30], [6, 36, 60])
  | 5 => ([3, -5, 30], [0, 6, 0, 60])
  | 6 => ([1405, 1740, 3780], [474, 3600, 4740, 7560])
  | 7 => ([-79, 600, -210, 1260], [0, 0, 1200, 0, 2520])
  | 8 => ([964337, 2646000, 2599730, 2621220], [380780, 2892000, 6304200, 6073200, 5242440])
  | 9 => ([2410, -6097, 39900, -5530, 33180], [0, 4820, 0, 79800, 0, 66360])
  | 10 => ([757663907, 1462202322, 3663389030, 1473250800, 1610005320],
      [252996980, 2155378680, 4188622200, 7907306400, 3483170040, 3220010640])
  | 11 => ([-262445, 2235870, -1311429, 8202600, -556710, 3340260],
      [0, 0, 4471740, 0, 16405200, 0, 6680520])
  | 12 => ([3604759235968501, 11032319618513046, 17366281558290420, 19958033982902400,
        7661417445218460, 4964130389017800],
      [1333929635059140, 11364260142657240, 28730241581806800, 41691368570695200,
        42745658802489720, 16977545020109520, 9928260778035600])
  | 13 => ([12706754130, -39577260671, 273678690600, -66288226620, 407186827740,
        -15762446700, 94574680200],
      [0, 25413508260, 0, 547357381200, 0, 814373655480, 0, 189149360400])
  | _ => ([0], [1])

private lemma xuYouRatND_snd_pos_data :
    ∀ k ∈ Finset.Icc 1 13,
      let q := (xuYouRatND k).2
      q ≠ [] ∧ (∀ c ∈ q, 0 ≤ c) ∧ q.getLast?.any (0 < ·) := by decide

private lemma polyEval_xuYouRatND_snd_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) : 0 < polyEval (xuYouRatND k).2 x := by
  rcases xuYouRatND_snd_pos_data k (Finset.mem_Icc.mpr ⟨hk1, hk13⟩) with ⟨hne, hnonneg, hlast_opt⟩
  have hlast : 0 < (xuYouRatND k).2.getLast hne := by
    rw [List.getLast?_eq_some_getLast hne] at hlast_opt; simpa using hlast_opt
  exact polyEval_pos_of_nonneg_last hx hne hnonneg hlast

private lemma xuYouRat_eq_polyEval {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) :
    xuYouRat k x = polyEval (xuYouRatND k).1 x / polyEval (xuYouRatND k).2 x := by
  interval_cases k <;>
    simp only [xuYouRat_one, xuYouRat_two, xuYouRat_three, xuYouRat_four, xuYouRat_five,
      xuYouRat_six, xuYouRat_seven, xuYouRat_eight, xuYouRat_nine, xuYouRat_ten,
      xuYouRat_eleven, xuYouRat_twelve, xuYouRat_thirteen, xuYouRatND, polyEval_cons,
      polyEval_nil] <;> norm_num <;> field_simp <;> ring

private lemma xuYouRatND_match :
    ∀ k ∈ Finset.Icc 2 13,
      let cfP := cfDenomPoly 2 (k - 2)
      let nd := xuYouRatND k
      polyTrim (polySub (polyMul cfP.2 nd.2) (polyMul nd.1 (polyScale 2 cfP.1))) = [] := by decide

private lemma xuYouRem_eq_xuYouRat_of_denoms {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x)
    (hden : ∀ j m, 2 ≤ j → j + m ≤ k →
      eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x j m ≠ 0) :
    xuYouRem k x = xuYouRat k x := by
  rw [xuYouRat_eq_polyEval hk1 hk13 hx, xuYouRem_def]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [eulerCF_one, xuYouCoeff_one, xuYouRatND, polyEval_cons, polyEval_nil]
    norm_num; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have hpoly := eulerCFDenom_xuYou_eq_polyEval x 2 m (by omega) (by omega) fun r hr ↦
      hden (2 + r) (m - r) (by omega) (by omega)
    rcases hpoly with ⟨_, hcf_den⟩
    have hm_ne : eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) x 2 m ≠ 0 := hden 2 m le_rfl (by omega)
    have hp_ne : polyEval (cfDenomPoly 2 m).1 x ≠ 0 := fun hp0 ↦
      hm_ne (by rw [hcf_den, hp0, zero_div])
    have h2p_ne : polyEval (polyScale 2 (cfDenomPoly 2 m).1) x ≠ 0 := by
      rw [polyEval_polyScale]; exact mul_ne_zero (by norm_num) hp_ne
    have hnd_pos : 0 < polyEval (xuYouRatND (m + 2)).2 x := polyEval_xuYouRatND_snd_pos hk1 hk13 hx
    have hmatch := xuYouRatND_match (m + 2) (Finset.mem_Icc.mpr ⟨hk2, hk13⟩)
    simp only [Nat.add_sub_cancel] at hmatch
    have hdiv := div_eq_div_of_polyTrim_sub h2p_ne hnd_pos.ne' hmatch
    rw [eulerCF_add_two, hcf_den, xuYouCoeff_one, polyEval_polyScale] at *
    norm_num at hdiv ⊢; rw [← hdiv]; field_simp

/-- On `x ≥ 2`, `xuYouRem k x` equals the explicit rational function
`xuYouRat k x` for every `1 ≤ k ≤ 13`. -/
theorem xuYouRem_eq_xuYouRat_of_two_le {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 2 ≤ x) :
    xuYouRem k x = xuYouRat k x :=
  xuYouRem_eq_xuYouRat_of_denoms hk1 hk13 (by linarith) fun _ _ hj hjm ↦
    (eulerCFDenom_xuYouCoeff_pos_of_two_le hj (by omega) hx).ne'

private def cfDenomPair : ℕ → ℕ → ℤ × ℤ
  | j, 0 => (xuYouDen j + xuYouNum j, xuYouDen j)
  | j, m + 1 => let pq := cfDenomPair (j + 1) m
    (xuYouDen j * pq.1 + xuYouNum j * pq.2, xuYouDen j * pq.1)

private lemma eulerCFDenom_xuYou_one_eq_pair (j m : ℕ) (hj : 1 ≤ j) (hjm : j + m ≤ 13)
    (hne : ∀ r ≤ m, (cfDenomPair (j + r) (m - r)).1 ≠ 0 ∧
      (cfDenomPair (j + r) (m - r)).2 ≠ 0) :
    eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) 1 j m =
      ((cfDenomPair j m).1 : ℝ) / ((cfDenomPair j m).2 : ℝ) := by
  induction m generalizing j with
  | zero =>
    have hd_ne : (xuYouDen j : ℝ) ≠ 0 := by exact_mod_cast (xuYouDen_pos (j := j)).ne'
    simp only [eulerCFDenom_zero, cfDenomPair, xuYouCoeff_eq_num_div_den hj hjm]
    push_cast; field_simp
  | succ m ih =>
    have hsub := ih (j + 1) (by omega) (by omega) fun r hr ↦ by
      have h0 := hne (r + 1) (by omega)
      rwa [show j + (r + 1) = j + 1 + r by omega, show m + 1 - (r + 1) = m - r by omega] at h0
    have h1_pair := hne 1 (Nat.succ_le_succ (Nat.zero_le m))
    simp only [Nat.add_sub_cancel] at h1_pair
    have hp_ne : ((cfDenomPair (j + 1) m).1 : ℝ) ≠ 0 := by exact_mod_cast h1_pair.1
    have hq_ne : ((cfDenomPair (j + 1) m).2 : ℝ) ≠ 0 := by exact_mod_cast h1_pair.2
    have hd_ne : (xuYouDen j : ℝ) ≠ 0 := by exact_mod_cast (xuYouDen_pos (j := j)).ne'
    simp only [eulerCFDenom_succ, cfDenomPair, xuYouCoeff_eq_num_div_den hj (by omega), hsub]
    push_cast; field_simp

private lemma cfDenomPair_ne_zero :
    ∀ j ∈ Finset.Icc 2 13, ∀ m ∈ Finset.range (14 - j),
      (cfDenomPair j m).1 ≠ 0 ∧ (cfDenomPair j m).2 ≠ 0 := by decide

/-- For every natural number `n ≥ 1`, every intermediate denominator `eulerCFDenom` of the Xu-You
continued fraction up to depth `13` is nonzero. -/
theorem eulerCFDenom_xuYouCoeff_nat_ne_zero {j m n : ℕ} (hj : 2 ≤ j) (hjm : j + m ≤ 13)
    (hn : 1 ≤ n) :
    eulerCFDenom (fun i ↦ (xuYouCoeff i : ℝ)) (n : ℝ) j m ≠ 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpair : ∀ r ≤ m, (cfDenomPair (j + r) (m - r)).1 ≠ 0 ∧
        (cfDenomPair (j + r) (m - r)).2 ≠ 0 := fun r hr ↦
      cfDenomPair_ne_zero (j + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (m - r) (Finset.mem_range.mpr (by omega))
    have heq := eulerCFDenom_xuYou_one_eq_pair j m (by omega) hjm hpair
    have h0 := hpair 0 (Nat.zero_le m)
    simp only [Nat.add_zero, Nat.sub_zero] at h0
    rw [Nat.cast_one, heq]
    exact div_ne_zero (by exact_mod_cast h0.1) (by exact_mod_cast h0.2)
  · exact (eulerCFDenom_xuYouCoeff_pos_of_two_le hj hjm (by exact_mod_cast hn2)).ne'

/-- At `x = 1`, `xuYouRem k 1` equals `xuYouRat k 1` for every `1 ≤ k ≤ 13`. -/
theorem xuYouRem_one_eq_xuYouRat_one {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    xuYouRem k 1 = xuYouRat k 1 :=
  xuYouRem_eq_xuYouRat_of_denoms hk1 hk13 zero_lt_one fun _ _ hj hjm ↦ by
    simpa using eulerCFDenom_xuYouCoeff_nat_ne_zero hj (by omega) le_rfl

/-- For every `1 ≤ k ≤ 13` and every natural number `n ≥ 1`, `xuYouRem k n` equals the
explicit rational function `xuYouRat k n`. -/
theorem xuYouRem_nat_eq_xuYouRat {k n : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) (hn : 1 ≤ n) :
    xuYouRem k n = xuYouRat k n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using xuYouRem_one_eq_xuYouRat_one hk1 hk13
  · exact xuYouRem_eq_xuYouRat_of_two_le hk1 hk13 (by exact_mod_cast hn2)

private lemma eulerCFDenom_step_pos_gt {a : ℕ → ℝ} {x c : ℝ} {j m : ℕ}
    (ha : a j = c) (hc : 0 < c) (hd_pos : 0 < eulerCFDenom a x (j + 1) m) (hx : 0 < x) :
    x < eulerCFDenom a x j (m + 1) := by
  rw [eulerCFDenom_succ, ha]
  exact lt_add_of_pos_right x (div_pos (mul_pos hc hx) hd_pos)

private lemma eulerCFDenom_step_neg_bound {a : ℕ → ℝ} {x c : ℝ} {j m : ℕ}
    (ha : a j = -c) (hc : 0 < c) (hd_gt : x < eulerCFDenom a x (j + 1) m) (hx : 0 < x) :
    x - c < eulerCFDenom a x j (m + 1) := by
  have hd_pos : 0 < eulerCFDenom a x (j + 1) m := lt_trans hx hd_gt
  have hrat : x / eulerCFDenom a x (j + 1) m < 1 := (div_lt_one hd_pos).mpr hd_gt
  have hmul : c * (x / eulerCFDenom a x (j + 1) m) < c := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hrat hc
  rw [eulerCFDenom_succ, ha, neg_mul, neg_div, mul_div_assoc]; linarith

private lemma eulerCFDenom_step_pos_forall {a : ℕ → ℝ} (x : ℝ) {c : ℝ} {j M : ℕ}
    (ha : a j = c) (hc : 0 < c) (hx : 0 < x)
    (hprev : ∀ m ≤ M, 0 < eulerCFDenom a x (j + 1) m) :
    ∀ m ≤ M + 1, x < eulerCFDenom a x j m
  | 0, _ => by rw [eulerCFDenom_zero, ha]; linarith
  | m + 1, _ => by
    rw [eulerCFDenom_succ, ha]
    exact lt_add_of_pos_right x (div_pos (mul_pos hc hx) (hprev m (by omega)))

private lemma eulerCFDenom_step_neg_forall {a : ℕ → ℝ} (x : ℝ) {c : ℝ} {j M : ℕ}
    (ha : a j = -c) (hc : 0 < c) (hx : 0 < x)
    (hprev : ∀ m ≤ M, x < eulerCFDenom a x (j + 1) m) :
    ∀ m ≤ M + 1, x - c ≤ eulerCFDenom a x j m
  | 0, _ => by rw [eulerCFDenom_zero, ha]; linarith
  | m + 1, _ => (eulerCFDenom_step_neg_bound ha hc (hprev m (by omega)) hx).le

private lemma eq29_coeff {a : ℕ → ℝ} (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ)) :
    a 1 = 1 / 2 ∧ a 2 = 1 / 6 ∧ a 3 = -(1 / 6) ∧ a 4 = 3 / 5 ∧ a 5 = -(3 / 5) ∧
      a 6 = 79 / 126 ∧ a 7 = -(79 / 126) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [rw [ha 1 (by omega) (by omega), xuYouCoeff_one];
     rw [ha 2 (by omega) (by omega), xuYouCoeff_two];
     rw [ha 3 (by omega) (by omega), xuYouCoeff_three];
     rw [ha 4 (by omega) (by omega), xuYouCoeff_four];
     rw [ha 5 (by omega) (by omega), xuYouCoeff_five];
     rw [ha 6 (by omega) (by omega), xuYouCoeff_six];
     rw [ha 7 (by omega) (by omega), xuYouCoeff_seven]] <;> norm_num

/-- For `max 2 (|a8| + 2) ≤ x` and any `a` matching `xuYouCoeff` on `1..7` with `a 8 = a8`,
all intermediate denominators `eulerCFDenom a x j m` up to depth `8` are strictly positive. -/
theorem eulerCFDenom_eight_param_pos {a : ℕ → ℝ} {a8 x : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ))
    (ha8 : a 8 = a8) (hx : max 2 (|a8| + 2) ≤ x)
    {j m : ℕ} (hj : 2 ≤ j) (hjm : j + m ≤ 8) :
    0 < eulerCFDenom a x j m := by
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxa : |a8| + 2 ≤ x := le_trans (le_max_right _ _) hx
  rcases eq29_coeff ha with ⟨_, ha2, ha3, ha4, ha5, ha6, ha7⟩
  have h80 : 2 ≤ eulerCFDenom a x 8 0 := by rw [eulerCFDenom_zero, ha8]; linarith [neg_le_abs a8]
  have h7 : ∀ m ≤ 1, (173 / 252 : ℝ) * x ≤ eulerCFDenom a x 7 m := by
    intro m hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rw [eulerCFDenom_zero, ha7]; linarith
    · rw [eulerCFDenom_succ, ha7, neg_mul, neg_div, mul_div_assoc]
      have hinv := div_le_div_of_nonneg_left (a := x) (by linarith) (by norm_num) h80; linarith
  have h6 := eulerCFDenom_step_pos_forall x ha6 (by norm_num) (by linarith)
    fun m hm ↦ by linarith [h7 m hm]
  have h5 := eulerCFDenom_step_neg_forall x ha5 (by norm_num) (by linarith) h6
  have h4 := eulerCFDenom_step_pos_forall x ha4 (by norm_num) (by linarith)
    fun m hm ↦ by linarith [h5 m hm]
  have h3 := eulerCFDenom_step_neg_forall x ha3 (by norm_num) (by linarith) h4
  have h2 := eulerCFDenom_step_pos_forall x ha2 (by norm_num) (by linarith)
    fun m hm ↦ by linarith [h3 m hm]
  have hj8 : j ≤ 8 := by omega
  interval_cases j
  · exact lt_trans (by linarith) (h2 m (by omega))
  · linarith [h3 m (by omega)]
  · exact lt_trans (by linarith) (h4 m (by omega))
  · linarith [h5 m (by omega)]
  · exact lt_trans (by linarith) (h6 m (by omega))
  · linarith [h7 m (by omega)]
  · have hm0 : m = 0 := by omega
    subst hm0; linarith

private lemma cf_cancel_x {x n d P Q : ℝ} (hx : x ≠ 0) (hd : d ≠ 0) (hP : P ≠ 0) :
    x + n / d * x / (x * P / (d * Q)) = (x * P + n * Q) / P := by
  have h1 : x * P ≠ 0 := mul_ne_zero hx hP
  field_simp

private lemma cf_step_odd {x n d P Q : ℝ} (hd : d ≠ 0) (hP : P ≠ 0) :
    x + -(n / d) * x / (P / Q) = x * (d * P - n * Q) / (d * P) := by
  field_simp; ring

/-- Parametric rational expression for `eulerCF a 8 x` when `a` matches `xuYouCoeff`
on `1..7` and `a 8 = a8`, for `max 2 (|a8| + 2) ≤ x`. -/
theorem eulerCF_eight_param {a : ℕ → ℝ} {a8 x : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ))
    (ha8 : a 8 = a8) (hx : max 2 (|a8| + 2) ≤ x) :
    eulerCF a 8 x =
      (-237 + 1405 * a8 + 1800 * x + 1740 * a8 * x - 630 * x ^ 2 +
          3780 * a8 * x ^ 2 + 3780 * x ^ 3) /
        (6 * (79 * a8 + 600 * a8 * x + 600 * x ^ 2 + 790 * a8 * x ^ 2 +
          1260 * a8 * x ^ 3 + 1260 * x ^ 4)) := by
  have hx0 : x ≠ 0 := by linarith [le_trans (le_max_left _ _) hx]
  have hpos : ∀ j m, 2 ≤ j → j + m ≤ 8 → eulerCFDenom a x j m ≠ 0 := fun j m hj hjm ↦
    (eulerCFDenom_eight_param_pos ha ha8 hx hj hjm).ne'
  rcases eq29_coeff ha with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  have h80_ne : x + a8 ≠ 0 := by
    simpa only [eulerCFDenom_zero, ha8] using hpos 8 0 (by omega) (by omega)
  have h71_eq : eulerCFDenom a x 7 1 = x * (-79 + 126 * a8 + 126 * x) / (126 * (x + a8)) := by
    rw [eulerCFDenom_succ, eulerCFDenom_zero, ha7, ha8]; field_simp; ring
  have h71_ne : -79 + 126 * a8 + 126 * x ≠ 0 := fun h0 ↦
    hpos 7 1 (by omega) (by omega) (by rw [h71_eq, h0, mul_zero, zero_div])
  have h62_eq : eulerCFDenom a x 6 2 =
      (79 * a8 + 126 * a8 * x + 126 * x ^ 2) / (-79 + 126 * a8 + 126 * x) := by
    rw [eulerCFDenom_succ, h71_eq, ha6, cf_cancel_x hx0 (by norm_num) h71_ne]; ring
  have h62_ne : 79 * a8 + 126 * a8 * x + 126 * x ^ 2 ≠ 0 := fun h0 ↦
    hpos 6 2 (by omega) (by omega) (by rw [h62_eq, h0, zero_div])
  have h53_eq : eulerCFDenom a x 5 3 = x * (237 + 17 * a8 - 378 * x + 630 * a8 * x +
      630 * x ^ 2) / (5 * (79 * a8 + 126 * a8 * x + 126 * x ^ 2)) := by
    rw [eulerCFDenom_succ, h62_eq, ha5, cf_step_odd (by norm_num) h62_ne]; ring
  have h53_ne : 237 + 17 * a8 - 378 * x + 630 * a8 * x + 630 * x ^ 2 ≠ 0 := fun h0 ↦
    hpos 5 3 (by omega) (by omega) (by rw [h53_eq, h0, mul_zero, zero_div])
  have h44_eq : eulerCFDenom a x 4 4 = (237 * a8 + 237 * x + 395 * a8 * x + 630 * a8 * x ^ 2 +
      630 * x ^ 3) / (237 + 17 * a8 - 378 * x + 630 * a8 * x + 630 * x ^ 2) := by
    rw [eulerCFDenom_succ, h53_eq, ha4, cf_cancel_x hx0 (by norm_num) h53_ne]; ring
  have h44_ne : 237 * a8 + 237 * x + 395 * a8 * x + 630 * a8 * x ^ 2 + 630 * x ^ 3 ≠ 0 := fun h0 ↦
    hpos 4 4 (by omega) (by omega) (by rw [h44_eq, h0, zero_div])
  have h35_eq : eulerCFDenom a x 3 5 = x * (-237 + 1405 * a8 + 1800 * x + 1740 * a8 * x -
      630 * x ^ 2 + 3780 * a8 * x ^ 2 + 3780 * x ^ 3) /
      (6 * (237 * a8 + 237 * x + 395 * a8 * x + 630 * a8 * x ^ 2 + 630 * x ^ 3)) := by
    rw [eulerCFDenom_succ, h44_eq, ha3, cf_step_odd (by norm_num) h44_ne]; ring
  have h35_ne : -237 + 1405 * a8 + 1800 * x + 1740 * a8 * x - 630 * x ^ 2 + 3780 * a8 * x ^ 2 +
      3780 * x ^ 3 ≠ 0 := fun h0 ↦
    hpos 3 5 (by omega) (by omega) (by rw [h35_eq, h0, mul_zero, zero_div])
  have h26_eq : eulerCFDenom a x 2 6 = 3 * (79 * a8 + 600 * a8 * x + 600 * x ^ 2 +
      790 * a8 * x ^ 2 + 1260 * a8 * x ^ 3 + 1260 * x ^ 4) / (-237 + 1405 * a8 + 1800 * x +
      1740 * a8 * x - 630 * x ^ 2 + 3780 * a8 * x ^ 2 + 3780 * x ^ 3) := by
    rw [eulerCFDenom_succ, h35_eq, ha2, cf_cancel_x hx0 (by norm_num) h35_ne]; ring
  have h26_ne : 79 * a8 + 600 * a8 * x + 600 * x ^ 2 + 790 * a8 * x ^ 2 + 1260 * a8 * x ^ 3 +
      1260 * x ^ 4 ≠ 0 := fun h0 ↦
    hpos 2 6 (by omega) (by omega) (by rw [h26_eq, h0, mul_zero, zero_div])
  rw [eulerCF_add_two, h26_eq, ha1]; field_simp; ring

/-- For `1 ≤ k ≤ 13`, the rational approximation `xuYouRat k x` tends to `0` as `x → +∞`. -/
theorem tendsto_xuYouRat_atTop_zero {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (xuYouRat k) atTop (𝓝 0) :=
  (tendsto_eulerCF_atTop_zero (fun j ↦ (xuYouCoeff j : ℝ)) k).congr'
    (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        exact xuYouRem_eq_xuYouRat_of_two_le hk1 hk13 hx)

/-- For `1 ≤ k ≤ 13`, `xuYouRem k n` tends to `0` as `n → ∞`. -/
theorem tendsto_xuYouRem_nat_atTop_zero {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (fun n : ℕ ↦ xuYouRem k n) atTop (𝓝 0) :=
  ((tendsto_xuYouRat_atTop_zero hk1 hk13).comp tendsto_natCast_atTop_atTop).congr'
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact (xuYouRem_nat_eq_xuYouRat hk1 hk13 hn).symm)

/-- For `1 ≤ k ≤ 13`, the Xu-You continued-fraction sequence `xuYouSeq k n` converges to
`Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_xuYouSeq {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (xuYouSeq k) atTop (𝓝 eulerMascheroniConstant) := by
  have hlim := tendsto_eulerMascheroniApprox.sub (tendsto_xuYouRem_nat_atTop_zero hk1 hk13)
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ by rw [xuYouSeq_eq_sub, eulerMascheroniApprox_def]

/-! ### Open Problem Predicates -/

/-- Optimality of a continued-fraction coefficient sequence `a` up to order `m`: for every
`1 ≤ k ≤ m`, `n ^ k * (eulerCFSeq a k n - γ) → 0` as `n → ∞`. -/
def IsOptimalEulerCFUpTo (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m →
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0)

/-- Definitional unfolding of `IsOptimalEulerCFUpTo`. -/
theorem isOptimalEulerCFUpTo_def (m : ℕ) (a : ℕ → ℝ) :
    IsOptimalEulerCFUpTo m a = (∀ k : ℕ, 1 ≤ k → k ≤ m → Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem isOptimalEulerCFUpTo_iff (m : ℕ) (a : ℕ → ℝ) :
    IsOptimalEulerCFUpTo m a ↔ ∀ k : ℕ, 1 ≤ k → k ≤ m → Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0) := by rfl

/-- Full optimality of a continued-fraction coefficient sequence `a`: for every `k ≥ 1`,
`n ^ k * (eulerCFSeq a k n - γ) → 0` as `n → ∞`. -/
def IsOptimalEulerCF (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0)

/-- Definitional unfolding of `IsOptimalEulerCF`. -/
theorem isOptimalEulerCF_def (a : ℕ → ℝ) :
    IsOptimalEulerCF a = (∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem isOptimalEulerCF_iff (a : ℕ → ℝ) :
    IsOptimalEulerCF a ↔ ∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ k * (eulerCFSeq a k n - eulerMascheroniConstant)) atTop (𝓝 0) := by rfl

/-- The Xu-You alternating problem: there exists an optimal continued-fraction sequence `a`, and
every optimal sequence satisfies `a (2 * k + 1) = -a (2 * k)` for all `k ≥ 1`. -/
def EulerMascheroniCFAlternatingProblem : Prop :=
  (∃ a : ℕ → ℝ, IsOptimalEulerCF a) ∧
    ∀ a : ℕ → ℝ, IsOptimalEulerCF a → ∀ k : ℕ, 1 ≤ k → a (2 * k + 1) = -a (2 * k)

/-- Definitional unfolding of `EulerMascheroniCFAlternatingProblem`. -/
theorem eulerMascheroniCFAlternatingProblem_def :
    EulerMascheroniCFAlternatingProblem = ((∃ a : ℕ → ℝ, IsOptimalEulerCF a) ∧
      ∀ a : ℕ → ℝ, IsOptimalEulerCF a → ∀ k : ℕ, 1 ≤ k → a (2 * k + 1) = -a (2 * k)) := by rfl

@[simp, grind =] theorem eulerMascheroniCFAlternatingProblem_iff :
    EulerMascheroniCFAlternatingProblem ↔ (∃ a : ℕ → ℝ, IsOptimalEulerCF a) ∧
      ∀ a : ℕ → ℝ, IsOptimalEulerCF a → ∀ k : ℕ, 1 ≤ k → a (2 * k + 1) = -a (2 * k) := by rfl

end Papers.arxiv_1407_3865
