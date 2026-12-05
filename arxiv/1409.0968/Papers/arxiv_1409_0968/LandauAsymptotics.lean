module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cao, Hongmin Xu, Xu You,
   "Multiple-correction and Faster Approximation", arXiv:1409.0968,
   https://arxiv.org/abs/1409.0968. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1409_0968.Lemmas
public import Papers.arxiv_1409_0968.Watson
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_1409_0968.PolyEval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Landau Constant Asymptotics

Formalizes the three-step multiple-correction asymptotics for the Landau constants `G(n)` from
Section 4.2 of `arXiv:1409.0968`, including sharp repairs and counterexamples for printed
discrepancies.

## Source correspondence

* `main.tex` (Section 4.2, `L690–907`):
  - Step 1 (`(4.29)`–`(4.38)`): `gamma_duplication`, `landauConstant_sub_prev`,
    `erratum_G_diff_16sq_disproof_at_one`, `erratum_G_diff_16sq_disproof`, `u0_sub_succ`,
    `qApprox_eight_eq`, `qApprox_nine_eq`, `qApprox_nine_sub_eight_isBigO`,
    `q_succ_sub_qApprox_eight_isBigO`, `q_succ_series15_isBigO`,
    `log_three_quarter_diff_order3_isBigO`, `C0Landau`, `u0_diff_isBigO`, `tendsto_u0_sq_mul`.
  - Step 2 (`(4.39)`–`(4.46)`): `eta1LandauParam`, `u1LandauParam`,
    `log_three_quarter_diff_isBigO`, `inv_quad_diff_isBigO`, `sigmaLandau`,
    `u1LandauParam_diff_isBigO`, `landau2_params_unique`, `phi1Landau`, `eta1Landau`, `u1Landau`,
    `C1Landau`, `u1Landau_diff_isBigO`, `tendsto_u1Landau_atTop`, `tendsto_u1Landau_atTop_rate`.
  - Step 3, Theorem 3, and Remark 8 (`(4.47)`–`(4.55)`, `L854–907`): `C2LandauTex`, `C2Landau`,
    `phi2Landau`, `eta2Landau`, `u2Landau`, `u2Landau_diff_isBigO`, `tendsto_u2Landau_diff`,
    `tendsto_u2Landau_rate`, `erratum_thm3_diff_disproof`, `erratum_thm3_rate_disproof`,
    `erratum_phi2Landau_missing_pow5_disproof`.

## Formalization notes

* Equation `(4.30)` (`L712`): prints `16^2` instead of `16^n` (`n = 2` coincides; refuted at
  `n = 1` by `erratum_G_diff_16sq_disproof_at_one` and for `n ≥ 1` by
  `erratum_G_diff_16sq_disproof`, repaired by `landauConstant_sub_prev`).
* Equation `(4.47)` (`L857`): prints `b_5 n` instead of `b_5 n^5` in the denominator expansion
  for `Φ₂(6; n)` (`erratum_phi2Landau_missing_pow5_disproof`).
* Equation `(4.50)` & Theorem 3 `(4.54)–(4.55)` (`L874`, `L896–899`): print a leading minus sign
  in `C₂`, whereas the true limit is positive (`erratum_thm3_diff_disproof`,
  `erratum_thm3_rate_disproof`, repaired by `tendsto_u2Landau_diff` and `tendsto_u2Landau_rate`).
-/

open Filter Topology
open scoped Nat

namespace Papers.arxiv_1409_0968

public section

/-! ### Step 1: Duplication Formula, Landau Differences, and `q(n)` Series -/

/-- Legendre's duplication formula relating `Γ(z)`, `Γ(z + 1/2)`, and `Γ(2z)`. -/
theorem gamma_duplication (z : ℝ) :
    (2 : ℝ) ^ (2 * z - 1) * Real.Gamma z * Real.Gamma (z + 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (2 * z) := by
  rw [mul_assoc, Real.Gamma_mul_Gamma_add_half z]
  have h2 : (2 : ℝ) ^ (2 * z - 1) * (2 : ℝ) ^ (1 - 2 * z) = 1 := by
    rw [← Real.rpow_add two_pos, show (2 * z - 1) + (1 - 2 * z) = 0 by ring, Real.rpow_zero]
  linear_combination (Real.sqrt Real.pi * Real.Gamma (2 * z)) * h2

/-- Repaired Landau constant difference identity with `16^n` in the gamma denominator (`1 ≤ n`). -/
theorem landauConstant_sub_prev {n : ℕ} (hn : 1 ≤ n) :
    landauConstant n - landauConstant (n - 1) =
        (Real.Gamma (2 * (n : ℝ) + 1)) ^ 2 / (16 ^ n * (Real.Gamma ((n : ℝ) + 1)) ^ 4) ∧
      landauConstant n - landauConstant (n - 1) =
        ((Nat.factorial (2 * n) : ℝ) / (4 ^ n * (Nat.factorial n : ℝ) ^ 2)) ^ 2 ∧
      landauConstant n - landauConstant (n - 1) = (1 / Real.pi) * q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have hdiff : landauConstant (m + 1) - landauConstant m =
      Real.centralBinomHalf (m + 1) ^ 2 := by rw [landauConstant_succ]; ring
  have hbin : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1)! : ℝ) ^ 2 = ((2 * (m + 1))! : ℝ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
    rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hc
    exact_mod_cast (by linarith : (2 * (m + 1)).choose (m + 1) * (m + 1)! ^ 2 = (2 * (m + 1))!)
  have hcb_fac : Real.centralBinomHalf (m + 1) =
      ((2 * (m + 1))! : ℝ) / (4 ^ (m + 1) * ((m + 1)! : ℝ) ^ 2) := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
      eq_div_of_mul_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hbin,
      div_div]; ring
  refine ⟨by rw [hdiff, hcb_fac, show (2 * ((m + 1 : ℕ) : ℝ) + 1) =
      ((2 * (m + 1) : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial, show (16 : ℝ) ^ (m + 1) = ((4 : ℝ) ^ (m + 1)) ^ 2 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, pow_right_comm]]; ring,
    by rw [hdiff, hcb_fac],
    by rw [hdiff, q_eq_pi_mul_centralBinomHalf_sq]; field_simp [Real.pi_ne_zero]⟩

/-- Disproof at `n = 1` of the literal difference formula having fixed `16^2` in the denominator. -/
theorem erratum_G_diff_16sq_disproof_at_one :
    landauConstant 1 - landauConstant 0 ≠
      (Real.Gamma (2 * (1 : ℝ) + 1)) ^ 2 / (16 ^ 2 * (Real.Gamma ((1 : ℝ) + 1)) ^ 4) := by
  have h := (landauConstant_sub_prev le_rfl).1
  rw [Nat.sub_self, Nat.cast_one] at h
  rw [h, show (2 * (1 : ℝ) + 1) = ((2 : ℕ) : ℝ) + 1 by norm_num,
    show ((1 : ℝ) + 1) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

/-- Disproof that the literal difference formula with fixed `16^2` holds for all `n ≥ 1`. -/
theorem erratum_G_diff_16sq_disproof :
    ¬ (∀ n : ℕ, 1 ≤ n → landauConstant n - landauConstant (n - 1) =
        (Real.Gamma (2 * (n : ℝ) + 1)) ^ 2 / (16 ^ 2 * (Real.Gamma ((n : ℝ) + 1)) ^ 4)) :=
  fun h ↦ erratum_G_diff_16sq_disproof_at_one (by simpa using h 1 le_rfl)

/-- Forward-difference identity for `u₀(n) - u₀(n + 1)` in terms of `q(n + 1)` and logarithms. -/
theorem u0_sub_succ (n : ℕ) :
    u0 n - u0 (n + 1) = -(1 / Real.pi) * q (n + 1) - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) +
      (1 / Real.pi) * Real.log ((n : ℝ) + 7 / 4) := by
  have hG := (landauConstant_sub_prev (by omega : 1 ≤ n + 1)).2.2
  rw [Nat.add_sub_cancel] at hG; rw [u0_def, u0_def]; push_cast
  rw [show ((n : ℝ) + 1 + 3 / 4) = (n : ℝ) + 7 / 4 by ring]; linarith

/-! ### Brouncker Rational Approximants `q₈`, `q₉` and Series Expansions -/

private lemma polyEval_all_zero {p : List ℤ} {x : ℝ} (hp : p.all (· == 0) = true) :
    polyEval p x = 0 := by
  induction p with | nil => simp | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    simp [polyEval_cons, hp.1, ih hp.2]

private def polyPow (p : List ℤ) : ℕ → List ℤ | 0 => [1] | k + 1 => polyMul p (polyPow p k)

private lemma polyEval_polyPow (p : List ℤ) (k : ℕ) (x : ℝ) :
    polyEval (polyPow p k) x = polyEval p x ^ k := by
  induction k with | zero => simp [polyPow] | succ k ih => simp [polyPow, ih, pow_succ']

private lemma isBigO_inv_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ b) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ a) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn _),
    abs_of_nonneg (pow_nonneg hnn _), one_mul, ← Nat.add_sub_of_le hab, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hnn _)
    (pow_le_one₀ hnn (inv_le_one_of_one_le₀ (by exact_mod_cast hn)))

private lemma rat_series_trunc_isBigO {f : ℕ → ℝ} {sNum : List ℤ} {sDen : ℤ} {m k : ℕ}
    (hk : k ≤ m) (h : (fun n : ℕ ↦ f n - polyEval sNum (n : ℝ)⁻¹ / (sDen : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m)) (hpre : checkPolySubPrefix sNum (sNum.take k) k = true) :
    (fun n : ℕ ↦ f n - polyEval (sNum.take k) (n : ℝ)⁻¹ / (sDen : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) :=
  ((h.trans (isBigO_inv_pow_of_le hk)).add ((isBigO_polyEval_inv_sub hpre).const_mul_left
    (sDen : ℝ)⁻¹)).congr (fun _ ↦ by ring) (fun _ ↦ rfl)

private def brounckerRat (j : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | m + 1 => let pq := brounckerRat (j + 1) m
    (polyScale ((2 * (j : ℤ) + 1) ^ 2) pq.2, polyAdd (polyMul [2, 8] pq.2) pq.1)

private lemma brounckerRat_spec (m j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ polyEval (brounckerRat j m).1 x ∧ 0 < polyEval (brounckerRat j m).2 x ∧
      brounckerDen j m (4 * x + 1) =
        polyEval (brounckerRat j m).1 x / polyEval (brounckerRat j m).2 x := by
  induction m generalizing j with | zero => simp [brounckerRat] | succ m ih =>
    rcases ih (j + 1) with ⟨hp, hq, hden⟩
    have hpos : 0 < polyEval (brounckerRat j (m + 1)).2 x := by
      simp only [brounckerRat, polyEval_add, polyEval_mul, polyEval_cons, polyEval_nil]
      norm_num; nlinarith
    refine ⟨by simp only [brounckerRat, polyEval_scale]; push_cast; positivity, hpos, ?_⟩
    rw [brounckerDen_succ, hden, show 2 * (4 * x + 1) + polyEval (brounckerRat (j + 1) m).1 x /
      polyEval (brounckerRat (j + 1) m).2 x = (2 * (4 * x + 1) * polyEval (brounckerRat (j + 1)
        m).2 x + polyEval (brounckerRat (j + 1) m).1 x) / polyEval (brounckerRat (j + 1) m).2 x by
      field_simp [hq.ne'], div_div_eq_mul_div, div_eq_div_iff (by nlinarith) hpos.ne']
    simp only [brounckerRat, polyEval_scale, polyEval_add, polyEval_mul, polyEval_cons,
      polyEval_nil]; push_cast; ring

private lemma qApprox_poly_of_check (k : ℕ) (num den : List ℤ)
    (hd1 : polyStrictPosAtNonneg (polyAdd (polyMul [1, 4] (brounckerRat 0 k).2)
      (brounckerRat 0 k).1) = true) (hd2 : polyStrictPosAtNonneg den = true)
    (hz : (polySub (polyMul (polyScale 4 (brounckerRat 0 k).2) den) (polyMul num
      (polyAdd (polyMul [1, 4] (brounckerRat 0 k).2) (brounckerRat 0 k).1))).all (· == 0) =
        true) (n : ℕ) : qApprox (k + 1) n = polyEval num (n : ℝ) / polyEval den (n : ℝ) := by
  rcases brounckerRat_spec k 0 (Nat.cast_nonneg n) with ⟨_, hq, hden⟩
  rw [qApprox_eq_four_div_add_brounckerDen, Nat.add_sub_cancel, hden, show (1 + 4 * (n : ℝ)) +
      polyEval (brounckerRat 0 k).1 (n : ℝ) / polyEval (brounckerRat 0 k).2 (n : ℝ) = polyEval
      (polyAdd (polyMul [1, 4] (brounckerRat 0 k).2) (brounckerRat 0 k).1) (n : ℝ) /
      polyEval (brounckerRat 0 k).2 (n : ℝ) by
        simp only [polyEval_add, polyEval_mul, polyEval_cons, polyEval_nil]
        field_simp [hq.ne']; ring,
    div_div_eq_mul_div, show 4 * polyEval (brounckerRat 0 k).2 (n : ℝ) =
      polyEval (polyScale 4 (brounckerRat 0 k).2) (n : ℝ) by simp,
    div_eq_div_iff (polyEval_pos_of_polyStrictPosAtNonneg hd1 (Nat.cast_nonneg n)).ne'
      (polyEval_pos_of_polyStrictPosAtNonneg hd2 (Nat.cast_nonneg n)).ne']
  have hev := polyEval_all_zero hz (x := (n : ℝ))
  simp only [polyEval_sub, polyEval_mul] at hev; linarith

private def q8Num : List ℤ :=
  [6115680, 35889024, 72375296, 122212352, 78970880, 70516736, 14680064, 8388608]
private def q8Den : List ℤ :=
  [2027025, 16392960, 57060864, 104833024, 144023552, 96993280, 74448896, 16777216, 8388608]
private def q9Num : List ℤ := [112074660, 569004288, 1602179584, 1947779072, 2407448576,
  1126694912, 829423616, 134217728, 67108864]
private def q9Den : List ℤ := [34459425, 286788420, 1011143808, 2153960960, 2578231296,
  2713829376, 1337720832, 865075200, 150994944, 67108864]

/-- Explicit rational formula for Brouncker's `8`-th convergent `q₈(n)`. -/
theorem qApprox_eight_eq (n : ℕ) : qApprox 8 n =
    (8388608 * (n : ℝ) ^ 7 + 14680064 * (n : ℝ) ^ 6 + 70516736 * (n : ℝ) ^ 5 + 78970880 *
      (n : ℝ) ^ 4 + 122212352 * (n : ℝ) ^ 3 + 72375296 * (n : ℝ) ^ 2 + 35889024 * (n : ℝ) +
      6115680) / (8388608 * (n : ℝ) ^ 8 + 16777216 * (n : ℝ) ^ 7 + 74448896 * (n : ℝ) ^ 6 +
      96993280 * (n : ℝ) ^ 5 + 144023552 * (n : ℝ) ^ 4 + 104833024 * (n : ℝ) ^ 3 + 57060864 *
      (n : ℝ) ^ 2 + 16392960 * (n : ℝ) + 2027025) := by
  rw [qApprox_poly_of_check 7 q8Num q8Den (by decide) (by decide) (by decide)]
  simp only [q8Num, q8Den, polyEval_cons, polyEval_nil]; ring

/-- Explicit rational formula for Brouncker's `9`-th convergent `q₉(n)`. -/
theorem qApprox_nine_eq (n : ℕ) : qApprox 9 n =
    (67108864 * (n : ℝ) ^ 8 + 134217728 * (n : ℝ) ^ 7 + 829423616 * (n : ℝ) ^ 6 + 1126694912 *
      (n : ℝ) ^ 5 + 2407448576 * (n : ℝ) ^ 4 + 1947779072 * (n : ℝ) ^ 3 + 1602179584 *
      (n : ℝ) ^ 2 + 569004288 * (n : ℝ) + 112074660) / (67108864 * (n : ℝ) ^ 9 + 150994944 *
      (n : ℝ) ^ 8 + 865075200 * (n : ℝ) ^ 7 + 1337720832 * (n : ℝ) ^ 6 + 2713829376 *
      (n : ℝ) ^ 5 + 2578231296 * (n : ℝ) ^ 4 + 2153960960 * (n : ℝ) ^ 3 + 1011143808 *
      (n : ℝ) ^ 2 + 286788420 * (n : ℝ) + 34459425) := by
  rw [qApprox_poly_of_check 8 q9Num q9Den (by decide) (by decide) (by decide)]
  simp only [q9Num, q9Den, polyEval_cons, polyEval_nil]; ring

private def q8InfNum : List ℤ := 0 :: q8Num.reverse
private def q8InfDen : List ℤ := q8Den.reverse
private def q9InfNum : List ℤ := 0 :: q9Num.reverse
private def q9InfDen : List ℤ := q9Den.reverse

/-- Difference estimate `q₉(n) - q₈(n) = O(n⁻¹⁷)` for Brouncker's convergents. -/
theorem qApprox_nine_sub_eight_isBigO :
    (fun n : ℕ ↦ qApprox 9 n - qApprox 8 n) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) := by
  refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem (polySub (polyMul q9InfNum q8InfDen)
    (polyMul q8InfNum q9InfDen)) (polyMul q9InfDen q8InfDen) [0] 1 17 = true)).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h8 : qApprox 8 n = polyEval q8InfNum (n : ℝ)⁻¹ / polyEval q8InfDen (n : ℝ)⁻¹ := by
    rw [qApprox_eight_eq]; simp [q8InfNum, q8InfDen, q8Num, q8Den]; field_simp [hn_ne]; ring
  have h9 : qApprox 9 n = polyEval q9InfNum (n : ℝ)⁻¹ / polyEval q9InfDen (n : ℝ)⁻¹ := by
    rw [qApprox_nine_eq]; simp [q9InfNum, q9InfDen, q9Num, q9Den]; field_simp [hn_ne]; ring
  rw [h9, h8, div_sub_div _ _
    (polyEval_pos_of_polyStrictPosAtNonneg (by decide : polyStrictPosAtNonneg q9InfDen = true)
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)).ne'
    (polyEval_pos_of_polyStrictPosAtNonneg (by decide : polyStrictPosAtNonneg q8InfDen = true)
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)).ne']
  simp [Int.cast_zero, Int.cast_one]; ring_nf

/-- Brouncker approximation `q(n + 1) - q₈(n + 1) = O(n⁻¹⁶)`. -/
theorem q_succ_sub_qApprox_eight_isBigO :
    (fun n : ℕ ↦ q (n + 1) - qApprox 8 (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
  have hpow : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ ^ 17) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
    Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity)
        (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast n.le_succ)) 17⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    ((qApprox_nine_sub_eight_isBigO.comp_tendsto (tendsto_add_atTop_nat 1)).trans hpow)
  refine (Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hCn ↦ ?_⟩).trans
    (isBigO_inv_pow_of_le (by norm_num : 16 ≤ 17))
  have hc := qApprox_even_lt_q_lt_qApprox_odd (by norm_num : 1 ≤ 4) 4 (n + 1); norm_num at hc
  have hp : 0 < q (n + 1) - qApprox 8 (n + 1) := sub_pos.mpr hc.1
  have hlt : q (n + 1) - qApprox 8 (n + 1) ≤ qApprox 9 (n + 1) - qApprox 8 (n + 1) := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hp]; rw [Function.comp_def, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le hp hlt)] at hCn; exact hlt.trans hCn

private def q8P1InfNum : List ℤ := [0, 8388608, 73400320, 334757888, 945356800, 1730465792,
  2014366720, 1362544512, 409148640]
private def q8P1InfDen : List ℤ := [8388608, 83886080, 426770432, 1365770240, 2920128512,
  4196802560, 3909570048, 2137317120, 520945425]
private def q8SeriesNum : List ℤ := [0, 549755813888, -687194767360, 841813590016,
  -1009317314560, 1184068796416, -1360632217600, 1535761186816, -1709587824640, 1884430729216,
  -2061105479680, 2236365961216, -2407448926720, 2581732597216, -2770007808760, 2947620308941]
private def q8SeriesDen : ℤ := 549755813888

private lemma q_succ_sub_series_isBigO :
    (fun n : ℕ ↦ q (n + 1) - polyEval q8SeriesNum (n : ℝ)⁻¹ / (q8SeriesDen : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
  have hrat : (fun n : ℕ ↦ qApprox 8 (n + 1) - polyEval q8SeriesNum (n : ℝ)⁻¹ / (q8SeriesDen : ℝ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
    refine (isBigO_rat_sub_polyEval
      (by decide : checkSeriesRem q8P1InfNum q8P1InfDen q8SeriesNum q8SeriesDen 16 = true)).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [qApprox_eight_eq]; push_cast
    simp only [q8P1InfNum, q8P1InfDen, polyEval_cons, polyEval_nil]; field_simp [hn_ne]; ring
  exact (q_succ_sub_qApprox_eight_isBigO.add hrat).congr (fun _ ↦ by ring) (fun _ ↦ rfl)

/-- 15-term asymptotic power series expansion of `q(n + 1)` to `O(n⁻¹⁶)`. -/
theorem q_succ_series15_isBigO :
    (fun n : ℕ ↦ q (n + 1) - (1 * (n : ℝ)⁻¹ - 5 / 4 * (n : ℝ)⁻¹ ^ 2 + 49 / 32 * (n : ℝ)⁻¹ ^ 3 -
      235 / 128 * (n : ℝ)⁻¹ ^ 4 + 4411 / 2048 * (n : ℝ)⁻¹ ^ 5 - 20275 / 8192 * (n : ℝ)⁻¹ ^ 6 +
      183077 / 65536 * (n : ℝ)⁻¹ ^ 7 - 815195 / 262144 * (n : ℝ)⁻¹ ^ 8 + 28754131 / 8388608 *
      (n : ℝ)⁻¹ ^ 9 - 125799895 / 33554432 * (n : ℝ)⁻¹ ^ 10 + 1091975567 / 268435456 *
      (n : ℝ)⁻¹ ^ 11 - 4702048685 / 1073741824 * (n : ℝ)⁻¹ ^ 12 + 80679143663 / 17179869184 *
      (n : ℝ)⁻¹ ^ 13 - 346250976095 / 68719476736 * (n : ℝ)⁻¹ ^ 14 + 2947620308941 /
      549755813888 * (n : ℝ)⁻¹ ^ 15)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) :=
  q_succ_sub_series_isBigO.congr (fun _ ↦ by
    simp only [q8SeriesNum, q8SeriesDen, polyEval_cons, polyEval_nil]; norm_num; ring) fun _ ↦ rfl

/-! ### Logarithmic Expansion and Initial-Correction Limit -/

private def logTerm15 (j : ℕ) : List ℤ := polyScale ((-1 : ℤ) ^ j * (360360 / ((j : ℤ) + 1)))
  (polyMul (polyPow [0, 4] (j + 1)) (polyPow [4, 3] (14 - j)))
private def logNumPrefix : ℕ → List ℤ | 0 => [] | k + 1 => polyAdd (logNumPrefix k) (logTerm15 k)
private def logDen15 : List ℤ := polyScale 360360 (polyPow [4, 3] 15)
private def landauLog16Num : List ℤ := [0, 12091675115520, -15114593894400, 19900881960960,
  -27395201433600, 39118458322944, -57525986918400, 86596417290240, -132802519449600,
  206716200570880, -325668805862400, 518171366119680, -831275790945600, 1342859586924240,
  -2182167347688900, 3564221031147777]
private def landauLog16Den : ℤ := 12091675115520

private lemma logTerm15_eval {j : ℕ} (hj : j < 15) {t : ℝ} (ht : 4 + 3 * t ≠ 0) :
    polyEval (logTerm15 j) t / polyEval logDen15 t =
      (-1 : ℝ) ^ j * (4 * t / (4 + 3 * t)) ^ (j + 1) / ((j : ℝ) + 1) := by
  have hdiv_r : (((j : ℝ) + 1) * ((360360 / ((j : ℤ) + 1) : ℤ) : ℝ)) = 360360 := by
    exact_mod_cast (by interval_cases j <;> norm_num :
      (((j : ℤ) + 1) * (360360 / ((j : ℤ) + 1)) : ℤ) = 360360)
  have hpow15 : (4 + 3 * t) ^ 15 = (4 + 3 * t) ^ (j + 1) * (4 + 3 * t) ^ (14 - j) := by
    rw [← pow_add]; congr 1; omega
  simp only [logTerm15, logDen15, polyEval_scale, polyEval_mul, polyEval_polyPow,
    show polyEval [0, 4] t = 4 * t by simp; ring,
    show polyEval [4, 3] t = 4 + 3 * t by simp; ring]
  rw [div_pow, mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero (by norm_num)
    (pow_ne_zero _ ht)) (mul_ne_zero (pow_ne_zero _ ht) (by positivity)),
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination ((-1 : ℝ) ^ j * (4 * t) ^ (j + 1) * (4 + 3 * t) ^ (14 - j)) *
    ((4 + 3 * t) ^ (j + 1) * hdiv_r) - ((-1 : ℝ) ^ j * (4 * t) ^ (j + 1) * 360360) * hpow15

private lemma log_three_quarter_diff_series_isBigO :
    (fun n : ℕ ↦ -Real.log ((n : ℝ) + 3 / 4) + Real.log ((n : ℝ) + 7 / 4) -
      polyEval landauLog16Num (n : ℝ)⁻¹ / (landauLog16Den : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
  have hu : (fun n : ℕ ↦ ((n : ℝ) + 3 / 4)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos
        (inv_pos.mpr hp), one_mul, inv_le_inv₀ (by positivity) hp]; linarith⟩
  refine ((isBigO_log_one_add_sub_taylor hu 15).add (isBigO_rat_sub_polyEval (by decide :
    checkSeriesRem (logNumPrefix 15) logDen15 landauLog16Num landauLog16Den 16 = true))).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog : Real.log (1 + ((n : ℝ) + 3 / 4)⁻¹) = -Real.log ((n : ℝ) + 3 / 4) +
      Real.log ((n : ℝ) + 7 / 4) := by
    rw [show 1 + ((n : ℝ) + 3 / 4)⁻¹ = ((n : ℝ) + 7 / 4) / ((n : ℝ) + 3 / 4) by
      field_simp [show (n : ℝ) + 3 / 4 ≠ 0 by positivity]; ring, Real.log_div (by positivity)
      (by positivity)]; ring
  have hu_eq : ((n : ℝ) + 3 / 4)⁻¹ = 4 * (n : ℝ)⁻¹ / (4 + 3 * (n : ℝ)⁻¹) := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), show (n : ℝ) + 3 / 4 ≠ 0 by positivity]
  have hpref : ∀ k ≤ 15, polyEval (logNumPrefix k) (n : ℝ)⁻¹ / polyEval logDen15 (n : ℝ)⁻¹ =
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (((n : ℝ) + 3 / 4)⁻¹) ^ (j + 1) / ((j : ℝ) + 1) := by
    intro k hk; induction k with | zero => simp [logNumPrefix] | succ k ih =>
      rw [logNumPrefix, polyEval_add, add_div, ih (by omega), Finset.sum_range_succ,
        logTerm15_eval (by omega) (by positivity), ← hu_eq]
  rw [hlog, hpref 15 le_rfl]; ring

/-- 15-term logarithmic expansion of `-ln(n + 3/4) + ln(n + 7/4)` to `O(n⁻¹⁶)`. -/
theorem log_three_quarter_diff_isBigO :
    (fun n : ℕ ↦ -Real.log ((n : ℝ) + 3 / 4) + Real.log ((n : ℝ) + 7 / 4) -
      (1 * (n : ℝ)⁻¹ - 5 / 4 * (n : ℝ)⁻¹ ^ 2 + 79 / 48 * (n : ℝ)⁻¹ ^ 3 -
        145 / 64 * (n : ℝ)⁻¹ ^ 4 + 4141 / 1280 * (n : ℝ)⁻¹ ^ 5 - 14615 / 3072 * (n : ℝ)⁻¹ ^ 6 +
        205339 / 28672 * (n : ℝ)⁻¹ ^ 7 - 179945 / 16384 * (n : ℝ)⁻¹ ^ 8 + 10083481 / 589824 *
        (n : ℝ)⁻¹ ^ 9 - 7060405 / 262144 * (n : ℝ)⁻¹ ^ 10 + 494287399 / 11534336 *
        (n : ℝ)⁻¹ ^ 11 - 865047235 / 12582912 * (n : ℝ)⁻¹ ^ 12 + 24221854021 / 218103808 *
        (n : ℝ)⁻¹ ^ 13 - 84777286235 / 469762048 * (n : ℝ)⁻¹ ^ 14 +
        1186886790259 / 4026531840 * (n : ℝ)⁻¹ ^ 15)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) :=
  log_three_quarter_diff_series_isBigO.congr (fun _ ↦ by
    simp only [landauLog16Num, landauLog16Den, polyEval_cons, polyEval_nil]; norm_num; ring)
    fun _ ↦ rfl

/-- Cubic logarithmic expansion of `-ln(n + 3/4) + ln(n + 7/4)` to `O(n⁻⁴)`. -/
theorem log_three_quarter_diff_order3_isBigO :
    (fun n : ℕ ↦ -Real.log ((n : ℝ) + 3 / 4) + Real.log ((n : ℝ) + 7 / 4) - (1 * (n : ℝ)⁻¹ -
      5 / 4 * (n : ℝ)⁻¹ ^ 2 + 79 / 48 * (n : ℝ)⁻¹ ^ 3)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) :=
  (rat_series_trunc_isBigO (by norm_num : 4 ≤ 16) log_three_quarter_diff_series_isBigO
    (by decide)).congr (fun _ ↦ by simp only [landauLog16Num, landauLog16Den, List.take,
      polyEval_cons, polyEval_nil]; norm_num; ring) fun _ ↦ rfl

/-- Leading constant `C₀ = 11 / (192 * π)` for the initial Landau remainder `u₀`. -/
noncomputable def C0Landau : ℝ := 11 / (192 * Real.pi)
theorem C0Landau_def : C0Landau = 11 / (192 * Real.pi) := (rfl)

/-- Forward-difference expansion `u₀(n) - u₀(n + 1) = (11 / (96π)) * n⁻³ + O(n⁻⁴)`. -/
theorem u0_diff_isBigO :
    (fun n : ℕ ↦ u0 n - u0 (n + 1) - (11 / (96 * Real.pi)) * (n : ℝ)⁻¹ ^ 3) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) := by
  have hq4 : (fun n : ℕ ↦ q (n + 1) - (1 * (n : ℝ)⁻¹ - 5 / 4 * (n : ℝ)⁻¹ ^ 2 +
      49 / 32 * (n : ℝ)⁻¹ ^ 3)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) :=
    (rat_series_trunc_isBigO (by norm_num : 4 ≤ 16) q_succ_sub_series_isBigO (by decide)).congr
      (fun _ ↦ by
        simp only [q8SeriesNum, q8SeriesDen, List.take, polyEval_cons, polyEval_nil]
        norm_num; ring) fun _ ↦ rfl
  exact ((log_three_quarter_diff_order3_isBigO.sub hq4).const_mul_left (1 / Real.pi)).congr
    (fun n ↦ by rw [u0_sub_succ]; ring) fun _ ↦ rfl

/-- Convergence rate `n² * u₀(n) → 11 / (192π)` for the initial Landau remainder. -/
theorem tendsto_u0_sq_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * u0 n) atTop (𝓝 C0Landau) := by
  simpa [C0Landau_def, show (11 / (96 * Real.pi)) / ((3 : ℝ) - 1) = 11 / (192 * Real.pi) by ring]
    using (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 3) tendsto_u0_atTop
      u0_diff_isBigO).2

/-! ### Step 2: First Correction -/

/-- Parametric first rational correction `η₁(x) = C₀ / (x² + a₁ x + a₀)`. -/
noncomputable def eta1LandauParam (a1 a0 x : ℝ) : ℝ := C0Landau / (x ^ 2 + a1 * x + a0)
theorem eta1LandauParam_def (a1 a0 x : ℝ) :
    eta1LandauParam a1 a0 x = C0Landau / (x ^ 2 + a1 * x + a0) := (rfl)

/-- Parametric first-correction Landau remainder sequence `u₁(n)`. -/
noncomputable def u1LandauParam (a1 a0 : ℝ) (n : ℕ) : ℝ :=
  landauConstant n - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀ - eta1LandauParam a1 a0 n
theorem u1LandauParam_def (a1 a0 : ℝ) (n : ℕ) : u1LandauParam a1 a0 n = landauConstant n -
    (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀ - eta1LandauParam a1 a0 (n : ℝ) := (rfl)
theorem u1LandauParam_eq_u0_sub (a1 a0 : ℝ) (n : ℕ) :
    u1LandauParam a1 a0 n = u0 n - eta1LandauParam a1 a0 (n : ℝ) := by
  rw [u1LandauParam_def, u0_def]

private lemma inv_quad_series_isBigO (b c : ℝ) :
    (fun n : ℕ ↦ ((n : ℝ) ^ 2 + b * (n : ℝ) + c)⁻¹ -
      ((n : ℝ)⁻¹ ^ 2 - b * (n : ℝ)⁻¹ ^ 3 + (b ^ 2 - c) * (n : ℝ)⁻¹ ^ 4 -
        (b ^ 3 - 2 * b * c) * (n : ℝ)⁻¹ ^ 5 + (b ^ 4 - 3 * b ^ 2 * c + c ^ 2) * (n : ℝ)⁻¹ ^ 6 -
        (b ^ 5 - 4 * b ^ 3 * c + 3 * b * c ^ 2) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  let Q : ℝ → ℝ := fun t ↦ 1 + b * t + c * t ^ 2
  let r0 : ℝ := b ^ 6 - 5 * b ^ 4 * c + 6 * b ^ 2 * c ^ 2 - c ^ 3
  let r1 : ℝ := c * (b ^ 5 - 4 * b ^ 3 * c + 3 * b * c ^ 2)
  have hQ : Tendsto (fun n : ℕ ↦ Q (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [Q] using ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul b)).add
      ((h0.pow 2).const_mul c)
  have hden : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ |Q (n : ℝ)⁻¹| :=
    (hQ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
      fun _ h ↦ h.le.trans (le_abs_self _)
  have hnum : ∀ᶠ n : ℕ in atTop, |r0 + r1 * (n : ℝ)⁻¹| ≤ |r0| + |r1| :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (abs_add_le r0 _).trans <| by
      have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]; nlinarith [abs_nonneg r1]
  refine (isBigO_natCast_inv_pow_mul_div (num := fun n : ℕ ↦ r0 + r1 * (n : ℝ)⁻¹)
    (den := fun n : ℕ ↦ Q (n : ℝ)⁻¹) (M := 8) (by norm_num : (0 : ℝ) < 1 / 2) hnum hden).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1, hQ.eventually (isOpen_ne.mem_nhds one_ne_zero)]
    with n hn hQ_ne
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv : ((n : ℝ) ^ 2 + b * (n : ℝ) + c)⁻¹ = (n : ℝ)⁻¹ ^ 2 / Q (n : ℝ)⁻¹ := by
    rw [inv_eq_one_div, div_eq_div_iff (fun hz ↦ hQ_ne (by
      dsimp [Q]; field_simp [hn_ne]; linear_combination hz)) hQ_ne]; dsimp [Q]; field_simp [hn_ne]
  rw [hinv, div_sub' hQ_ne, mul_div_assoc']; congr 1; dsimp [Q, r0, r1]; ring

/-- Symbolic difference expansion of `1/Φ₁(2; n) - 1/Φ₁(2; n + 1)` to `O(n⁻⁸)`. -/
theorem inv_quad_diff_isBigO (a1 a0 : ℝ) :
    (fun n : ℕ ↦
      ((n : ℝ) ^ 2 + a1 * (n : ℝ) + a0)⁻¹ - (((n : ℝ) + 1) ^ 2 + a1 * ((n : ℝ) + 1) + a0)⁻¹ -
      (2 * (n : ℝ)⁻¹ ^ 3 + (-3 - 3 * a1) * (n : ℝ)⁻¹ ^ 4 +
        (4 + 6 * a1 + 4 * a1 ^ 2 - 4 * a0) * (n : ℝ)⁻¹ ^ 5 +
        (-5 - 10 * a1 - 10 * a1 ^ 2 - 5 * a1 ^ 3 + 10 * a0 + 10 * a1 * a0) * (n : ℝ)⁻¹ ^ 6 +
        (6 + 15 * a1 + 20 * a1 ^ 2 + 15 * a1 ^ 3 + 6 * a1 ^ 4 - 20 * a0 - 30 * a1 * a0 -
          18 * a1 ^ 2 * a0 + 6 * a0 ^ 2) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) :=
  ((inv_quad_series_isBigO a1 a0).sub (inv_quad_series_isBigO (2 + a1) (1 + a1 + a0))).congr
    (fun _ ↦ by ring) (fun _ ↦ rfl)

/-- Auxiliary polynomial `σ(a₁, a₀)` appearing in the `n⁻⁷` term of `π * (u₁(n) - u₁(n + 1))`. -/
noncomputable def sigmaLandau (a1 a0 : ℝ) : ℝ :=
  586449 - 73920 * a1 - 98560 * a1 ^ 2 - 73920 * a1 ^ 3 - 29568 * a1 ^ 4 +
    98560 * a0 + 147840 * a1 * a0 + 88704 * a1 ^ 2 * a0 - 29568 * a0 ^ 2
theorem sigmaLandau_def (a1 a0 : ℝ) : sigmaLandau a1 a0 = 586449 - 73920 * a1 -
    98560 * a1 ^ 2 - 73920 * a1 ^ 3 - 29568 * a1 ^ 4 + 98560 * a0 + 147840 * a1 * a0 +
    88704 * a1 ^ 2 * a0 - 29568 * a0 ^ 2 := (rfl)

/-- Parametric difference expansion for `π * (u₁(n) - u₁(n + 1))` to `O(n⁻⁸)`. -/
theorem u1LandauParam_diff_isBigO (a1 a0 : ℝ) :
    (fun n : ℕ ↦ Real.pi * (u1LandauParam a1 a0 n - u1LandauParam a1 a0 (n + 1)) -
      ((235 / 128 + (-134 + 11 * a1) / 64) * (n : ℝ)⁻¹ ^ 4 +
       (-4411 / 2048 + (11543 - 1320 * a1 - 880 * a1 ^ 2 + 880 * a0) / 3840) * (n : ℝ)⁻¹ ^ 5 +
       (20275 / 8192 + 5 * (-2747 + 352 * a1 + 352 * a1 ^ 2 + 176 * a1 ^ 3 -
         352 * a0 - 352 * a1 * a0) / 3072) * (n : ℝ)⁻¹ ^ 6 +
       (-183077 / 65536 + sigmaLandau a1 a0 / 86016) * (n : ℝ)⁻¹ ^ 7)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  have hlog8 := rat_series_trunc_isBigO (by norm_num : 8 ≤ 16)
    log_three_quarter_diff_series_isBigO (by decide)
  have hq8 := rat_series_trunc_isBigO (by norm_num : 8 ≤ 16) q_succ_sub_series_isBigO (by decide)
  refine ((hlog8.sub hq8).sub ((inv_quad_diff_isBigO a1 a0).const_mul_left (11 / 192))).congr
    (fun n ↦ ?_) (fun _ ↦ rfl)
  rw [u1LandauParam_eq_u0_sub, u1LandauParam_eq_u0_sub, show Real.pi * ((u0 n - eta1LandauParam a1
      a0 (n : ℝ)) - (u0 (n + 1) - eta1LandauParam a1 a0 (((n + 1 : ℕ) : ℝ)))) =
      Real.pi * (u0 n - u0 (n + 1)) - Real.pi * (eta1LandauParam a1 a0 (n : ℝ) -
        eta1LandauParam a1 a0 (((n + 1 : ℕ) : ℝ))) by ring,
    show Real.pi * (u0 n - u0 (n + 1)) = -q (n + 1) - Real.log ((n : ℝ) + 3 / 4) +
      Real.log ((n : ℝ) + 7 / 4) by rw [u0_sub_succ]; field_simp [Real.pi_ne_zero],
    show Real.pi * (eta1LandauParam a1 a0 (n : ℝ) - eta1LandauParam a1 a0 (((n + 1 : ℕ) : ℝ))) =
      (11 / 192 : ℝ) * (((n : ℝ) ^ 2 + a1 * (n : ℝ) + a0)⁻¹ - (((n : ℝ) + 1) ^ 2 +
        a1 * ((n : ℝ) + 1) + a0)⁻¹) by
      rw [eta1LandauParam_def, eta1LandauParam_def, C0Landau_def]; push_cast
      field_simp [Real.pi_ne_zero]]
  simp only [landauLog16Num, landauLog16Den, q8SeriesNum, q8SeriesDen, List.take,
    polyEval_cons, polyEval_nil, sigmaLandau_def]; norm_num; ring

/-- Unique quadratic denominator parameters `(a₁, a₀) = (3/2, 5501/7040)` eliminating the
`n⁻⁴` and `n⁻⁵` difference coefficients. -/
theorem landau2_params_unique {a1 a0 : ℝ}
    (h4 : (235 / 128 : ℝ) + (-134 + 11 * a1) / 64 = 0)
    (h5 : (-4411 / 2048 : ℝ) + (11543 - 1320 * a1 - 880 * a1 ^ 2 + 880 * a0) / 3840 = 0) :
    a1 = 3 / 2 ∧ a0 = 5501 / 7040 := by
  have ha1 : a1 = 3 / 2 := by linarith
  exact ⟨ha1, by rw [ha1] at h5; linarith⟩

/-- Optimal first-correction denominator `Φ₁(2; x) = (x + 3/4)² + 1541/7040`. -/
noncomputable def phi1Landau (x : ℝ) : ℝ := (x + 3 / 4) ^ 2 + 1541 / 7040
theorem phi1Landau_def (x : ℝ) : phi1Landau x = (x + 3 / 4) ^ 2 + 1541 / 7040 := (rfl)
theorem phi1Landau_eq_quad (x : ℝ) : phi1Landau x = x ^ 2 + 3 / 2 * x + 5501 / 7040 := by
  rw [phi1Landau_def]; ring

/-- Optimal first rational correction `η₁(x) = C₀ / Φ₁(2; x)`. -/
noncomputable def eta1Landau (x : ℝ) : ℝ := C0Landau / phi1Landau x
theorem eta1Landau_def (x : ℝ) : eta1Landau x = C0Landau / phi1Landau x := (rfl)
theorem eta1Landau_eq_param (x : ℝ) : eta1Landau x = eta1LandauParam (3 / 2) (5501 / 7040) x := by
  rw [eta1Landau_def, eta1LandauParam_def, phi1Landau_eq_quad]

/-- Optimal first-correction Landau remainder `u₁(n) = G(n) - (1/π) ln(n + 3/4) - c₀ - η₁(n)`. -/
noncomputable def u1Landau (n : ℕ) : ℝ :=
  landauConstant n - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀ - eta1Landau (n : ℝ)
theorem u1Landau_def (n : ℕ) : u1Landau n = landauConstant n -
    (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀ - eta1Landau (n : ℝ) := (rfl)
theorem u1Landau_eq_param (n : ℕ) : u1Landau n = u1LandauParam (3 / 2) (5501 / 7040) n := by
  rw [u1Landau_def, u1LandauParam_def, eta1Landau_eq_param]

/-- Leading asymptotic constant `C₁ = 89684299 / (18166579200 * π)` for `u₁`. -/
noncomputable def C1Landau : ℝ := 89684299 / (18166579200 * Real.pi)
theorem C1Landau_def : C1Landau = 89684299 / (18166579200 * Real.pi) := (rfl)

/-- Forward-difference asymptotic `u₁(n) - u₁(n + 1) = (6 * C₁) * n⁻⁷ + O(n⁻⁸)`. -/
theorem u1Landau_diff_isBigO :
    (fun n : ℕ ↦ (u1Landau n - u1Landau (n + 1)) - (89684299 / (3027763200 * Real.pi)) *
      (n : ℝ)⁻¹ ^ 7) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) := by
  refine ((u1LandauParam_diff_isBigO (3 / 2) (5501 / 7040)).const_mul_left (Real.pi)⁻¹).congr
    (fun n ↦ ?_) (fun _ ↦ rfl)
  rw [u1Landau_eq_param, u1Landau_eq_param, sigmaLandau_def]; field_simp [Real.pi_ne_zero]
  norm_num; ring

theorem tendsto_u1Landau_atTop : Tendsto u1Landau atTop (𝓝 0) := by
  have heta1 : Tendsto (fun n : ℕ ↦ eta1Landau (n : ℝ)) atTop (𝓝 0) := by
    simpa [eta1Landau_def, phi1Landau_def] using tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds)
  simpa [sub_zero] using (tendsto_u0_atTop.sub heta1).congr fun n ↦ by rw [u1Landau_def, u0_def]

/-- Convergence rate `n⁶ * u₁(n) → C₁` for the first-correction Landau remainder. -/
theorem tendsto_u1Landau_atTop_rate :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 6 * u1Landau n) atTop (𝓝 C1Landau) := by
  simpa [C1Landau_def, show (89684299 / (3027763200 * Real.pi)) / ((7 : ℝ) - 1) =
    89684299 / (18166579200 * Real.pi) by ring] using (tendsto_sub_limit_of_diff_isBigO
      (by norm_num : 2 ≤ 7) tendsto_u1Landau_atTop u1Landau_diff_isBigO).2

/-! ### Step 3: Second Correction and Asymptotic Rate -/

/-- Literal printed constant `C₂` with the erroneous leading minus sign. -/
noncomputable def C2LandauTex : ℝ := -5691942495934169497683736629269380931519449 /
  (65873649616252391923660120676946385934745600 * Real.pi)
theorem C2LandauTex_def : C2LandauTex = -5691942495934169497683736629269380931519449 /
    (65873649616252391923660120676946385934745600 * Real.pi) := (rfl)

/-- Repaired sharp second-correction rate constant `C₂ > 0`. -/
noncomputable def C2Landau : ℝ := 5691942495934169497683736629269380931519449 /
  (65873649616252391923660120676946385934745600 * Real.pi)
theorem C2Landau_def : C2Landau = 5691942495934169497683736629269380931519449 /
    (65873649616252391923660120676946385934745600 * Real.pi) := (rfl)

/-- Second-correction degree-6 denominator polynomial `Φ₂(6; x)`. -/
noncomputable def phi2Landau (x : ℝ) : ℝ :=
  (x + 3 / 4) ^ 6 + (1092000370209 / 631377464960 : ℝ) * (x + 3 / 4) ^ 4 -
    (111862508515629162375 / 181198865117870921728 : ℝ) * (x + 3 / 4) ^ 2 +
    (1824588073050833974528912179250963 / 540823069619183303269309779804160 : ℝ)
theorem phi2Landau_def (x : ℝ) : phi2Landau x =
    (x + 3 / 4) ^ 6 + (1092000370209 / 631377464960 : ℝ) * (x + 3 / 4) ^ 4 -
      (111862508515629162375 / 181198865117870921728 : ℝ) * (x + 3 / 4) ^ 2 +
      (1824588073050833974528912179250963 / 540823069619183303269309779804160 : ℝ) := (rfl)

/-- Second rational correction `η₂(x) = C₁ / Φ₂(6; x)`. -/
noncomputable def eta2Landau (x : ℝ) : ℝ := C1Landau / phi2Landau x
theorem eta2Landau_def (x : ℝ) : eta2Landau x = C1Landau / phi2Landau x := (rfl)

/-- Second-correction Landau remainder sequence `u₂(n)`. -/
noncomputable def u2Landau (n : ℕ) : ℝ := landauConstant n -
  ((1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) + c₀ + eta1Landau (n : ℝ) + eta2Landau (n : ℝ))
theorem u2Landau_def (n : ℕ) : u2Landau n = landauConstant n - ((1 / Real.pi) *
    Real.log ((n : ℝ) + 3 / 4) + c₀ + eta1Landau (n : ℝ) + eta2Landau (n : ℝ)) := (rfl)
theorem u2Landau_eq_u1_sub (n : ℕ) :
    u2Landau n = u1Landau n - eta2Landau (n : ℝ) := by rw [u2Landau_def, u1Landau_def]; ring

private def e1Num : List ℤ := [0, 0, 1210]
private def e1Den0 : List ℤ := [21120, 31680, 16503]
private def e1Den1 : List ℤ := [21120, 73920, 69303]
private def e1SerDen : ℤ := 4249858731958861824000000
private def e1Ser0 : List ℤ := [0, 0, 243481489851809792000000, -365222234777714688000000,
  357578852780946227200000, -250986530092980633600000, 97070523953677598720000,
  50513092200376565760000, -151619773566073438208000, 187959131912423866368000,
  -163464212870486654156800, 98326548758820366336000, -19760187484743747726080,
  -47191301830025122049280, 86227406062306909812722, -92466201228834200458701]
private def e1Ser1 : List ℤ := [0, 0, 243481489851809792000000, -852185214481334272000000,
  2183690026669519667200000, -4846561309290292838400000, 9797421499264238878720000,
  -18387507519311902146560000, 32207095343940637294592000, -52388212794186512990208000,
  77674638310849860502323200, -99954969349550841788416000, 94961452436646323040113920,
  -4373642200993097095768320, -296298006946945567629252878, 1051394659042312545794621431]
private def e2Num : List ℤ := [0, 0, 0, 0, 0, 0, 841025229052190806756669058636413]
private def e2Den0 : List ℤ := [170359266930042740529832580638310400,
  766616701185192332384246612872396800, 1732051583013409642702480287824732160,
  2321342119595757681666516065202708480, 1697798113396707844409072639568791040,
  582020127174840405187986465611224320, 639134607378979258965756781011723105]
private def e2Den1 : List ℤ := [170359266930042740529832580638310400,
  1788772302765448775563242096702259200, 8120524092890012412571202061761372160,
  20322900802102174386915554957991813120, 29275689986067003177413457400423933440,
  22725088152315385814915829639847706880, 7909322518674929905845891432729886305]
private def e2SerDen : ℤ := 836924718374486639390101833200603833300942848000000
private def e2Ser0 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4131708334125351113905201836194404787353026560000,
  -18592687503564080012573408262874821543088619520000,
  41659798890730947064403551315200437953236566016000,
  -54735574556962842254400521131017001516988891136000,
  34923060532943120390447464632465621342699628953600,
  2861503244122474669082654026793252095737366528000,
  10732898980757764580094436274705022293287928316160,
  -80337974233892370692721617485954786911705741277440,
  -103929475851888442118052473487283846074101154159294,
  1195755778919243840774749226403758145243959002318827]
private def e2Ser1 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 4131708334125351113905201836194404787353026560000,
  -43382937508316186696004619280041250267206778880000,
  258574486432311880544426647715406689289270460416000,
  -1139984882493624321500375665840002176441132253184000,
  4109676992011099756406801727600814414138041411993600,
  -12754300699984395561756368198942383114445719738368000,
  35177799005459880848357171583169520762623930800636160,
  -88243973246214393708159461596810963418776755929007360,
  205084688396363892667048920838585394492685946220451906,
  -447071245728689790710482557813051156402893624713359537]

private lemma phi2Landau_pos_of_one_le (x : ℝ) (hx : 1 ≤ x) : 0 < phi2Landau x := by
  have ht : 1 ≤ x + 3 / 4 := by linarith
  have ht2 : 1 ≤ (x + 3 / 4) ^ 2 := by nlinarith
  have h24 : (x + 3 / 4) ^ 2 ≤ (x + 3 / 4) ^ 4 := by nlinarith
  have h1 : (111862508515629162375 / 181198865117870921728 : ℝ) * (x + 3 / 4) ^ 2 ≤
      (1092000370209 / 631377464960 : ℝ) * (x + 3 / 4) ^ 4 := by nlinarith [sq_nonneg (x + 3 / 4)]
  rw [phi2Landau_def]; linarith [pow_nonneg (by linarith : 0 ≤ x + 3 / 4) 6]

private lemma pi_mul_eta_aux (eta phi : ℕ → ℝ) (C : ℝ) (eNum den ser : List ℤ) (eSerDen : ℤ)
    (hchk : checkSeriesRem eNum den ser eSerDen 16 = true)
    (hstrict : polyStrictPosAtNonneg den = true) (heta : ∀ n, eta n = C / phi n)
    (hphi : ∀ n : ℕ, 1 ≤ n → 0 < phi n) (hnum : ∀ n : ℕ, (n : ℝ) ≠ 0 →
      polyEval eNum (n : ℝ)⁻¹ * phi n = Real.pi * C * polyEval den (n : ℝ)⁻¹) :
    (fun n : ℕ ↦ Real.pi * eta n - polyEval ser (n : ℝ)⁻¹ / (eSerDen : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
  refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hdn := polyEval_pos_of_polyStrictPosAtNonneg hstrict (inv_nonneg.mpr n.cast_nonneg)
  congr 1; rw [heta, ← mul_div_assoc, div_eq_div_iff hdn.ne' (hphi n hn).ne']
  exact hnum n (Nat.cast_ne_zero.mpr (by omega))

private lemma pi_mul_eta2_zero_isBigO :
    (fun n : ℕ ↦ Real.pi * eta2Landau (n : ℝ) -
      polyEval e2Ser0 (n : ℝ)⁻¹ / (e2SerDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) :=
  pi_mul_eta_aux (fun n ↦ eta2Landau (n : ℝ)) (fun n ↦ phi2Landau (n : ℝ)) C1Landau
    e2Num e2Den0 e2Ser0 e2SerDen (by decide) (by decide) (fun _ ↦ eta2Landau_def _)
    (fun _ hn ↦ phi2Landau_pos_of_one_le _ (by exact_mod_cast hn)) fun n hn_ne ↦ by
      simp only [C1Landau_def, phi2Landau_def, e2Num, e2Den0, polyEval_cons, polyEval_nil]
      field_simp [Real.pi_ne_zero, hn_ne]; ring

private def u2CombNum : List ℤ := polySub (polySub (polySub
    (polyScale 69214952467608940062639549703782400000 landauLog16Num)
    (polyScale 1522357194288791359922655525589296000000 q8SeriesNum))
    (polyScale 196930009009670766807131427 (polySub e1Ser0 e1Ser1))) (polySub e2Ser0 e2Ser1)
private def u2LeadTarget : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1012425811751810728553006234248144786289364393630000]

/-- Forward-difference asymptotic `u₂(n) - u₂(n + 1) = (14 * C₂) * n⁻¹⁵ + O(n⁻¹⁶)`. -/
theorem u2Landau_diff_isBigO :
    (fun n : ℕ ↦ (u2Landau n - u2Landau (n + 1)) - (14 * C2Landau) * (n : ℝ)⁻¹ ^ 15) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 16) := by
  have he1_0 := pi_mul_eta_aux (fun n ↦ eta1Landau (n : ℝ)) (fun n ↦ phi1Landau (n : ℝ))
    C0Landau e1Num e1Den0 e1Ser0 e1SerDen (by decide) (by decide) (fun _ ↦ eta1Landau_def _)
    (fun _ _ ↦ by rw [phi1Landau_def]; positivity) fun n hn_ne ↦ by
      simp only [C0Landau_def, phi1Landau_def, e1Num, e1Den0, polyEval_cons, polyEval_nil]
      field_simp [Real.pi_ne_zero, hn_ne]; ring
  have he1_1 := pi_mul_eta_aux (fun n ↦ eta1Landau (((n + 1 : ℕ) : ℝ)))
    (fun n ↦ phi1Landau (((n + 1 : ℕ) : ℝ))) C0Landau e1Num e1Den1 e1Ser1 e1SerDen (by decide)
    (by decide) (fun _ ↦ eta1Landau_def _) (fun _ _ ↦ by rw [phi1Landau_def]; positivity)
    fun n hn_ne ↦ by
      simp only [C0Landau_def, phi1Landau_def, e1Num, e1Den1, polyEval_cons, polyEval_nil]
      push_cast; field_simp [Real.pi_ne_zero, hn_ne]; ring
  have he2_1 := pi_mul_eta_aux (fun n ↦ eta2Landau (((n + 1 : ℕ) : ℝ)))
    (fun n ↦ phi2Landau (((n + 1 : ℕ) : ℝ))) C1Landau e2Num e2Den1 e2Ser1 e2SerDen (by decide)
    (by decide) (fun _ ↦ eta2Landau_def _)
    (fun n _ ↦ phi2Landau_pos_of_one_le _ (by exact_mod_cast Nat.succ_pos n)) fun n hn_ne ↦ by
      simp only [C1Landau_def, phi2Landau_def, e2Num, e2Den1, polyEval_cons, polyEval_nil]
      push_cast; field_simp [Real.pi_ne_zero, hn_ne]; ring
  have hcomb := ((log_three_quarter_diff_series_isBigO.sub q_succ_sub_series_isBigO).sub
    (he1_0.sub he1_1)).sub (pi_mul_eta2_zero_isBigO.sub he2_1)
  have hpoly := isBigO_polyEval_inv_sub
    (by decide : checkPolySubPrefix u2CombNum u2LeadTarget 16 = true)
  refine ((hcomb.add (hpoly.const_mul_left (e2SerDen : ℝ)⁻¹)).const_mul_left
    (Real.pi)⁻¹).congr (fun n ↦ ?_) (fun _ ↦ rfl)
  rw [inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero, mul_sub Real.pi]
  have hpi_u2 : Real.pi * (u2Landau n - u2Landau (n + 1)) = -Real.log ((n : ℝ) + 3 / 4) +
      Real.log ((n : ℝ) + 7 / 4) - q (n + 1) - (Real.pi * eta1Landau (n : ℝ) -
      Real.pi * eta1Landau (((n + 1 : ℕ) : ℝ))) - (Real.pi * eta2Landau (n : ℝ) -
      Real.pi * eta2Landau (((n + 1 : ℕ) : ℝ))) := by
    rw [u2Landau_eq_u1_sub, u2Landau_eq_u1_sub, u1Landau_def, u1Landau_def, ← u0_def, ← u0_def]
    linarith [show Real.pi * (u0 n - u0 (n + 1)) = -q (n + 1) - Real.log ((n : ℝ) + 3 / 4) +
      Real.log ((n : ℝ) + 7 / 4) by rw [u0_sub_succ]; field_simp [Real.pi_ne_zero]]
  have hden : (q8SeriesDen : ℝ) = (e2SerDen : ℝ) / 1522357194288791359922655525589296000000 ∧
      (landauLog16Den : ℝ) = (e2SerDen : ℝ) / 69214952467608940062639549703782400000 ∧
      (e1SerDen : ℝ) = (e2SerDen : ℝ) / 196930009009670766807131427 := by
    simp only [q8SeriesDen, landauLog16Den, e1SerDen, e2SerDen]; norm_num
  have hlead : (e2SerDen : ℝ)⁻¹ * polyEval u2LeadTarget (n : ℝ)⁻¹ =
      Real.pi * (14 * C2Landau * (n : ℝ)⁻¹ ^ 15) := by
    simp only [u2LeadTarget, e2SerDen, C2Landau_def, polyEval_cons, polyEval_nil]
    field_simp [Real.pi_ne_zero]; norm_num; ring
  rw [hpi_u2, ← hlead]
  simp only [u2CombNum, polyEval_sub, polyEval_scale, hden.1, hden.2.1, hden.2.2]; push_cast; ring

private lemma tendsto_u2Landau_atTop : Tendsto u2Landau atTop (𝓝 0) := by
  have heta2 : Tendsto (fun n : ℕ ↦ eta2Landau (n : ℝ)) atTop (𝓝 0) := by
    have hdiff := pi_mul_eta2_zero_isBigO.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega))
    have hser : Tendsto (fun n : ℕ ↦ polyEval e2Ser0 (n : ℝ)⁻¹ / (e2SerDen : ℝ)) atTop (𝓝 0) := by
      simpa [e2Ser0] using (tendsto_polyEval_inv 0 e2Ser0.tail).div_const (e2SerDen : ℝ)
    simpa [Real.pi_ne_zero] using (by simpa using hdiff.add hser :
      Tendsto (fun n : ℕ ↦ Real.pi * eta2Landau (n : ℝ)) atTop (𝓝 0)).const_mul (Real.pi)⁻¹
  simpa [sub_zero] using (tendsto_u1Landau_atTop.sub heta2).congr fun n ↦
    (u2Landau_eq_u1_sub n).symm

/-- Repaired forward-difference limit `n¹⁵ * (u₂(n) - u₂(n + 1)) → 14 * C2Landau`. -/
theorem tendsto_u2Landau_diff : Tendsto
    (fun n : ℕ ↦ (n : ℝ) ^ 15 * (u2Landau n - u2Landau (n + 1))) atTop (𝓝 (14 * C2Landau)) :=
  (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 15)
    tendsto_u2Landau_atTop u2Landau_diff_isBigO).1

/-- Repaired asymptotic convergence rate `n¹⁴ * u₂(n) → C2Landau` (`C2Landau > 0`). -/
theorem tendsto_u2Landau_rate :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 14 * u2Landau n) atTop (𝓝 C2Landau) := by
  simpa [show (14 * C2Landau) / ((15 : ℝ) - 1) = C2Landau by ring] using
    (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 15)
      tendsto_u2Landau_atTop u2Landau_diff_isBigO).2

private lemma C2Landau_ne_tex : C2Landau ≠ C2LandauTex := by
  have hpos : 0 < C2Landau := by rw [C2Landau_def]; positivity
  linarith [show C2LandauTex = -C2Landau by rw [C2LandauTex_def, C2Landau_def]; ring]

/-- Disproof showing that negative `14 * C2LandauTex` is not the limit of
`n¹⁵ * (u₂(n) - u₂(n + 1))`. -/
theorem erratum_thm3_diff_disproof : ¬ Tendsto
    (fun n : ℕ ↦ (n : ℝ) ^ 15 * (u2Landau n - u2Landau (n + 1))) atTop (𝓝 (14 * C2LandauTex)) :=
  fun h ↦ C2Landau_ne_tex (by linarith [tendsto_nhds_unique tendsto_u2Landau_diff h])

/-- Disproof showing that negative `C2LandauTex` is not the limit of `n¹⁴ * u₂(n)`. -/
theorem erratum_thm3_rate_disproof :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 14 * u2Landau n) atTop (𝓝 C2LandauTex) :=
  fun h ↦ C2Landau_ne_tex (tendsto_nhds_unique tendsto_u2Landau_rate h)

/-- Disproof showing that `Φ₂(6; x)` cannot equal a degree-6 polynomial missing the `x⁵` term. -/
theorem erratum_phi2Landau_missing_pow5_disproof :
    ¬ ∃ b5 b4 b3 b2 b1 b0 : ℝ, ∀ x : ℝ,
      phi2Landau x = x ^ 6 + b5 * x + b4 * x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 := by
  rintro ⟨b5, b4, b3, b2, b1, b0, h⟩
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have h3 := h 3
  have hm3 := h (-3)
  simp only [phi2Landau_def] at h1 hm1 h2 hm2 h3 hm3
  linarith

end

end Papers.arxiv_1409_0968
