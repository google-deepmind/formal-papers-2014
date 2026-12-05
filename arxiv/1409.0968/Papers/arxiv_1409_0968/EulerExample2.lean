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

public import Papers.arxiv_1409_0968.EulerLu
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_1409_0968.Lemmas
import Papers.arxiv_1409_0968.PolyEval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Twice-Correction Bounds and Monotonicity for Euler's Constant

Formalizes the second Euler–Mascheroni example of `arXiv:1409.0968`, establishing the degree-4
optimal rational correction `etaEx2`, the `O(n⁻¹⁰)` convergence rate of `muEx2`, non-asymptotic
two-sided error bounds `theorem1_muEx2_bounds`, and strict monotonicity `strictMonoOn_muEx2`.

## Source correspondence

* `main.tex` (Section 3, Example 2, `L407–508`):
  - Eqs. `(3.13)`–`(3.14)`: `eta0Ex2`, `mu0Ex2`, `tendsto_mu0Ex2_sub_gamma`.
  - Eq. `(3.15)` & Remark 3 (`L419–445`): `etaEx2Param`, `muEx2Param`,
    `muEx2Param_diff_isBigO`, `ex2_params_unique`.
  - Eqs. `(3.16)`–`(3.19)`: `etaEx2`, `muEx2`, `muEx2_diff_isBigO`, `tendsto_muEx2_diff`,
    `tendsto_muEx2_sub_gamma`.
  - Theorem 1 (`(3.20)`–`(3.28)`, `L447–508`) and Remark 4 (`L453–455`): `omegaEx2`,
    `omegaEx2_nat_eq`, `theorem1_muEx2_bounds`, `strictMonoOn_muEx2`.
-/

open Filter Finset MeasureTheory Set Topology

namespace Papers.arxiv_1409_0968

public section

/-! ### Initial and Parametric Correction Sequences -/

/-- Initial rational correction function `η₀(x) = (6x - 1) / (12x²)`. -/
noncomputable def eta0Ex2 (x : ℝ) : ℝ := (6 * x - 1) / (12 * x ^ 2)

theorem eta0Ex2_def (x : ℝ) : eta0Ex2 x = (6 * x - 1) / (12 * x ^ 2) := (rfl)

/-- First-level corrected Euler sequence `μ₀(n) = ∑_{m=1}^n 1/m - ln n - η₀(n)`. -/
noncomputable def mu0Ex2 (n : ℕ) : ℝ := eulerSeq n - eta0Ex2 (n : ℝ)

theorem mu0Ex2_def (n : ℕ) : mu0Ex2 n = eulerSeq n - eta0Ex2 (n : ℝ) := (rfl)

private def sLog12 : List ℤ :=
  [0, 0, 13860, -18480, 20790, -22176, 23100, -23760, 24255, -24640, 24948, -25200]
private def sE0_0 : List ℤ := [0, 6, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def sE0_1 : List ℤ := [0, 6, -7, 8, -9, 10, -11, 12, -13, 14, -15, 16]

private lemma isBigO_inv_pow_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ b) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ a) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos b),
    abs_of_nonneg (pow_nonneg hpos a), one_mul]
  exact pow_le_pow_of_le_one hpos (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hab

private lemma isBigO_const_mul_inv_pow (c : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ b) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ a) :=
  (isBigO_inv_pow_le hab).const_mul_left c

private lemma const_eq_zero_of_mul_inv_pow_isBigO {c : ℝ} {k : ℕ}
    (hc : (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1))) :
    c = 0 := by
  have ht0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (c * (n : ℝ)⁻¹ ^ k)) atTop (𝓝 0) :=
    tendsto_nat_pow_mul_of_sub_isBigO (by simpa using hc)
  have htc : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (c * (n : ℝ)⁻¹ ^ k)) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hpow : (n : ℝ) ^ k * (n : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_pow]
    dsimp only; rw [mul_left_comm, hpow, mul_one]
  exact tendsto_nhds_unique htc ht0

private lemma peel_inv_pow_coeff {k : ℕ} {c : ℝ} {tail : ℕ → ℝ}
    (h : (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ k + tail n) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10))
    (htail : tail =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1))) (hk : k < 10) : c = 0 :=
  const_eq_zero_of_mul_inv_pow_isBigO <|
    ((h.trans (isBigO_inv_pow_le (by omega : k + 1 ≤ 10))).sub htail).congr
      (fun _ ↦ by ring) (fun _ ↦ rfl)

private lemma eulerSeq_diff_isBigO_12 :
    (fun n : ℕ ↦ eulerSeq n - eulerSeq (n + 1) -
      polyEval sLog12 (n : ℝ)⁻¹ / (27720 : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  have hinv : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ -
      polyEval [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] (n : ℝ)⁻¹ / (1 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
    refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, -1] [1, 1]
      [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] 1 12 = true)).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_neg, Int.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
  refine (hinv.add (isBigO_log_one_add_mul_inv_sub_taylor 1 11)).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [eulerSeq_diff n hn]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sLog12, polyEval_cons,
    polyEval_nil]; norm_num; ring

private lemma eta0Ex2_zero_isBigO_12 :
    (fun n : ℕ ↦ eta0Ex2 (n : ℝ) - polyEval sE0_0 (n : ℝ)⁻¹ / (12 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, 6, -1] [12, 0, 0]
    sE0_0 12 12 = true)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [eta0Ex2_def]; simp only [polyEval_cons, polyEval_nil]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring

private lemma eta0Ex2_succ_isBigO_12 :
    (fun n : ℕ ↦ eta0Ex2 ((n : ℝ) + 1) - polyEval sE0_1 (n : ℝ)⁻¹ / (12 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, 6, 5] [12, 24, 12]
    sE0_1 12 12 = true)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : 12 * ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [eta0Ex2_def]; simp only [polyEval_cons, polyEval_nil]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hden]; ring

private lemma mu0Ex2_diff_isBigO_11 :
    (fun n : ℕ ↦ (mu0Ex2 n - mu0Ex2 (n + 1)) -
      ((1 / 30 : ℝ) * (n : ℝ)⁻¹ ^ 5 - (1 / 12 : ℝ) * (n : ℝ)⁻¹ ^ 6 +
        (1 / 7 : ℝ) * (n : ℝ)⁻¹ ^ 7 - (5 / 24 : ℝ) * (n : ℝ)⁻¹ ^ 8 +
        (5 / 18 : ℝ) * (n : ℝ)⁻¹ ^ 9 - (7 / 20 : ℝ) * (n : ℝ)⁻¹ ^ 10)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  let sMu0 : List ℤ := [0, 0, 0, 0, 0, 924, -2310, 3960, -5775, 7700, -9702]
  have hpoly := isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix
    (polyAdd sLog12 (polyScale 2310 (polySub sE0_1 sE0_0))) sMu0 11 = true)
  have hcomb := ((eulerSeq_diff_isBigO_12.add
    (eta0Ex2_succ_isBigO_12.sub eta0Ex2_zero_isBigO_12)).trans
    (isBigO_inv_pow_le (by omega : 11 ≤ 12))).add (hpoly.const_mul_left ((27720 : ℤ) : ℝ)⁻¹)
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [show mu0Ex2 n - mu0Ex2 (n + 1) = (eulerSeq n - eulerSeq (n + 1)) +
    (eta0Ex2 ((n : ℝ) + 1) - eta0Ex2 (n : ℝ)) by rw [mu0Ex2_def, mu0Ex2_def]; push_cast; ring]
  simp only [polyEval_add, polyEval_scale, polyEval_sub, polyEval_cons, polyEval_nil, sMu0]
  norm_num; ring

private lemma tendsto_eta0Ex2_atTop : Tendsto eta0Ex2 atTop (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ ↦ 1 / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
  have hb : Tendsto (fun x : ℝ ↦ 1 / (12 * x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
  have hab := ha.sub hb; rw [sub_zero] at hab; refine hab.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [eta0Ex2_def]; field_simp [show x ≠ 0 by linarith]; ring

/-- Asymptotic convergence rate `n⁴ * (μ₀(n) - γ) → 1 / 120`. -/
theorem tendsto_mu0Ex2_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * (mu0Ex2 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (1 / 120 : ℝ)) := by
  have htail : (fun n : ℕ ↦ -(1 / 12 : ℝ) * (n : ℝ)⁻¹ ^ 6 + (1 / 7 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
      -(5 / 24 : ℝ) * (n : ℝ)⁻¹ ^ 8 + (5 / 18 : ℝ) * (n : ℝ)⁻¹ ^ 9 +
      -(7 / 20 : ℝ) * (n : ℝ)⁻¹ ^ 10) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) :=
    ((((isBigO_const_mul_inv_pow _ (by omega : 6 ≤ 6)).add
      (isBigO_const_mul_inv_pow _ (by omega : 6 ≤ 7))).add
      (isBigO_const_mul_inv_pow _ (by omega : 6 ≤ 8))).add
      (isBigO_const_mul_inv_pow _ (by omega : 6 ≤ 9))).add
      (isBigO_const_mul_inv_pow _ (by omega : 6 ≤ 10))
  have hdiff5 : (fun n : ℕ ↦ (mu0Ex2 n - mu0Ex2 (n + 1)) -
      (1 / 30 : ℝ) * (n : ℝ)⁻¹ ^ 5) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) :=
    ((mu0Ex2_diff_isBigO_11.trans (isBigO_inv_pow_le (by omega : 6 ≤ 11))).add htail).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hlim_mu0 : Tendsto mu0Ex2 atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hsub := tendsto_eulerSeq_atTop.sub (tendsto_eta0Ex2_atTop.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub; exact hsub.congr fun n ↦ (mu0Ex2_def n).symm
  have hres := (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 5) hlim_mu0 hdiff5).2
  convert hres using 2; norm_num

/-- Parametric second-stage rational correction `η(x)`. -/
noncomputable def etaEx2Param (b3 b2 b1 b0 x : ℝ) : ℝ :=
  (1 / 120 : ℝ) / (x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0)

theorem etaEx2Param_def (b3 b2 b1 b0 x : ℝ) :
    etaEx2Param b3 b2 b1 b0 x =
      (1 / 120 : ℝ) / (x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0) := (rfl)

/-- Parametric twice-corrected Euler sequence `μ₀(n) - η(n)`. -/
noncomputable def muEx2Param (b3 b2 b1 b0 : ℝ) (n : ℕ) : ℝ :=
  mu0Ex2 n - etaEx2Param b3 b2 b1 b0 (n : ℝ)

theorem muEx2Param_def (b3 b2 b1 b0 : ℝ) (n : ℕ) :
    muEx2Param b3 b2 b1 b0 n = mu0Ex2 n - etaEx2Param b3 b2 b1 b0 (n : ℝ) := (rfl)

private noncomputable def quarticInvPoly (c1 c2 c3 c4 x : ℝ) : ℝ :=
  1 - c1 * x + (c1 ^ 2 - c2) * x ^ 2 + (-c1 ^ 3 + 2 * c1 * c2 - c3) * x ^ 3 +
    (c1 ^ 4 - 3 * c1 ^ 2 * c2 + 2 * c1 * c3 + c2 ^ 2 - c4) * x ^ 4 +
    (-c1 ^ 5 + 4 * c1 ^ 3 * c2 - 3 * c1 ^ 2 * c3 - 3 * c1 * c2 ^ 2 + 2 * c1 * c4 +
      2 * c2 * c3) * x ^ 5 +
    (c1 ^ 6 - 5 * c1 ^ 4 * c2 + 4 * c1 ^ 3 * c3 + 6 * c1 ^ 2 * c2 ^ 2 - 3 * c1 ^ 2 * c4 -
      6 * c1 * c2 * c3 - c2 ^ 3 + 2 * c2 * c4 + c3 ^ 2) * x ^ 6

private noncomputable def quarticInvRem (c1 c2 c3 c4 x : ℝ) : ℝ :=
  let k3 := -c1 ^ 3 + 2 * c1 * c2 - c3
  let k4 := c1 ^ 4 - 3 * c1 ^ 2 * c2 + 2 * c1 * c3 + c2 ^ 2 - c4
  let k5 := -c1 ^ 5 + 4 * c1 ^ 3 * c2 - 3 * c1 ^ 2 * c3 - 3 * c1 * c2 ^ 2 +
    2 * c1 * c4 + 2 * c2 * c3
  let k6 := c1 ^ 6 - 5 * c1 ^ 4 * c2 + 4 * c1 ^ 3 * c3 + 6 * c1 ^ 2 * c2 ^ 2 -
    3 * c1 ^ 2 * c4 - 6 * c1 * c2 * c3 - c2 ^ 3 + 2 * c2 * c4 + c3 ^ 2
  (c1 * k6 + c2 * k5 + c3 * k4 + c4 * k3) + (c2 * k6 + c3 * k5 + c4 * k4) * x +
    (c3 * k6 + c4 * k5) * x ^ 2 + (c4 * k6) * x ^ 3

private lemma inv_one_add_quartic_isBigO (c1 c2 c3 c4 : ℝ) :
    (fun n : ℕ ↦ (1 + (c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 +
      c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4))⁻¹ -
      quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 7) := by
  let w : ℕ → ℝ := fun n ↦
    c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4
  have hw : w =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 1) :=
    ((((isBigO_const_mul_inv_pow c1 (by omega : 1 ≤ 1)).add
      (isBigO_const_mul_inv_pow c2 (by omega : 1 ≤ 2))).add
      (isBigO_const_mul_inv_pow c3 (by omega : 1 ≤ 3))).add
      (isBigO_const_mul_inv_pow c4 (by omega : 1 ≤ 4))).congr
      (fun _ ↦ by dsimp [w]; simp only [pow_one]) (fun _ ↦ rfl)
  have h1w_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ |1 + w n| := by
    have hw0 : Tendsto (fun n : ℕ ↦ |w n|) atTop (𝓝 0) := by
      simpa using (hw.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ 1))).abs
    filter_upwards [hw0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have : 1 / 2 ≤ 1 + w n := by linarith [(abs_le.mp hn).1]
    rwa [abs_of_pos (by linarith)]
  let rem0 : ℝ := quarticInvRem c1 c2 c3 c4 0
  have hrem_tend : Tendsto (fun n : ℕ ↦ quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹) atTop (𝓝 rem0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    dsimp [quarticInvRem, rem0]
    exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))).add (tendsto_const_nhds.mul (hinv.pow 3)))
  have hrem_bd : ∀ᶠ n : ℕ in atTop, |(-quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹)| ≤ |rem0| + 1 :=
    (hrem_tend.eventually (Metric.ball_mem_nhds rem0 (by norm_num : (0 : ℝ) < 1))).mono fun n hn ↦
      by rw [Real.dist_eq] at hn; rw [abs_neg]
         linarith [abs_sub_abs_le_abs_sub (quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹) rem0]
  refine (isBigO_natCast_inv_pow_mul_div
    (num := fun n : ℕ ↦ -quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹)
    (den := fun n : ℕ ↦ 1 + w n) (M := 7) (by norm_num : (0 : ℝ) < 1 / 2) hrem_bd h1w_ge).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [h1w_ge] with n hdn
  have hne : 1 + w n ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hdn; linarith
  have hid : (1 + w n) * quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹ =
      1 + (n : ℝ)⁻¹ ^ 7 * quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹ := by
    dsimp [w, quarticInvPoly, quarticInvRem]; ring
  calc (n : ℝ)⁻¹ ^ 7 * (-quarticInvRem c1 c2 c3 c4 (n : ℝ)⁻¹ / (1 + w n))
      = (1 - (1 + w n) * quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹) / (1 + w n) := by rw [hid]; ring
    _ = (1 + w n)⁻¹ - quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹ := by
          rw [sub_div, one_div, mul_comm (1 + w n), mul_div_cancel_right₀ _ hne]

private noncomputable def ex2Coeff6 (b3 : ℝ) : ℝ := b3 / 24
private noncomputable def ex2Coeff7 (b3 b2 : ℝ) : ℝ := (42 * b2 - 42 * b3 ^ 2 - 105 * b3 - 20) / 840
private noncomputable def ex2Coeff8 (b3 b2 b1 : ℝ) : ℝ :=
  (7 * b1 - 14 * b2 * b3 - 21 * b2 + 7 * b3 ^ 3 + 21 * b3 ^ 2 + 35 * b3 + 10) / 120
private noncomputable def ex2Coeff9 (b3 b2 b1 b0 : ℝ) : ℝ :=
  (12 * b0 - 24 * b1 * b3 - 42 * b1 - 12 * b2 ^ 2 + 36 * b2 * b3 ^ 2 + 84 * b2 * b3 +
    84 * b2 - 12 * b3 ^ 4 - 42 * b3 ^ 3 - 84 * b3 ^ 2 - 105 * b3 - 34) / 180
private noncomputable def ex2Coeff10 (b3 b2 b1 b0 : ℝ) : ℝ :=
  -(6 * b0 * b3 + 12 * b0 + 6 * b1 * b2 - 9 * b1 * b3 ^ 2 - 24 * b1 * b3 - 28 * b1 -
    9 * b2 ^ 2 * b3 - 12 * b2 ^ 2 + 12 * b2 * b3 ^ 3 + 36 * b2 * b3 ^ 2 + 56 * b2 * b3 +
    42 * b2 - 3 * b3 ^ 5 - 12 * b3 ^ 4 - 28 * b3 ^ 3 - 42 * b3 ^ 2 - 42 * b3 - 14) / 40

/-- Symbolic asymptotic expansion of `μ(n) - μ(n + 1)` to `O(n⁻¹¹)` for parametric
`(b3, b2, b1, b0)`. -/
theorem muEx2Param_diff_isBigO (b3 b2 b1 b0 : ℝ) :
    (fun n : ℕ ↦ (muEx2Param b3 b2 b1 b0 n - muEx2Param b3 b2 b1 b0 (n + 1)) -
      ((b3 / 24) * (n : ℝ)⁻¹ ^ 6 +
        ((42 * b2 - 42 * b3 ^ 2 - 105 * b3 - 20) / 840) * (n : ℝ)⁻¹ ^ 7 +
        ((7 * b1 - 14 * b2 * b3 - 21 * b2 + 7 * b3 ^ 3 + 21 * b3 ^ 2 + 35 * b3 + 10) / 120) *
          (n : ℝ)⁻¹ ^ 8 +
        ((12 * b0 - 24 * b1 * b3 - 42 * b1 - 12 * b2 ^ 2 + 36 * b2 * b3 ^ 2 + 84 * b2 * b3 +
          84 * b2 - 12 * b3 ^ 4 - 42 * b3 ^ 3 - 84 * b3 ^ 2 - 105 * b3 - 34) / 180) *
          (n : ℝ)⁻¹ ^ 9 +
        (-(6 * b0 * b3 + 12 * b0 + 6 * b1 * b2 - 9 * b1 * b3 ^ 2 - 24 * b1 * b3 - 28 * b1 -
          9 * b2 ^ 2 * b3 - 12 * b2 ^ 2 + 12 * b2 * b3 ^ 3 + 36 * b2 * b3 ^ 2 + 56 * b2 * b3 +
          42 * b2 - 3 * b3 ^ 5 - 12 * b3 ^ 4 - 28 * b3 ^ 3 - 42 * b3 ^ 2 - 42 * b3 - 14) / 40) *
          (n : ℝ)⁻¹ ^ 10)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) := by
  let c1 := 4 + b3; let c2 := 6 + 3 * b3 + b2
  let c3 := 4 + 3 * b3 + 2 * b2 + b1; let c4 := 1 + b3 + b2 + b1 + b0
  have hmul : (fun n : ℕ ↦ (1 / 120 : ℝ) * (n : ℝ)⁻¹ ^ 4 *
      (((1 + (c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 +
        c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4))⁻¹ -
        quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹) -
      ((1 + (b3 * (n : ℝ)⁻¹ + b2 * (n : ℝ)⁻¹ ^ 2 +
        b1 * (n : ℝ)⁻¹ ^ 3 + b0 * (n : ℝ)⁻¹ ^ 4))⁻¹ -
        quarticInvPoly b3 b2 b1 b0 (n : ℝ)⁻¹))) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 11) :=
    ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) atTop).mul
      (((inv_one_add_quartic_isBigO c1 c2 c3 c4).sub
        (inv_one_add_quartic_isBigO b3 b2 b1 b0)).const_mul_left (1 / 120 : ℝ))).congr
      (fun _ ↦ by ring) (fun _ ↦ by rw [← pow_add])
  refine (mu0Ex2_diff_isBigO_11.add hmul).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heta0 : etaEx2Param b3 b2 b1 b0 (n : ℝ) = (1 / 120 : ℝ) * (n : ℝ)⁻¹ ^ 4 *
      (1 + (b3 * (n : ℝ)⁻¹ + b2 * (n : ℝ)⁻¹ ^ 2 + b1 * (n : ℝ)⁻¹ ^ 3 + b0 * (n : ℝ)⁻¹ ^ 4))⁻¹ := by
    rw [etaEx2Param_def, div_eq_mul_inv, show (n : ℝ) ^ 4 + b3 * (n : ℝ) ^ 3 + b2 * (n : ℝ) ^ 2 +
      b1 * (n : ℝ) + b0 = (n : ℝ) ^ 4 * (1 + (b3 * (n : ℝ)⁻¹ + b2 * (n : ℝ)⁻¹ ^ 2 +
        b1 * (n : ℝ)⁻¹ ^ 3 + b0 * (n : ℝ)⁻¹ ^ 4)) by field_simp [hn_ne]; ring,
      mul_inv_rev, ← inv_pow]; ring
  have heta1 : etaEx2Param b3 b2 b1 b0 ((n : ℝ) + 1) = (1 / 120 : ℝ) * (n : ℝ)⁻¹ ^ 4 *
      (1 + (c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4))⁻¹ := by
    rw [etaEx2Param_def, div_eq_mul_inv, show ((n : ℝ) + 1) ^ 4 + b3 * ((n : ℝ) + 1) ^ 3 +
      b2 * ((n : ℝ) + 1) ^ 2 + b1 * ((n : ℝ) + 1) + b0 = (n : ℝ) ^ 4 * (1 + (c1 * (n : ℝ)⁻¹ +
        c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4)) by
      dsimp [c1, c2, c3, c4]; field_simp [hn_ne]; ring, mul_inv_rev, ← inv_pow]; ring
  have hid : (1 / 30 : ℝ) * (n : ℝ)⁻¹ ^ 5 - (1 / 12 : ℝ) * (n : ℝ)⁻¹ ^ 6 +
      (1 / 7 : ℝ) * (n : ℝ)⁻¹ ^ 7 - (5 / 24 : ℝ) * (n : ℝ)⁻¹ ^ 8 +
      (5 / 18 : ℝ) * (n : ℝ)⁻¹ ^ 9 - (7 / 20 : ℝ) * (n : ℝ)⁻¹ ^ 10 +
      (1 / 120 : ℝ) * (n : ℝ)⁻¹ ^ 4 * (quarticInvPoly c1 c2 c3 c4 (n : ℝ)⁻¹ -
      quarticInvPoly b3 b2 b1 b0 (n : ℝ)⁻¹) =
      ex2Coeff6 b3 * (n : ℝ)⁻¹ ^ 6 + ex2Coeff7 b3 b2 * (n : ℝ)⁻¹ ^ 7 +
      ex2Coeff8 b3 b2 b1 * (n : ℝ)⁻¹ ^ 8 + ex2Coeff9 b3 b2 b1 b0 * (n : ℝ)⁻¹ ^ 9 +
      ex2Coeff10 b3 b2 b1 b0 * (n : ℝ)⁻¹ ^ 10 := by
    dsimp [c1, c2, c3, c4, quarticInvPoly, ex2Coeff6, ex2Coeff7, ex2Coeff8, ex2Coeff9, ex2Coeff10]
    ring
  rw [muEx2Param_def, muEx2Param_def]; push_cast; rw [heta0, heta1]
  dsimp [ex2Coeff6, ex2Coeff7, ex2Coeff8, ex2Coeff9, ex2Coeff10] at hid; linarith

/-- Uniqueness of the parameters `(b3, b2, b1, b0) = (0, 10 / 21, 0, -241 / 882)`
achieving difference order `O(n⁻¹⁰)`. -/
theorem ex2_params_unique (b3 b2 b1 b0 : ℝ) :
    (fun n : ℕ ↦ muEx2Param b3 b2 b1 b0 n - muEx2Param b3 b2 b1 b0 (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) ↔
    b3 = 0 ∧ b2 = 10 / 21 ∧ b1 = 0 ∧ b0 = -241 / 882 := by
  constructor
  · intro h10
    have hpoly : (fun n : ℕ ↦ ex2Coeff6 b3 * (n : ℝ)⁻¹ ^ 6 + (ex2Coeff7 b3 b2 * (n : ℝ)⁻¹ ^ 7 +
        (ex2Coeff8 b3 b2 b1 * (n : ℝ)⁻¹ ^ 8 + (ex2Coeff9 b3 b2 b1 b0 * (n : ℝ)⁻¹ ^ 9 +
        ex2Coeff10 b3 b2 b1 b0 * (n : ℝ)⁻¹ ^ 10)))) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
      refine (h10.sub ((muEx2Param_diff_isBigO b3 b2 b1 b0).trans
        (isBigO_inv_pow_le (by omega : 10 ≤ 11)))).congr'
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp [ex2Coeff6, ex2Coeff7, ex2Coeff8, ex2Coeff9, ex2Coeff10]; ring
    have t10 := isBigO_const_mul_inv_pow (ex2Coeff10 b3 b2 b1 b0) (by omega : 10 ≤ 10)
    have t9 := (isBigO_const_mul_inv_pow (ex2Coeff9 b3 b2 b1 b0) (by omega : 9 ≤ 9)).add
      (t10.trans (isBigO_inv_pow_le (by omega : 9 ≤ 10)))
    have t8 := (isBigO_const_mul_inv_pow (ex2Coeff8 b3 b2 b1) (by omega : 8 ≤ 8)).add
      (t9.trans (isBigO_inv_pow_le (by omega : 8 ≤ 9)))
    have t7 := (isBigO_const_mul_inv_pow (ex2Coeff7 b3 b2) (by omega : 7 ≤ 7)).add
      (t8.trans (isBigO_inv_pow_le (by omega : 7 ≤ 8)))
    have hc6 : ex2Coeff6 b3 = 0 := peel_inv_pow_coeff hpoly t7 (by omega)
    have hb3 : b3 = 0 := by dsimp [ex2Coeff6] at hc6; linarith
    have hc7 : ex2Coeff7 b3 b2 = 0 := peel_inv_pow_coeff
      (hpoly.congr (fun _ ↦ by rw [hc6, zero_mul, zero_add]) (fun _ ↦ rfl)) t8 (by omega)
    have hb2 : b2 = 10 / 21 := by dsimp [ex2Coeff7] at hc7; rw [hb3] at hc7; linarith
    have hc8 : ex2Coeff8 b3 b2 b1 = 0 := peel_inv_pow_coeff
      (hpoly.congr (fun _ ↦ by rw [hc6, hc7, zero_mul, zero_mul, zero_add, zero_add])
        (fun _ ↦ rfl)) t9 (by omega)
    have hb1 : b1 = 0 := by dsimp [ex2Coeff8] at hc8; rw [hb3, hb2] at hc8; linarith
    have hc9 : ex2Coeff9 b3 b2 b1 b0 = 0 := peel_inv_pow_coeff
      (hpoly.congr (fun _ ↦ by rw [hc6, hc7, hc8, zero_mul, zero_mul, zero_mul, zero_add,
        zero_add, zero_add]) (fun _ ↦ rfl)) t10 (by omega)
    exact ⟨hb3, hb2, hb1, by dsimp [ex2Coeff9] at hc9; rw [hb3, hb2, hb1] at hc9; linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ((muEx2Param_diff_isBigO 0 (10 / 21) 0 (-241 / 882)).trans
      (isBigO_inv_pow_le (by omega : 10 ≤ 11))).congr (fun _ ↦ by norm_num) (fun _ ↦ rfl)

/-- Optimal second-stage correction `η(x) = (1 / 120) / (x⁴ + 10/21 x² - 241/882)`. -/
noncomputable def etaEx2 (x : ℝ) : ℝ :=
  (1 / 120 : ℝ) / (x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882)

theorem etaEx2_def (x : ℝ) :
    etaEx2 x = (1 / 120 : ℝ) / (x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882) := (rfl)

/-- Optimal twice-corrected Euler sequence `μ(n) = μ₀(n) - η(n)`. -/
noncomputable def muEx2 (n : ℕ) : ℝ := mu0Ex2 n - etaEx2 (n : ℝ)

theorem muEx2_def (n : ℕ) : muEx2 n = mu0Ex2 n - etaEx2 (n : ℝ) := (rfl)

private def sE_0 : List ℤ := [0, 0, 0, 0, 18522, 0, -8820, 0, 9261, 0, -6820, 0]
private def sE_1 : List ℤ :=
  [0, 0, 0, 0, 18522, -74088, 176400, -317520, 472311, -617400, 771104, -1043120]

private lemma etaEx2_zero_isBigO_12 :
    (fun n : ℕ ↦ etaEx2 (n : ℝ) - polyEval sE_0 (n : ℝ)⁻¹ / (2222640 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, 0, 0, 0, 147]
    [17640, 0, 8400, 0, -4820] sE_0 2222640 12 = true)).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden1 : (n : ℝ) ^ 4 + (10 / 21 : ℝ) * (n : ℝ) ^ 2 - 241 / 882 ≠ 0 := by nlinarith
  have hden2 : polyEval [17640, 0, 8400, 0, -4820] (n : ℝ)⁻¹ ≠ 0 := by
    rw [show polyEval [17640, 0, 8400, 0, -4820] (n : ℝ)⁻¹ =
        17640 + 8400 * (n : ℝ)⁻¹ ^ 2 - 4820 * (n : ℝ)⁻¹ ^ 4 by
      simp only [polyEval_cons, polyEval_nil]; norm_num; ring]
    have hinv4 : (n : ℝ)⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn_ge)
    nlinarith [sq_nonneg ((n : ℝ)⁻¹)]
  rw [show polyEval [0, 0, 0, 0, 147] (n : ℝ)⁻¹ /
      polyEval [17640, 0, 8400, 0, -4820] (n : ℝ)⁻¹ = etaEx2 (n : ℝ) by
    rw [etaEx2_def, div_eq_div_iff hden2 hden1]; simp only [polyEval_cons, polyEval_nil]
    norm_num; field_simp [show (n : ℝ) ≠ 0 by linarith]; ring]

private lemma etaEx2_succ_isBigO_12 :
    (fun n : ℕ ↦ etaEx2 ((n : ℝ) + 1) - polyEval sE_1 (n : ℝ)⁻¹ / (2222640 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  refine (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, 0, 0, 0, 147]
    [17640, 70560, 114240, 87360, 21220] sE_1 2222640 12 = true)).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden1 : ((n : ℝ) + 1) ^ 4 + (10 / 21 : ℝ) * ((n : ℝ) + 1) ^ 2 - 241 / 882 ≠ 0 := by
    nlinarith
  have hden2 : polyEval [17640, 70560, 114240, 87360, 21220] (n : ℝ)⁻¹ ≠ 0 := by
    simp only [polyEval_cons, polyEval_nil]; norm_num; positivity
  rw [show polyEval [0, 0, 0, 0, 147] (n : ℝ)⁻¹ /
      polyEval [17640, 70560, 114240, 87360, 21220] (n : ℝ)⁻¹ = etaEx2 ((n : ℝ) + 1) by
    rw [etaEx2_def, div_eq_div_iff hden2 hden1]; simp only [polyEval_cons, polyEval_nil]
    norm_num; field_simp [hn_pos.ne']; ring]

/-- Asymptotic difference expansion `μ(n) - μ(n + 1) = -13775 / 305613 * n⁻¹¹ + O(n⁻¹²)`. -/
theorem muEx2_diff_isBigO :
    (fun n : ℕ ↦ (muEx2 n - muEx2 (n + 1)) -
      (-13775 / 305613 : ℝ) * (n : ℝ)⁻¹ ^ 11) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 12) := by
  let sTar : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1102000]
  have hpoly := isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix (polyAdd
    (polyScale 882 sLog12) (polyAdd (polyScale 2037420 (polySub sE0_1 sE0_0))
      (polyScale 11 (polySub sE_1 sE_0)))) sTar 12 = true)
  have hcomb := ((eulerSeq_diff_isBigO_12.add
    (eta0Ex2_succ_isBigO_12.sub eta0Ex2_zero_isBigO_12)).add
    (etaEx2_succ_isBigO_12.sub etaEx2_zero_isBigO_12)).add
    (hpoly.const_mul_left ((24449040 : ℤ) : ℝ)⁻¹)
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [show muEx2 n - muEx2 (n + 1) = (eulerSeq n - eulerSeq (n + 1)) +
    (eta0Ex2 ((n : ℝ) + 1) - eta0Ex2 (n : ℝ)) + (etaEx2 ((n : ℝ) + 1) - etaEx2 (n : ℝ)) by
    rw [muEx2_def, muEx2_def, mu0Ex2_def, mu0Ex2_def]; push_cast; ring]
  simp only [polyEval_add, polyEval_scale, polyEval_sub, polyEval_cons, polyEval_nil, sTar]
  norm_num; ring

/-- Forward-difference limit `n¹¹ * (μ(n) - μ(n + 1)) → -13775 / 305613`. -/
theorem tendsto_muEx2_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 11 * (muEx2 n - muEx2 (n + 1)))
      atTop (𝓝 (-13775 / 305613 : ℝ)) :=
  tendsto_nat_pow_mul_of_sub_isBigO muEx2_diff_isBigO

private lemma tendsto_etaEx2_atTop : Tendsto etaEx2 atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ ↦ (1 / 120 : ℝ) / x ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [etaEx2_def]; have : 0 < x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882 := by nlinarith
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [etaEx2_def]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

private lemma tendsto_muEx2_atTop : Tendsto muEx2 atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hsub := (tendsto_eulerSeq_atTop.sub
    (tendsto_eta0Ex2_atTop.comp tendsto_natCast_atTop_atTop)).sub
    (tendsto_etaEx2_atTop.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero, sub_zero] at hsub
  exact hsub.congr fun n ↦ by simp only [Function.comp_def, muEx2_def, mu0Ex2_def]

/-- Asymptotic convergence rate `n¹⁰ * (μ(n) - γ) → -13775 / 3056130`. -/
theorem tendsto_muEx2_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 10 * (muEx2 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-13775 / 3056130 : ℝ)) := by
  have hres := (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 11)
    tendsto_muEx2_atTop muEx2_diff_isBigO).2
  convert hres using 2; norm_num

/-! ### Non-Asymptotic Two-Sided Error Bounds and Strict Monotonicity -/

/-- Auxiliary difference function `ω(x)` satisfying `ω(n) = μ(n + 1) - μ(n)`. -/
noncomputable def omegaEx2 (x : ℝ) : ℝ :=
  1 / (x + 1) - Real.log (1 + 1 / x) - eta0Ex2 (x + 1) + eta0Ex2 x - etaEx2 (x + 1) + etaEx2 x

theorem omegaEx2_def (x : ℝ) :
    omegaEx2 x = 1 / (x + 1) - Real.log (1 + 1 / x) - eta0Ex2 (x + 1) + eta0Ex2 x -
      etaEx2 (x + 1) + etaEx2 x := (rfl)

theorem omegaEx2_nat_eq (n : ℕ) (hn : 1 ≤ n) :
    omegaEx2 (n : ℝ) = muEx2 (n + 1) - muEx2 n := by
  have hdiff := eulerSeq_diff n hn
  rw [omegaEx2_def, muEx2_def, muEx2_def, mu0Ex2_def, mu0Ex2_def, one_div, one_div]
  push_cast; linarith

private noncomputable def omegaDerivEx2 (x : ℝ) : ℝ :=
  1 / (x * (x + 1) ^ 2) + (3 * x + 2) / (6 * (x + 1) ^ 3) - (3 * x - 1) / (6 * x ^ 3) +
    (1 / 120 : ℝ) * (4 * (x + 1) ^ 3 + (20 / 21 : ℝ) * (x + 1)) /
      ((x + 1) ^ 4 + (10 / 21 : ℝ) * (x + 1) ^ 2 - 241 / 882) ^ 2 -
    (1 / 120 : ℝ) * (4 * x ^ 3 + (20 / 21 : ℝ) * x) /
      (x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882) ^ 2

private lemma hasDerivAt_eta0Ex2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt eta0Ex2 (-(3 * x - 1) / (6 * x ^ 3)) x := by
  have hdiv := (((hasDerivAt_id x).const_mul 6).sub_const 1).div
    ((hasDerivAt_pow 2 x).const_mul 12) (by positivity : 12 * x ^ 2 ≠ 0)
  change HasDerivAt eta0Ex2 _ x at hdiv
  refine hdiv.congr_deriv ?_; simp only [id_eq]; field_simp [hx]; ring

private lemma hasDerivAt_etaEx2 {x : ℝ}
    (hden : x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882 ≠ 0) :
    HasDerivAt etaEx2 (-(1 / 120 : ℝ) * (4 * x ^ 3 + (20 / 21 : ℝ) * x) /
      (x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882) ^ 2) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 4 + (10 / 21 : ℝ) * y ^ 2 - 241 / 882)
      (4 * x ^ 3 + (20 / 21 : ℝ) * x) x := by
    convert ((hasDerivAt_pow 4 x).add ((hasDerivAt_pow 2 x).const_mul (10 / 21 : ℝ))).sub_const
      (241 / 882 : ℝ) using 1; ring
  have hq := (hasDerivAt_const x (1 / 120 : ℝ)).div hd hden
  change HasDerivAt etaEx2 _ x at hq; exact hq.congr_deriv (by ring)

private lemma hasDerivAt_omegaEx2 {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt omegaEx2 (omegaDerivEx2 x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have h1x_pos : 0 < 1 + 1 / x := add_pos zero_lt_one (one_div_pos.mpr (by linarith))
  have hden_x : x ^ 4 + (10 / 21 : ℝ) * x ^ 2 - 241 / 882 ≠ 0 := by nlinarith
  have hden_x1 : (x + 1) ^ 4 + (10 / 21 : ℝ) * (x + 1) ^ 2 - 241 / 882 ≠ 0 := by nlinarith
  have h_inv1 : HasDerivAt (fun y : ℝ ↦ 1 / (y + 1)) (-(1 / (x + 1) ^ 2)) x :=
    ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).add_const 1) hx1).congr_deriv
      (by simp; ring)
  have h_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 + 1 / y)) (-(1 / x ^ 2) / (1 + 1 / x)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0).const_add 1).congr_deriv
      (by simp; ring)).log h1x_pos.ne'
  have htot := ((((h_inv1.sub h_log).sub
    ((hasDerivAt_eta0Ex2 hx1).comp x ((hasDerivAt_id x).add_const 1))).add
    (hasDerivAt_eta0Ex2 hx0)).sub
    ((hasDerivAt_etaEx2 hden_x1).comp x ((hasDerivAt_id x).add_const 1))).add
    (hasDerivAt_etaEx2 hden_x)
  change HasDerivAt omegaEx2 _ x at htot
  refine htot.congr_deriv ?_; dsimp [omegaDerivEx2]; field_simp [hx0, hx1]; ring

private def ex2PieceTerms : List (List ℤ × List ℤ) :=
  [ ([-1], [4, 8, 5, 1]), ([-5, -3], [48, 72, 36, 6]), ([2, 3], [6, 18, 18, 6]),
    ([-1098972, -1586718, -777924, -129654],
      [1209168005, 4650371040, 7828395960, 7552954080, 4577394780, 1787002560, 439341840,
       62233920, 3889620]),
    ([160524, 419832, 388962, 129654],
      [5628605, 46344480, 156001440, 286932240, 326595780, 240045120, 112613760, 31116960,
       3889620]) ]

private def ex2UpperTerm : List ℤ × List ℤ :=
  ([-231106150400],
    [6782958984375, 65116406250000, 286512187500000, 764032500000000, 1375258500000000,
     1760330880000000, 1642975488000000, 1126611763200000, 563305881600000, 200286535680000,
     48068768563200, 6991820881920, 466121392128])

private def ex2LowerTerm : List ℤ × List ℤ :=
  ([-231106150400],
    [384552482305383, 2636931307236912, 8287498394173152, 15785711226996480, 20295914434709760,
     18556264626020352, 12370843084013568, 6059188449312768, 2163995874754560, 549586253905920,
     94214786383872, 9788549234688, 466121392128])

private lemma neg_omegaDerivEx2_eq_ratSumVal {t : ℝ} (ht : 0 ≤ t) :
    -omegaDerivEx2 (t + 1) = ratSumVal ex2PieceTerms t := by
  have ht1 : 0 < t + 1 := by linarith
  have ht2 : 0 < t + 2 := by linarith
  have hden3 : (t + 2) ^ 4 + (10 / 21 : ℝ) * (t + 2) ^ 2 - 241 / 882 ≠ 0 := by nlinarith
  have hden4 : (t + 1) ^ 4 + (10 / 21 : ℝ) * (t + 1) ^ 2 - 241 / 882 ≠ 0 := by nlinarith
  dsimp [omegaDerivEx2, ex2PieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]
  rw [show polyEval [4, 8, 5, 1] t = (t + 1) * (t + 2) ^ 2 by simp; ring,
    show polyEval [48, 72, 36, 6] t = 6 * (t + 2) ^ 3 by simp; ring,
    show polyEval [6, 18, 18, 6] t = 6 * (t + 1) ^ 3 by simp; ring,
    show polyEval [1209168005, 4650371040, 7828395960, 7552954080, 4577394780,
      1787002560, 439341840, 62233920, 3889620] t =
      3889620 * ((t + 2) ^ 4 + (10 / 21 : ℝ) * (t + 2) ^ 2 - 241 / 882) ^ 2 by simp; ring,
    show polyEval [5628605, 46344480, 156001440, 286932240, 326595780,
      240045120, 112613760, 31116960, 3889620] t =
      3889620 * ((t + 1) ^ 4 + (10 / 21 : ℝ) * (t + 1) ^ 2 - 241 / 882) ^ 2 by simp; ring,
    show polyEval [-5, -3] t = -(3 * (t + 1) + 2) by simp; ring,
    show polyEval [2, 3] t = 3 * (t + 1) - 1 by simp; ring,
    show polyEval [-1098972, -1586718, -777924, -129654] t =
      -(32413.5 : ℝ) * (4 * (t + 2) ^ 3 + (20 / 21 : ℝ) * (t + 2)) by simp; ring,
    show polyEval [160524, 419832, 388962, 129654] t =
      (32413.5 : ℝ) * (4 * (t + 1) ^ 3 + (20 / 21 : ℝ) * (t + 1)) by simp; ring]
  simp only [polyEval_cons, polyEval_nil]; rw [show t + 1 + 1 = t + 2 by ring]
  field_simp [ht1.ne', ht2.ne', hden3, hden4]; ring

private lemma ratSumVal_ex2_append_eq {term : List ℤ × List ℤ} {c x : ℝ} (hx : 1 ≤ x)
    (hnum : polyEval term.1 (x - 1) = -231106150400)
    (hden : polyEval term.2 (x - 1) = 27783 * (4 * (x + c)) ^ 12) (hpos : 0 < x + c) :
    ratSumVal (ex2PieceTerms ++ [term]) (x - 1) =
      -omegaDerivEx2 x - (13775 / 27783 : ℝ) / (x + c) ^ 12 := by
  have hsum : ratSumVal (ex2PieceTerms ++ [term]) (x - 1) =
      ratSumVal ex2PieceTerms (x - 1) + polyEval term.1 (x - 1) / polyEval term.2 (x - 1) := by
    dsimp [ex2PieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]; ring
  have hterm : polyEval term.1 (x - 1) / polyEval term.2 (x - 1) =
      -((13775 / 27783 : ℝ) / (x + c) ^ 12) := by
    rw [hnum, hden, ← neg_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  have hom := neg_omegaDerivEx2_eq_ratSumVal (by linarith : 0 ≤ x - 1)
  rw [show (x - 1) + 1 = x by ring] at hom; linarith

private lemma omegaDerivEx2_upper_lt {x : ℝ} (hx : 1 ≤ x) :
    0 < omegaDerivEx2 x + (13775 / 27783 : ℝ) / (x + 1 / 4) ^ 12 := by
  have hneg := ratSumVal_neg_of_check (by decide :
    checkRatSumNeg (ex2PieceTerms ++ [ex2UpperTerm]) = true) (by linarith : 0 ≤ x - 1)
  linarith [ratSumVal_ex2_append_eq (term := ex2UpperTerm) (c := 1 / 4) hx
    (by dsimp [ex2UpperTerm]; simp) (by dsimp [ex2UpperTerm]; simp; ring) (by linarith)]

private lemma omegaDerivEx2_lower_gt {x : ℝ} (hx : 1 ≤ x) :
    omegaDerivEx2 x + (13775 / 27783 : ℝ) / (x + 3 / 4) ^ 12 < 0 := by
  have hpos := ratSumVal_pos_of_check (by decide :
    checkRatSumPos (ex2PieceTerms ++ [ex2LowerTerm]) = true) (by linarith : 0 ≤ x - 1)
  linarith [ratSumVal_ex2_append_eq (term := ex2LowerTerm) (c := 3 / 4) hx
    (by dsimp [ex2LowerTerm]; simp) (by dsimp [ex2LowerTerm]; simp; ring) (by linarith)]

private lemma tendsto_omegaEx2_atTop : Tendsto omegaEx2 atTop (𝓝 0) := by
  have hinv1 : Tendsto (fun x : ℝ ↦ 1 / (x + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / x)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    rw [add_zero] at h1
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hadd1 : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have htot := ((((hinv1.sub hlog).sub (tendsto_eta0Ex2_atTop.comp hadd1)).add
    tendsto_eta0Ex2_atTop).sub (tendsto_etaEx2_atTop.comp hadd1)).add tendsto_etaEx2_atTop
  simp only [sub_zero, add_zero] at htot; exact htot.congr fun x ↦ (omegaEx2_def x).symm

private lemma hasDerivAt_shift_inv_pow11 (c : ℝ) {z : ℝ} (hz : z + c ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ (13775 / 27783 : ℝ) / 11 / (w + c) ^ 11)
      (-(13775 / 27783 : ℝ) / (z + c) ^ 12) z := by
  have hpow : HasDerivAt (fun w : ℝ ↦ (w + c) ^ 11) (11 * (z + c) ^ 10) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 11 (z + c)).comp z ((hasDerivAt_id z).add_const c)
  refine ((hasDerivAt_const z ((13775 / 27783 : ℝ) / 11)).div hpow (pow_ne_zero 11 hz)).congr_deriv
    (by field_simp [hz]; ring)

private lemma pos_of_neg_deriv_tendsto_zero {g g' : ℝ → ℝ} {y : ℝ} (hy : 1 ≤ y)
    (hd : ∀ z : ℝ, 1 ≤ z → HasDerivAt g (g' z) z)
    (hneg : ∀ z : ℝ, 1 ≤ z → g' z < 0) (ht : Tendsto g atTop (𝓝 0)) : 0 < g y := by
  have hg : StrictAntiOn g (Set.Ici 1) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt) fun z hz ↦ hneg z (interior_subset hz)
  have hge0 : 0 ≤ g (y + 1) := le_of_tendsto ht <| (eventually_ge_atTop (y + 1)).mono fun _ hz ↦
    hg.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hz
  exact hge0.trans_lt (hg (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (by linarith)) (by linarith))

private lemma omegaEx2_bounds {x : ℝ} (hx : 1 ≤ x) :
    (13775 / 27783 : ℝ) / 11 / (x + 3 / 4) ^ 11 < omegaEx2 x ∧
      omegaEx2 x < (13775 / 27783 : ℝ) / 11 / (x + 1 / 4) ^ 11 := by
  have ht_shift : ∀ c : ℝ,
      Tendsto (fun z : ℝ ↦ (13775 / 27783 : ℝ) / 11 / (z + c) ^ 11) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 11 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds))
  refine ⟨?_, ?_⟩
  · linarith [pos_of_neg_deriv_tendsto_zero hx
      (g := fun z ↦ omegaEx2 z - (13775 / 27783 : ℝ) / 11 / (z + 3 / 4) ^ 11)
      (g' := fun z ↦ omegaDerivEx2 z - -(13775 / 27783 : ℝ) / (z + 3 / 4) ^ 12)
      (fun z hz ↦ (hasDerivAt_omegaEx2 hz).sub (hasDerivAt_shift_inv_pow11 (3 / 4) (by linarith)))
      (fun z hz ↦ by have h := omegaDerivEx2_lower_gt hz; rw [neg_div]; linarith)
      (by simpa [sub_zero] using tendsto_omegaEx2_atTop.sub (ht_shift (3 / 4)))]
  · linarith [pos_of_neg_deriv_tendsto_zero hx
      (g := fun z ↦ (13775 / 27783 : ℝ) / 11 / (z + 1 / 4) ^ 11 - omegaEx2 z)
      (g' := fun z ↦ -(13775 / 27783 : ℝ) / (z + 1 / 4) ^ 12 - omegaDerivEx2 z)
      (fun z hz ↦ (hasDerivAt_shift_inv_pow11 (1 / 4) (by linarith)).sub (hasDerivAt_omegaEx2 hz))
      (fun z hz ↦ by have h := omegaDerivEx2_upper_lt hz; rw [neg_div]; linarith)
      (by simpa [sub_zero] using (ht_shift (1 / 4)).sub tendsto_omegaEx2_atTop)]

private lemma hasDerivAt_const_mul_inv_pow (c : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c * y⁻¹ ^ k) (-c * (k : ℝ) * x⁻¹ ^ (k + 1)) x := by
  refine (((hasDerivAt_pow k x⁻¹).comp x (hasDerivAt_inv hx)).const_mul c).congr_deriv ?_
  cases k with | zero => omega | succ k => simp [inv_pow]; field_simp [hx]; ring

private lemma intervalIntegrable_inv_pow11 {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x : ℝ ↦ x⁻¹ ^ 11) volume a (a + 1) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
  exact fun x hx ↦ ((continuousAt_id.inv₀ (lt_of_lt_of_le ha hx.1).ne').pow 11).continuousWithinAt

private lemma integral_inv_pow11_eq {a : ℝ} (ha : 0 < a) :
    (∫ x in a..(a + 1), x⁻¹ ^ 11) = (1 / 10 : ℝ) * (a⁻¹ ^ 10 - (a + 1)⁻¹ ^ 10) := by
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ ↦ -(1 / 10 : ℝ) * y⁻¹ ^ 10) (x⁻¹ ^ 11) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    exact (hasDerivAt_const_mul_inv_pow (-(1 / 10 : ℝ)) (by omega : 1 ≤ 10)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_inv_pow11 ha)]; ring

private lemma inv_pow11_midpoint_lt_sub {a : ℝ} (ha : 0 < a) :
    (a + 1 / 2)⁻¹ ^ 11 < (1 / 10 : ℝ) * (a⁻¹ ^ 10 - (a + 1)⁻¹ ^ 10) := by
  have hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ 11) (-11 * x⁻¹ ^ 12) x :=
    fun x hx ↦ by simpa using (hasDerivAt_const_mul_inv_pow 1 (by omega : 1 ≤ 11)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  have hf'' : ∀ x ∈ Icc a (a + 1), HasDerivAt (fun y : ℝ ↦ -11 * y⁻¹ ^ 12) (132 * x⁻¹ ^ 13) x :=
    fun x hx ↦ (hasDerivAt_const_mul_inv_pow (-11) (by omega : 1 ≤ 12)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ 132 * x⁻¹ ^ 13) (Icc a (a + 1)) := fun x hx ↦
    (continuousAt_const.mul ((continuousAt_id.inv₀
      (lt_of_lt_of_le ha hx.1).ne').pow 13)).continuousWithinAt
  have hl3 := lemma3 hf' hf'' hcont fun x hx ↦
    by have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1; positivity
  rwa [integral_inv_pow11_eq ha] at hl3

private lemma sub_lt_inv_pow11_left {a : ℝ} (ha : 0 < a) :
    (1 / 10 : ℝ) * (a⁻¹ ^ 10 - (a + 1)⁻¹ ^ 10) < a⁻¹ ^ 11 := by
  have hint : ContinuousOn (fun x : ℝ ↦ a⁻¹ ^ 11 - x⁻¹ ^ 11) (Icc a (a + 1)) := fun x hx ↦
    (continuousAt_const.sub ((continuousAt_id.inv₀
      (lt_of_lt_of_le ha hx.1).ne').pow 11)).continuousWithinAt
  have hpos : ∀ x ∈ Ioc a (a + 1), 0 < a⁻¹ ^ 11 - x⁻¹ ^ 11 := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans ha hx.1
    linarith [pow_lt_pow_left₀ (inv_strictAnti₀ ha hx.1) (inv_pos.mpr hx_pos).le
      (by norm_num : 11 ≠ 0)]
  have hint_pos : 0 < ∫ x in a..(a + 1), (a⁻¹ ^ 11 - x⁻¹ ^ 11) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ (hpos x hx).le)
      (hint.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr
      (lt_of_lt_of_le (by simp) (measure_mono fun x hx ↦ ⟨(hpos x hx).ne', hx⟩))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_inv_pow11 ha),
    intervalIntegral.integral_const, smul_eq_mul, integral_inv_pow11_eq ha] at hint_pos
  linarith

private lemma sum_Ico_sub_add (f : ℕ → ℝ) (a d : ℕ) :
    ∑ m ∈ Finset.Ico a (a + d), (f (m + 1) - f m) = f (a + d) - f a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + d), ih]; ring

private lemma telescope_diff_lt {a b : ℕ → ℝ} {La Lb : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : Tendsto a atTop (𝓝 La)) (hb : Tendsto b atTop (𝓝 Lb))
    (hstep : ∀ m : ℕ, 1 ≤ m → a (m + 1) - a m < b m - b (m + 1)) : La - a n < b n - Lb := by
  let δ : ℝ := (b n - b (n + 1)) - (a (n + 1) - a n)
  have hδ : 0 < δ := sub_pos.mpr (hstep n hn)
  have htel : ∀ d : ℕ, a (n + 1 + d) - a n ≤ (b n - b (n + 1 + d)) - δ := fun d ↦ by
    have hsum := Finset.sum_le_sum (s := Finset.Ico (n + 1) (n + 1 + d)) fun m hm ↦
      (hstep m (by rw [Finset.mem_Ico] at hm; omega)).le
    have hrev := sum_Ico_sub_add (fun m ↦ -b m) (n + 1) d
    simp only [sub_neg_eq_add, neg_add_eq_sub] at hrev
    rw [sum_Ico_sub_add, hrev] at hsum; dsimp [δ]; linarith
  have hshift := (((tendsto_add_atTop_iff_nat (n + 1)).mpr ha).congr
    fun d ↦ by rw [Nat.add_comm]).sub_const (a n)
  have ht := ((tendsto_const_nhds (x := b n)).sub (((tendsto_add_atTop_iff_nat
    (n + 1)).mpr hb).congr fun d ↦ by rw [Nat.add_comm])).sub_const δ
  linarith [le_of_tendsto_of_tendsto hshift ht (Eventually.of_forall htel)]

private lemma tendsto_nat_const_inv_pow10 (c : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + c)⁻¹ ^ 10) atTop (𝓝 0) :=
  by simpa using (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c)))).pow 10

/-- Error bounds `13775 / 3056130 / (n + 3/4)¹⁰ < γ - μ(n) < 13775 / 3056130 / (n - 1/4)¹⁰`
for all `n ≥ 1`. -/
theorem theorem1_muEx2_bounds {n : ℕ} (hn : 1 ≤ n) :
    (13775 / 3056130 : ℝ) / ((n : ℝ) + 3 / 4) ^ 10 <
        Real.eulerMascheroniConstant - muEx2 n ∧
      Real.eulerMascheroniConstant - muEx2 n <
        (13775 / 3056130 : ℝ) / ((n : ℝ) - 1 / 4) ^ 10 := by
  let C : ℝ := 13775 / 3056130
  have hC_eq : C = (13775 / 27783 : ℝ) / 11 * (1 / 10 : ℝ) := by dsimp [C]; norm_num
  have hstep_hi : ∀ m : ℕ, 1 ≤ m → muEx2 (m + 1) - muEx2 m <
      C * ((m : ℝ) - 1 / 4)⁻¹ ^ 10 - C * (((m + 1 : ℕ) : ℝ) - 1 / 4)⁻¹ ^ 10 := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := (omegaEx2_bounds hm1).2
    have h2 := inv_pow11_midpoint_lt_sub (a := (m : ℝ) - 1 / 4) (by linarith)
    rw [show (m : ℝ) - 1 / 4 + 1 / 2 = (m : ℝ) + 1 / 4 by ring,
      show (m : ℝ) - 1 / 4 + 1 = ((m + 1 : ℕ) : ℝ) - 1 / 4 by push_cast; ring] at h2
    have hmul := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℝ) < (13775 / 27783 : ℝ) / 11)
    have hom := omegaEx2_nat_eq m hm
    rw [div_eq_mul_inv ((13775 / 27783 : ℝ) / 11), ← inv_pow] at h1
    rw [← mul_assoc, ← hC_eq] at hmul; linarith
  have hstep_lo : ∀ m : ℕ, 1 ≤ m → -muEx2 (m + 1) - -muEx2 m <
      (-C * ((m : ℝ) + 3 / 4)⁻¹ ^ 10) - (-C * (((m + 1 : ℕ) : ℝ) + 3 / 4)⁻¹ ^ 10) :=
    fun m hm ↦ by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 := (omegaEx2_bounds hm1).1
      have h2 := sub_lt_inv_pow11_left (a := (m : ℝ) + 3 / 4) (by linarith)
      rw [show (m : ℝ) + 3 / 4 + 1 = ((m + 1 : ℕ) : ℝ) + 3 / 4 by push_cast; ring] at h2
      have hmul := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℝ) < (13775 / 27783 : ℝ) / 11)
      have hom := omegaEx2_nat_eq m hm
      rw [div_eq_mul_inv ((13775 / 27783 : ℝ) / 11), ← inv_pow] at h1
      rw [← mul_assoc, ← hC_eq] at hmul; linarith
  have hhi := telescope_diff_lt hn tendsto_muEx2_atTop
    (by simpa [sub_eq_add_neg] using (tendsto_nat_const_inv_pow10 (-(1 / 4))).const_mul C) hstep_hi
  have hlo := telescope_diff_lt hn tendsto_muEx2_atTop.neg
    (by simpa using (tendsto_nat_const_inv_pow10 (3 / 4)).const_mul (-C)) hstep_lo
  refine ⟨by rw [show (13775 / 3056130 : ℝ) / ((n : ℝ) + 3 / 4) ^ 10 =
        C * ((n : ℝ) + 3 / 4)⁻¹ ^ 10 by dsimp [C]; rw [div_eq_mul_inv, inv_pow]]; linarith,
    by rw [show (13775 / 3056130 : ℝ) / ((n : ℝ) - 1 / 4) ^ 10 =
        C * ((n : ℝ) - 1 / 4)⁻¹ ^ 10 by dsimp [C]; rw [div_eq_mul_inv ((13775 : ℝ) / _), inv_pow]]
       linarith⟩

/-- Strict monotonicity of the twice-corrected Euler sequence `μ(n)` on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_muEx2 : StrictMonoOn (fun n : ℕ ↦ muEx2 n) (Set.Ici 1) := by
  have hsucc : ∀ n : ℕ, 1 ≤ n → muEx2 n < muEx2 (n + 1) := fun n hn ↦ by
    have hpos : (0 : ℝ) < (13775 / 27783 : ℝ) / 11 / ((n : ℝ) + 3 / 4) ^ 11 := by positivity
    have hlt := hpos.trans (omegaEx2_bounds (by exact_mod_cast hn : (1 : ℝ) ≤ n)).1
    rw [omegaEx2_nat_eq n hn] at hlt; linarith
  intro a ha b hb hab; clear hb
  induction b, hab using Nat.le_induction with
  | base => exact hsucc a (Set.mem_Ici.mp ha)
  | succ m _ ih => exact ih.trans (hsucc m (by have := Set.mem_Ici.mp ha; omega))

end

end Papers.arxiv_1409_0968
