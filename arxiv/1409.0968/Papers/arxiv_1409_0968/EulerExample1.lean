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
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Section 3, Example 1 and Remark 1: Twice-Correction for Euler's Constant

Formalizes Section 3, Example 1 and Remark 1 of `arXiv:1409.0968`, establishing the initial
correction `theta0` and `nu0Ex1`, the 5-parameter twice-correction family `nuEx1Param`, the
unique optimal parameter tuple `(a4, a3, a2, a1, a0)` annihilating terms through `n⁻¹¹`, the
step-by-step determination of `a3`, the `O(n⁻¹¹)` convergence rate of `nuEx1`, and the
intermediate stage convergence rates of Remark 1.

## Source correspondence

* `main.tex`:
  - Eqs. `(3.1)`–`(3.2)` (`L270–277`): `theta0`, `nu0Ex1`.
  - Eqs. `(3.3)`–`(3.4)` (`L280–285`): `tendsto_nu0Ex1_diff`, `tendsto_nu0Ex1_sub_gamma`.
  - Eq. `(3.5)` (`L289–293`): `tendsto_nu0Ex1_sub_pow5_sub_gamma`.
  - Eqs. `(3.6)`–`(3.8)` (`L296–347`): `thetaEx1Param`, `nuEx1Param`, `phi10`, `phi11`, `phi12`,
    `nuEx1Param_diff_isBigO`.
  - Parameter system (`L351–360`): `ex1_system_unique`.
  - Eqs. `(3.9)`–`(3.10)` and `(3.12)` (`L362–374`, `L393–396`): `thetaEx1`, `nuEx1`,
    `nuEx1_diff_isBigO`, `tendsto_nuEx1_diff`, `tendsto_nuEx1_sub_gamma`.
  - Eq. `(3.11)` (`L384–390`): `nuEx1StepA3`, `nuEx1StepA3_diff_isBigO`, `nuEx1StepA3_unique`.
  - Remark 1 (`L399–401`): `nuEx1Stage4`, `nuEx1Stage3`, `nuEx1Stage2`, `nuEx1Stage1` and their
    `tendsto_..._sub_gamma` limits.
-/

open Filter Topology

namespace Papers.arxiv_1409_0968

public section

/-! ### Initial Correction and Asymptotics -/

/-- Initial rational correction function `θ₀(x) = (13 + 30x) / (6(1 + 6x + 10x²))`. -/
noncomputable def theta0 (x : ℝ) : ℝ :=
  (13 + 30 * x) / (6 * (1 + 6 * x + 10 * x ^ 2))

theorem theta0_def (x : ℝ) :
    theta0 x = (13 + 30 * x) / (6 * (1 + 6 * x + 10 * x ^ 2)) := (rfl)

theorem theta0_eq_luRatFrac_four {x : ℝ} (hx : 1 ≤ x) :
    theta0 x = luRatFrac 4 x :=
  (luRatFrac_four hx).symm

/-- Initially corrected Euler sequence `ν₀(n) = ∑_{m=1}^n 1/m - ln n - θ₀(n)`. -/
noncomputable def nu0Ex1 (n : ℕ) : ℝ :=
  eulerSeq n - theta0 (n : ℝ)

theorem nu0Ex1_def (n : ℕ) : nu0Ex1 n = eulerSeq n - theta0 (n : ℝ) := (rfl)

private lemma isBigO_inv_pow_ge {k m : ℕ} (hkm : m ≤ k) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn1) hkm

private lemma isBigO_const_mul_inv_pow_of {c : ℝ} {k m : ℕ} (h : c = 0 ∨ m ≤ k) :
    (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) := by
  rcases h with rfl | hkm
  · simpa using Asymptotics.isBigO_zero (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) atTop
  · exact (isBigO_inv_pow_ge hkm).const_mul_left c

private lemma isBigO_tail6 {m : ℕ} {a7 a8 a9 a10 a11 a12 : ℝ}
    (h7 : a7 = 0 ∨ m ≤ 7) (h8 : a8 = 0 ∨ m ≤ 8) (h9 : a9 = 0 ∨ m ≤ 9)
    (h10 : a10 = 0 ∨ m ≤ 10) (h11 : a11 = 0 ∨ m ≤ 11) (h12 : a12 = 0 ∨ m ≤ 12) :
    (fun n : ℕ ↦ a7 * (n : ℝ)⁻¹ ^ 7 + a8 * (n : ℝ)⁻¹ ^ 8 + a9 * (n : ℝ)⁻¹ ^ 9 +
      a10 * (n : ℝ)⁻¹ ^ 10 + a11 * (n : ℝ)⁻¹ ^ 11 + a12 * (n : ℝ)⁻¹ ^ 12) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) :=
  (((((isBigO_const_mul_inv_pow_of h7).add (isBigO_const_mul_inv_pow_of h8)).add
    (isBigO_const_mul_inv_pow_of h9)).add (isBigO_const_mul_inv_pow_of h10)).add
    (isBigO_const_mul_inv_pow_of h11)).add (isBigO_const_mul_inv_pow_of h12)

private lemma isBigO_poly4_inv (c0 c1 c2 c3 c4 : ℝ) :
    (fun n : ℕ ↦ c0 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 +
      c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|c0| + |c1| + |c2| + |c3| + |c4|, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hp : ∀ k : ℕ, |(n : ℝ)⁻¹ ^ k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity) hinv_le
  have hp1 : |(n : ℝ)⁻¹| ≤ 1 := by simpa using hp 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  calc |c0 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 + c4 * (n : ℝ)⁻¹ ^ 4|
      ≤ |c0 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3| +
        |c4 * (n : ℝ)⁻¹ ^ 4| := abs_add_le _ _
    _ ≤ |c0 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2| + |c3 * (n : ℝ)⁻¹ ^ 3| +
        |c4 * (n : ℝ)⁻¹ ^ 4| := by gcongr; exact abs_add_le _ _
    _ ≤ |c0 + c1 * (n : ℝ)⁻¹| + |c2 * (n : ℝ)⁻¹ ^ 2| + |c3 * (n : ℝ)⁻¹ ^ 3| +
        |c4 * (n : ℝ)⁻¹ ^ 4| := by gcongr; exact abs_add_le _ _
    _ ≤ |c0| + |c1 * (n : ℝ)⁻¹| + |c2 * (n : ℝ)⁻¹ ^ 2| + |c3 * (n : ℝ)⁻¹ ^ 3| +
        |c4 * (n : ℝ)⁻¹ ^ 4| := by gcongr; exact abs_add_le _ _
    _ ≤ |c0| + |c1| + |c2| + |c3| + |c4| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        nlinarith [hp 2, hp 3, hp 4, abs_nonneg c1, abs_nonneg c2, abs_nonneg c3, abs_nonneg c4]

private lemma theta0_isBigO13 :
    (fun n : ℕ ↦ theta0 (n : ℝ) -
      polyEval [0, 375000000, -62500000, 0, 6250000, -3750000, 1625000, -600000, 197500,
        -58500, 15350, -3360, 481] (n : ℝ)⁻¹ / (750000000 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
  have hchk : checkSeriesRem [0, 30, 13] [60, 36, 6]
      [0, 375000000, -62500000, 0, 6250000, -3750000, 1625000, -600000, 197500,
        -58500, 15350, -3360, 481] 750000000 13 = true := by decide
  refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 6 * (1 + 6 * (n : ℝ) + 10 * (n : ℝ) ^ 2) ≠ 0 := by positivity
  rw [theta0_def]
  simp only [polyEval_cons, polyEval_nil]
  field_simp [hn_ne, hden]
  ring

private lemma nu0Ex1_diff_isBigO13 :
    (fun n : ℕ ↦ (nu0Ex1 n - nu0Ex1 (n + 1)) -
      ((1 / 40 : ℝ) * (n : ℝ)⁻¹ ^ 6 + (-587 / 5250 : ℝ) * (n : ℝ)⁻¹ ^ 7 +
        (9283 / 30000 : ℝ) * (n : ℝ)⁻¹ ^ 8 + (-19258 / 28125 : ℝ) * (n : ℝ)⁻¹ ^ 9 +
        (665191 / 500000 : ℝ) * (n : ℝ)⁻¹ ^ 10 + (-9797173 / 4125000 : ℝ) * (n : ℝ)⁻¹ ^ 11 +
        (299740871 / 75000000 : ℝ) * (n : ℝ)⁻¹ ^ 12)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
  let dLog : ℤ := 27720
  let sLog : List ℤ :=
    [0, 0, 13860, -18480, 20790, -22176, 23100, -23760, 24255, -24640, 24948, -25200, 25410]
  let dTh : ℤ := 750000000
  let sTh0 : List ℤ :=
    [0, 375000000, -62500000, 0, 6250000, -3750000, 1625000, -600000, 197500, -58500, 15350,
      -3360, 481]
  let sTh1 : List ℤ :=
    [0, 375000000, -437500000, 500000000, -556250000, 596250000, -604625000, 558400000,
      -423977500, 153061500, 322801850, -1099489360, 2309909191]
  let dNu : ℤ := 17325000000
  let sNu : List ℤ :=
    [0, 0, 0, 0, 0, 0, 433125000, -1937100000, 5360932500, -11862928000, 23048868150,
      -41148126600, 69240141201]
  have hlog : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ + Real.log (1 + (n : ℝ)⁻¹) -
      polyEval sLog (n : ℝ)⁻¹ / (dLog : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
    have htay := isBigO_log_one_add_mul_inv_sub_taylor 1 12
    have hinv : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ -
        polyEval [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] (n : ℝ)⁻¹ / (1 : ℤ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
      have hchk : checkSeriesRem [0, -1] [1, 1]
          [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] 1 13 = true := by decide
      refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_neg, Int.cast_one]
      field_simp [hn_ne]; ring
    refine (hinv.add htay).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sLog, dLog,
      polyEval_cons, polyEval_nil]
    norm_num; ring
  have hth1 : (fun n : ℕ ↦ theta0 ((n : ℝ) + 1) -
      polyEval sTh1 (n : ℝ)⁻¹ / (dTh : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
    have hchk : checkSeriesRem [0, 30, 43] [60, 156, 102] sTh1 dTh 13 = true := by decide
    refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 6 * (1 + 6 * ((n : ℝ) + 1) + 10 * ((n : ℝ) + 1) ^ 2) ≠ 0 := by positivity
    rw [theta0_def]
    simp only [polyEval_cons, polyEval_nil]
    field_simp [hn_ne, hden]; ring
  have hpoly : (fun n : ℕ ↦
      polyEval (polyAdd (polyScale 6250000 sLog) (polyScale 231 (polySub sTh1 sTh0)))
        (n : ℝ)⁻¹ - polyEval (polyScale 10 sNu) (n : ℝ)⁻¹) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) :=
    isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix
      (polyAdd (polyScale 6250000 sLog) (polyScale 231 (polySub sTh1 sTh0)))
      (polyScale 10 sNu) 13 = true)
  have hcomb := (hlog.add (hth1.sub theta0_isBigO13)).add
    (hpoly.const_mul_left ((10 * dNu : ℤ) : ℝ)⁻¹)
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hstep : nu0Ex1 n - nu0Ex1 (n + 1) =
      (eulerSeq n - eulerSeq (n + 1)) + (theta0 ((n : ℝ) + 1) - theta0 (n : ℝ)) := by
    rw [nu0Ex1_def, nu0Ex1_def]; push_cast; ring
  rw [hstep, eulerSeq_diff n hn]
  simp only [polyEval_add, polyEval_scale, polyEval_sub, polyEval_cons, polyEval_nil,
    dLog, dTh, dNu, sLog, sTh0, sTh1, sNu]
  norm_num; ring

private lemma tendsto_nu0Ex1_atTop :
    Tendsto nu0Ex1 atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hth : Tendsto (fun n : ℕ ↦ theta0 (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ polyEval
        [0, 375000000, -62500000, 0, 6250000, -3750000, 1625000, -600000, 197500, -58500,
          15350, -3360, 481] (n : ℝ)⁻¹ / ((750000000 : ℤ) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_polyEval_inv 0 [375000000, -62500000, 0, 6250000, -3750000,
        1625000, -600000, 197500, -58500, 15350, -3360, 481]).div_const ((750000000 : ℤ) : ℝ)
    have hz := theta0_isBigO13.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ 13))
    simpa using hz.add h0
  have hsub := tendsto_eulerSeq_atTop.sub hth
  rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ (nu0Ex1_def n).symm

private lemma nu0Ex1_diff_isBigO7 :
    (fun n : ℕ ↦ (nu0Ex1 n - nu0Ex1 (n + 1)) - (1 / 40 : ℝ) * (n : ℝ)⁻¹ ^ 6) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 7) := by
  have h1 := nu0Ex1_diff_isBigO13.trans (isBigO_inv_pow_ge (by omega : 7 ≤ 13))
  have htail := isBigO_tail6 (m := 7) (a7 := -587 / 5250) (a8 := 9283 / 30000)
    (a9 := -19258 / 28125) (a10 := 665191 / 500000) (a11 := -9797173 / 4125000)
    (a12 := 299740871 / 75000000) (Or.inr le_rfl) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  refine (h1.add htail).congr' (Eventually.of_forall fun n ↦ by ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Limit of `n⁶ (ν₀(n) - ν₀(n + 1))` as `n → ∞` is `1 / 40`. -/
theorem tendsto_nu0Ex1_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 6 * (nu0Ex1 n - nu0Ex1 (n + 1))) atTop (𝓝 (1 / 40 : ℝ)) :=
  (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 6) tendsto_nu0Ex1_atTop
    nu0Ex1_diff_isBigO7).1

/-- Limit of `n⁵ (ν₀(n) - γ)` as `n → ∞` is `1 / 200`. -/
theorem tendsto_nu0Ex1_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 5 * (nu0Ex1 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (1 / 200 : ℝ)) := by
  have hres := (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 6) tendsto_nu0Ex1_atTop
    nu0Ex1_diff_isBigO7).2
  convert hres using 2
  norm_num

/-! ### Parametric Second Correction and Uniqueness -/

/-- Parametric rational correction function
`θ(x) = (1 / 200) / (x⁵ + a₄x⁴ + a₃x³ + a₂x² + a₁x + a₀)`. -/
noncomputable def thetaEx1Param (a4 a3 a2 a1 a0 x : ℝ) : ℝ :=
  (1 / 200 : ℝ) / (x ^ 5 + a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0)

theorem thetaEx1Param_def (a4 a3 a2 a1 a0 x : ℝ) :
    thetaEx1Param a4 a3 a2 a1 a0 x =
      (1 / 200 : ℝ) / (x ^ 5 + a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0) := (rfl)

/-- Twice-corrected Euler sequence `ν(n) = ν₀(n) - θ(n)` with parameters `a₄, …, a₀`. -/
noncomputable def nuEx1Param (a4 a3 a2 a1 a0 : ℝ) (n : ℕ) : ℝ :=
  nu0Ex1 n - thetaEx1Param a4 a3 a2 a1 a0 (n : ℝ)

theorem nuEx1Param_def (a4 a3 a2 a1 a0 : ℝ) (n : ℕ) :
    nuEx1Param a4 a3 a2 a1 a0 n = nu0Ex1 n - thetaEx1Param a4 a3 a2 a1 a0 (n : ℝ) := (rfl)

/-- Polynomial numerator `φ₁₀(a₄, a₃, a₂, a₁, a₀)` of the `n⁻¹⁰` coefficient. -/
noncomputable def phi10 (a4 a3 a2 a1 _a0 : ℝ) : ℝ :=
  350191 + 22500 * a1 - 90000 * a2 + 210000 * a3 - 22500 * a3 ^ 2 - 315000 * a4 -
    45000 * a2 * a4 + 180000 * a3 * a4 - 210000 * a4 ^ 2 + 67500 * a3 * a4 ^ 2 -
    90000 * a4 ^ 3 - 22500 * a4 ^ 4

theorem phi10_def (a4 a3 a2 a1 _a0 : ℝ) :
    phi10 a4 a3 a2 a1 _a0 =
      350191 + 22500 * a1 - 90000 * a2 + 210000 * a3 - 22500 * a3 ^ 2 - 315000 * a4 -
        45000 * a2 * a4 + 180000 * a3 * a4 - 210000 * a4 ^ 2 + 67500 * a3 * a4 ^ 2 -
        90000 * a4 ^ 3 - 22500 * a4 ^ 4 := (rfl)

/-- Polynomial numerator `φ₁₁(a₄, a₃, a₂, a₁, a₀)` of the `n⁻¹¹` coefficient. -/
noncomputable def phi11 (a4 a3 a2 a1 a0 : ℝ) : ℝ :=
  -5465923 + 206250 * a0 - 928125 * a1 + 2475000 * a2 - 4331250 * a3 - 412500 * a2 * a3 +
    928125 * a3 ^ 2 + 5197500 * a4 - 412500 * a1 * a4 + 1856250 * a2 * a4 -
    4950000 * a3 * a4 + 618750 * a3 ^ 2 * a4 + 4331250 * a4 ^ 2 + 618750 * a2 * a4 ^ 2 -
    2784375 * a3 * a4 ^ 2 + 2475000 * a4 ^ 3 - 825000 * a3 * a4 ^ 3 + 928125 * a4 ^ 4 +
    206250 * a4 ^ 5

theorem phi11_def (a4 a3 a2 a1 a0 : ℝ) :
    phi11 a4 a3 a2 a1 a0 =
      -5465923 + 206250 * a0 - 928125 * a1 + 2475000 * a2 - 4331250 * a3 - 412500 * a2 * a3 +
        928125 * a3 ^ 2 + 5197500 * a4 - 412500 * a1 * a4 + 1856250 * a2 * a4 -
        4950000 * a3 * a4 + 618750 * a3 ^ 2 * a4 + 4331250 * a4 ^ 2 + 618750 * a2 * a4 ^ 2 -
        2784375 * a3 * a4 ^ 2 + 2475000 * a4 ^ 3 - 825000 * a3 * a4 ^ 3 + 928125 * a4 ^ 4 +
        206250 * a4 ^ 5 := (rfl)

/-- Polynomial numerator `φ₁₂(a₄, a₃, a₂, a₁, a₀)` of the `n⁻¹²` coefficient. -/
noncomputable def phi12 (a4 a3 a2 a1 a0 : ℝ) : ℝ :=
  175990871 - 20625000 * a0 + 61875000 * a1 - 123750000 * a2 - 4125000 * a2 ^ 2 +
    173250000 * a3 - 8250000 * a1 * a3 + 41250000 * a2 * a3 - 61875000 * a3 ^ 2 +
    4125000 * a3 ^ 3 - 173250000 * a4 - 8250000 * a0 * a4 + 41250000 * a1 * a4 -
    123750000 * a2 * a4 + 247500000 * a3 * a4 + 24750000 * a2 * a3 * a4 -
    61875000 * a3 ^ 2 * a4 - 173250000 * a4 ^ 2 + 12375000 * a1 * a4 ^ 2 -
    61875000 * a2 * a4 ^ 2 + 185625000 * a3 * a4 ^ 2 - 24750000 * a3 ^ 2 * a4 ^ 2 -
    123750000 * a4 ^ 3 - 16500000 * a2 * a4 ^ 3 + 82500000 * a3 * a4 ^ 3 -
    61875000 * a4 ^ 4 + 20625000 * a3 * a4 ^ 4 - 20625000 * a4 ^ 5 - 4125000 * a4 ^ 6

theorem phi12_def (a4 a3 a2 a1 a0 : ℝ) :
    phi12 a4 a3 a2 a1 a0 =
      175990871 - 20625000 * a0 + 61875000 * a1 - 123750000 * a2 - 4125000 * a2 ^ 2 +
        173250000 * a3 - 8250000 * a1 * a3 + 41250000 * a2 * a3 - 61875000 * a3 ^ 2 +
        4125000 * a3 ^ 3 - 173250000 * a4 - 8250000 * a0 * a4 + 41250000 * a1 * a4 -
        123750000 * a2 * a4 + 247500000 * a3 * a4 + 24750000 * a2 * a3 * a4 -
        61875000 * a3 ^ 2 * a4 - 173250000 * a4 ^ 2 + 12375000 * a1 * a4 ^ 2 -
        61875000 * a2 * a4 ^ 2 + 185625000 * a3 * a4 ^ 2 - 24750000 * a3 ^ 2 * a4 ^ 2 -
        123750000 * a4 ^ 3 - 16500000 * a2 * a4 ^ 3 + 82500000 * a3 * a4 ^ 3 -
        61875000 * a4 ^ 4 + 20625000 * a3 * a4 ^ 4 - 20625000 * a4 ^ 5 - 4125000 * a4 ^ 6 :=
  (rfl)

private noncomputable def invP5c1 (b4 : ℝ) : ℝ := -b4

private noncomputable def invP5c2 (b4 b3 : ℝ) : ℝ := -b3 - b4 * invP5c1 b4

private noncomputable def invP5c3 (b4 b3 b2 : ℝ) : ℝ :=
  -b2 - b4 * invP5c2 b4 b3 - b3 * invP5c1 b4

private noncomputable def invP5c4 (b4 b3 b2 b1 : ℝ) : ℝ :=
  -b1 - b4 * invP5c3 b4 b3 b2 - b3 * invP5c2 b4 b3 - b2 * invP5c1 b4

private noncomputable def invP5c5 (b4 b3 b2 b1 b0 : ℝ) : ℝ :=
  -b0 - b4 * invP5c4 b4 b3 b2 b1 - b3 * invP5c3 b4 b3 b2 - b2 * invP5c2 b4 b3 -
    b1 * invP5c1 b4

private noncomputable def invP5c6 (b4 b3 b2 b1 b0 : ℝ) : ℝ :=
  -b4 * invP5c5 b4 b3 b2 b1 b0 - b3 * invP5c4 b4 b3 b2 b1 - b2 * invP5c3 b4 b3 b2 -
    b1 * invP5c2 b4 b3 - b0 * invP5c1 b4

private noncomputable def invP5c7 (b4 b3 b2 b1 b0 : ℝ) : ℝ :=
  -b4 * invP5c6 b4 b3 b2 b1 b0 - b3 * invP5c5 b4 b3 b2 b1 b0 - b2 * invP5c4 b4 b3 b2 b1 -
    b1 * invP5c3 b4 b3 b2 - b0 * invP5c2 b4 b3

private noncomputable def invP5Trunc (b4 b3 b2 b1 b0 x : ℝ) : ℝ :=
  x ^ 5 + invP5c1 b4 * x ^ 6 + invP5c2 b4 b3 * x ^ 7 + invP5c3 b4 b3 b2 * x ^ 8 +
    invP5c4 b4 b3 b2 b1 * x ^ 9 + invP5c5 b4 b3 b2 b1 b0 * x ^ 10 +
    invP5c6 b4 b3 b2 b1 b0 * x ^ 11 + invP5c7 b4 b3 b2 b1 b0 * x ^ 12

private lemma isBigO_inv_poly5_sub_series (b4 b3 b2 b1 b0 : ℝ) :
    (fun n : ℕ ↦ ((n : ℝ) ^ 5 + b4 * (n : ℝ) ^ 4 + b3 * (n : ℝ) ^ 3 +
      b2 * (n : ℝ) ^ 2 + b1 * (n : ℝ) + b0)⁻¹ -
      invP5Trunc b4 b3 b2 b1 b0 (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
  let c1 := invP5c1 b4
  let c2 := invP5c2 b4 b3
  let c3 := invP5c3 b4 b3 b2
  let c4 := invP5c4 b4 b3 b2 b1
  let c5 := invP5c5 b4 b3 b2 b1 b0
  let c6 := invP5c6 b4 b3 b2 b1 b0
  let c7 := invP5c7 b4 b3 b2 b1 b0
  let w : ℕ → ℝ := fun n ↦ b4 * (n : ℝ)⁻¹ + b3 * (n : ℝ)⁻¹ ^ 2 + b2 * (n : ℝ)⁻¹ ^ 3 +
    b1 * (n : ℝ)⁻¹ ^ 4 + b0 * (n : ℝ)⁻¹ ^ 5
  have hw : w =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have hq := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).mul
      (isBigO_poly4_inv b4 b3 b2 b1 b0)
    refine hq.congr (fun n ↦ by dsimp [w]; ring) (fun _ ↦ by ring)
  have hinv_bd : (fun n : ℕ ↦ (1 + w n)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isBigO_inv_one_add_sub_geom hw 0).congr (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hw0 : Tendsto w atTop (𝓝 0) :=
    hw.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev_ne : ∀ᶠ n : ℕ in atTop, 1 + w n ≠ 0 := by
    have h0 : Tendsto (fun n : ℕ ↦ |w n|) atTop (𝓝 0) := by simpa using hw0.abs
    filter_upwards [h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    linarith [(abs_le.mp hn).1]
  let r0 := b4 * c7 + b3 * c6 + b2 * c5 + b1 * c4 + b0 * c3
  let r1 := b3 * c7 + b2 * c6 + b1 * c5 + b0 * c4
  let r2 := b2 * c7 + b1 * c6 + b0 * c5
  let r3 := b1 * c7 + b0 * c6
  let r4 := b0 * c7
  let R : ℝ → ℝ := fun x ↦ r0 + r1 * x + r2 * x ^ 2 + r3 * x ^ 3 + r4 * x ^ 4
  have hR_bd : (fun n : ℕ ↦ -((n : ℝ)⁻¹ ^ 8 * R (n : ℝ)⁻¹)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) :=
    ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 8) atTop).mul
      (isBigO_poly4_inv r0 r1 r2 r3 r4)).neg_left.congr (fun _ ↦ rfl)
      (fun _ ↦ by ring)
  have hprod := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) atTop).mul
    (hinv_bd.mul hR_bd)
  refine hprod.congr' ?_ (Eventually.of_forall fun n ↦ by ring)
  filter_upwards [eventually_ge_atTop 1, hev_ne] with n hn hne
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (n : ℝ) ^ 5 + b4 * (n : ℝ) ^ 4 + b3 * (n : ℝ) ^ 3 +
      b2 * (n : ℝ) ^ 2 + b1 * (n : ℝ) + b0 = (n : ℝ) ^ 5 * (1 + w n) := by
    dsimp [w]; field_simp [hn_ne]; ring
  have hc1 : c1 + b4 = 0 := by dsimp [c1, invP5c1]; ring
  have hc2 : c2 + b4 * c1 + b3 = 0 := by dsimp [c2, invP5c2]; ring
  have hc3 : c3 + b4 * c2 + b3 * c1 + b2 = 0 := by dsimp [c3, invP5c3]; ring
  have hc4 : c4 + b4 * c3 + b3 * c2 + b2 * c1 + b1 = 0 := by dsimp [c4, invP5c4]; ring
  have hc5 : c5 + b4 * c4 + b3 * c3 + b2 * c2 + b1 * c1 + b0 = 0 := by
    dsimp [c5, invP5c5]; ring
  have hc6 : c6 + b4 * c5 + b3 * c4 + b2 * c3 + b1 * c2 + b0 * c1 = 0 := by
    dsimp [c6, invP5c6]; ring
  have hc7 : c7 + b4 * c6 + b3 * c5 + b2 * c4 + b1 * c3 + b0 * c2 = 0 := by
    dsimp [c7, invP5c7]; ring
  have hmul : (1 + w n) * (1 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 +
      c4 * (n : ℝ)⁻¹ ^ 4 + c5 * (n : ℝ)⁻¹ ^ 5 + c6 * (n : ℝ)⁻¹ ^ 6 + c7 * (n : ℝ)⁻¹ ^ 7) =
      1 + (n : ℝ)⁻¹ ^ 8 * R (n : ℝ)⁻¹ := by
    dsimp [w, R, r0, r1, r2, r3, r4]
    linear_combination (n : ℝ)⁻¹ * hc1 + (n : ℝ)⁻¹ ^ 2 * hc2 + (n : ℝ)⁻¹ ^ 3 * hc3 +
      (n : ℝ)⁻¹ ^ 4 * hc4 + (n : ℝ)⁻¹ ^ 5 * hc5 + (n : ℝ)⁻¹ ^ 6 * hc6 + (n : ℝ)⁻¹ ^ 7 * hc7
  have hsub : (1 + w n)⁻¹ - (1 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 +
      c4 * (n : ℝ)⁻¹ ^ 4 + c5 * (n : ℝ)⁻¹ ^ 5 + c6 * (n : ℝ)⁻¹ ^ 6 + c7 * (n : ℝ)⁻¹ ^ 7) =
      (1 + w n)⁻¹ * -((n : ℝ)⁻¹ ^ 8 * R (n : ℝ)⁻¹) := by
    apply mul_left_cancel₀ hne
    rw [mul_sub, mul_inv_cancel₀ hne, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hmul]
    ring
  rw [hfac, mul_inv, ← inv_pow, mul_comm ((1 + w n)⁻¹)]
  have htr : invP5Trunc b4 b3 b2 b1 b0 (n : ℝ)⁻¹ = (n : ℝ)⁻¹ ^ 5 *
      (1 + c1 * (n : ℝ)⁻¹ + c2 * (n : ℝ)⁻¹ ^ 2 + c3 * (n : ℝ)⁻¹ ^ 3 +
      c4 * (n : ℝ)⁻¹ ^ 4 + c5 * (n : ℝ)⁻¹ ^ 5 + c6 * (n : ℝ)⁻¹ ^ 6 + c7 * (n : ℝ)⁻¹ ^ 7) := by
    dsimp [invP5Trunc, c1, c2, c3, c4, c5, c6, c7]; ring
  rw [htr, ← mul_sub, hsub]; ring

/-- Asymptotic difference expansion of `ν(n) - ν(n + 1)` up to `O(n⁻¹³)`. -/
theorem nuEx1Param_diff_isBigO (a4 a3 a2 a1 a0 : ℝ) :
    (fun n : ℕ ↦ (nuEx1Param a4 a3 a2 a1 a0 n - nuEx1Param a4 a3 a2 a1 a0 (n + 1)) -
      ((-773 + 630 * a4) / 21000 * (n : ℝ)⁻¹ ^ 7 +
       (4033 + 1050 * a3 - 3150 * a4 - 1050 * a4 ^ 2) / 30000 * (n : ℝ)⁻¹ ^ 8 +
       (-37657 + 4500 * a2 - 15750 * a3 + 31500 * a4 - 9000 * a3 * a4 +
         15750 * a4 ^ 2 + 4500 * a4 ^ 3) / 112500 * (n : ℝ)⁻¹ ^ 9 +
       phi10 a4 a3 a2 a1 a0 / 500000 * (n : ℝ)⁻¹ ^ 10 +
       phi11 a4 a3 a2 a1 a0 / 4125000 * (n : ℝ)⁻¹ ^ 11 +
       phi12 a4 a3 a2 a1 a0 / 75000000 * (n : ℝ)⁻¹ ^ 12)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
  let b4 := a4 + 5
  let b3 := a3 + 4 * a4 + 10
  let b2 := a2 + 3 * a3 + 6 * a4 + 10
  let b1 := a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5
  let b0 := a0 + a1 + a2 + a3 + a4 + 1
  have hA := (isBigO_inv_poly5_sub_series a4 a3 a2 a1 a0).const_mul_left (1 / 200 : ℝ)
  have hB := (isBigO_inv_poly5_sub_series b4 b3 b2 b1 b0).const_mul_left (1 / 200 : ℝ)
  have hc1 : (1 / 40 : ℝ) + (1 / 200 : ℝ) * (invP5c1 b4 - invP5c1 a4) = 0 := by
    dsimp [invP5c1, b4]; ring
  have hc2 : (-587 / 5250 : ℝ) + (1 / 200 : ℝ) * (invP5c2 b4 b3 - invP5c2 a4 a3) =
      (-773 + 630 * a4) / 21000 := by
    dsimp [invP5c2, invP5c1, b4, b3]; ring
  have hc3 : (9283 / 30000 : ℝ) + (1 / 200 : ℝ) * (invP5c3 b4 b3 b2 - invP5c3 a4 a3 a2) =
      (4033 + 1050 * a3 - 3150 * a4 - 1050 * a4 ^ 2) / 30000 := by
    dsimp [invP5c3, invP5c2, invP5c1, b4, b3, b2]; ring
  have hc4 : (-19258 / 28125 : ℝ) +
      (1 / 200 : ℝ) * (invP5c4 b4 b3 b2 b1 - invP5c4 a4 a3 a2 a1) =
      (-37657 + 4500 * a2 - 15750 * a3 + 31500 * a4 - 9000 * a3 * a4 +
        15750 * a4 ^ 2 + 4500 * a4 ^ 3) / 112500 := by
    dsimp [invP5c4, invP5c3, invP5c2, invP5c1, b4, b3, b2, b1]; ring
  have hc5 : (665191 / 500000 : ℝ) +
      (1 / 200 : ℝ) * (invP5c5 b4 b3 b2 b1 b0 - invP5c5 a4 a3 a2 a1 a0) =
      phi10 a4 a3 a2 a1 a0 / 500000 := by
    dsimp [invP5c5, invP5c4, invP5c3, invP5c2, invP5c1, b4, b3, b2, b1, b0]
    rw [phi10_def]; ring
  have hc6 : (-9797173 / 4125000 : ℝ) +
      (1 / 200 : ℝ) * (invP5c6 b4 b3 b2 b1 b0 - invP5c6 a4 a3 a2 a1 a0) =
      phi11 a4 a3 a2 a1 a0 / 4125000 := by
    dsimp [invP5c6, invP5c5, invP5c4, invP5c3, invP5c2, invP5c1, b4, b3, b2, b1, b0]
    rw [phi11_def]; ring
  have hc7 : (299740871 / 75000000 : ℝ) +
      (1 / 200 : ℝ) * (invP5c7 b4 b3 b2 b1 b0 - invP5c7 a4 a3 a2 a1 a0) =
      phi12 a4 a3 a2 a1 a0 / 75000000 := by
    dsimp [invP5c7, invP5c6, invP5c5, invP5c4, invP5c3, invP5c2, invP5c1, b4, b3, b2, b1, b0]
    rw [phi12_def]; ring
  refine (nu0Ex1_diff_isBigO13.add (hB.sub hA)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with n
  have hstep : nuEx1Param a4 a3 a2 a1 a0 n - nuEx1Param a4 a3 a2 a1 a0 (n + 1) =
      (nu0Ex1 n - nu0Ex1 (n + 1)) +
        (thetaEx1Param a4 a3 a2 a1 a0 ((n : ℝ) + 1) - thetaEx1Param a4 a3 a2 a1 a0 (n : ℝ)) := by
    rw [nuEx1Param_def, nuEx1Param_def]; push_cast; ring
  have hth1 : thetaEx1Param a4 a3 a2 a1 a0 ((n : ℝ) + 1) =
      (1 / 200 : ℝ) * ((n : ℝ) ^ 5 + b4 * (n : ℝ) ^ 4 + b3 * (n : ℝ) ^ 3 +
        b2 * (n : ℝ) ^ 2 + b1 * (n : ℝ) + b0)⁻¹ := by
    rw [thetaEx1Param_def, div_eq_mul_inv]
    congr 2; dsimp [b4, b3, b2, b1, b0]; ring
  have hth0 : thetaEx1Param a4 a3 a2 a1 a0 (n : ℝ) =
      (1 / 200 : ℝ) * ((n : ℝ) ^ 5 + a4 * (n : ℝ) ^ 4 + a3 * (n : ℝ) ^ 3 +
        a2 * (n : ℝ) ^ 2 + a1 * (n : ℝ) + a0)⁻¹ := by
    rw [thetaEx1Param_def, div_eq_mul_inv]
  rw [hstep, hth1, hth0]
  dsimp [invP5Trunc]
  linear_combination -((n : ℝ)⁻¹ ^ 6 * hc1 + (n : ℝ)⁻¹ ^ 7 * hc2 + (n : ℝ)⁻¹ ^ 8 * hc3 +
    (n : ℝ)⁻¹ ^ 9 * hc4 + (n : ℝ)⁻¹ ^ 10 * hc5 + (n : ℝ)⁻¹ ^ 11 * hc6 + (n : ℝ)⁻¹ ^ 12 * hc7)

private lemma tendsto_nuEx1Param_atTop (a4 a3 a2 a1 a0 : ℝ) :
    Tendsto (nuEx1Param a4 a3 a2 a1 a0) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hinv := (isBigO_inv_poly5_sub_series a4 a3 a2 a1 a0).const_mul_left (1 / 200 : ℝ)
  have htrunc : (fun n : ℕ ↦ (1 / 200 : ℝ) * invP5Trunc a4 a3 a2 a1 a0 (n : ℝ)⁻¹) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) := by
    have h5 := (isBigO_inv_pow_ge (k := 5) (m := 5) le_rfl).const_mul_left (1 : ℝ)
    have h6 := isBigO_const_mul_inv_pow_of (c := invP5c1 a4) (k := 6) (m := 5) (Or.inr (by omega))
    have htail := isBigO_tail6 (m := 5) (a7 := invP5c2 a4 a3) (a8 := invP5c3 a4 a3 a2)
      (a9 := invP5c4 a4 a3 a2 a1) (a10 := invP5c5 a4 a3 a2 a1 a0)
      (a11 := invP5c6 a4 a3 a2 a1 a0) (a12 := invP5c7 a4 a3 a2 a1 a0)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    exact (((h5.add h6).add htail).const_mul_left (1 / 200 : ℝ)).congr
      (fun n ↦ by dsimp [invP5Trunc]; ring) (fun _ ↦ by ring)
  have hth : Tendsto (fun n : ℕ ↦ thetaEx1Param a4 a3 a2 a1 a0 (n : ℝ)) atTop (𝓝 0) := by
    have hbig := (hinv.trans (isBigO_inv_pow_ge (by omega : 5 ≤ 13))).add htrunc
    have hz := hbig.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ 5))
    refine hz.congr fun n ↦ ?_
    rw [thetaEx1Param_def, div_eq_mul_inv]; ring
  have hsub := tendsto_nu0Ex1_atTop.sub hth
  rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ (nuEx1Param_def a4 a3 a2 a1 a0 n).symm

private lemma nuEx1Param_stage_sub_gamma {a4 a3 a2 a1 a0 : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hk13 : k + 1 ≤ 13) {c L : ℝ} (hL : c / ((k : ℝ) - 1) = L)
    {a7 a8 a9 a10 a11 a12 : ℝ}
    (h7 : a7 = 0 ∨ k + 1 ≤ 7) (h8 : a8 = 0 ∨ k + 1 ≤ 8) (h9 : a9 = 0 ∨ k + 1 ≤ 9)
    (h10 : a10 = 0 ∨ k + 1 ≤ 10) (h11 : a11 = 0 ∨ k + 1 ≤ 11) (h12 : a12 = 0 ∨ k + 1 ≤ 12)
    (hid : ∀ x : ℝ,
      (-773 + 630 * a4) / 21000 * x ^ 7 +
      (4033 + 1050 * a3 - 3150 * a4 - 1050 * a4 ^ 2) / 30000 * x ^ 8 +
      (-37657 + 4500 * a2 - 15750 * a3 + 31500 * a4 - 9000 * a3 * a4 +
        15750 * a4 ^ 2 + 4500 * a4 ^ 3) / 112500 * x ^ 9 +
      phi10 a4 a3 a2 a1 a0 / 500000 * x ^ 10 +
      phi11 a4 a3 a2 a1 a0 / 4125000 * x ^ 11 +
      phi12 a4 a3 a2 a1 a0 / 75000000 * x ^ 12 - c * x ^ k =
      a7 * x ^ 7 + a8 * x ^ 8 + a9 * x ^ 9 + a10 * x ^ 10 + a11 * x ^ 11 + a12 * x ^ 12) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) *
      (nuEx1Param a4 a3 a2 a1 a0 n - Real.eulerMascheroniConstant)) atTop (𝓝 L) := by
  have hbase := (nuEx1Param_diff_isBigO a4 a3 a2 a1 a0).trans (isBigO_inv_pow_ge hk13)
  have htail := isBigO_tail6 h7 h8 h9 h10 h11 h12
  have hdiff : (fun n : ℕ ↦ (nuEx1Param a4 a3 a2 a1 a0 n -
      nuEx1Param a4 a3 a2 a1 a0 (n + 1)) - c * (n : ℝ)⁻¹ ^ k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1)) := by
    refine (hbase.add htail).congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    linear_combination -(hid (n : ℝ)⁻¹)
  rw [← hL]
  exact (tendsto_sub_limit_of_diff_isBigO hk (tendsto_nuEx1Param_atTop a4 a3 a2 a1 a0) hdiff).2

/-- Limit of `n⁶ (ν₀(n) - 1/(200 n⁵) - γ)` as `n → ∞` is `-773 / 126000`. -/
theorem tendsto_nu0Ex1_sub_pow5_sub_gamma :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 6 * (nu0Ex1 n - (1 / 200 : ℝ) / (n : ℝ) ^ 5 - Real.eulerMascheroniConstant))
      atTop (𝓝 (-773 / 126000 : ℝ)) := by
  have hres := nuEx1Param_stage_sub_gamma (a4 := 0) (a3 := 0) (a2 := 0) (a1 := 0) (a0 := 0)
    (k := 7) (by omega) (by omega) (c := -773 / 21000) (L := -773 / 126000) (by norm_num)
    (a7 := 0) (a8 := 4033 / 30000) (a9 := -37657 / 112500) (a10 := phi10 0 0 0 0 0 / 500000)
    (a11 := phi11 0 0 0 0 0 / 4125000) (a12 := phi12 0 0 0 0 0 / 75000000)
    (Or.inl rfl) (Or.inr le_rfl) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) fun x ↦ by norm_num; ring
  refine hres.congr fun n ↦ ?_
  rw [nuEx1Param_def, thetaEx1Param_def]
  norm_num

/-- Uniqueness of the optimal parameters `(a₄, a₃, a₂, a₁, a₀)` annihilating the `n⁻⁷..n⁻¹¹`
coefficients. -/
theorem ex1_system_unique (a4 a3 a2 a1 a0 : ℝ) :
    (-773 + 630 * a4 = 0 ∧
     4033 + 1050 * a3 - 3150 * a4 - 1050 * a4 ^ 2 = 0 ∧
     -37657 + 4500 * a2 - 15750 * a3 + 31500 * a4 - 9000 * a3 * a4 +
       15750 * a4 ^ 2 + 4500 * a4 ^ 3 = 0 ∧
     phi10 a4 a3 a2 a1 a0 = 0 ∧
     phi11 a4 a3 a2 a1 a0 = 0) ↔
    (a4 = 773 / 630 ∧
     a3 = 21361 / 15876 ∧
     a2 = 1348075 / 2000376 ∧
     a1 = -91207415 / 252047376 ∧
     a0 = -178345771979 / 1746688315680) := by
  constructor
  · rintro ⟨h4, h3, h2, h1, h0⟩
    have ha4 : a4 = 773 / 630 := by linarith
    rw [ha4] at h3 h2 h1 h0
    have ha3 : a3 = 21361 / 15876 := by linarith
    rw [ha3] at h2 h1 h0
    have ha2 : a2 = 1348075 / 2000376 := by linarith
    rw [ha2] at h1 h0
    rw [phi10_def] at h1
    have ha1 : a1 = -91207415 / 252047376 := by linarith
    rw [ha1] at h0
    rw [phi11_def] at h0
    have ha0 : a0 = -178345771979 / 1746688315680 := by linarith
    exact ⟨ha4, ha3, ha2, ha1, ha0⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [phi10_def, phi11_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Optimal Twice-Correction Sequence and Step-by-Step Determination -/

/-- Optimal second correction function `θ(x)`. -/
noncomputable def thetaEx1 (x : ℝ) : ℝ :=
  (1 / 200 : ℝ) / (x ^ 5 + 773 / 630 * x ^ 4 + 21361 / 15876 * x ^ 3 +
    1348075 / 2000376 * x ^ 2 - 91207415 / 252047376 * x -
    178345771979 / 1746688315680)

theorem thetaEx1_def (x : ℝ) :
    thetaEx1 x = (1 / 200 : ℝ) / (x ^ 5 + 773 / 630 * x ^ 4 + 21361 / 15876 * x ^ 3 +
      1348075 / 2000376 * x ^ 2 - 91207415 / 252047376 * x -
      178345771979 / 1746688315680) := (rfl)

theorem thetaEx1_eq_param (x : ℝ) :
    thetaEx1 x = thetaEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376)
      (-91207415 / 252047376) (-178345771979 / 1746688315680) x := by
  rw [thetaEx1_def, thetaEx1Param_def]
  ring_nf

/-- Optimal twice-corrected Euler sequence `ν(n) = ν₀(n) - θ(n)`. -/
noncomputable def nuEx1 (n : ℕ) : ℝ :=
  nu0Ex1 n - thetaEx1 (n : ℝ)

theorem nuEx1_def (n : ℕ) : nuEx1 n = nu0Ex1 n - thetaEx1 (n : ℝ) := (rfl)

theorem nuEx1_eq_param (n : ℕ) :
    nuEx1 n = nuEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376)
      (-91207415 / 252047376) (-178345771979 / 1746688315680) n := by
  rw [nuEx1_def, nuEx1Param_def, thetaEx1_eq_param]

/-- Asymptotic difference expansion for `ν(n) - ν(n + 1)` at the optimal parameters. -/
theorem nuEx1_diff_isBigO :
    (fun n : ℕ ↦ (nuEx1 n - nuEx1 (n + 1)) -
      (-10992878936527 / 160060165655040 : ℝ) * (n : ℝ)⁻¹ ^ 12) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 13) := by
  have hsys := (ex1_system_unique (773 / 630) (21361 / 15876) (1348075 / 2000376)
    (-91207415 / 252047376) (-178345771979 / 1746688315680)).mpr
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h12 : phi12 (773 / 630) (21361 / 15876) (1348075 / 2000376)
      (-91207415 / 252047376) (-178345771979 / 1746688315680) / 75000000 =
      -10992878936527 / 160060165655040 := by
    rw [phi12_def]; norm_num
  have hbig := nuEx1Param_diff_isBigO (773 / 630) (21361 / 15876) (1348075 / 2000376)
    (-91207415 / 252047376) (-178345771979 / 1746688315680)
  refine hbig.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← nuEx1_eq_param, ← nuEx1_eq_param, hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1,
    hsys.2.2.2.2, h12]
  simp only [zero_div, zero_mul, zero_add]

/-- Limit of `n¹² (ν(n) - ν(n + 1))` as `n → ∞`. -/
theorem tendsto_nuEx1_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 12 * (nuEx1 n - nuEx1 (n + 1))) atTop
      (𝓝 (-10992878936527 / 160060165655040 : ℝ)) :=
  tendsto_nat_pow_mul_of_sub_isBigO nuEx1_diff_isBigO

/-- Optimal convergence rate `n¹¹ (ν(n) - γ) → -10992878936527 / 1760661822205440`. -/
theorem tendsto_nuEx1_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 11 * (nuEx1 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-10992878936527 / 1760661822205440 : ℝ)) := by
  have hlim : Tendsto nuEx1 atTop (𝓝 Real.eulerMascheroniConstant) :=
    (tendsto_nuEx1Param_atTop (773 / 630) (21361 / 15876) (1348075 / 2000376)
      (-91207415 / 252047376) (-178345771979 / 1746688315680)).congr
      fun n ↦ (nuEx1_eq_param n).symm
  have hres := (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 12) hlim
    nuEx1_diff_isBigO).2
  convert hres using 2; norm_num

/-- Step-by-step sequence with `a₄ = 773 / 630` and free parameter `a₃`. -/
noncomputable def nuEx1StepA3 (a3 : ℝ) (n : ℕ) : ℝ :=
  nuEx1Param (773 / 630) a3 0 0 0 n

theorem nuEx1StepA3_eq_param (a3 : ℝ) (n : ℕ) :
    nuEx1StepA3 a3 n = nuEx1Param (773 / 630) a3 0 0 0 n := (rfl)

theorem nuEx1StepA3_def (a3 : ℝ) (n : ℕ) :
    nuEx1StepA3 a3 n =
      nu0Ex1 n - (1 / 200 : ℝ) / ((n : ℝ) ^ 5 + 773 / 630 * (n : ℝ) ^ 4 + a3 * (n : ℝ) ^ 3) := by
  rw [nuEx1StepA3_eq_param, nuEx1Param_def, thetaEx1Param_def]
  simp only [zero_mul, add_zero]

/-- Step-by-step asymptotic difference expansion in `a₃`. -/
theorem nuEx1StepA3_diff_isBigO (a3 : ℝ) :
    (fun n : ℕ ↦ (nuEx1StepA3 a3 n - nuEx1StepA3 a3 (n + 1)) -
      ((-21361 / 453600 + 7 * a3 / 200) * (n : ℝ)⁻¹ ^ 8 +
       (9173092 / 31255875 - 3751 * a3 / 15750) * (n : ℝ)⁻¹ ^ 9)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 10) := by
  have hbase := (nuEx1Param_diff_isBigO (773 / 630) a3 0 0 0).trans
    (isBigO_inv_pow_ge (by omega : 10 ≤ 13))
  have htail := isBigO_tail6 (m := 10) (a7 := 0) (a8 := 0) (a9 := 0)
    (a10 := phi10 (773 / 630) a3 0 0 0 / 500000)
    (a11 := phi11 (773 / 630) a3 0 0 0 / 4125000)
    (a12 := phi12 (773 / 630) a3 0 0 0 / 75000000)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl) (Or.inr (by omega)) (Or.inr (by omega))
  refine (hbase.add htail).congr' (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← nuEx1StepA3_eq_param, ← nuEx1StepA3_eq_param]
  have hc7 : (-773 + 630 * (773 / 630 : ℝ)) / 21000 = 0 := by norm_num
  have hc8 : (4033 + 1050 * a3 - 3150 * (773 / 630) - 1050 * (773 / 630) ^ 2) / 30000 =
      -21361 / 453600 + 7 * a3 / 200 := by ring
  have hc9 : (-37657 + 4500 * 0 - 15750 * a3 + 31500 * (773 / 630) - 9000 * a3 * (773 / 630) +
      15750 * (773 / 630) ^ 2 + 4500 * (773 / 630) ^ 3) / 112500 =
      9173092 / 31255875 - 3751 * a3 / 15750 := by ring
  linear_combination -((n : ℝ)⁻¹ ^ 7 * hc7 + (n : ℝ)⁻¹ ^ 8 * hc8 + (n : ℝ)⁻¹ ^ 9 * hc9)

/-- Unique vanishing condition for the `n⁻⁸` coefficient in the step-by-step expansion. -/
theorem nuEx1StepA3_unique (a3 : ℝ) :
    (-21361 / 453600 + 7 * a3 / 200 : ℝ) = 0 ↔ a3 = 21361 / 15876 := by
  constructor <;> intro h <;> linarith

/-! ### Remark 1: Intermediate Stage Convergence Rates -/

/-- Stage-4 approximation using `n⁵ + (773/630) n⁴`. -/
noncomputable def nuEx1Stage4 (n : ℕ) : ℝ :=
  nuEx1Param (773 / 630) 0 0 0 0 n

theorem nuEx1Stage4_def (n : ℕ) :
    nuEx1Stage4 n = nuEx1Param (773 / 630) 0 0 0 0 n := (rfl)

/-- Stage-3 approximation using `n⁵ + (773/630) n⁴ + (21361/15876) n³`. -/
noncomputable def nuEx1Stage3 (n : ℕ) : ℝ :=
  nuEx1Param (773 / 630) (21361 / 15876) 0 0 0 n

theorem nuEx1Stage3_def (n : ℕ) :
    nuEx1Stage3 n = nuEx1Param (773 / 630) (21361 / 15876) 0 0 0 n := (rfl)

/-- Stage-2 approximation adding `(1348075/2000376) n²`. -/
noncomputable def nuEx1Stage2 (n : ℕ) : ℝ :=
  nuEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376) 0 0 n

theorem nuEx1Stage2_def (n : ℕ) :
    nuEx1Stage2 n = nuEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376) 0 0 n := (rfl)

/-- Stage-1 approximation adding `(-91207415/252047376) n`. -/
noncomputable def nuEx1Stage1 (n : ℕ) : ℝ :=
  nuEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376) (-91207415 / 252047376) 0 n

theorem nuEx1Stage1_def (n : ℕ) :
    nuEx1Stage1 n =
      nuEx1Param (773 / 630) (21361 / 15876) (1348075 / 2000376) (-91207415 / 252047376) 0 n :=
  (rfl)

/-- Stage-4 convergence rate: `n⁷ (ν_stage4(n) - γ) → -21361 / 3175200`. -/
theorem tendsto_nuEx1Stage4_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 7 * (nuEx1Stage4 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-21361 / 3175200 : ℝ)) :=
  (nuEx1Param_stage_sub_gamma (a4 := 773 / 630) (a3 := 0) (a2 := 0) (a1 := 0) (a0 := 0)
    (k := 8) (by omega) (by omega) (c := -21361 / 453600) (L := -21361 / 3175200) (by norm_num)
    (a7 := 0) (a8 := 0)
    (a9 := (-37657 + 31500 * (773 / 630) + 15750 * (773 / 630) ^ 2 +
      4500 * (773 / 630) ^ 3) / 112500)
    (a10 := phi10 (773 / 630) 0 0 0 0 / 500000)
    (a11 := phi11 (773 / 630) 0 0 0 0 / 4125000)
    (a12 := phi12 (773 / 630) 0 0 0 0 / 75000000)
    (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) fun x ↦ by norm_num; ring).congr
    fun n ↦ by rw [nuEx1Stage4_def]

/-- Stage-3 convergence rate: `n⁸ (ν_stage3(n) - γ) → -53923 / 16003008`. -/
theorem tendsto_nuEx1Stage3_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 8 * (nuEx1Stage3 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-53923 / 16003008 : ℝ)) :=
  (nuEx1Param_stage_sub_gamma (a4 := 773 / 630) (a3 := 21361 / 15876) (a2 := 0) (a1 := 0)
    (a0 := 0) (k := 9) (by omega) (by omega) (c := -53923 / 2000376) (L := -53923 / 16003008)
    (by norm_num) (a7 := 0) (a8 := 0) (a9 := 0)
    (a10 := phi10 (773 / 630) (21361 / 15876) 0 0 0 / 500000)
    (a11 := phi11 (773 / 630) (21361 / 15876) 0 0 0 / 4125000)
    (a12 := phi12 (773 / 630) (21361 / 15876) 0 0 0 / 75000000)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl)
    (Or.inr (by omega)) (Or.inr (by omega)) fun x ↦ by norm_num; ring).congr
    fun n ↦ by rw [nuEx1Stage3_def]

/-- Stage-2 convergence rate: `n⁹ (ν_stage2(n) - γ) → 18241483 / 10081895040`. -/
theorem tendsto_nuEx1Stage2_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 9 * (nuEx1Stage2 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (18241483 / 10081895040 : ℝ)) :=
  (nuEx1Param_stage_sub_gamma (a4 := 773 / 630) (a3 := 21361 / 15876) (a2 := 1348075 / 2000376)
    (a1 := 0) (a0 := 0) (k := 10) (by omega) (by omega) (c := 18241483 / 1120210560)
    (L := 18241483 / 10081895040) (by norm_num) (a7 := 0) (a8 := 0) (a9 := 0) (a10 := 0)
    (a11 := phi11 (773 / 630) (21361 / 15876) (1348075 / 2000376) 0 0 / 4125000)
    (a12 := phi12 (773 / 630) (21361 / 15876) (1348075 / 2000376) 0 0 / 75000000)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl) (Or.inr (by omega))
    fun x ↦ by rw [phi10_def]; norm_num; ring).congr
    fun n ↦ by rw [nuEx1Stage2_def]

/-- Stage-1 convergence rate: `n¹⁰ (ν_stage1(n) - γ) → 178345771979 / 349337663136000`. -/
theorem tendsto_nuEx1Stage1_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 10 * (nuEx1Stage1 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (178345771979 / 349337663136000 : ℝ)) :=
  (nuEx1Param_stage_sub_gamma (a4 := 773 / 630) (a3 := 21361 / 15876) (a2 := 1348075 / 2000376)
    (a1 := -91207415 / 252047376) (a0 := 0) (k := 11) (by omega) (by omega)
    (c := 178345771979 / 34933766313600) (L := 178345771979 / 349337663136000) (by norm_num)
    (a7 := 0) (a8 := 0) (a9 := 0) (a10 := 0) (a11 := 0)
    (a12 := phi12 (773 / 630) (21361 / 15876) (1348075 / 2000376)
      (-91207415 / 252047376) 0 / 75000000)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl)
    fun x ↦ by rw [phi10_def, phi11_def]; norm_num).congr
    fun n ↦ by rw [nuEx1Stage1_def]

end

end Papers.arxiv_1409_0968
