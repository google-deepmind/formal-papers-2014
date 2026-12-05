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

public import Papers.arxiv_1409_0968.PolyEval
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Euler's Sequence and Lu–Xu–You Continued Fraction Approximants

Formalizes equation `(1.1)` (`eulerSeq`) and equations `(1.6)`–`(1.7)` (`luRatCoeff`,
`luRatFrac`, `luSeq`) from Section 1 of `arXiv:1409.0968`, together with explicit rational forms
for `R₂`, `R₃`, `R₄`, `R₆` and the asymptotic rate `n⁷ * (r₆(n) - γ) → -6241 / 3175200`
used in Remark 6.

## Source correspondence

* `main.tex`:
  - `(1.1)` (L56–58): `eulerSeq`, `tendsto_eulerSeq_atTop`.
  - `(1.6)`–`(1.7)` (L91–105): `luRatCoeff`, `luRatFrac`, `luSeq`, `luRatFrac_two`,
    `luRatFrac_three`, `luRatFrac_four`, `luRatFrac_six`.
  - `(1.9)` (L115–125): `tendsto_luSeq_six_sub_gamma`.

## Formalization notes

Minor background citation typos in `(1.3)` and `(1.19)` are noted in `README.md`.
-/

open Filter Topology

namespace Papers.arxiv_1409_0968

public section

/-- Euler's sequence `γ(n) = ∑_{m=1}^n 1/m - ln n`. -/
noncomputable def eulerSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ)

theorem eulerSeq_def (n : ℕ) : eulerSeq n = (harmonic n : ℝ) - Real.log (n : ℝ) := (rfl)

/-- Forward-difference identity for Euler's sequence at positive integers `n ≥ 1`. -/
theorem eulerSeq_diff (n : ℕ) (hn : 1 ≤ n) :
    eulerSeq n - eulerSeq (n + 1) =
      -((n : ℝ) + 1)⁻¹ + Real.log (1 + (n : ℝ)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hharm : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    rfl
  have hlog : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hn_pos.ne']
    congr 1
    field_simp [hn_pos.ne']
  rw [eulerSeq_def, eulerSeq_def, hharm]
  push_cast
  linarith

/-- Convergence of Euler's sequence to the Euler–Mascheroni constant `γ`. -/
theorem tendsto_eulerSeq_atTop :
    Tendsto eulerSeq atTop (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- Rational coefficients `a₁, …, a₁₃` of Lu's continued fraction approximants. -/
@[expose] def luRatCoeff : ℕ → ℚ
  | 1 => 1 / 2
  | 2 => 1 / 6
  | 3 => -1 / 6
  | 4 => 3 / 5
  | 5 => -3 / 5
  | 6 => 79 / 126
  | 7 => -79 / 126
  | 8 => 7230 / 6241
  | 9 => -7230 / 6241
  | 10 => 4146631 / 3833346
  | 11 => -4146631 / 3833346
  | 12 => 306232774533 / 179081182865
  | 13 => -306232774533 / 179081182865
  | _ => 0

private noncomputable def luTailFuel : ℕ → ℕ → ℝ → ℝ
  | 0, j, x => x + (luRatCoeff j : ℝ)
  | m + 1, j, x => x + (luRatCoeff j : ℝ) * x / luTailFuel m (j + 1) x

/-- Lu's rational continued fraction approximant `R_k(x)`. -/
noncomputable def luRatFrac (k : ℕ) (x : ℝ) : ℝ :=
  if k ≤ 1 then (luRatCoeff 1 : ℝ) / x
  else (luRatCoeff 1 : ℝ) / luTailFuel (k - 2) 2 x

theorem luRatFrac_one (x : ℝ) : luRatFrac 1 x = (1 / 2 : ℝ) / x := by
  simp [luRatFrac, luRatCoeff]

/-- Explicit closed form of Lu's second continued fraction approximant `R₂(x)`. -/
theorem luRatFrac_two (x : ℝ) : luRatFrac 2 x = (1 / 2 : ℝ) / (x + 1 / 6) := by
  simp [luRatFrac, luTailFuel, luRatCoeff]

private lemma luTail_step {x c P Q R S : ℝ} (hP : P ≠ 0) (hS : S ≠ 0)
    (hid : (x * P + c * x * Q) * S = R * P) :
    x + c * x / (P / Q) = R / S := by
  have h0 : x + c * x * Q / P = (x * P + c * x * Q) / P := by
    rw [add_div, mul_div_cancel_right₀ x hP]
  rw [div_div_eq_mul_div, h0, div_eq_div_iff hP hS]
  exact hid

/-- Explicit closed form of Lu's third continued fraction approximant `R₃(x)` for `1 ≤ x`. -/
theorem luRatFrac_three {x : ℝ} (hx : 1 ≤ x) :
    luRatFrac 3 x = (6 * x - 1) / (12 * x ^ 2) := by
  have hs0 : luTailFuel 0 3 x = (6 * x - 1) / 6 := by
    simp only [luTailFuel, luRatCoeff]; push_cast; ring
  have hs1 : luTailFuel 1 2 x = 6 * x ^ 2 / (6 * x - 1) := by
    rw [luTailFuel, hs0, luRatCoeff]; push_cast
    exact luTail_step (by linarith) (by linarith) (by field_simp; ring)
  simp only [luRatFrac, show ¬(3 ≤ 1) by omega, ↓reduceIte, hs1, luRatCoeff]
  push_cast
  rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

/-- Explicit closed form of Lu's fourth continued fraction approximant `R₄(x)` for `1 ≤ x`. -/
theorem luRatFrac_four {x : ℝ} (hx : 1 ≤ x) :
    luRatFrac 4 x = (13 + 30 * x) / (6 * (1 + 6 * x + 10 * x ^ 2)) := by
  have hs0 : luTailFuel 0 4 x = (5 * x + 3) / 5 := by
    simp only [luTailFuel, luRatCoeff]; push_cast; ring
  have hs1 : luTailFuel 1 3 x = x * (30 * x + 13) / (30 * x + 18) := by
    rw [luTailFuel, hs0, luRatCoeff]; push_cast
    exact luTail_step (by linarith) (by linarith) (by field_simp; ring)
  have hs2 : luTailFuel 2 2 x =
      3 * (1 + 6 * x + 10 * x ^ 2) / (13 + 30 * x) := by
    rw [luTailFuel, hs1, luRatCoeff]; push_cast
    exact luTail_step (by nlinarith) (by linarith) (by field_simp; ring)
  simp only [luRatFrac, show ¬(4 ≤ 1) by omega, ↓reduceIte, hs2, luRatCoeff]
  push_cast
  rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

/-- Explicit closed form of Lu's sixth continued fraction approximant `R₆(x)` for `1 ≤ x`. -/
theorem luRatFrac_six {x : ℝ} (hx : 1 ≤ x) :
    luRatFrac 6 x =
      (3780 * x ^ 2 + 1740 * x + 1405) / (7560 * x ^ 3 + 4740 * x ^ 2 + 3600 * x + 474) := by
  have hs0 : luTailFuel 0 6 x = (126 * x + 79) / 126 := by
    simp only [luTailFuel, luRatCoeff]; push_cast; ring
  have hs1 : luTailFuel 1 5 x = x * (630 * x + 17) / (5 * (126 * x + 79)) := by
    rw [luTailFuel, hs0, luRatCoeff]; push_cast
    exact luTail_step (by linarith) (by linarith) (by field_simp; ring)
  have hs2 : luTailFuel 2 4 x =
      (630 * x ^ 2 + 395 * x + 237) / (630 * x + 17) := by
    rw [luTailFuel, hs1, luRatCoeff]; push_cast
    exact luTail_step (by nlinarith) (by linarith) (by field_simp; ring)
  have hs3 : luTailFuel 3 3 x =
      5 * x * (756 * x ^ 2 + 348 * x + 281) / (6 * (630 * x ^ 2 + 395 * x + 237)) := by
    rw [luTailFuel, hs2, luRatCoeff]; push_cast
    exact luTail_step (by positivity) (by positivity) (by field_simp; ring)
  have hs4 : luTailFuel 4 2 x =
      3 * (1260 * x ^ 3 + 790 * x ^ 2 + 600 * x + 79) / (5 * (756 * x ^ 2 + 348 * x + 281)) := by
    rw [luTailFuel, hs3, luRatCoeff]; push_cast
    exact luTail_step (by positivity) (by positivity) (by field_simp; ring)
  simp only [luRatFrac, show ¬(6 ≤ 1) by omega, ↓reduceIte, hs4, luRatCoeff]
  push_cast
  rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

/-- Lu's approximation sequence `r_k(n) = ∑_{m=1}^n 1/m - ln n - R_k(n)`. -/
noncomputable def luSeq (k n : ℕ) : ℝ :=
  eulerSeq n - luRatFrac k (n : ℝ)

theorem luSeq_def (k n : ℕ) : luSeq k n = eulerSeq n - luRatFrac k (n : ℝ) := (rfl)

/-- Asymptotic convergence rate `n⁷ * (r₆(n) - γ) → -6241 / 3175200` for Lu's sixth approximant.
-/
theorem tendsto_luSeq_six_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 7 * (luSeq 6 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-6241 / 3175200 : ℝ)) := by
  let D : ℤ := 400075200
  let sLog : List ℤ :=
    [0, 0, 200037600, -266716800, 300056400, -320060160, 333396000, -342921600, 350065800]
  let sR6_0 : List ℤ :=
    [0, 200037600, -33339600, 0, 3333960, 0, -1587600, 786366, 262961]
  let sR6_1 : List ℤ :=
    [0, 200037600, -233377200, 266716800, -296722440, 320060160, -334983600, 343707966,
      -355307401]
  have hlog : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ + Real.log (1 + (n : ℝ)⁻¹) -
      polyEval sLog (n : ℝ)⁻¹ / (D : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
    have htay := isBigO_log_one_add_mul_inv_sub_taylor 1 8
    have hinv : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ -
        polyEval [0, -1, 1, -1, 1, -1, 1, -1, 1] (n : ℝ)⁻¹ / (1 : ℤ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
      have hchk : checkSeriesRem [0, -1] [1, 1] [0, -1, 1, -1, 1, -1, 1, -1, 1] 1 9 = true := by
        decide
      refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_neg, Int.cast_one]
      field_simp [hn_ne]
      ring
    have hsum := hinv.add htay
    refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sLog, D, polyEval_cons,
      polyEval_nil]
    norm_num
    ring
  have hr0 : (fun n : ℕ ↦ luRatFrac 6 (n : ℝ) - polyEval sR6_0 (n : ℝ)⁻¹ / (D : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
    have hchk : checkSeriesRem [0, 3780, 1740, 1405] [7560, 4740, 3600, 474] sR6_0 D 9 = true := by
      decide
    refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hden : 7560 * (n : ℝ) ^ 3 + 4740 * (n : ℝ) ^ 2 + 3600 * (n : ℝ) + 474 ≠ 0 := by
      positivity
    rw [luRatFrac_six hn_ge]
    simp only [polyEval_cons, polyEval_nil]
    field_simp [hn_ne, hden]
    ring
  have hr1 : (fun n : ℕ ↦ luRatFrac 6 ((n : ℝ) + 1) -
      polyEval sR6_1 (n : ℝ)⁻¹ / (D : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
    have hchk : checkSeriesRem [0, 3780, 9300, 6925]
        [7560, 27420, 35760, 16374] sR6_1 D 9 = true := by
      decide
    refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 7560 * ((n : ℝ) + 1) ^ 3 + 4740 * ((n : ℝ) + 1) ^ 2 +
        3600 * ((n : ℝ) + 1) + 474 ≠ 0 := by positivity
    rw [luRatFrac_six hn_ge]
    simp only [polyEval_cons, polyEval_nil]
    field_simp [hn_ne, hden]
    ring
  have hdiff : (fun n : ℕ ↦ (luSeq 6 n - luSeq 6 (n + 1)) -
      (-6241 / 453600 : ℝ) * (n : ℝ)⁻¹ ^ 8) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
    have hpoly : (fun n : ℕ ↦ polyEval (polyAdd sLog (polySub sR6_1 sR6_0)) (n : ℝ)⁻¹ -
        polyEval [0, 0, 0, 0, 0, 0, 0, 0, -5504562] (n : ℝ)⁻¹) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) :=
      isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix
        (polyAdd sLog (polySub sR6_1 sR6_0)) [0, 0, 0, 0, 0, 0, 0, 0, -5504562] 9 = true)
    have hcomb := (hlog.add (hr1.sub hr0)).add (hpoly.const_mul_left (D : ℝ)⁻¹)
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hstep : luSeq 6 n - luSeq 6 (n + 1) =
        (eulerSeq n - eulerSeq (n + 1)) +
          (luRatFrac 6 ((n : ℝ) + 1) - luRatFrac 6 (n : ℝ)) := by
      rw [luSeq_def, luSeq_def]
      push_cast
      ring
    rw [hstep, eulerSeq_diff n hn]
    simp only [polyEval_add, polyEval_sub, polyEval_cons, polyEval_nil, D]
    norm_num
    ring
  have hlim_lu : Tendsto (luSeq 6) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hR0 : Tendsto (fun n : ℕ ↦ luRatFrac 6 (n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ polyEval sR6_0 (n : ℝ)⁻¹ / (D : ℝ)) atTop (𝓝 0) := by
        simpa [sR6_0] using (tendsto_polyEval_inv 0 sR6_0.tail).div_const (D : ℝ)
      have hz := hr0.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ 9))
      simpa using hz.add h0
    have hsub := tendsto_eulerSeq_atTop.sub hR0
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ (luSeq_def 6 n).symm
  have hres := (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 8) hlim_lu hdiff).2
  convert hres using 2
  norm_num

end

end Papers.arxiv_1409_0968
