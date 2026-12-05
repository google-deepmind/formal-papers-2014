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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Computable Integer Polynomial and Rational Power-Series Helpers

Provides computable `List ℤ` polynomial arithmetic (`polyAdd`, `polySub`, `polyScale`, `polyMul`,
`polyNeg`, `ratSumCombine`) with kernel-decidable remainder and positivity predicates
(`checkSeriesRem`, `checkPolySubPrefix`, `checkRatListEq`, `checkRatSumPos`, `checkRatSumNeg`),
Horner evaluation `polyEval : List ℤ → ℝ → ℝ`, and asymptotic transfer theorems built on
`isBigO_natCast_inv_pow_mul_div`.

## Main declarations

* `polyEval`: Horner evaluation of an integer coefficient list `[c₀, c₁, ..., c_d]` at `x : ℝ`.
* `isBigO_polyEval_inv_sub`, `isBigO_rat_sub_polyEval`: prove polynomial and rational `O(n⁻ᵐ)`
  asymptotic expansions via `decide` on `checkPolySubPrefix` / `checkSeriesRem`.
* `isBigO_inv_one_add_sub_geom`: geometric series expansion `(1 + w n)⁻¹ - ∑ j < M, (-w n)^j =
  O(n⁻ᴹ)` whenever `w = O(n⁻¹)`.
* `ratSumVal_pos_of_check`, `ratSumVal_neg_of_check`: prove strict positivity or negativity of a
  rational sum on `[0, ∞)` via `decide` on shifted `List ℤ` coefficients.
-/

open Filter Topology

namespace Papers.arxiv_1409_0968

public section

/-- Computable addition of integer coefficient lists `[c₀, c₁, ...]`. -/
@[expose] def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Computable subtraction of integer coefficient lists. -/
@[expose] def polySub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (-·)
  | p, [] => p
  | a :: as, b :: bs => (a - b) :: polySub as bs

/-- Computable scalar multiplication of an integer coefficient list. -/
@[expose] def polyScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

/-- Computable negation of an integer coefficient list. -/
@[expose] def polyNeg (p : List ℤ) : List ℤ :=
  polyScale (-1) p

/-- Computable multiplication of integer coefficient lists. -/
@[expose] def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

/-- Computable check that all coefficients in a `List ℤ` are nonnegative. -/
@[expose] def polyAllNonneg (p : List ℤ) : Bool :=
  p.all (fun c ↦ decide (0 ≤ c))

/-- Computable check that a `List ℤ` has strictly positive constant term and nonnegative higher
coefficients. -/
@[expose] def polyStrictPosAtNonneg : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && polyAllNonneg cs

/-- Computable check that the first `m` coefficients of `p - s` vanish. -/
@[expose] def checkPolySubPrefix (p s : List ℤ) (m : ℕ) : Bool :=
  ((polySub p s).take m).all (· == 0)

/-- Computable check that `0 < sDen`, `pDen` has nonzero constant term, and
`sDen * pNum - pDen * sNum` vanishes to order `m`. -/
@[expose] def checkSeriesRem (pNum pDen sNum : List ℤ) (sDen : ℤ) (m : ℕ) : Bool :=
  match pDen with
  | [] => false
  | c0 :: _ => decide (0 < sDen) && decide (c0 ≠ 0) &&
      ((polySub (polyScale sDen pNum) (polyMul pDen sNum)).take m).all (· == 0)

/-- Computable check that a `List ℤ` divided by `sDen > 0` matches a `List (ℤ × ℤ)`. -/
@[expose] def checkRatListEq (sNum : List ℤ) (sDen : ℤ) (qList : List (ℤ × ℤ)) : Bool :=
  decide (0 < sDen) && decide (sNum.length = qList.length) &&
    qList.all (fun q ↦ decide (0 < q.2)) &&
    (List.zipWith (fun a q ↦ decide (a * q.2 = q.1 * sDen)) sNum qList).all id

/-- Computable combination of a list of `(num, den)` integer polynomial pairs over a common
denominator. -/
@[expose] def ratSumCombine : List (List ℤ × List ℤ) → List ℤ × List ℤ
  | [] => ([], [1])
  | (n1, d1) :: rest =>
    let res := ratSumCombine rest
    (polyAdd (polyMul n1 res.2) (polyMul res.1 d1), polyMul d1 res.2)

/-- Computable check that every denominator in `terms` is strictly positive on `[0, ∞)` and
the combined numerator is strictly positive on `[0, ∞)`. -/
@[expose] def checkRatSumPos (terms : List (List ℤ × List ℤ)) : Bool :=
  terms.all (fun pq ↦ polyStrictPosAtNonneg pq.2) &&
    polyStrictPosAtNonneg (ratSumCombine terms).1

/-- Computable check that every denominator in `terms` is strictly positive on `[0, ∞)` and
the combined numerator is strictly negative on `[0, ∞)`. -/
@[expose] def checkRatSumNeg (terms : List (List ℤ × List ℤ)) : Bool :=
  terms.all (fun pq ↦ polyStrictPosAtNonneg pq.2) &&
    polyStrictPosAtNonneg (polyNeg (ratSumCombine terms).1)

/-- Horner evaluation of an integer coefficient list `[c₀, c₁, ..., c_d]` at `x : ℝ`. -/
noncomputable def polyEval (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun c acc ↦ (c : ℝ) + x * acc) 0

@[simp]
theorem polyEval_nil (x : ℝ) : polyEval [] x = 0 := (rfl)

@[simp]
theorem polyEval_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    polyEval (c :: cs) x = (c : ℝ) + x * polyEval cs x := (rfl)

/-- Horner evaluation of rational `(num, den)` coefficient pairs at `x : ℝ`. -/
noncomputable def ratPolyEval (qList : List (ℤ × ℤ)) (x : ℝ) : ℝ :=
  qList.foldr (fun q acc ↦ (q.1 : ℝ) / (q.2 : ℝ) + x * acc) 0

@[simp]
theorem ratPolyEval_nil (x : ℝ) : ratPolyEval [] x = 0 := (rfl)

@[simp]
theorem ratPolyEval_cons (q : ℤ × ℤ) (qs : List (ℤ × ℤ)) (x : ℝ) :
    ratPolyEval (q :: qs) x = (q.1 : ℝ) / (q.2 : ℝ) + x * ratPolyEval qs x := (rfl)

@[simp]
theorem polyEval_add (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b bs =>
      simp only [polyAdd, polyEval_cons, Int.cast_add, ih]
      ring

@[simp]
theorem polyEval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyScale c p) x = (c : ℝ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale]
  | cons a as ih =>
    dsimp [polyScale] at ih
    simp only [polyScale, List.map_cons, polyEval_cons, Int.cast_mul, ih]
    ring

@[simp]
theorem polyEval_neg (p : List ℤ) (x : ℝ) :
    polyEval (polyNeg p) x = -polyEval p x := by
  simp [polyNeg]

private lemma polyEval_map_neg (q : List ℤ) (x : ℝ) :
    polyEval (q.map (-·)) x = -polyEval q x := by
  induction q with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, polyEval_cons, Int.cast_neg, ih]
    ring

@[simp]
theorem polyEval_sub (p q : List ℤ) (x : ℝ) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [polySub]
    | cons b bs =>
      simpa [polySub, sub_eq_add_neg] using polyEval_map_neg (b :: bs) x
  | cons a as ih =>
    cases q with
    | nil => simp [polySub]
    | cons b bs =>
      simp only [polySub, polyEval_cons, Int.cast_sub, ih]
      ring

@[simp]
theorem polyEval_mul (p q : List ℤ) (x : ℝ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul]
  | cons a as ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval_cons, ih, Int.cast_zero, zero_add]
    ring

theorem ratPolyEval_eq_div {sNum : List ℤ} {sDen : ℤ} {qList : List (ℤ × ℤ)}
    (hcheck : checkRatListEq sNum sDen qList = true) (x : ℝ) :
    ratPolyEval qList x = polyEval sNum x / (sDen : ℝ) := by
  induction sNum generalizing qList with
  | nil =>
    cases qList with
    | nil => simp
    | cons _ _ => simp [checkRatListEq] at hcheck
  | cons a as ih =>
    cases qList with
    | nil => simp [checkRatListEq] at hcheck
    | cons q qs =>
      simp only [checkRatListEq, List.length_cons, Nat.succ.injEq, List.all_cons,
        List.zipWith_cons_cons, id_eq, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨⟨hsDen, hlen⟩, ⟨hqden, hqsden⟩⟩, ⟨hzip1, hzip2⟩⟩
      have hih : ratPolyEval qs x = polyEval as x / (sDen : ℝ) := by
        refine ih ?_
        simp only [checkRatListEq, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hsDen, hlen⟩, hqsden⟩, hzip2⟩
      simp only [ratPolyEval_cons, polyEval_cons, hih]
      have hsDen_ne : (sDen : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hq2_ne : (q.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hcross : (a : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) * (sDen : ℝ) := by exact_mod_cast hzip1
      have hq : (q.1 : ℝ) / (q.2 : ℝ) = (a : ℝ) / (sDen : ℝ) :=
        (div_eq_div_iff hq2_ne hsDen_ne).mpr hcross.symm
      rw [hq]
      ring

private lemma polyEval_drop_of_take_zero :
    ∀ (m : ℕ) (p : List ℤ) (x : ℝ), (p.take m).all (· == 0) = true →
      polyEval p x = x ^ m * polyEval (p.drop m) x
  | 0, p, x, _ => by simp
  | m + 1, [], x, _ => by simp
  | m + 1, c :: cs, x, h => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hcs⟩
    simp only [polyEval_cons, Int.cast_zero, zero_add, List.drop_succ_cons]
    rw [polyEval_drop_of_take_zero m cs x hcs, pow_succ']
    ring

private lemma polyEval_inv_bound (p : List ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |polyEval p (n : ℝ)⁻¹| ≤ C := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | cons c cs ih =>
    rcases ih with ⟨C, hC0, hC⟩
    refine ⟨|(c : ℝ)| + C, by positivity, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv_le : |(n : ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n)]
      exact inv_le_one_of_one_le₀ hn1
    rw [polyEval_cons]
    calc |(c : ℝ) + (n : ℝ)⁻¹ * polyEval cs (n : ℝ)⁻¹|
        ≤ |(c : ℝ)| + |(n : ℝ)⁻¹ * polyEval cs (n : ℝ)⁻¹| := abs_add_le _ _
      _ = |(c : ℝ)| + |(n : ℝ)⁻¹| * |polyEval cs (n : ℝ)⁻¹| := by rw [abs_mul]
      _ ≤ |(c : ℝ)| + 1 * C :=
          add_le_add le_rfl (mul_le_mul hinv_le (hC n hn) (abs_nonneg _) zero_le_one)
      _ = |(c : ℝ)| + C := by ring

/-- Limit of `polyEval (c0 :: cs) (n⁻¹)` as `n → ∞` is `(c0 : ℝ)`. -/
theorem tendsto_polyEval_inv (c0 : ℤ) (cs : List ℤ) :
    Tendsto (fun n : ℕ ↦ polyEval (c0 :: cs) (n : ℝ)⁻¹) atTop (𝓝 (c0 : ℝ)) := by
  rcases polyEval_inv_bound cs with ⟨C, _, hC⟩
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * polyEval cs (n : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    exact mul_le_mul_of_nonneg_left (hC n hn) (inv_pos.mpr hpos).le
  simpa using (tendsto_const_nhds (x := (c0 : ℝ))).add h0

/-- Limit `(n : ℝ)⁻¹ ^ m → 0` for `1 ≤ m`. -/
theorem tendsto_inv_pow_atTop_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hp := h0.pow m
  rwa [zero_pow (by omega : m ≠ 0)] at hp

/-- Asymptotic big-O polynomial equivalence from `checkPolySubPrefix`:
if the first `m` coefficients of `p - s` vanish, then
`polyEval p (n⁻¹) - polyEval s (n⁻¹) = O(n⁻ᵐ)`. -/
theorem isBigO_polyEval_inv_sub {p s : List ℤ} {m : ℕ} (hcheck : checkPolySubPrefix p s m = true) :
    (fun n : ℕ ↦ polyEval p (n : ℝ)⁻¹ - polyEval s (n : ℝ)⁻¹) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) := by
  have hpre : ((polySub p s).take m).all (· == 0) = true := hcheck
  rcases polyEval_inv_bound ((polySub p s).drop m) with ⟨C, _, hC⟩
  have heq : ∀ n : ℕ, polyEval p (n : ℝ)⁻¹ - polyEval s (n : ℝ)⁻¹ =
      (n : ℝ)⁻¹ ^ m * polyEval ((polySub p s).drop m) (n : ℝ)⁻¹ := fun n ↦ by
    rw [← polyEval_sub, polyEval_drop_of_take_zero m (polySub p s) (n : ℝ)⁻¹ hpre]
  simp_rw [heq]
  exact isBigO_natCast_inv_pow_mul_div (den := fun _ ↦ 1) (C := C) (D := 1) one_pos
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hC n hn)
    (Eventually.of_forall fun _ ↦ by norm_num) |>.congr (fun _ ↦ by simp) (fun _ ↦ rfl)

/-- Asymptotic big-O rational expansion via `checkSeriesRem`:
if `0 < sDen`, `pDen` has nonzero constant term `c0`, and `sDen * pNum - pDen * sNum` vanishes
to order `m`, then `polyEval pNum (n⁻¹) / polyEval pDen (n⁻¹) - polyEval sNum (n⁻¹) / sDen =
O(n⁻ᵐ)`. -/
theorem isBigO_rat_sub_polyEval {pNum pDen sNum : List ℤ} {sDen : ℤ} {m : ℕ}
    (hcheck : checkSeriesRem pNum pDen sNum sDen m = true) :
    (fun n : ℕ ↦ polyEval pNum (n : ℝ)⁻¹ / polyEval pDen (n : ℝ)⁻¹ -
      polyEval sNum (n : ℝ)⁻¹ / (sDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ m) := by
  cases pDen with
  | nil => simp [checkSeriesRem] at hcheck
  | cons c0 ds =>
    simp only [checkSeriesRem, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hsDen, hc0⟩, hpre⟩
    have hsDen_pos : (0 : ℝ) < sDen := by exact_mod_cast hsDen
    have hc0_real : |(c0 : ℝ)| / 2 > 0 := by
      have : (c0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      positivity
    have htend := tendsto_polyEval_inv c0 ds
    have hden_ge : ∀ᶠ n : ℕ in atTop, |(c0 : ℝ)| / 2 ≤ |polyEval (c0 :: ds) (n : ℝ)⁻¹| := by
      have hmem : Metric.ball (c0 : ℝ) (|(c0 : ℝ)| / 2) ∈ 𝓝 (c0 : ℝ) :=
        Metric.ball_mem_nhds _ hc0_real
      filter_upwards [htend.eventually hmem] with n hn
      rw [Real.dist_eq, abs_sub_comm] at hn
      have htri := abs_sub_abs_le_abs_sub (c0 : ℝ) (polyEval (c0 :: ds) (n : ℝ)⁻¹)
      linarith
    have hD_pos : 0 < (sDen : ℝ) * (|(c0 : ℝ)| / 2) := mul_pos hsDen_pos hc0_real
    have hden2_ge : ∀ᶠ n : ℕ in atTop,
        (sDen : ℝ) * (|(c0 : ℝ)| / 2) ≤ |(sDen : ℝ) * polyEval (c0 :: ds) (n : ℝ)⁻¹| := by
      filter_upwards [hden_ge] with n hn
      rw [abs_mul, abs_of_pos hsDen_pos]
      exact mul_le_mul_of_nonneg_left hn hsDen_pos.le
    rcases polyEval_inv_bound
        ((polySub (polyScale sDen pNum) (polyMul (c0 :: ds) sNum)).drop m) with ⟨C, _, hC⟩
    have hbig := isBigO_natCast_inv_pow_mul_div (num := fun n : ℕ ↦
        polyEval ((polySub (polyScale sDen pNum) (polyMul (c0 :: ds) sNum)).drop m) (n : ℝ)⁻¹)
      (den := fun n : ℕ ↦ (sDen : ℝ) * polyEval (c0 :: ds) (n : ℝ)⁻¹) (M := m) hD_pos
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ hC n hn) hden2_ge
    refine hbig.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hden_ge] with n hdn
    have hne : polyEval (c0 :: ds) (n : ℝ)⁻¹ ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hdn; linarith
    have hnum_eq : (sDen : ℝ) * polyEval pNum (n : ℝ)⁻¹ -
        polyEval (c0 :: ds) (n : ℝ)⁻¹ * polyEval sNum (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ ^ m * polyEval ((polySub (polyScale sDen pNum)
          (polyMul (c0 :: ds) sNum)).drop m) (n : ℝ)⁻¹ := by
      rw [← polyEval_scale, ← polyEval_mul, ← polyEval_sub,
        polyEval_drop_of_take_zero m _ (n : ℝ)⁻¹ hpre]
    rw [div_sub_div _ _ hne hsDen_pos.ne']
    rw [show polyEval pNum (n : ℝ)⁻¹ * (sDen : ℝ) -
        polyEval (c0 :: ds) (n : ℝ)⁻¹ * polyEval sNum (n : ℝ)⁻¹ =
        (sDen : ℝ) * polyEval pNum (n : ℝ)⁻¹ -
          polyEval (c0 :: ds) (n : ℝ)⁻¹ * polyEval sNum (n : ℝ)⁻¹ by ring]
    rw [hnum_eq, mul_div_assoc', mul_comm (polyEval (c0 :: ds) (n : ℝ)⁻¹) (sDen : ℝ)]

/-- Big-O geometric-series bound for `(1 + w n)⁻¹` when `w = O(n⁻¹)`:
`(1 + w n)⁻¹ - ∑ j < M, (-1)^j * (w n)^j = O(n⁻ᴹ)`. -/
theorem isBigO_inv_one_add_sub_geom {w : ℕ → ℝ}
    (hw : w =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) (M : ℕ) :
    (fun n : ℕ ↦ (1 + w n)⁻¹ - ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * (w n) ^ j) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ M) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hw
  have hw0 : Tendsto w atTop (𝓝 0) :=
    Asymptotics.IsBigO.trans_tendsto hw (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, |w n| ≤ 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ |w n|) atTop (𝓝 0) := by simpa using hw0.abs
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine Asymptotics.isBigO_iff.mpr ⟨|C| ^ M * 2, ?_⟩
  filter_upwards [hev, hC] with n hn hCn
  have h1w_pos : 1 / 2 ≤ 1 + w n := by linarith [(abs_le.mp hn).1]
  have h1w_ne : 1 + w n ≠ 0 := by linarith
  have hsum : (∑ j ∈ Finset.range M, (-w n) ^ j) * (1 + w n) = 1 - (-w n) ^ M := by
    have h := geom_sum_mul (-w n) M
    have heq : (-w n - 1) = -(1 + w n) := by ring
    have hrhs : (-w n) ^ M - 1 = -(1 - (-w n) ^ M) := by ring
    rw [heq, hrhs] at h
    linarith
  have hdiff : (1 + w n)⁻¹ - ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * (w n) ^ j =
      (-w n) ^ M / (1 + w n) := by
    have hpow : ∀ j : ℕ, (-1 : ℝ) ^ j * (w n) ^ j = (-w n) ^ j := fun j ↦ by
      rw [← mul_pow]; simp
    simp_rw [hpow]
    apply mul_right_cancel₀ h1w_ne
    rw [sub_mul, inv_mul_cancel₀ h1w_ne, hsum, div_mul_cancel₀ _ h1w_ne]
    ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by linarith : 0 < 1 + w n)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCn
  rw [Real.norm_eq_abs]
  have hCn' : |w n| ≤ |C| * |(n : ℝ)⁻¹| :=
    hCn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  have hpow_le : |w n| ^ M ≤ |C| ^ M * |(n : ℝ)⁻¹| ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hCn' M
  have hdiv_le : |w n| ^ M / (1 + w n) ≤ (|C| ^ M * |(n : ℝ)⁻¹| ^ M) / (1 / 2) :=
    div_le_div₀ (by positivity) hpow_le (by norm_num) h1w_pos
  rw [abs_pow]
  calc |w n| ^ M / (1 + w n)
      ≤ |C| ^ M * |(n : ℝ)⁻¹| ^ M / (1 / 2) := hdiv_le
    _ = |C| ^ M * 2 * |(n : ℝ)⁻¹| ^ M := by ring

theorem polyEval_nonneg_of_polyAllNonneg {p : List ℤ} {x : ℝ}
    (hp : polyAllNonneg p = true) (hx : 0 ≤ x) : 0 ≤ polyEval p x := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [polyEval_cons]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp.1
    exact add_nonneg hc (mul_nonneg hx (ih hp.2))

theorem polyEval_pos_of_polyStrictPosAtNonneg {p : List ℤ} {x : ℝ}
    (hp : polyStrictPosAtNonneg p = true) (hx : 0 ≤ x) : 0 < polyEval p x := by
  cases p with
  | nil => simp [polyStrictPosAtNonneg] at hp
  | cons c cs =>
    simp only [polyStrictPosAtNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [polyEval_cons]
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.1
    have hcs : 0 ≤ polyEval cs x := polyEval_nonneg_of_polyAllNonneg hp.2 hx
    linarith [mul_nonneg hx hcs]

/-- Value of a rational sum `∑ (num_i / den_i)(x)` at `x : ℝ`. -/
noncomputable def ratSumVal (terms : List (List ℤ × List ℤ)) (x : ℝ) : ℝ :=
  (terms.map fun pq ↦ polyEval pq.1 x / polyEval pq.2 x).sum

@[simp]
theorem ratSumVal_nil (x : ℝ) : ratSumVal [] x = 0 := (rfl)

@[simp]
theorem ratSumVal_cons (pq : List ℤ × List ℤ) (rest : List (List ℤ × List ℤ)) (x : ℝ) :
    ratSumVal (pq :: rest) x = polyEval pq.1 x / polyEval pq.2 x + ratSumVal rest x := (rfl)

theorem ratSumVal_eq_div_ratSumCombine {terms : List (List ℤ × List ℤ)} {x : ℝ}
    (hden : terms.all (fun pq ↦ polyStrictPosAtNonneg pq.2) = true) (hx : 0 ≤ x) :
    0 < polyEval (ratSumCombine terms).2 x ∧
      ratSumVal terms x =
        polyEval (ratSumCombine terms).1 x / polyEval (ratSumCombine terms).2 x := by
  induction terms with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [ratSumCombine]
    · simp [ratSumCombine]
  | cons pq rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hden
    rcases ih hden.2 with ⟨hd2, hval⟩
    have hd1 : 0 < polyEval pq.2 x := polyEval_pos_of_polyStrictPosAtNonneg hden.1 hx
    simp only [ratSumCombine, polyEval_mul, polyEval_add, ratSumVal_cons, hval]
    refine ⟨mul_pos hd1 hd2, ?_⟩
    rw [div_add_div _ _ hd1.ne' hd2.ne']
    ring

/-- Proves strict positivity of `ratSumVal terms x` for all `0 ≤ x` via `decide` on
`checkRatSumPos terms`. -/
theorem ratSumVal_pos_of_check {terms : List (List ℤ × List ℤ)} {x : ℝ}
    (hcheck : checkRatSumPos terms = true) (hx : 0 ≤ x) : 0 < ratSumVal terms x := by
  simp only [checkRatSumPos, Bool.and_eq_true] at hcheck
  rcases ratSumVal_eq_div_ratSumCombine hcheck.1 hx with ⟨hden, hval⟩
  rw [hval]
  exact div_pos (polyEval_pos_of_polyStrictPosAtNonneg hcheck.2 hx) hden

/-- Proves strict negativity of `ratSumVal terms x` for all `0 ≤ x` via `decide` on
`checkRatSumNeg terms`. -/
theorem ratSumVal_neg_of_check {terms : List (List ℤ × List ℤ)} {x : ℝ}
    (hcheck : checkRatSumNeg terms = true) (hx : 0 ≤ x) : ratSumVal terms x < 0 := by
  simp only [checkRatSumNeg, Bool.and_eq_true] at hcheck
  rcases ratSumVal_eq_div_ratSumCombine hcheck.1 hx with ⟨hden, hval⟩
  rw [hval]
  have hneg : 0 < -polyEval (ratSumCombine terms).1 x := by
    simpa [polyEval_neg] using polyEval_pos_of_polyStrictPosAtNonneg hcheck.2 hx
  exact div_neg_of_neg_of_pos (by linarith) hden

end

end Papers.arxiv_1409_0968
