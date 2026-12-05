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

public import Papers.arxiv_1407_3865.Defs

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_1407_3865.Preliminaries

/-!
# Asymptotic Convergence Rates and Coefficient Uniqueness (`arXiv:1407.3865v1`)

Asymptotic convergence-rate theorems, parametric step analyses, uniqueness of the optimal
continued-fraction coefficients up to depth `13`, and verified alternating base cases for
Hongmin Xu and Xu You, *"Inequalities for Euler-Mascheroni constant"* (`arXiv:1407.3865v1`,
https://arxiv.org/abs/1407.3865).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1407.3865»`:

- **Parametric `k = 1` rate analysis**: `tendsto_pow_two_mul_eulerCFSeq_one_sub_succ`,
  `tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni`, `tendsto_mul_eulerCFSeq_one_sub_zero_iff`.
- **Consecutive-difference limits and exact convergence rates (`1 ≤ k ≤ 13`)**:
  `tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ`, `tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni`,
  `isOptimalEulerCFUpTo_thirteen_xuYouCoeff`.
- **Parametric `k = 8` rate analysis and sign discrepancy disproof**:
  `tendsto_pow_nine_mul_eulerCFSeq_eight_param_sub_succ`,
  `tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub`,
  `tendsto_pow_eight_mul_eulerCFSeq_eight_param_zero_iff`,
  `not_tendsto_pow_nine_mul_xuYouSeq_eight_neg`.
- **Uniqueness of `(a_1, ..., a_{13})` and verified alternating base cases (`1 ≤ k ≤ 6`)**:
  `tendsto_pow_mul_eulerCFSeq_sub_zero_iff`, `isOptimalEulerCFUpTo_iff_eq_xuYouCoeff`,
  `xuYouCoeff_unique_of_isOptimalEulerCFUpTo_thirteen`, `optimalEulerCF_odd_eq_neg_even_of_le_six`.

## Source correspondence

- `main.tex`, Theorem 1, Eq. (1.5) (lines 126–138):
  `tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni`, `isOptimalEulerCFUpTo_thirteen_xuYouCoeff`.
- `main.tex`, Open problem verified cases `1 ≤ k ≤ 6` (line 141):
  `optimalEulerCF_odd_eq_neg_even_of_le_six`.
- `main.tex`, Section 2, `k = 1` analysis, Eq. (2.3)–(2.5)
  (lines 180–217): `tendsto_pow_two_mul_eulerCFSeq_one_sub_succ`,
  `tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni`, `tendsto_mul_eulerCFSeq_one_sub_zero_iff`.
- `main.tex`, Section 2, Step 1 (`k = 8`), Eq. (2.11) and line 271
  (lines 238–272): `tendsto_pow_nine_mul_eulerCFSeq_eight_param_sub_succ`,
  `tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub`,
  `tendsto_pow_eight_mul_eulerCFSeq_eight_param_zero_iff`,
  `not_tendsto_pow_nine_mul_xuYouSeq_eight_neg`.
- `main.tex`, Section 2, Step 2, Eq. (2.12), (2.14), (2.16)
  (lines 265–327): `tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ`.
- `main.tex`, Section 2, Remark 3 (lines 331–337):
  `tendsto_pow_mul_eulerCFSeq_sub_zero_iff`, `isOptimalEulerCFUpTo_iff_eq_xuYouCoeff`,
  `xuYouCoeff_unique_of_isOptimalEulerCFUpTo_thirteen`.

## Formalization notes

- **Section 2, line 271 (sign typo in unnumbered display for `k = 8`)**: after Eq. (2.12) records
  `r_8(n) - r_8(n + 1) = (58081 / 2446472) / n^{10} + O(1 / n^{11})`, the unnumbered display on
  line 271 writes `lim_{n → ∞} n^9 (r_8(n) - γ) = -58081 / 22018248` with a minus sign, whereas
  dividing `58081 / 2446472` by `9` yields the positive constant `+58081 / 22018248` stated as
  `C_8` in Theorem 1 (line 133). Theorem `tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni`
  establishes the positive limit `58081 / 22018248`, and
  `not_tendsto_pow_nine_mul_xuYouSeq_eight_neg` disproves the negative value.
-/

public section

open Filter
open Real (eulerMascheroniConstant)
open scoped Topology

namespace Papers.arxiv_1407_3865

/-! ### Parametric Depth-1 Rate Analysis -/

/-- For any coefficient sequence `a : ℕ → ℝ`, the scaled consecutive difference
`n ^ 2 * (eulerCFSeq a 1 n - eulerCFSeq a 1 (n + 1))` converges to `1 / 2 - a 1` as `n → ∞`. -/
theorem tendsto_pow_two_mul_eulerCFSeq_one_sub_succ (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (eulerCFSeq a 1 n - eulerCFSeq a 1 (n + 1)))
      atTop (𝓝 (1 / 2 - a 1)) := by
  refine tendsto_atTop_of_eventually_abs_sub_le_div ⟨2 + |a 1|, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le (M := 2) (by omega) hn1
  have htrunc : logStepTrunc 2 (n : ℝ) = 1 / (2 * (n : ℝ) ^ 2) := by
    rw [logStepTrunc_succ 1, logStepTrunc_one]; norm_num; ring
  have hdecomp : (n : ℝ) ^ 2 * (eulerCFSeq a 1 n - eulerCFSeq a 1 (n + 1)) - (1 / 2 - a 1) =
      (n : ℝ) ^ 2 * ((Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1)) - logStepTrunc 2 (n : ℝ)) +
        a 1 / ((n : ℝ) + 1) := by
    rw [eulerCFSeq_sub_succ a 1 hn, eulerCF_one, eulerCF_one, htrunc]
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [hdecomp]
  have hpart1 : |(n : ℝ) ^ 2 *
      ((Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1)) - logStepTrunc 2 (n : ℝ))| ≤
      2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    refine (mul_le_mul_of_nonneg_left hlog (sq_nonneg (n : ℝ))).trans_eq ?_
    field_simp [hn_pos.ne']
  have hpart2 : |a 1 / ((n : ℝ) + 1)| ≤ |a 1| / (n : ℝ) := by
    rw [abs_div, abs_of_pos hn1_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg (a 1)) hn_pos (by linarith)
  refine (abs_add_le _ _).trans ?_
  rw [add_div]; exact add_le_add hpart1 hpart2

/-- For any coefficient sequence `a : ℕ → ℝ`, `n * (eulerCFSeq a 1 n - γ)` converges to
`1 / 2 - a 1` as `n → ∞`. -/
theorem tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (eulerCFSeq a 1 n - eulerMascheroniConstant))
      atTop (𝓝 (1 / 2 - a 1)) := by
  have hx0 : Tendsto (fun n : ℕ ↦ eulerCFSeq a 1 n - eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa using (tendsto_eulerCFSeq a 1).sub_const eulerMascheroniConstant
  have hstep : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ((eulerCFSeq a 1 n - eulerMascheroniConstant) -
      (eulerCFSeq a 1 (n + 1) - eulerMascheroniConstant))) atTop (𝓝 (1 / 2 - a 1)) :=
    (tendsto_pow_two_mul_eulerCFSeq_one_sub_succ a).congr fun n ↦ by ring
  have hm := tendsto_pow_mul_of_tendsto_pow_succ_mul_sub hx0 le_rfl hstep
  simpa [pow_one, Nat.cast_one, div_one] using hm

/-- The depth-`1` continued-fraction sequence `eulerCFSeq a 1 n` achieves error `o(1 / n)` if and
only if `a 1 = 1 / 2`. -/
theorem tendsto_mul_eulerCFSeq_one_sub_zero_iff (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (eulerCFSeq a 1 n - eulerMascheroniConstant))
      atTop (𝓝 0) ↔ a 1 = 1 / 2 := by
  refine ⟨fun h0 ↦ ?_, fun ha1 ↦ ?_⟩
  · linarith [tendsto_nhds_unique h0 (tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni a)]
  · have h := tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni a; rwa [ha1, sub_self] at h

/-! ### Integer Polynomial Evaluator for Consecutive-Difference Asymptotics -/

private def polyEval (p : List ℤ) (x : ℝ) : ℝ := p.foldr (fun c acc ↦ (c : ℝ) + x * acc) 0

private lemma polyEval_nil (x : ℝ) : polyEval [] x = 0 := rfl

private lemma polyEval_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (c :: p) x = (c : ℝ) + x * polyEval p x := rfl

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
  | a :: p => match polyTrim p with | [] => if a = 0 then [] else [a] | b :: q => a :: b :: q
private def polyShiftOne : List ℤ → List ℤ
  | [] => []
  | c :: p => polyAdd [c] (polyMul [1, 1] (polyShiftOne p))
private def polyMonomial (m : ℕ) : List ℤ := List.replicate m 0 ++ [1]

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
    simp only [polyTrim]
    rcases h : polyTrim p with _ | ⟨b, q⟩
    · rw [h, polyEval_nil] at ih
      split_ifs with ha <;> simp [ha, polyEval_cons, polyEval_nil, ← ih]
    · rw [h] at ih; simp only [polyEval_cons, ih]

private lemma polyEval_polyShiftOne (p : List ℤ) (x : ℝ) :
    polyEval (polyShiftOne p) x = polyEval p (x + 1) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [polyShiftOne, polyEval_polyAdd, polyEval_polyMul, polyEval_cons, polyEval_nil,
      Int.cast_one, mul_zero, add_zero, ih]; ring

private lemma polyEval_polyMonomial (m : ℕ) (x : ℝ) :
    polyEval (polyMonomial m) x = x ^ m := by
  induction m with
  | zero => simp [polyMonomial, polyEval_cons, polyEval_nil]
  | succ m ih =>
    simp only [polyMonomial, List.replicate_succ, List.cons_append, polyEval_cons, Int.cast_zero,
      zero_add]
    rw [polyMonomial] at ih; rw [ih, pow_succ']

private lemma abs_intCast_eq_natAbs (a : ℤ) : |(a : ℝ)| = ((a.natAbs : ℕ) : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma abs_polyEval_le {p : List ℤ} {d : ℕ} (hlen : p.length ≤ d + 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |polyEval p x| ≤ (((p.map Int.natAbs).sum : ℕ) : ℝ) * x ^ d := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simp [polyEval_nil]
    | cons a p =>
      cases p with
      | nil =>
        simp only [polyEval_cons, polyEval_nil, mul_zero, add_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one, abs_intCast_eq_natAbs]
        exact le_rfl
      | cons b p => simp at hlen
  | succ d ih =>
    cases p with
    | nil => simp [polyEval_nil]
    | cons a p =>
      have hlen' : p.length ≤ d + 1 := by simpa using hlen
      have hx0 : 0 ≤ x := by linarith
      have hxpow : 1 ≤ x ^ (d + 1) := one_le_pow₀ hx
      have hstep : |polyEval p x| ≤ (((p.map Int.natAbs).sum : ℕ) : ℝ) * x ^ d := ih hlen'
      have h1 : ((a.natAbs : ℕ) : ℝ) ≤ ((a.natAbs : ℕ) : ℝ) * x ^ (d + 1) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hxpow
      have h2 : x * |polyEval p x| ≤ (((p.map Int.natAbs).sum : ℕ) : ℝ) * x ^ (d + 1) := by
        rw [pow_succ']
        linarith [mul_le_mul_of_nonneg_left hstep hx0]
      rw [polyEval_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hx0, abs_intCast_eq_natAbs, List.map_cons, List.sum_cons,
        Nat.cast_add, add_mul]
      linarith

private lemma pow_le_polyEval_of_nonneg_last {q : List ℤ} (hne : q ≠ [])
    (hnn : ∀ c ∈ q, 0 ≤ c) (hlast : 0 < q.getLast hne) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (q.length - 1) ≤ polyEval q x := by
  induction q with
  | nil => contradiction
  | cons a q ih =>
    cases q with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlast
      simpa [polyEval_cons, polyEval_nil] using ha1
    | cons b q =>
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnn a List.mem_cons_self
      have hne' : b :: q ≠ [] := List.cons_ne_nil b q
      have hnn' : ∀ c ∈ b :: q, 0 ≤ c := fun c hc ↦ hnn c (List.mem_cons_of_mem a hc)
      have hlast' : 0 < (b :: q).getLast hne' := by simpa [List.getLast_cons hne'] using hlast
      have hsub := ih hne' hnn' hlast'
      simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      have hmul : x * x ^ q.length ≤ x * polyEval (b :: q) x :=
        mul_le_mul_of_nonneg_left hsub hx
      rw [polyEval_cons, pow_succ']
      linarith

private lemma abs_polyEval_div_le_div {p q : List ℤ} (hlen : p.length < q.length)
    (hne : q ≠ []) (hnn : ∀ c ∈ q, 0 ≤ c) (hlast : 0 < q.getLast hne)
    {x : ℝ} (hx : 1 ≤ x) :
    |polyEval p x / polyEval q x| ≤ (((p.map Int.natAbs).sum : ℕ) : ℝ) / x := by
  cases p with
  | nil => simp [polyEval_nil]
  | cons a p =>
    have hq2 : 2 ≤ q.length := by simp only [List.length_cons] at hlen; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hq2
    have hx_pos : 0 < x := by linarith
    have hden_ge : x ^ (d + 1) ≤ polyEval q x := by
      have h := pow_le_polyEval_of_nonneg_last hne hnn hlast hx_pos.le
      rwa [show q.length - 1 = d + 1 by omega] at h
    have hden_pos : 0 < polyEval q x := lt_of_lt_of_le (pow_pos hx_pos (d + 1)) hden_ge
    have hnum_le : |polyEval (a :: p) x| ≤
        ((((a :: p).map Int.natAbs).sum : ℕ) : ℝ) * x ^ d :=
      abs_polyEval_le (by simp only [List.length_cons] at hlen ⊢; omega) hx
    rw [abs_div, abs_of_pos hden_pos]
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos (d + 1)) hden_ge).trans_eq ?_
    rw [pow_succ]
    field_simp [hx_pos.ne']

private def logTruncPoly : ℕ → List ℤ
  | 0 => []
  | 1 => []
  | m + 2 =>
    ((-1 : ℤ) ^ (m + 2) * ((m : ℤ) + 1) * (360360 / ((m : ℤ) + 2))) :: logTruncPoly (m + 1)

private lemma logTruncPoly_div_exact :
    ∀ m ∈ Finset.range 14, ((m : ℤ) + 2) * (360360 / ((m : ℤ) + 2)) = 360360 := by decide

private lemma polyEval_logTruncPoly {M : ℕ} (hM : M ≤ 15) {x : ℝ} (hx : x ≠ 0) :
    polyEval (logTruncPoly M) x = 360360 * x ^ M * logStepTrunc M x := by
  induction M with
  | zero => simp [logTruncPoly, polyEval_nil, logStepTrunc_zero]
  | succ M ih =>
    cases M with
    | zero => simp [logTruncPoly, polyEval_nil]
    | succ m =>
      have hm14 : m ∈ Finset.range 14 := Finset.mem_range.mpr (by omega)
      have hdiv : (((m : ℝ) + 2) * ((360360 / ((m : ℤ) + 2) : ℤ) : ℝ)) = 360360 := by
        exact_mod_cast logTruncPoly_div_exact m hm14
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      have hx_pow : x ^ (m + 2) * (1 / x) ^ (m + 2) = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero (m + 2) hx)]
      have hterm : (360360 : ℝ) * x ^ (m + 2) *
          ((-1 : ℝ) ^ (m + 2) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (1 / x) ^ (m + 2)) =
          (-1 : ℝ) ^ (m + 2) * ((m : ℝ) + 1) * ((360360 / ((m : ℤ) + 2) : ℤ) : ℝ) := by
        calc (360360 : ℝ) * x ^ (m + 2) *
              ((-1 : ℝ) ^ (m + 2) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (1 / x) ^ (m + 2))
            = (360360 : ℝ) * (-1 : ℝ) ^ (m + 2) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
                (x ^ (m + 2) * (1 / x) ^ (m + 2)) := by ring
          _ = (((m : ℝ) + 2) * ((360360 / ((m : ℤ) + 2) : ℤ) : ℝ)) *
                (-1 : ℝ) ^ (m + 2) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) * 1 := by
              rw [hx_pow, hdiv]
          _ = (-1 : ℝ) ^ (m + 2) * ((m : ℝ) + 1) * ((360360 / ((m : ℤ) + 2) : ℤ) : ℝ) := by
              field_simp [hm2_ne]
      have hm_rat : (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) =
          ((m : ℝ) + 1) / ((m : ℝ) + 2) := by push_cast; ring
      have hpow_step : x * (360360 * x ^ (m + 1) * logStepTrunc (m + 1) x) =
          360360 * x ^ (m + 2) * logStepTrunc (m + 1) x := by rw [pow_succ]; ring
      rw [logTruncPoly, polyEval_cons, ih (by omega), logStepTrunc_succ (m + 1) x, hm_rat,
        show m + 1 + 1 = m + 2 by rfl]
      push_cast
      linarith [hterm, hpow_step]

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

private lemma xuYouRat_eq_polyEval {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) :
    xuYouRat k x = polyEval (xuYouRatND k).1 x / polyEval (xuYouRatND k).2 x := by
  interval_cases k <;>
    simp only [xuYouRat_one, xuYouRat_two, xuYouRat_three, xuYouRat_four, xuYouRat_five,
      xuYouRat_six, xuYouRat_seven, xuYouRat_eight, xuYouRat_nine, xuYouRat_ten,
      xuYouRat_eleven, xuYouRat_twelve, xuYouRat_thirteen, xuYouRatND, polyEval_cons,
      polyEval_nil] <;> norm_num <;> field_simp <;> ring

private lemma xuYouRatND_snd_pos_data :
    ∀ k ∈ Finset.Icc 1 13,
      let q := (xuYouRatND k).2
      q ≠ [] ∧ (∀ c ∈ q, 0 ≤ c) ∧ q.getLast?.any (0 < ·) := by decide

private lemma polyEval_xuYouRatND_snd_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) : 0 < polyEval (xuYouRatND k).2 x := by
  rcases xuYouRatND_snd_pos_data k (Finset.mem_Icc.mpr ⟨hk1, hk13⟩) with ⟨hne, hnn, hlast_opt⟩
  have hlast : 0 < (xuYouRatND k).2.getLast hne := by
    rw [List.getLast?_eq_some_getLast hne] at hlast_opt; simpa using hlast_opt
  exact lt_of_lt_of_le (pow_pos hx _) (pow_le_polyEval_of_nonneg_last hne hnn hlast hx.le)

private def xuYouConstNum : ℕ → ℤ
  | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -79
  | 6 => -6241 | 7 => 241 | 8 => 58081 | 9 => -262445
  | 10 => -2755095121 | 11 => 20169451
  | 12 => 406806753641401 | 13 => -71521421431
  | _ => 0

private def xuYouConstDen : ℕ → ℤ
  | 1 => 12 | 2 => 72 | 3 => 120 | 4 => 200 | 5 => 25200
  | 6 => 3175200 | 7 => 105840 | 8 => 22018248 | 9 => 91974960
  | 10 => 892586949408 | 11 => 3821257440
  | 12 => 45071152103463200 | 13 => 5152068292800
  | _ => 1

private lemma xuYouConst_eq_num_div_den {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    (xuYouConst k : ℝ) = (xuYouConstNum k : ℝ) / (xuYouConstDen k : ℝ) := by
  interval_cases k <;>
    simp only [xuYouConst_one, xuYouConst_two, xuYouConst_three, xuYouConst_four,
      xuYouConst_five, xuYouConst_six, xuYouConst_seven, xuYouConst_eight, xuYouConst_nine,
      xuYouConst_ten, xuYouConst_eleven, xuYouConst_twelve, xuYouConst_thirteen,
      xuYouConstNum, xuYouConstDen] <;> norm_num

private lemma xuYouConstDen_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    0 < xuYouConstDen k := by
  interval_cases k <;> decide

private def stepRemND (k : ℕ) : List ℤ × List ℤ :=
  let pq := xuYouRatND k
  let p1 := polyShiftOne pq.1
  let q1 := polyShiftOne pq.2
  let qq1 := polyMul q1 pq.2
  let lPoly := logTruncPoly (k + 2)
  let cNum : ℤ := ((k : ℤ) + 1) * xuYouConstNum k
  let cDen : ℤ := xuYouConstDen k
  let ratDiff := polySub (polyMul p1 pq.2) (polyMul pq.1 q1)
  let scaledDiff := polyScale 360360 (polyMul (polyMonomial (k + 2)) ratDiff)
  let rawNum := polyAdd (polyMul lPoly qq1) scaledDiff
  (polyTrim (polySub (polyScale cDen rawNum) (polyScale (360360 * cNum) qq1)),
    polyTrim (polyScale (360360 * cDen) qq1))

private def checkStepRem (k : ℕ) : Bool :=
  let nd := stepRemND k
  decide (nd.1.length < nd.2.length) && decide (nd.2 ≠ []) &&
    nd.2.all (0 ≤ ·) && nd.2.getLast?.any (0 < ·)

private lemma checkStepRem_true {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    checkStepRem k = true := by
  interval_cases k <;> decide

private lemma step_rat_sub_eq_stepRemND {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 1 ≤ x) :
    x ^ (k + 2) * (logStepTrunc (k + 2) x + xuYouRat k (x + 1) - xuYouRat k x) -
        ((k : ℝ) + 1) * (xuYouConst k : ℝ) =
      polyEval (stepRemND k).1 x / polyEval (stepRemND k).2 x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hq_pos : 0 < polyEval (xuYouRatND k).2 x := polyEval_xuYouRatND_snd_pos hk1 hk13 hx_pos
  have hq1_pos : 0 < polyEval (xuYouRatND k).2 (x + 1) :=
    polyEval_xuYouRatND_snd_pos hk1 hk13 hx1_pos
  have hcDen_ne : (xuYouConstDen k : ℝ) ≠ 0 :=
    by exact_mod_cast (xuYouConstDen_pos hk1 hk13).ne'
  have hL : x ^ (k + 2) * logStepTrunc (k + 2) x = polyEval (logTruncPoly (k + 2)) x / 360360 := by
    linarith [polyEval_logTruncPoly (M := k + 2) (by omega) hx_pos.ne']
  rw [xuYouRat_eq_polyEval hk1 hk13 hx1_pos, xuYouRat_eq_polyEval hk1 hk13 hx_pos,
    xuYouConst_eq_num_div_den hk1 hk13]
  simp only [stepRemND, polyEval_polyTrim, polyEval_polySub, polyEval_polyScale, polyEval_polyAdd,
    polyEval_polyMul, polyEval_polyShiftOne, polyEval_polyMonomial]
  have hmul_lhs : x ^ (k + 2) * (logStepTrunc (k + 2) x +
      polyEval (xuYouRatND k).1 (x + 1) / polyEval (xuYouRatND k).2 (x + 1) -
      polyEval (xuYouRatND k).1 x / polyEval (xuYouRatND k).2 x) =
      polyEval (logTruncPoly (k + 2)) x / 360360 + x ^ (k + 2) *
        (polyEval (xuYouRatND k).1 (x + 1) / polyEval (xuYouRatND k).2 (x + 1) -
          polyEval (xuYouRatND k).1 x / polyEval (xuYouRatND k).2 x) := by linarith [hL]
  rw [hmul_lhs]; push_cast; field_simp [hq_pos.ne', hq1_pos.ne', hcDen_ne]

/-! ### Consecutive-Difference Limits and Asymptotic Convergence Rates -/

/-- For every `1 ≤ k ≤ 13`, the scaled consecutive difference
`n ^ (k + 2) * (xuYouSeq k n - xuYouSeq k (n + 1))` converges to `(k + 1) * xuYouConst k`
as `n → ∞`. -/
theorem tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k + 2) * (xuYouSeq k n - xuYouSeq k (n + 1)))
      atTop (𝓝 (((k : ℝ) + 1) * (xuYouConst k : ℝ))) := by
  have hchk := checkStepRem_true hk1 hk13
  simp only [checkStepRem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hlen, hne⟩, hnn⟩, hlast_opt⟩
  have hlast : 0 < (stepRemND k).2.getLast hne := by
    rw [List.getLast?_eq_some_getLast hne] at hlast_opt; simpa using hlast_opt
  refine tendsto_atTop_of_eventually_abs_sub_le_div
    ⟨2 + ((((stepRemND k).1.map Int.natAbs).sum : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrem_n : xuYouRem k (n : ℝ) = xuYouRat k (n : ℝ) := xuYouRem_nat_eq_xuYouRat hk1 hk13 hn
  have hrem_succ : xuYouRem k ((n : ℝ) + 1) = xuYouRat k ((n : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      xuYouRem_nat_eq_xuYouRat hk1 hk13 (Nat.succ_le_succ (Nat.zero_le n))
  have hsplit : (n : ℝ) ^ (k + 2) * (xuYouSeq k n - xuYouSeq k (n + 1)) -
      ((k : ℝ) + 1) * (xuYouConst k : ℝ) =
      (n : ℝ) ^ (k + 2) *
        ((Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1)) - logStepTrunc (k + 2) (n : ℝ)) +
      ((n : ℝ) ^ (k + 2) *
        (logStepTrunc (k + 2) (n : ℝ) + xuYouRat k ((n : ℝ) + 1) - xuYouRat k (n : ℝ)) -
        ((k : ℝ) + 1) * (xuYouConst k : ℝ)) := by
    rw [xuYouSeq_sub_succ k hn, hrem_n, hrem_succ]
    ring
  rw [hsplit, step_rat_sub_eq_stepRemND hk1 hk13 hn1]
  have hlog := abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le (M := k + 2) (by omega) hn1
  have hpart1 : |(n : ℝ) ^ (k + 2) *
      ((Real.log (1 + 1 / (n : ℝ)) - 1 / ((n : ℝ) + 1)) - logStepTrunc (k + 2) (n : ℝ))| ≤
      2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn_pos.le (k + 2))]
    refine (mul_le_mul_of_nonneg_left hlog (pow_nonneg hn_pos.le (k + 2))).trans_eq ?_
    rw [pow_succ (n : ℝ) (k + 2)]
    field_simp [hn_pos.ne']
  have hpart2 := abs_polyEval_div_le_div hlen hne hnn hlast hn1
  refine (abs_add_le _ _).trans ?_
  rw [add_div]
  exact add_le_add hpart1 hpart2

/-- For every `1 ≤ k ≤ 13`, `n ^ (k + 1) * (xuYouSeq k n - γ)` converges to `xuYouConst k`
as `n → ∞`. -/
theorem tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k + 1) * (xuYouSeq k n - eulerMascheroniConstant))
      atTop (𝓝 (xuYouConst k : ℝ)) := by
  have hx0 : Tendsto (fun n : ℕ ↦ xuYouSeq k n - eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa using (tendsto_xuYouSeq hk1 hk13).sub_const eulerMascheroniConstant
  have hstep : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k + 2) * ((xuYouSeq k n - eulerMascheroniConstant) -
      (xuYouSeq k (n + 1) - eulerMascheroniConstant)))
      atTop (𝓝 (((k : ℝ) + 1) * (xuYouConst k : ℝ))) :=
    (tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ hk1 hk13).congr fun n ↦ by ring
  have hm := tendsto_pow_mul_of_tendsto_pow_succ_mul_sub hx0 (Nat.le_add_left 1 k) hstep
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  simpa [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hk_ne] using hm

private lemma tendsto_pow_lt_zero_of_tendsto_pow {f : ℕ → ℝ} {j m : ℕ} {c : ℝ} (hjm : j < m)
    (hm : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * f n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j * f n) atTop (𝓝 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (d + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop)
  have hmul := hm.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (Nat.cast_pos.mpr hn).ne'
  rw [show j + 1 + d = j + (d + 1) by omega, pow_add (n : ℝ) j (d + 1)]
  field_simp [hn_ne]

/-- The Xu-You coefficient sequence `xuYouCoeff` satisfies `IsOptimalEulerCFUpTo 13`. -/
theorem isOptimalEulerCFUpTo_thirteen_xuYouCoeff :
    IsOptimalEulerCFUpTo 13 (fun j ↦ (xuYouCoeff j : ℝ)) := by
  rw [isOptimalEulerCFUpTo_iff]
  intro k hk1 hk13
  exact (tendsto_pow_lt_zero_of_tendsto_pow (Nat.lt_succ_self k)
    (tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni hk1 hk13)).congr fun n ↦ by rw [xuYouSeq_def]

/-! ### Parametric Depth-8 Rate Analysis and Sign Discrepancy -/

private def eightParamDen (t x : ℝ) : ℝ :=
  79 * t + 600 * t * x + 600 * x ^ 2 + 790 * t * x ^ 2 + 1260 * t * x ^ 3 + 1260 * x ^ 4

private lemma tendsto_quartic_div_pow_four (c4 c3 c2 c1 c0 : ℝ) :
    Tendsto (fun x : ℝ ↦ (c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) / x ^ 4)
      atTop (𝓝 c4) := by
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun x : ℝ ↦
      c4 + c3 * x⁻¹ + c2 * (x⁻¹) ^ 2 + c1 * (x⁻¹) ^ 3 + c0 * (x⁻¹) ^ 4)
      atTop (𝓝 (c4 + c3 * 0 + c2 * 0 ^ 2 + c1 * 0 ^ 3 + c0 * 0 ^ 4)) :=
    ((((tendsto_const_nhds.add (h0.const_mul c3)).add ((h0.pow 2).const_mul c2)).add
      ((h0.pow 3).const_mul c1)).add ((h0.pow 4).const_mul c0))
  have hval : c4 + c3 * 0 + c2 * (0 : ℝ) ^ 2 + c1 * 0 ^ 3 + c0 * 0 ^ 4 = c4 := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  field_simp [hx]

private lemma tendsto_eightParamDen_div_pow_four (t : ℝ) :
    Tendsto (fun x : ℝ ↦ eightParamDen t x / x ^ 4) atTop (𝓝 1260) :=
  (tendsto_quartic_div_pow_four 1260 (1260 * t) (600 + 790 * t) (600 * t) (79 * t)).congr
    fun x ↦ by simp only [eightParamDen]; ring

private lemma tendsto_eightParamDen_shift_div_pow_four (t : ℝ) :
    Tendsto (fun x : ℝ ↦ eightParamDen t (x + 1) / x ^ 4) atTop (𝓝 1260) :=
  (tendsto_quartic_div_pow_four 1260 (5040 + 1260 * t) (8160 + 4570 * t) (6240 + 5960 * t)
    (1860 + 2729 * t)).congr fun x ↦ by simp only [eightParamDen]; ring

private lemma tendsto_eightParamDen_diff_div_pow_three (t : ℝ) :
    Tendsto (fun x : ℝ ↦ (eightParamDen t (x + 1) - eightParamDen t x) / x ^ 3)
      atTop (𝓝 5040) := by
  refine (tendsto_quartic_div_pow_four 5040 (7560 + 3780 * t) (6240 + 5360 * t)
    (1860 + 2650 * t) 0).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  simp only [eightParamDen]; field_simp [hx]; ring

private lemma eventually_eightParamDen_pos (t : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < eightParamDen t x := by
  have h1 := (tendsto_eightParamDen_div_pow_four t).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1260))
  filter_upwards [eventually_gt_atTop (0 : ℝ), h1] with x hx hq
  exact (div_pos_iff_of_pos_right (pow_pos hx 4)).mp hq

private lemma xuYouRem_sub_eulerCF_eight_param {a : ℕ → ℝ} {a8 x : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ)) (ha8 : a 8 = a8)
    (hx : max 4 (|a8| + 2) ≤ x) (hd1 : eightParamDen (7230 / 6241) x ≠ 0)
    (hd2 : eightParamDen a8 x ≠ 0) :
    xuYouRem 8 x - eulerCF a 8 x =
      (7230 - 6241 * a8) / (2 * (eightParamDen (7230 / 6241) x * eightParamDen a8 x)) := by
  have hxa : max 2 (|a8| + 2) ≤ x := max_le (by linarith [le_max_left 4 (|a8| + 2)])
    (le_trans (le_max_right 4 (|a8| + 2)) hx)
  have hxb : max 2 (|(7230 / 6241 : ℝ)| + 2) ≤ x := by
    have h4 : (4 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have habs : |(7230 / 6241 : ℝ)| + 2 ≤ 4 := by norm_num
    exact max_le (by linarith) (by linarith)
  have hb_eq := eulerCF_eight_param (a := fun i ↦ (xuYouCoeff i : ℝ)) (a8 := 7230 / 6241)
    (fun _ _ _ ↦ rfl) (by rw [xuYouCoeff_eight]; norm_num) hxb
  have ha_eq := eulerCF_eight_param ha ha8 hxa
  rw [xuYouRem_def, hb_eq, ha_eq]
  change (-237 + 1405 * (7230 / 6241 : ℝ) + 1800 * x + 1740 * (7230 / 6241) * x - 630 * x ^ 2 +
        3780 * (7230 / 6241) * x ^ 2 + 3780 * x ^ 3) / (6 * eightParamDen (7230 / 6241) x) -
      (-237 + 1405 * a8 + 1800 * x + 1740 * a8 * x - 630 * x ^ 2 + 3780 * a8 * x ^ 2 +
        3780 * x ^ 3) / (6 * eightParamDen a8 x) =
      (7230 - 6241 * a8) / (2 * (eightParamDen (7230 / 6241) x * eightParamDen a8 x))
  field_simp [hd1, hd2]
  simp only [eightParamDen]; ring

/-- When `a 1, ..., a 7` match `xuYouCoeff` and `a 8 = a8`, the scaled consecutive difference
`n ^ 9 * (eulerCFSeq a 8 n - eulerCFSeq a 8 (n + 1))` converges to
`-8 / 9 + (360030 - 6241 * a8) / 396900` as `n → ∞`. -/
theorem tendsto_pow_nine_mul_eulerCFSeq_eight_param_sub_succ {a : ℕ → ℝ} {a8 : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ)) (ha8 : a 8 = a8) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 9 * (eulerCFSeq a 8 n - eulerCFSeq a 8 (n + 1)))
      atTop (𝓝 (-8 / 9 + (360030 - 6241 * a8) / 396900)) := by
  have hxuyou9 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 9 * (xuYouSeq 8 n - xuYouSeq 8 (n + 1)))
      atTop (𝓝 0) :=
    tendsto_pow_lt_zero_of_tendsto_pow (by omega : 9 < 8 + 2)
      (tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ (k := 8) (by omega) (by omega))
  set c8 : ℝ := 7230 / 6241
  have hW : Tendsto (fun x : ℝ ↦
      (eightParamDen c8 x / x ^ 4) * (eightParamDen a8 x / x ^ 4))
      atTop (𝓝 (1260 * 1260)) :=
    (tendsto_eightParamDen_div_pow_four c8).mul (tendsto_eightParamDen_div_pow_four a8)
  have hW1 : Tendsto (fun x : ℝ ↦
      (eightParamDen c8 (x + 1) / x ^ 4) * (eightParamDen a8 (x + 1) / x ^ 4))
      atTop (𝓝 (1260 * 1260)) :=
    (tendsto_eightParamDen_shift_div_pow_four c8).mul
      (tendsto_eightParamDen_shift_div_pow_four a8)
  have hW_diff : Tendsto (fun x : ℝ ↦
      ((eightParamDen c8 (x + 1) - eightParamDen c8 x) / x ^ 3) *
        (eightParamDen a8 (x + 1) / x ^ 4) +
      (eightParamDen c8 x / x ^ 4) *
        ((eightParamDen a8 (x + 1) - eightParamDen a8 x) / x ^ 3))
      atTop (𝓝 (5040 * 1260 + 1260 * 5040)) :=
    ((tendsto_eightParamDen_diff_div_pow_three c8).mul
      (tendsto_eightParamDen_shift_div_pow_four a8)).add
      ((tendsto_eightParamDen_div_pow_four c8).mul
        (tendsto_eightParamDen_diff_div_pow_three a8))
  have hpert_real : Tendsto (fun x : ℝ ↦ x ^ 9 *
      ((xuYouRem 8 x - eulerCF a 8 x) - (xuYouRem 8 (x + 1) - eulerCF a 8 (x + 1))))
      atTop (𝓝 (-8 / 9 + (360030 - 6241 * a8) / 396900)) := by
    have hquot := (hW_diff.const_mul ((7230 - 6241 * a8) / 2)).div (hW.mul hW1) (by norm_num)
    have hval : ((7230 - 6241 * a8) / 2 * (5040 * 1260 + 1260 * 5040)) /
        ((1260 * 1260) * (1260 * 1260)) = -8 / 9 + (360030 - 6241 * a8) / 396900 := by ring
    rw [hval] at hquot
    have hp1 := eventually_eightParamDen_pos c8
    have hp2 := eventually_eightParamDen_pos a8
    have hshift : Tendsto (fun x : ℝ ↦ x + (1 : ℝ)) atTop atTop :=
      tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (max 4 (|a8| + 2)), eventually_gt_atTop (0 : ℝ),
      hp1, hp2, hshift.eventually hp1, hshift.eventually hp2] with x hx hx0 hd1 hd2 hd1' hd2'
    have hx1 : max 4 (|a8| + 2) ≤ x + 1 := by linarith
    rw [xuYouRem_sub_eulerCF_eight_param ha ha8 hx hd1.ne' hd2.ne',
      xuYouRem_sub_eulerCF_eight_param ha ha8 hx1 hd1'.ne' hd2'.ne']
    dsimp only [Pi.div_apply, Pi.mul_apply, c8] at hd1 hd1' ⊢
    field_simp [hx0.ne', hd1.ne', hd2.ne', hd1'.ne', hd2'.ne']; ring
  have hsum := hxuyou9.add (hpert_real.comp tendsto_natCast_atTop_atTop)
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [xuYouSeq_def, eulerCFSeq_def, xuYouRem_def, Nat.cast_add, Nat.cast_one]
  ring

/-- When `a 1, ..., a 7` match `xuYouCoeff` and `a 8 = a8`, `n ^ 8 * (eulerCFSeq a 8 n - γ)`
converges to `(7230 - 6241 * a8) / 3175200` as `n → ∞`. -/
theorem tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub {a : ℕ → ℝ} {a8 : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ)) (ha8 : a 8 = a8) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 8 * (eulerCFSeq a 8 n - eulerMascheroniConstant))
      atTop (𝓝 ((7230 - 6241 * a8) / 3175200)) := by
  have hx0 : Tendsto (fun n : ℕ ↦ eulerCFSeq a 8 n - eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa using (tendsto_eulerCFSeq a 8).sub_const eulerMascheroniConstant
  have hstep : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 9 * ((eulerCFSeq a 8 n - eulerMascheroniConstant) -
      (eulerCFSeq a 8 (n + 1) - eulerMascheroniConstant)))
      atTop (𝓝 (-8 / 9 + (360030 - 6241 * a8) / 396900)) :=
    (tendsto_pow_nine_mul_eulerCFSeq_eight_param_sub_succ ha ha8).congr fun n ↦ by ring
  have hm := tendsto_pow_mul_of_tendsto_pow_succ_mul_sub hx0 (m := 8) (by omega) hstep
  have hval : (-8 / 9 + (360030 - 6241 * a8) / 396900) / ((8 : ℕ) : ℝ) =
      (7230 - 6241 * a8) / 3175200 := by
    push_cast; ring
  rwa [hval] at hm

/-- When `a 1, ..., a 7` match `xuYouCoeff` and `a 8 = a8`, the depth-`8` sequence `eulerCFSeq a 8`
achieves error `o(1 / n ^ 8)` if and only if `a8 = 7230 / 6241`. -/
theorem tendsto_pow_eight_mul_eulerCFSeq_eight_param_zero_iff {a : ℕ → ℝ} {a8 : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ 7 → a i = (xuYouCoeff i : ℝ)) (ha8 : a 8 = a8) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 8 * (eulerCFSeq a 8 n - eulerMascheroniConstant))
      atTop (𝓝 0) ↔ a8 = 7230 / 6241 := by
  refine ⟨fun h0 ↦ ?_, fun hval ↦ ?_⟩
  · linarith [tendsto_nhds_unique h0 (tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub ha ha8)]
  · have h := tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub ha ha8
    have hzero : (7230 - 6241 * a8) / 3175200 = 0 := by rw [hval]; norm_num
    rwa [hzero] at h

/-- Disproof of the negative sign `-58081 / 22018248` in the depth-`8` scaled error limit:
`n ^ 9 * (xuYouSeq 8 n - γ)` does not converge to `-58081 / 22018248`. -/
theorem not_tendsto_pow_nine_mul_xuYouSeq_eight_neg :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 9 * (xuYouSeq 8 n - eulerMascheroniConstant))
      atTop (𝓝 (-58081 / 22018248)) := by
  intro hneg
  have hpos := tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni (k := 8) (by omega) (by omega)
  rw [xuYouConst_eight] at hpos
  have heq := tendsto_nhds_unique hneg hpos; norm_num at heq

/-! ### General Continued-Fraction Perturbation and Coefficient Uniqueness -/

private lemma tendsto_div_self_of_sub {U : ℝ → ℝ} {c : ℝ}
    (hU : Tendsto (fun x : ℝ ↦ U x - x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ U x / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + (U x - x) / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hU.div_atTop tendsto_id)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx; field_simp [hx]; ring

private lemma eventually_pos_of_sub {U : ℝ → ℝ} {c : ℝ}
    (hU : Tendsto (fun x : ℝ ↦ U x - x) atTop (𝓝 c)) :
    ∀ᶠ x : ℝ in atTop, 0 < U x := by
  have htop : Tendsto U atTop atTop :=
    (Tendsto.pos_mul_atTop zero_lt_one (tendsto_div_self_of_sub hU) tendsto_id).congr'
      (by filter_upwards [eventually_ne_atTop 0] with x hx; exact div_mul_cancel₀ _ hx)
  exact htop.eventually_gt_atTop 0

private lemma tendsto_eulerCFDenom_sub_self (a : ℕ → ℝ) (j m : ℕ) :
    Tendsto (fun x : ℝ ↦ eulerCFDenom a x j m - x) atTop (𝓝 (a j)) := by
  induction m generalizing j with
  | zero => exact tendsto_const_nhds.congr fun x ↦ by simp
  | succ m ih =>
    have hdiv := tendsto_div_self_of_sub (ih (j + 1))
    have hinv : Tendsto (fun x : ℝ ↦ a j * (eulerCFDenom a x (j + 1) m / x)⁻¹)
        atTop (𝓝 (a j * 1⁻¹)) :=
      tendsto_const_nhds.mul (hdiv.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hinv
    refine hinv.congr fun x ↦ ?_
    simp only [eulerCFDenom_succ, add_sub_cancel_left, inv_div]
    ring

private lemma prod_Ico_succ_left (a : ℕ → ℝ) (r s : ℕ) :
    (∏ i ∈ Finset.Ico r (r + (s + 1)), a i) =
      a r * ∏ i ∈ Finset.Ico (r + 1) (r + (s + 1)), a i := by
  have hmem : r ∈ Finset.Ico r (r + (s + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.mul_prod_erase (Finset.Ico r (r + (s + 1))) a hmem]
  have herase : (Finset.Ico r (r + (s + 1))).erase r = Finset.Ico (r + 1) (r + (s + 1)) := by
    ext t; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  rw [herase]

private lemma tendsto_pow_mul_eulerCFDenom_sub {a b : ℕ → ℝ} (r s m : ℕ) (hsm : s ≤ m)
    (hab : ∀ i, r ≤ i → i < r + s → a i = b i) :
    Tendsto (fun x : ℝ ↦ x ^ s * (eulerCFDenom b x r m - eulerCFDenom a x r m))
      atTop (𝓝 ((-1 : ℝ) ^ s * (∏ i ∈ Finset.Ico r (r + s), a i) *
        (b (r + s) - a (r + s)))) := by
  induction s generalizing r m with
  | zero =>
    simpa [Nat.add_zero] using ((tendsto_eulerCFDenom_sub_self b r m).sub
      (tendsto_eulerCFDenom_sub_self a r m)).congr fun _ ↦ by ring
  | succ s ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hab_r : a r = b r := hab r le_rfl (by omega)
      have hsub := ih (r + 1) m (by omega) fun i hi1 hi2 ↦ hab i (by omega) (by omega)
      have hUb := tendsto_eulerCFDenom_sub_self b (r + 1) m
      have hUa := tendsto_eulerCFDenom_sub_self a (r + 1) m
      have hlim := (hsub.const_mul (-a r)).div
        ((tendsto_div_self_of_sub hUb).mul (tendsto_div_self_of_sub hUa)) (by norm_num)
      have hconst : (-a r * ((-1 : ℝ) ^ s * (∏ i ∈ Finset.Ico (r + 1) (r + 1 + s), a i) *
          (b (r + 1 + s) - a (r + 1 + s)))) / (1 * 1) =
          (-1 : ℝ) ^ (s + 1) * (∏ i ∈ Finset.Ico r (r + (s + 1)), a i) *
          (b (r + (s + 1)) - a (r + (s + 1))) := by
        rw [show r + 1 + s = r + (s + 1) by omega, prod_Ico_succ_left, pow_succ (-1 : ℝ) s]; ring
      rw [hconst] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_pos_of_sub hUb,
        eventually_pos_of_sub hUa] with x hx hpos_b hpos_a
      dsimp only [Pi.div_apply, Pi.mul_apply]
      rw [eulerCFDenom_succ, eulerCFDenom_succ, ← hab_r, pow_succ x s]
      field_simp [hx.ne', hpos_b.ne', hpos_a.ne']; ring

private lemma tendsto_pow_mul_eulerCF_sub {a b : ℕ → ℝ} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hab : ∀ i, 1 ≤ i → i < j → a i = b i) :
    Tendsto (fun x : ℝ ↦ x ^ j * (eulerCF b k x - eulerCF a k x))
      atTop (𝓝 ((-1 : ℝ) ^ (j - 1) * (∏ i ∈ Finset.Ico 1 j, a i) * (b j - a j))) := by
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [Nat.sub_self, pow_zero, Finset.Ico_self, Finset.prod_empty, one_mul, pow_one]
    rcases k with _ | _ | m
    · omega
    · refine (tendsto_const_nhds (x := b 1 - a 1)).congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
      rw [eulerCF_one, eulerCF_one]; field_simp [hx]
    · have hdiv_b := tendsto_div_self_of_sub (tendsto_eulerCFDenom_sub_self b 2 m)
      have hdiv_a := tendsto_div_self_of_sub (tendsto_eulerCFDenom_sub_self a 2 m)
      have hlim : Tendsto (fun x : ℝ ↦ b 1 / (eulerCFDenom b x 2 m / x) -
          a 1 / (eulerCFDenom a x 2 m / x)) atTop (𝓝 (b 1 / 1 - a 1 / 1)) :=
        (tendsto_const_nhds.div hdiv_b one_ne_zero).sub
          (tendsto_const_nhds.div hdiv_a one_ne_zero)
      rw [div_one, div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
      rw [eulerCF_add_two, eulerCF_add_two]; field_simp [hx]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (lt_of_lt_of_le (by omega : 1 < j) hjk)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have hab1 : a 1 = b 1 := hab 1 le_rfl (by omega)
    have hden := tendsto_pow_mul_eulerCFDenom_sub (a := a) (b := b) 2 s m (by omega)
      fun i hi1 hi2 ↦ hab i (by omega) (by omega)
    have hUb := tendsto_eulerCFDenom_sub_self b 2 m
    have hUa := tendsto_eulerCFDenom_sub_self a 2 m
    have hlim := (hden.const_mul (-a 1)).div
      ((tendsto_div_self_of_sub hUb).mul (tendsto_div_self_of_sub hUa)) (by norm_num)
    have hconst : (-a 1 * ((-1 : ℝ) ^ s * (∏ i ∈ Finset.Ico 2 (2 + s), a i) *
        (b (2 + s) - a (2 + s)))) / (1 * 1) =
        (-1 : ℝ) ^ (s + 2 - 1) * (∏ i ∈ Finset.Ico 1 (s + 2), a i) * (b (s + 2) - a (s + 2)) := by
      have hp1 := prod_Ico_succ_left a 1 s
      rw [show 1 + (s + 1) = s + 2 by omega] at hp1
      rw [show 2 + s = s + 2 by omega, show s + 2 - 1 = s + 1 by omega, hp1, pow_succ (-1 : ℝ) s]
      ring
    rw [hconst] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_pos_of_sub hUb,
      eventually_pos_of_sub hUa] with x hx hpos_b hpos_a
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [eulerCF_add_two, eulerCF_add_two, ← hab1, pow_add x s 2]
    field_simp [hx.ne', hpos_b.ne', hpos_a.ne']; ring

private lemma xuYouCoeff_ne_zero {i : ℕ} (hi1 : 1 ≤ i) (hi13 : i ≤ 13) :
    (xuYouCoeff i : ℝ) ≠ 0 := by
  interval_cases i <;>
    simp only [xuYouCoeff_one, xuYouCoeff_two, xuYouCoeff_three, xuYouCoeff_four,
      xuYouCoeff_five, xuYouCoeff_six, xuYouCoeff_seven, xuYouCoeff_eight, xuYouCoeff_nine,
      xuYouCoeff_ten, xuYouCoeff_eleven, xuYouCoeff_twelve, xuYouCoeff_thirteen] <;> norm_num

private lemma tendsto_pow_le_of_tendsto_pow_zero {f : ℕ → ℝ} {j m : ℕ} (hjm : j ≤ m)
    (hm : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j * f n) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hjm with hlt | rfl
  · exact tendsto_pow_lt_zero_of_tendsto_pow hlt hm
  · exact hm

/-- For every `1 ≤ m ≤ 13` and any coefficient sequence `a : ℕ → ℝ`, the single depth-`m` sequence
`eulerCFSeq a m n` satisfies `n ^ m * (eulerCFSeq a m n - γ) → 0` if and only if `a j` agrees with
`xuYouCoeff j` for all `1 ≤ j ≤ m`. -/
theorem tendsto_pow_mul_eulerCFSeq_sub_zero_iff {m : ℕ} (hm1 : 1 ≤ m) (hm13 : m ≤ 13)
    (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * (eulerCFSeq a m n - eulerMascheroniConstant))
      atTop (𝓝 0) ↔ ∀ j : ℕ, 1 ≤ j → j ≤ m → a j = (xuYouCoeff j : ℝ) := by
  constructor
  · intro hm_zero
    have hxuyou_m : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * (xuYouSeq m n - eulerMascheroniConstant))
        atTop (𝓝 0) := by
      simpa only [xuYouSeq_def] using
        (isOptimalEulerCFUpTo_iff 13 (fun i ↦ (xuYouCoeff i : ℝ))).mp
          isOptimalEulerCFUpTo_thirteen_xuYouCoeff m hm1 hm13
    have hall : ∀ n : ℕ, n ≤ m → ∀ j : ℕ, 1 ≤ j → j ≤ n → a j = (xuYouCoeff j : ℝ) := by
      intro n
      induction n with
      | zero => intro _ j hj1 hj0; omega
      | succ n ih =>
        intro hnm j hj1 hjn
        rcases lt_or_eq_of_le hjn with hjlt | rfl
        · exact ih (by omega) j hj1 (by omega)
        · have hprev : ∀ i, 1 ≤ i → i < n + 1 → a i = (xuYouCoeff i : ℝ) := fun i hi1 hilt ↦
            ih (by omega) i hi1 (by omega)
          have ha_j := tendsto_pow_le_of_tendsto_pow_zero hnm hm_zero
          have hb_j := tendsto_pow_le_of_tendsto_pow_zero hnm hxuyou_m
          have hdiff_zero : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (n + 1) *
              (eulerCF (fun i ↦ (xuYouCoeff i : ℝ)) m r - eulerCF a m r)) atTop (𝓝 0) := by
            have hsub := ha_j.sub hb_j
            rw [sub_zero] at hsub
            refine hsub.congr fun r ↦ ?_
            rw [xuYouSeq_def, eulerCFSeq_def, eulerCFSeq_def]
            ring
          have hpert := (tendsto_pow_mul_eulerCF_sub (a := a)
            (b := fun i ↦ (xuYouCoeff i : ℝ)) (Nat.succ_le_succ (Nat.zero_le n)) hnm
            hprev).comp tendsto_natCast_atTop_atTop
          have heq := tendsto_nhds_unique hdiff_zero hpert
          have hprod_ne : ∏ i ∈ Finset.Ico 1 (n + 1), a i ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
            rcases Finset.mem_Ico.mp hi with ⟨hi1, hilt⟩
            rw [hprev i hi1 hilt]
            exact xuYouCoeff_ne_zero hi1 (by omega)
          have hpow_ne : (-1 : ℝ) ^ (n + 1 - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hfac_ne : (-1 : ℝ) ^ (n + 1 - 1) * ∏ i ∈ Finset.Ico 1 (n + 1), a i ≠ 0 :=
            mul_ne_zero hpow_ne hprod_ne
          rcases mul_eq_zero.mp heq.symm with hbad | hsub_eq
          · exact absurd hbad hfac_ne
          · linarith
    exact hall m le_rfl
  · intro ha_eq
    have hopt := (isOptimalEulerCFUpTo_iff 13 (fun i ↦ (xuYouCoeff i : ℝ))).mp
      isOptimalEulerCFUpTo_thirteen_xuYouCoeff m hm1 hm13
    exact hopt.congr fun n ↦ by rw [eulerCFSeq_congr ha_eq]

/-- For every `m ≤ 13`, a coefficient sequence `a : ℕ → ℝ` satisfies `IsOptimalEulerCFUpTo m a` if
and only if `a j = xuYouCoeff j` for all `1 ≤ j ≤ m`. -/
theorem isOptimalEulerCFUpTo_iff_eq_xuYouCoeff {m : ℕ} (hm : m ≤ 13) (a : ℕ → ℝ) :
    IsOptimalEulerCFUpTo m a ↔ ∀ j : ℕ, 1 ≤ j → j ≤ m → a j = (xuYouCoeff j : ℝ) := by
  rw [isOptimalEulerCFUpTo_iff]
  rcases eq_or_ne m 0 with rfl | hm0
  · constructor
    · intro _ j hj1 hj0; omega
    · intro _ k hk1 hk0; omega
  · have hm1 : 1 ≤ m := Nat.pos_iff_ne_zero.mpr hm0
    constructor
    · intro hopt
      exact (tendsto_pow_mul_eulerCFSeq_sub_zero_iff hm1 hm a).mp (hopt m hm1 le_rfl)
    · intro ha_eq k hk1 hkm
      exact (tendsto_pow_mul_eulerCFSeq_sub_zero_iff hk1 (hkm.trans hm) a).mpr
        fun j hj1 hjk ↦ ha_eq j hj1 (hjk.trans hkm)

/-- Any coefficient sequence `a : ℕ → ℝ` that is optimal up to order `13` uniquely agrees with
`xuYouCoeff` on `1 ≤ j ≤ 13`. -/
theorem xuYouCoeff_unique_of_isOptimalEulerCFUpTo_thirteen {a : ℕ → ℝ}
    (ha : IsOptimalEulerCFUpTo 13 a) {j : ℕ} (hj1 : 1 ≤ j) (hj13 : j ≤ 13) :
    a j = (xuYouCoeff j : ℝ) :=
  (isOptimalEulerCFUpTo_iff_eq_xuYouCoeff le_rfl a).mp ha j hj1 hj13

/-- Every globally optimal continued-fraction sequence `a : ℕ → ℝ` satisfies the alternating
symmetry `a (2 * k + 1) = -a (2 * k)` for all `1 ≤ k ≤ 6`. -/
theorem optimalEulerCF_odd_eq_neg_even_of_le_six {a : ℕ → ℝ} (ha : IsOptimalEulerCF a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    a (2 * k + 1) = -a (2 * k) := by
  have ha13 : IsOptimalEulerCFUpTo 13 a := by
    rw [isOptimalEulerCFUpTo_iff]
    intro m hm1 _
    exact (isOptimalEulerCF_iff a).mp ha m hm1
  have hodd := xuYouCoeff_unique_of_isOptimalEulerCFUpTo_thirteen ha13
    (j := 2 * k + 1) (by omega) (by omega)
  have heven := xuYouCoeff_unique_of_isOptimalEulerCFUpTo_thirteen ha13
    (j := 2 * k) (by omega) (by omega)
  rw [hodd, heven]
  exact_mod_cast xuYouCoeff_odd_eq_neg_even hk1 hk6

end Papers.arxiv_1407_3865
