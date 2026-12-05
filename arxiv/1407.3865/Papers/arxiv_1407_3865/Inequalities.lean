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
public import Papers.arxiv_1407_3865.Preliminaries

/-!
# Two-Sided Continued-Fraction Inequalities for the Euler–Mascheroni Constant (`arXiv:1407.3865v1`)

Sharp two-sided bounds, derivative inequalities, telescoping tail representations, strict
monotonicity, and concrete bracketing witnesses for the continued-fraction sequences `r_{10}(n)`
and `r_{11}(n)` of Hongmin Xu and Xu You, *"Inequalities for Euler-Mascheroni constant"*
(`arXiv:1407.3865v1`, https://arxiv.org/abs/1407.3865).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1407.3865»`:

- **Step constants and step functions**: `xuYouDerivConstTen`, `xuYouDerivConstEleven`,
  `xuYouDerivConstTen_div_132`, `xuYouDerivConstEleven_div_156`, `xuYouStepTen`,
  `xuYouSeq_ten_succ_sub_eq_step`, `tendsto_xuYouStepTen_atTop_zero`, `xuYouStepEleven`,
  `xuYouSeq_eleven_sub_succ_eq_step`, `tendsto_xuYouStepEleven_atTop_zero`.
- **Closed-form derivatives and two-sided derivative bounds**: `xuYouRatTenDeriv`,
  `xuYouRatElevenDeriv`, `xuYouStepTenDeriv`, `xuYouStepElevenDeriv`, `hasDerivAt_xuYouRat_ten`,
  `hasDerivAt_xuYouRat_eleven`, `hasDerivAt_xuYouStepTen`, `hasDerivAt_xuYouStepEleven`,
  `xuYouStepTenDeriv_neg_bounds`, `xuYouStepTen_neg_deriv_bounds`,
  `xuYouStepElevenDeriv_neg_bounds`, `xuYouStepEleven_neg_deriv_bounds`.
- **Stepwise integral bounds, telescoping sums, and two-sided tail inequalities**:
  `xuYouStepTen_integral_bounds`, `xuYouStepEleven_integral_bounds`, `hasSum_xuYouStepTen`,
  `hasSum_xuYouStepEleven`, `xuYouSeq_ten_bounds`, `xuYouSeq_ten_sub_eulerMascheroni_bounds`,
  `xuYouSeq_eleven_bounds`, `xuYouSeq_ten_and_eleven_bounds`,
  `xuYouSeq_ten_and_eleven_bounds_of_two_le`.
- **Literal-sign disproofs, strict monotonicity, and bracketing witness**:
  `not_literal_xuYouSeq_ten_bounds`, `not_literal_xuYouSeq_ten_bounds_two`,
  `strictMonoOn_xuYouSeq_ten`, `strictAntiOn_xuYouSeq_eleven`,
  `xuYouSeq_ten_two_lt_eulerMascheroni_lt_eleven_two`.

## Source correspondence

Read against `main.tex` (`arXiv:1407.3865v1`):

- Section 1, Theorem 2, Eq. (1.6)–(1.7) (lines 145–152, standing assumption `n ≥ 2` at line 177):
  `xuYouSeq_ten_bounds`, `xuYouSeq_ten_sub_eulerMascheroni_bounds`, `xuYouSeq_eleven_bounds`,
  `xuYouSeq_ten_and_eleven_bounds`, `xuYouSeq_ten_and_eleven_bounds_of_two_le`,
  `not_literal_xuYouSeq_ten_bounds`, `not_literal_xuYouSeq_ten_bounds_two`,
  `xuYouSeq_ten_two_lt_eulerMascheroni_lt_eleven_two`.
- Section 1, Remark 1 (lines 154–156): `strictMonoOn_xuYouSeq_ten`, `strictAntiOn_xuYouSeq_eleven`.
- Section 3, Eq. (3.1)–(3.6) (lines 362–414): `xuYouDerivConstTen`, `xuYouDerivConstTen_div_132`,
  `xuYouStepTen`, `xuYouSeq_ten_succ_sub_eq_step`, `tendsto_xuYouStepTen_atTop_zero`,
  `hasDerivAt_xuYouStepTen`, `xuYouStepTen_neg_deriv_bounds`, `xuYouStepTen_integral_bounds`,
  `hasSum_xuYouStepTen`.
- Section 3, Eq. (3.7)–(3.11) (lines 417–461): `xuYouDerivConstEleven`,
  `xuYouDerivConstEleven_div_156`, `xuYouStepEleven`, `xuYouSeq_eleven_sub_succ_eq_step`,
  `tendsto_xuYouStepEleven_atTop_zero`, `hasDerivAt_xuYouStepEleven`,
  `xuYouStepEleven_neg_deriv_bounds`, `xuYouStepEleven_integral_bounds`, `hasSum_xuYouStepEleven`.

## Formalization notes

In Theorem 2, display `(1.6)` writes `C_{10} / (n + 1)^{11} < \gamma - r_{10}(n) < C_{10} / n^{11}`
without a leading minus sign, whereas Theorem 1 defines
`C_{10} = -2755095121 / 892586949408 < 0` and the Section 3 proof (displays `(3.5)` and `(3.6)`)
establishes the positive-constant inequality with
`D_1 / 132 = 2755095121 / 892586949408 = -C_{10} > 0`:
`(-C_{10}) / (n + 1)^{11} < \gamma - r_{10}(n) < (-C_{10}) / n^{11}`, equivalently
`C_{10} / n^{11} < r_{10}(n) - \gamma < C_{10} / (n + 1)^{11}`. Because `C_{10} < 0` and
`\gamma - r_{10}(n) > 0`, the literal unnegated display `(1.6)` fails for every `n ≥ 1` (and in
particular at `n = 2` under the Section 2 standing assumption `n ≥ 2`), as recorded in
`not_literal_xuYouSeq_ten_bounds` and `not_literal_xuYouSeq_ten_bounds_two`, while the
sign-repaired forms are proved in `xuYouSeq_ten_bounds` and
`xuYouSeq_ten_sub_eulerMascheroni_bounds`. In Section 3 displays `(3.2)` and `(3.7)`, the informal
prose notes `r_{10}(\infty) = 0` and `r_{11}(\infty) = 0` refer to `\gamma - r_k(m) → 0`
(i.e. `r_k(m) → \gamma`), matching the telescoping identities immediately following them.
-/

public section

open Filter
open Real (eulerMascheroniConstant)
open scoped Topology

namespace Papers.arxiv_1407_3865

/-! ### Step Constants and Step Functions -/

/-- Exact rational derivative comparison constant `D_1 = 2755095121 / 6762022344` for the depth-`10`
continued-fraction step function. -/
def xuYouDerivConstTen : ℚ := 2755095121 / 6762022344

/-- Definitional unfolding of `xuYouDerivConstTen`. -/
theorem xuYouDerivConstTen_def : xuYouDerivConstTen = 2755095121 / 6762022344 := by rfl

/-- Dividing `xuYouDerivConstTen` by `132 = 11 * 12` yields `-xuYouConst 10`. -/
theorem xuYouDerivConstTen_div_132 :
    (xuYouDerivConstTen : ℝ) / 132 = -(xuYouConst 10 : ℝ) := by
  rw [xuYouDerivConstTen_def, xuYouConst_ten]
  norm_num

/-- Exact rational derivative comparison constant `D_2 = 20169451 / 24495240` for the depth-`11`
continued-fraction step function. -/
def xuYouDerivConstEleven : ℚ := 20169451 / 24495240

/-- Definitional unfolding of `xuYouDerivConstEleven`. -/
theorem xuYouDerivConstEleven_def : xuYouDerivConstEleven = 20169451 / 24495240 := by rfl

/-- Dividing `xuYouDerivConstEleven` by `156 = 12 * 13` yields `xuYouConst 11`. -/
theorem xuYouDerivConstEleven_div_156 :
    (xuYouDerivConstEleven : ℝ) / 156 = (xuYouConst 11 : ℝ) := by
  rw [xuYouDerivConstEleven_def, xuYouConst_eleven]
  norm_num

/-- Continuous step function `1 / (x + 1) - log (1 + 1 / x) - xuYouRat 10 (x + 1) + xuYouRat 10 x`
interpolating the forward differences `xuYouSeq 10 (m + 1) - xuYouSeq 10 m`. -/
noncomputable def xuYouStepTen (x : ℝ) : ℝ :=
  1 / (x + 1) - Real.log (1 + 1 / x) - xuYouRat 10 (x + 1) + xuYouRat 10 x

/-- Definitional unfolding of `xuYouStepTen`. -/
theorem xuYouStepTen_def (x : ℝ) :
    xuYouStepTen x =
      1 / (x + 1) - Real.log (1 + 1 / x) - xuYouRat 10 (x + 1) + xuYouRat 10 x := by rfl

/-- For every integer `m ≥ 1`, the forward difference `xuYouSeq 10 (m + 1) - xuYouSeq 10 m` equals
`xuYouStepTen m`. -/
theorem xuYouSeq_ten_succ_sub_eq_step {m : ℕ} (hm : 1 ≤ m) :
    xuYouSeq 10 (m + 1) - xuYouSeq 10 m = xuYouStepTen m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  rw [xuYouSeq_succ_sub 10 hm, xuYouRem_eq_xuYouRat_of_two_le (by omega) (by omega) hm2,
    xuYouRem_nat_eq_xuYouRat (by omega) (by omega) hm, xuYouStepTen_def]

private lemma tendsto_inv_succ_and_log :
    Tendsto (fun x : ℝ ↦ 1 / (x + 1)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / (x + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr fun _ ↦
      (one_div _).symm
  have hinv : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.congr fun _ ↦ (one_div _).symm)
  rw [add_zero] at hinv
  have hlog_raw := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
  rw [Real.log_one] at hlog_raw
  exact ⟨h1, hlog_raw.congr fun _ ↦ rfl⟩

/-- As `x → +∞`, the step function `xuYouStepTen x` tends to `0`. -/
theorem tendsto_xuYouStepTen_atTop_zero : Tendsto xuYouStepTen atTop (𝓝 0) := by
  rcases tendsto_inv_succ_and_log with ⟨h1, hlog⟩
  have hr10 : Tendsto (xuYouRat 10) atTop (𝓝 0) :=
    tendsto_xuYouRat_atTop_zero (by omega) (by omega)
  have hr10_shift : Tendsto (fun x : ℝ ↦ xuYouRat 10 (x + 1)) atTop (𝓝 0) :=
    hr10.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim := ((h1.sub hlog).sub hr10_shift).add hr10
  simp only [sub_zero, add_zero] at hlim
  exact hlim.congr fun x ↦ (xuYouStepTen_def x).symm

/-- Continuous step function `log (1 + 1 / x) - 1 / (x + 1) - xuYouRat 11 x + xuYouRat 11 (x + 1)`
interpolating the backward differences `xuYouSeq 11 m - xuYouSeq 11 (m + 1)`. -/
noncomputable def xuYouStepEleven (x : ℝ) : ℝ :=
  Real.log (1 + 1 / x) - 1 / (x + 1) - xuYouRat 11 x + xuYouRat 11 (x + 1)

/-- Definitional unfolding of `xuYouStepEleven`. -/
theorem xuYouStepEleven_def (x : ℝ) :
    xuYouStepEleven x =
      Real.log (1 + 1 / x) - 1 / (x + 1) - xuYouRat 11 x + xuYouRat 11 (x + 1) := by rfl

/-- For every integer `m ≥ 1`, the backward difference `xuYouSeq 11 m - xuYouSeq 11 (m + 1)` equals
`xuYouStepEleven m`. -/
theorem xuYouSeq_eleven_sub_succ_eq_step {m : ℕ} (hm : 1 ≤ m) :
    xuYouSeq 11 m - xuYouSeq 11 (m + 1) = xuYouStepEleven m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  rw [xuYouSeq_sub_succ 11 hm, xuYouRem_eq_xuYouRat_of_two_le (by omega) (by omega) hm2,
    xuYouRem_nat_eq_xuYouRat (by omega) (by omega) hm, xuYouStepEleven_def]
  ring

/-- As `x → +∞`, the step function `xuYouStepEleven x` tends to `0`. -/
theorem tendsto_xuYouStepEleven_atTop_zero : Tendsto xuYouStepEleven atTop (𝓝 0) := by
  rcases tendsto_inv_succ_and_log with ⟨h1, hlog⟩
  have hr11 : Tendsto (xuYouRat 11) atTop (𝓝 0) :=
    tendsto_xuYouRat_atTop_zero (by omega) (by omega)
  have hr11_shift : Tendsto (fun x : ℝ ↦ xuYouRat 11 (x + 1)) atTop (𝓝 0) :=
    hr11.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim := ((hlog.sub h1).sub hr11).add hr11_shift
  simp only [sub_zero, add_zero] at hlim
  exact hlim.congr fun x ↦ (xuYouStepEleven_def x).symm

/-! ### Closed-Form Derivatives and Polynomial Positivity Engine -/

/-- Exact rational derivative of `xuYouRat 10` on `(0, ∞)`. -/
noncomputable def xuYouRatTenDeriv (x : ℝ) : ℝ :=
  -(15788998251728940 + 56168537496095150 * x + 188546005850942880 * x ^ 2 +
      321253997231203554 * x ^ 3 + 498298278287045628 * x ^ 4 + 385827923950899234 * x ^ 5 +
      347365408028422770 * x ^ 6 + 118597081284712800 * x ^ 7 + 64802928260707560 * x ^ 8) /
    (5 * (12649849 + 107768934 * x + 209431110 * x ^ 2 + 395365320 * x ^ 3 +
      174158502 * x ^ 4 + 161000532 * x ^ 5) ^ 2)

/-- Definitional unfolding of `xuYouRatTenDeriv`. -/
theorem xuYouRatTenDeriv_def (x : ℝ) :
    xuYouRatTenDeriv x =
      -(15788998251728940 + 56168537496095150 * x + 188546005850942880 * x ^ 2 +
          321253997231203554 * x ^ 3 + 498298278287045628 * x ^ 4 + 385827923950899234 * x ^ 5 +
          347365408028422770 * x ^ 6 + 118597081284712800 * x ^ 7 + 64802928260707560 * x ^ 8) /
        (5 * (12649849 + 107768934 * x + 209431110 * x ^ 2 + 395365320 * x ^ 3 +
          174158502 * x ^ 4 + 161000532 * x ^ 5) ^ 2) := by rfl

/-- Exact rational derivative of `xuYouRat 11` on `(0, ∞)`. -/
noncomputable def xuYouRatElevenDeriv (x : ℝ) : ℝ :=
  -1 / (2 * x ^ 2) + 52489 / (447174 * x ^ 3) +
    (7017546242910 * x + 6559780846542 * x ^ 3 + 1548927340400 * x ^ 5) /
      (1117935 * (3549 + 13020 * x ^ 2 + 5302 * x ^ 4) ^ 2)

/-- Definitional unfolding of `xuYouRatElevenDeriv`. -/
theorem xuYouRatElevenDeriv_def (x : ℝ) :
    xuYouRatElevenDeriv x =
      -1 / (2 * x ^ 2) + 52489 / (447174 * x ^ 3) +
        (7017546242910 * x + 6559780846542 * x ^ 3 + 1548927340400 * x ^ 5) /
          (1117935 * (3549 + 13020 * x ^ 2 + 5302 * x ^ 4) ^ 2) := by rfl

/-- Exact closed-form derivative of `xuYouStepTen` on `(0, ∞)`. -/
noncomputable def xuYouStepTenDeriv (x : ℝ) : ℝ :=
  1 / (x * (x + 1) ^ 2) - xuYouRatTenDeriv (x + 1) + xuYouRatTenDeriv x

/-- Definitional unfolding of `xuYouStepTenDeriv`. -/
theorem xuYouStepTenDeriv_def (x : ℝ) :
    xuYouStepTenDeriv x =
      1 / (x * (x + 1) ^ 2) - xuYouRatTenDeriv (x + 1) + xuYouRatTenDeriv x := by rfl

/-- Exact closed-form derivative of `xuYouStepEleven` on `(0, ∞)`. -/
noncomputable def xuYouStepElevenDeriv (x : ℝ) : ℝ :=
  -1 / (x * (x + 1) ^ 2) - xuYouRatElevenDeriv x + xuYouRatElevenDeriv (x + 1)

/-- Definitional unfolding of `xuYouStepElevenDeriv`. -/
theorem xuYouStepElevenDeriv_def (x : ℝ) :
    xuYouStepElevenDeriv x =
      -1 / (x * (x + 1) ^ 2) - xuYouRatElevenDeriv x + xuYouRatElevenDeriv (x + 1) := by rfl

private def polyEval (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun c acc ↦ (c : ℝ) + x * acc) 0

private lemma polyEval_nil (x : ℝ) : polyEval [] x = 0 := rfl

private lemma polyEval_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (c :: p) x = (c : ℝ) + x * polyEval p x := rfl

private noncomputable def polyDerivEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | _ :: p, x => polyEval p x + x * polyDerivEval p x

private lemma hasDerivAt_polyEval (p : List ℤ) (x : ℝ) :
    HasDerivAt (polyEval p) (polyDerivEval p x) x := by
  induction p with
  | nil =>
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  | cons a p ih =>
    have hadd := (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul ih)
    refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [polyDerivEval, id_eq]; ring

private def polyAllPos : List ℤ → Bool
  | [] => false
  | [a] => decide (0 < a)
  | a :: b :: p => decide (0 < a) && polyAllPos (b :: p)

private lemma polyEval_pos_of_polyAllPos {p : List ℤ} (h : polyAllPos p = true)
    {y : ℝ} (hy : 0 ≤ y) : 0 < polyEval p y := by
  induction p with
  | nil => simp [polyAllPos] at h
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [polyAllPos, decide_eq_true_eq] at h
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h
      simp only [polyEval_cons, polyEval_nil, mul_zero, add_zero, ha]
    | cons b q =>
      simp only [polyAllPos, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h.1
      have hmul : 0 ≤ y * polyEval (b :: q) y := mul_nonneg hy (ih h.2).le
      rw [polyEval_cons]; linarith

private def p10NumPoly : List ℤ :=
  [108237701, 208886046, 523341290, 210464400, 230000760]

private def q10Poly : List ℤ :=
  [12649849, 107768934, 209431110, 395365320, 174158502, 161000532]

private def n10Poly : List ℤ :=
  [-15788998251728940, -56168537496095150, -188546005850942880, -321253997231203554,
    -498298278287045628, -385827923950899234, -347365408028422770, -118597081284712800,
    -64802928260707560]

private def p11NumPoly : List ℤ :=
  [-262445, 2235870, -1311429, 8202600, -556710, 3340260]

private def q11DenPoly : List ℤ :=
  [0, 0, 4471740, 0, 16405200, 0, 6680520]

private def q11Poly : List ℤ := [3549, 0, 13020, 0, 5302]

private def n11Poly : List ℤ :=
  [310472435, -1322517105, 2278022600, -9703675800, 6424497320, -21751169580,
    4635464372, -14496728400, 983892140, -2951676420]

private lemma polyEval_q10Poly_pos {x : ℝ} (hx : 0 < x) : 0 < polyEval q10Poly x := by
  simp only [q10Poly, polyEval_cons, polyEval_nil]; positivity

private lemma polyEval_q11Poly_pos {x : ℝ} (hx : 0 < x) : 0 < polyEval q11Poly x := by
  simp only [q11Poly, polyEval_cons, polyEval_nil]; positivity

private lemma xuYouRatTenDeriv_eq_poly (x : ℝ) :
    xuYouRatTenDeriv x = polyEval n10Poly x / (5 * (polyEval q10Poly x) ^ 2) := by
  simp only [xuYouRatTenDeriv_def, n10Poly, q10Poly, polyEval_cons, polyEval_nil]
  norm_num; ring

private lemma xuYouRatElevenDeriv_eq_poly {x : ℝ} (hx : 0 < x) :
    xuYouRatElevenDeriv x = polyEval n11Poly x / (210 * x ^ 3 * (polyEval q11Poly x) ^ 2) := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hq : polyEval q11Poly x ≠ 0 := (polyEval_q11Poly_pos hx).ne'
  have hqe : polyEval q11Poly x = 3549 + 13020 * x ^ 2 + 5302 * x ^ 4 := by
    simp only [q11Poly, polyEval_cons, polyEval_nil]; push_cast; ring
  rw [xuYouRatElevenDeriv_def, ← hqe]
  have hn : polyEval n11Poly x = 310472435 - 1322517105 * x + 2278022600 * x ^ 2 -
      9703675800 * x ^ 3 + 6424497320 * x ^ 4 - 21751169580 * x ^ 5 + 4635464372 * x ^ 6 -
      14496728400 * x ^ 7 + 983892140 * x ^ 8 - 2951676420 * x ^ 9 := by
    simp only [n11Poly, polyEval_cons, polyEval_nil]; push_cast; ring
  rw [hn, hqe]
  have hq2 : 3549 + 13020 * x ^ 2 + 5302 * x ^ 4 ≠ 0 := by rw [← hqe]; exact hq
  field_simp; ring

/-- Exact derivative of `xuYouRat 10` at every `x > 0`. -/
theorem hasDerivAt_xuYouRat_ten {x : ℝ} (hx : 0 < x) :
    HasDerivAt (xuYouRat 10) (xuYouRatTenDeriv x) x := by
  have hq10 : 0 < polyEval q10Poly x := polyEval_q10Poly_pos hx
  have hq_ne : polyEval q10Poly x ≠ 0 := hq10.ne'
  have hev : xuYouRat 10 =ᶠ[𝓝 x]
      fun y ↦ (7 / 20 : ℝ) * (polyEval p10NumPoly y / polyEval q10Poly y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hqy : polyEval q10Poly y ≠ 0 := (polyEval_q10Poly_pos hy).ne'
    have hqy' : 12649849 + 107768934 * y + 209431110 * y ^ 2 + 395365320 * y ^ 3 +
        174158502 * y ^ 4 + 161000532 * y ^ 5 ≠ 0 := by positivity
    simp only [xuYouRat_ten, p10NumPoly, q10Poly, polyEval_cons, polyEval_nil]
    push_cast; field_simp; ring
  have hd := (((hasDerivAt_polyEval p10NumPoly x).div (hasDerivAt_polyEval q10Poly x)
    hq_ne).const_mul (7 / 20 : ℝ)).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  rw [xuYouRatTenDeriv_eq_poly]
  field_simp
  simp only [p10NumPoly, q10Poly, n10Poly, polyDerivEval, polyEval_cons, polyEval_nil]
  push_cast; ring

/-- Exact derivative of `xuYouRat 11` at every `x > 0`. -/
theorem hasDerivAt_xuYouRat_eleven {x : ℝ} (hx : 0 < x) :
    HasDerivAt (xuYouRat 11) (xuYouRatElevenDeriv x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hq11 : polyEval q11Poly x ≠ 0 := (polyEval_q11Poly_pos hx).ne'
  have hqd_eq : polyEval q11DenPoly x = 1260 * x ^ 2 * polyEval q11Poly x := by
    simp only [q11DenPoly, q11Poly, polyEval_cons, polyEval_nil]; push_cast; ring
  have hqd_ne : polyEval q11DenPoly x ≠ 0 := by rw [hqd_eq]; positivity
  have hev : xuYouRat 11 =ᶠ[𝓝 x] fun y ↦ polyEval p11NumPoly y / polyEval q11DenPoly y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hy_ne : y ≠ 0 := hy.ne'
    have hqy : 0 < 3549 + 13020 * y ^ 2 + 5302 * y ^ 4 := by positivity
    simp only [xuYouRat_eleven, p11NumPoly, q11DenPoly, polyEval_cons, polyEval_nil]
    norm_num; field_simp; ring
  have hd := ((hasDerivAt_polyEval p11NumPoly x).div
    (hasDerivAt_polyEval q11DenPoly x) hqd_ne).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  rw [xuYouRatElevenDeriv_eq_poly hx, hqd_eq]
  field_simp
  simp only [p11NumPoly, q11DenPoly, q11Poly, n11Poly, polyDerivEval, polyEval_cons, polyEval_nil]
  push_cast; ring

private lemma hasDerivAt_inv_succ_sub_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 1 / (t + 1) - Real.log (1 + 1 / t))
      (1 / (x * (x + 1) ^ 2)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / (t + 1)) (-1 / (x + 1) ^ 2) x := by
    have hd := ((hasDerivAt_id x).add_const (1 : ℝ)).inv hx1.ne'
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ one_div (t + 1))).congr_deriv ?_
    simp only [id_eq]
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-1 / x ^ 2) x := by
    have hd := (hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_inv hx.ne').congr_of_eventuallyEq (Eventually.of_forall fun t ↦ one_div t))
    exact hd.congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) (-1 / (x * (x + 1))) x := by
    have hpos : 1 + 1 / x ≠ 0 := by positivity
    refine (hinv.log hpos).congr_deriv ?_
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
  refine (h1.sub hlog).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp; ring

/-- Differentiability and closed-form derivative of `xuYouStepTen` on `[1, ∞)`. -/
theorem hasDerivAt_xuYouStepTen {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt xuYouStepTen (xuYouStepTenDeriv x) x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hshift : HasDerivAt (fun t : ℝ ↦ xuYouRat 10 (t + 1)) (xuYouRatTenDeriv (x + 1)) x := by
    have hc := (hasDerivAt_xuYouRat_ten hx1_pos).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa only [Function.comp_def, id_eq, mul_one] using hc
  have hd := ((hasDerivAt_inv_succ_sub_log hx_pos).sub hshift).add (hasDerivAt_xuYouRat_ten hx_pos)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ xuYouStepTen_def t)

/-- Differentiability and closed-form derivative of `xuYouStepEleven` on `[1, ∞)`. -/
theorem hasDerivAt_xuYouStepEleven {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt xuYouStepEleven (xuYouStepElevenDeriv x) x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hlog_sub : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t) - 1 / (t + 1))
      (-1 / (x * (x + 1) ^ 2)) x := by
    have hd := (hasDerivAt_inv_succ_sub_log hx_pos).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    dsimp only [Pi.neg_apply]; ring
  have hshift : HasDerivAt (fun t : ℝ ↦ xuYouRat 11 (t + 1)) (xuYouRatElevenDeriv (x + 1)) x := by
    have hc := (hasDerivAt_xuYouRat_eleven hx1_pos).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa only [Function.comp_def, id_eq, mul_one] using hc
  have hd := (hlog_sub.sub (hasDerivAt_xuYouRat_eleven hx_pos)).add hshift
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ xuYouStepEleven_def t)

/-! ### Two-Sided Negative Derivative Bounds -/

private def p10LoY : List ℤ :=
  [1619906998377088963487340959019310176726255270931,
    19827851134795593776725511232129364606967575148947,
    112545778708825478518236698668665508317216035283072,
    396958785742871295964240407188320165801548734999040,
    980660051450147709765075549586406149747658901128640,
    1810000459548693824137620044293617489040465852006560,
    2596230742380978639933431610769727443930979774248848,
    2969114513620510694281830736611966012874981739238768,
    2753536396294890526071001971196394310720332954519640,
    2093593894174208954655938056727627775113234735394360,
    1313408958505916211118128665756168760864674295037296,
    681558368514897925458723287041119881486381653557624,
    292225370839262523916049510654816538728032026132864,
    103018486475090837923515955868346147897268225777440,
    29583237712003386608420995070977285569167285674560,
    6816670091944634605253340514608402473171992258944,
    1231352094708747416868557994632557467584182939824,
    168124879143939659738285810984488967530221389424,
    16330040656012136627430521134036108603712333760,
    1006551665519151829649169129255665755790628960,
    29624807356466196278933433118061198378641152]

private def p10HiX : List ℤ :=
  [760406192337736333043309245529391589898685, 2560624488217322414192445952156879827133962938,
    64022622681886195722088791432013234206545653972,
    695653840162125909033447781003916169001761623096,
    4521400409286498952817587930944061350120639007272,
    20479559824995931099117208921435772392496202680000,
    69850620772425850269009273653188773689088105265656,
    187552042553852815661323415160955000607085313566576,
    407672724146021361367127529927921337346028422669412,
    730692511248651630486466557788205261349438463802408,
    1093594662693070740211534508523928640406679124171712,
    1378727044061063900652568101979876439122213696198272,
    1472542095335438256283355122113460864098701822705088,
    1335922591096280223001011319413839852203650262997376,
    1028872250965651917122418612304029418838690581237248,
    669808119793025892744822141337653564049629509004288,
    365384709423890271202313879008083987626815469263872,
    164587054180635242137469602441850265018570996946944,
    59815886522339865933077837779040242695945457139712,
    16907476853485369557274960439678112174182246400000,
    3496909629565556246208491514455794884726746923008,
    471940322077473926204171532419129619976726020096,
    31271069405142802306957492740702035510890463232]

private def p11LoX : List ℤ :=
  [17322985154024327517740, 243577016422421968466180, 1698892830669736592211860,
    7730905162915470767459641, 26373102728234825923568968, 70009953016683276693520624,
    149297412603635879095496200, 259133280940772346996100360, 369624848393484687661953484,
    436649660611085741605221044, 429815666112530771048687124, 353302009970480668029563572,
    242009240702704376724150416, 136976379376216403035257168, 62988894570730380264234992,
    22828818735385905565827504, 6196505774482718251234832, 1137354023004301214625744,
    111570919105124246325712]

private def p11HiY : List ℤ :=
  [4622005677839353997724676307741, 53169720290043519152055940945548,
    291697666179058773636821840374364, 1015228084742815741838050890202824,
    2515103207074288814884228240420964, 4716555508382722794293401705254120,
    6950192509149356760135088774540944, 8244637386794143796309191891611408,
    7999861006832708364734947003777140, 6414856414507008157797938860657488,
    4276030776198049739405496784944240, 2374549544996003447021542523543424,
    1097014835202573619244560867259712, 419488905124782777796339701043968,
    131519215376754148914981323323136, 33298596316008039336248518926336,
    6650728660765742456826439351296, 1010252657016132257516520517632,
    109832025140867281238614921216, 7622658954336391173201100800,
    254088631811213039106703360]

private lemma deriv_poly_certs :
    polyAllPos p10LoY = true ∧ polyAllPos p10HiX = true ∧
      polyAllPos p11LoX = true ∧ polyAllPos p11HiY = true := by decide

/-- Two-sided inverse-power bounds on `-xuYouStepTenDeriv x` for all `x ≥ 1`. -/
theorem xuYouStepTenDeriv_neg_bounds {x : ℝ} (hx : 1 ≤ x) :
    (xuYouDerivConstTen : ℝ) / (x + 1) ^ 13 < -xuYouStepTenDeriv x ∧
      -xuYouStepTenDeriv x < (xuYouDerivConstTen : ℝ) / (x + 1 / 2) ^ 13 := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have h2x1_pos : 0 < 2 * x + 1 := by linarith
  have hq0 : 0 < polyEval q10Poly x := polyEval_q10Poly_pos hx_pos
  have hq1 : 0 < polyEval q10Poly (x + 1) := polyEval_q10Poly_pos hx1_pos
  rcases deriv_poly_certs with ⟨hlo_cert, hhi_cert, _, _⟩
  rw [xuYouStepTenDeriv_def, xuYouRatTenDeriv_eq_poly x, xuYouRatTenDeriv_eq_poly (x + 1),
    xuYouDerivConstTen_def]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_ne : x + 1 ≠ 0 := hx1_pos.ne'
  have h2x1_ne : 2 * x + 1 ≠ 0 := h2x1_pos.ne'
  have hq0_ne : polyEval q10Poly x ≠ 0 := hq0.ne'
  have hq1_ne : polyEval q10Poly (x + 1) ≠ 0 := hq1.ne'
  refine ⟨?_, ?_⟩
  · have hnum := polyEval_pos_of_polyAllPos hlo_cert (sub_nonneg.mpr hx)
    have hden : 0 < 33810111720 * x * (x + 1) ^ 13 *
        (polyEval q10Poly x) ^ 2 * (polyEval q10Poly (x + 1)) ^ 2 := by positivity
    have hquot := div_pos hnum hden
    have hid : -(1 / (x * (x + 1) ^ 2) -
          polyEval n10Poly (x + 1) / (5 * (polyEval q10Poly (x + 1)) ^ 2) +
          polyEval n10Poly x / (5 * (polyEval q10Poly x) ^ 2)) -
        ((2755095121 / 6762022344 : ℚ) : ℝ) / (x + 1) ^ 13 =
        polyEval p10LoY (x - 1) /
          (33810111720 * x * (x + 1) ^ 13 *
            (polyEval q10Poly x) ^ 2 * (polyEval q10Poly (x + 1)) ^ 2) := by
      push_cast
      field_simp
      simp only [p10LoY, n10Poly, q10Poly, polyEval_cons, polyEval_nil]
      push_cast; ring
    linarith
  · have hnum := polyEval_pos_of_polyAllPos hhi_cert hx_pos.le
    have hden : 0 < 4226263965 * x * (x + 1) ^ 2 * (2 * x + 1) ^ 13 *
        (polyEval q10Poly x) ^ 2 * (polyEval q10Poly (x + 1)) ^ 2 := by positivity
    have hquot := div_pos hnum hden
    have hid : ((2755095121 / 6762022344 : ℚ) : ℝ) / (x + 1 / 2) ^ 13 -
        -(1 / (x * (x + 1) ^ 2) -
          polyEval n10Poly (x + 1) / (5 * (polyEval q10Poly (x + 1)) ^ 2) +
          polyEval n10Poly x / (5 * (polyEval q10Poly x) ^ 2)) =
        polyEval p10HiX x /
          (4226263965 * x * (x + 1) ^ 2 * (2 * x + 1) ^ 13 *
            (polyEval q10Poly x) ^ 2 * (polyEval q10Poly (x + 1)) ^ 2) := by
      have hhalf : (x + 1 / 2) ^ 13 = (2 * x + 1) ^ 13 / 8192 := by ring
      rw [hhalf]; push_cast; field_simp
      simp only [p10HiX, n10Poly, q10Poly, polyEval_cons, polyEval_nil]
      push_cast; ring
    linarith

/-- Two-sided inverse-power bounds on `-deriv xuYouStepTen x` for all `x ≥ 1`. -/
theorem xuYouStepTen_neg_deriv_bounds {x : ℝ} (hx : 1 ≤ x) :
    (xuYouDerivConstTen : ℝ) / (x + 1) ^ 13 < -deriv xuYouStepTen x ∧
      -deriv xuYouStepTen x < (xuYouDerivConstTen : ℝ) / (x + 1 / 2) ^ 13 := by
  rw [(hasDerivAt_xuYouStepTen hx).deriv]
  exact xuYouStepTenDeriv_neg_bounds hx

/-- Two-sided inverse-power bounds on `-xuYouStepElevenDeriv x` for all `x ≥ 1`. -/
theorem xuYouStepElevenDeriv_neg_bounds {x : ℝ} (hx : 1 ≤ x) :
    (xuYouDerivConstEleven : ℝ) / (x + 1) ^ 14 < -xuYouStepElevenDeriv x ∧
      -xuYouStepElevenDeriv x < (xuYouDerivConstEleven : ℝ) / (x + 1 / 2) ^ 14 := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have h2x1_pos : 0 < 2 * x + 1 := by linarith
  have hq0 : 0 < polyEval q11Poly x := polyEval_q11Poly_pos hx_pos
  have hq1 : 0 < polyEval q11Poly (x + 1) := polyEval_q11Poly_pos hx1_pos
  rcases deriv_poly_certs with ⟨_, _, hlo_cert, hhi_cert⟩
  rw [xuYouStepElevenDeriv_def, xuYouRatElevenDeriv_eq_poly hx_pos,
    xuYouRatElevenDeriv_eq_poly hx1_pos, xuYouDerivConstEleven_def]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_ne : x + 1 ≠ 0 := hx1_pos.ne'
  have h2x1_ne : 2 * x + 1 ≠ 0 := h2x1_pos.ne'
  have hq0_ne : polyEval q11Poly x ≠ 0 := hq0.ne'
  have hq1_ne : polyEval q11Poly (x + 1) ≠ 0 := hq1.ne'
  refine ⟨?_, ?_⟩
  · have hnum := polyEval_pos_of_polyAllPos hlo_cert hx_pos.le
    have hden : 0 < 24495240 * x ^ 3 * (x + 1) ^ 14 *
        (polyEval q11Poly x) ^ 2 * (polyEval q11Poly (x + 1)) ^ 2 := by positivity
    have hquot := div_pos hnum hden
    have hid : -(-1 / (x * (x + 1) ^ 2) -
          polyEval n11Poly x / (210 * x ^ 3 * (polyEval q11Poly x) ^ 2) +
          polyEval n11Poly (x + 1) / (210 * (x + 1) ^ 3 * (polyEval q11Poly (x + 1)) ^ 2)) -
        ((20169451 / 24495240 : ℚ) : ℝ) / (x + 1) ^ 14 =
        polyEval p11LoX x /
          (24495240 * x ^ 3 * (x + 1) ^ 14 *
            (polyEval q11Poly x) ^ 2 * (polyEval q11Poly (x + 1)) ^ 2) := by
      push_cast
      field_simp
      simp only [p11LoX, n11Poly, q11Poly, polyEval_cons, polyEval_nil]
      push_cast; ring
    linarith
  · have hnum := polyEval_pos_of_polyAllPos hhi_cert (sub_nonneg.mpr hx)
    have hden : 0 < 6123810 * x ^ 3 * (x + 1) ^ 3 * (2 * x + 1) ^ 14 *
        (polyEval q11Poly x) ^ 2 * (polyEval q11Poly (x + 1)) ^ 2 := by positivity
    have hquot := div_pos hnum hden
    have hid : ((20169451 / 24495240 : ℚ) : ℝ) / (x + 1 / 2) ^ 14 -
        -(-1 / (x * (x + 1) ^ 2) -
          polyEval n11Poly x / (210 * x ^ 3 * (polyEval q11Poly x) ^ 2) +
          polyEval n11Poly (x + 1) / (210 * (x + 1) ^ 3 * (polyEval q11Poly (x + 1)) ^ 2)) =
        polyEval p11HiY (x - 1) /
          (6123810 * x ^ 3 * (x + 1) ^ 3 * (2 * x + 1) ^ 14 *
            (polyEval q11Poly x) ^ 2 * (polyEval q11Poly (x + 1)) ^ 2) := by
      have hhalf : (x + 1 / 2) ^ 14 = (2 * x + 1) ^ 14 / 16384 := by ring
      rw [hhalf]; push_cast; field_simp
      simp only [p11HiY, n11Poly, q11Poly, polyEval_cons, polyEval_nil]
      push_cast; ring
    linarith

/-- Two-sided inverse-power bounds on `-deriv xuYouStepEleven x` for all `x ≥ 1`. -/
theorem xuYouStepEleven_neg_deriv_bounds {x : ℝ} (hx : 1 ≤ x) :
    (xuYouDerivConstEleven : ℝ) / (x + 1) ^ 14 < -deriv xuYouStepEleven x ∧
      -deriv xuYouStepEleven x < (xuYouDerivConstEleven : ℝ) / (x + 1 / 2) ^ 14 := by
  rw [(hasDerivAt_xuYouStepEleven hx).deriv]
  exact xuYouStepElevenDeriv_neg_bounds hx

/-! ### Stepwise Integral Bounds, Telescoping Sums, and Tail Inequalities -/

/-- Two-sided unit-interval integral bounds on `xuYouStepTen m` for all `m ≥ 1`. -/
theorem xuYouStepTen_integral_bounds {m : ℝ} (hm : 1 ≤ m) :
    ((xuYouDerivConstTen : ℝ) / 12) * (∫ x in (m + 1)..(m + 2), (1 / x ^ 12)) <
        xuYouStepTen m ∧
      xuYouStepTen m <
        ((xuYouDerivConstTen : ℝ) / 12) * (∫ x in m..(m + 1), (1 / x ^ 12)) := by
  have hD : (0 : ℝ) < xuYouDerivConstTen := by rw [xuYouDerivConstTen_def]; norm_num
  have hb := step_integral_bounds_of_neg_deriv_bounds tendsto_xuYouStepTen_atTop_zero hD
    (p := 11) (by omega) (fun _ hx ↦ hasDerivAt_xuYouStepTen hx)
    (fun _ hx ↦ (xuYouStepTenDeriv_neg_bounds hx).1)
    (fun _ hx ↦ (xuYouStepTenDeriv_neg_bounds hx).2) hm
  simpa only [show ((11 : ℕ) : ℝ) + 1 = 12 by norm_num] using hb

/-- Two-sided unit-interval integral bounds on `xuYouStepEleven m` for all `m ≥ 1`. -/
theorem xuYouStepEleven_integral_bounds {m : ℝ} (hm : 1 ≤ m) :
    ((xuYouDerivConstEleven : ℝ) / 13) * (∫ x in (m + 1)..(m + 2), (1 / x ^ 13)) <
        xuYouStepEleven m ∧
      xuYouStepEleven m <
        ((xuYouDerivConstEleven : ℝ) / 13) * (∫ x in m..(m + 1), (1 / x ^ 13)) := by
  have hD : (0 : ℝ) < xuYouDerivConstEleven := by rw [xuYouDerivConstEleven_def]; norm_num
  have hb := step_integral_bounds_of_neg_deriv_bounds tendsto_xuYouStepEleven_atTop_zero hD
    (p := 12) (by omega) (fun _ hx ↦ hasDerivAt_xuYouStepEleven hx)
    (fun _ hx ↦ (xuYouStepElevenDeriv_neg_bounds hx).1)
    (fun _ hx ↦ (xuYouStepElevenDeriv_neg_bounds hx).2) hm
  simpa only [show ((12 : ℕ) : ℝ) + 1 = 13 by norm_num] using hb

private lemma xuYouSeq_ten_tail_core {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ xuYouStepTen ((n + j : ℕ) : ℝ))
        (eulerMascheroniConstant - xuYouSeq 10 n) ∧
      -(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 n ∧
      eulerMascheroniConstant - xuYouSeq 10 n <
        -(xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11) := by
  have hD : (0 : ℝ) < xuYouDerivConstTen := by rw [xuYouDerivConstTen_def]; norm_num
  have htail := two_sided_tail_bounds_of_neg_deriv_bounds tendsto_xuYouStepTen_atTop_zero hD
    (p := 11) (by omega) (fun _ hx ↦ hasDerivAt_xuYouStepTen hx)
    (fun _ hx ↦ (xuYouStepTenDeriv_neg_bounds hx).1)
    (fun _ hx ↦ (xuYouStepTenDeriv_neg_bounds hx).2)
    (tendsto_xuYouSeq (by omega) (by omega))
    (fun _ hm ↦ xuYouSeq_ten_succ_sub_eq_step hm) hn
  have hconst : (xuYouDerivConstTen : ℝ) / (((11 : ℕ) : ℝ) * (((11 : ℕ) : ℝ) + 1)) =
      -(xuYouConst 10 : ℝ) := by
    rw [show (((11 : ℕ) : ℝ) * (((11 : ℕ) : ℝ) + 1)) = (132 : ℝ) by norm_num]
    exact xuYouDerivConstTen_div_132
  rw [hconst] at htail
  exact htail

private lemma xuYouSeq_eleven_tail_core {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ xuYouStepEleven ((n + j : ℕ) : ℝ))
        (xuYouSeq 11 n - eulerMascheroniConstant) ∧
      (xuYouConst 11 : ℝ) * (1 / ((n : ℝ) + 1) ^ 12) <
        xuYouSeq 11 n - eulerMascheroniConstant ∧
      xuYouSeq 11 n - eulerMascheroniConstant <
        (xuYouConst 11 : ℝ) * (1 / (n : ℝ) ^ 12) := by
  have hD : (0 : ℝ) < xuYouDerivConstEleven := by rw [xuYouDerivConstEleven_def]; norm_num
  have htail := two_sided_tail_bounds_of_neg_deriv_bounds tendsto_xuYouStepEleven_atTop_zero hD
    (p := 12) (by omega) (fun _ hx ↦ hasDerivAt_xuYouStepEleven hx)
    (fun _ hx ↦ (xuYouStepElevenDeriv_neg_bounds hx).1)
    (fun _ hx ↦ (xuYouStepElevenDeriv_neg_bounds hx).2)
    (u := fun m ↦ -xuYouSeq 11 m) (γ := -eulerMascheroniConstant)
    (tendsto_xuYouSeq (by omega) (by omega)).neg
    (fun m hm ↦ by linarith [xuYouSeq_eleven_sub_succ_eq_step hm]) hn
  have hconst : (xuYouDerivConstEleven : ℝ) / (((12 : ℕ) : ℝ) * (((12 : ℕ) : ℝ) + 1)) =
      (xuYouConst 11 : ℝ) := by
    rw [show (((12 : ℕ) : ℝ) * (((12 : ℕ) : ℝ) + 1)) = (156 : ℝ) by norm_num]
    exact xuYouDerivConstEleven_div_156
  have hsub : -eulerMascheroniConstant - -xuYouSeq 11 n =
      xuYouSeq 11 n - eulerMascheroniConstant := by ring
  rw [hconst, hsub] at htail
  exact htail

/-- Telescoping infinite series representation
`∑' j, xuYouStepTen (n + j) = γ - xuYouSeq 10 n` for every `n ≥ 1`. -/
theorem hasSum_xuYouStepTen {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ xuYouStepTen ((n + j : ℕ) : ℝ))
      (eulerMascheroniConstant - xuYouSeq 10 n) :=
  (xuYouSeq_ten_tail_core hn).1

/-- Telescoping infinite series representation
`∑' j, xuYouStepEleven (n + j) = xuYouSeq 11 n - γ` for every `n ≥ 1`. -/
theorem hasSum_xuYouStepEleven {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ xuYouStepEleven ((n + j : ℕ) : ℝ))
      (xuYouSeq 11 n - eulerMascheroniConstant) :=
  (xuYouSeq_eleven_tail_core hn).1

/-- Two-sided error bounds on `γ - xuYouSeq 10 n` for every `n ≥ 1`, using the positive constant
`-(xuYouConst 10 : ℝ) = 2755095121 / 892586949408`. -/
theorem xuYouSeq_ten_bounds {n : ℕ} (hn : 1 ≤ n) :
    -(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 n ∧
      eulerMascheroniConstant - xuYouSeq 10 n <
        -(xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11) :=
  (xuYouSeq_ten_tail_core hn).2

/-- Signed two-sided error bounds on `xuYouSeq 10 n - γ` for every `n ≥ 1` directly in terms of
`xuYouConst 10 < 0`. -/
theorem xuYouSeq_ten_sub_eulerMascheroni_bounds {n : ℕ} (hn : 1 ≤ n) :
    (xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11) <
        xuYouSeq 10 n - eulerMascheroniConstant ∧
      xuYouSeq 10 n - eulerMascheroniConstant <
        (xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) := by
  rcases xuYouSeq_ten_bounds hn with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Two-sided error bounds on `xuYouSeq 11 n - γ` for every `n ≥ 1`, using the positive constant
`xuYouConst 11 = 20169451 / 3821257440`. -/
theorem xuYouSeq_eleven_bounds {n : ℕ} (hn : 1 ≤ n) :
    (xuYouConst 11 : ℝ) * (1 / ((n : ℝ) + 1) ^ 12) <
        xuYouSeq 11 n - eulerMascheroniConstant ∧
      xuYouSeq 11 n - eulerMascheroniConstant <
        (xuYouConst 11 : ℝ) * (1 / (n : ℝ) ^ 12) :=
  (xuYouSeq_eleven_tail_core hn).2

/-- Combined sharp two-sided error bounds for both `xuYouSeq 10 n` and `xuYouSeq 11 n` for all
`n ≥ 1`. -/
theorem xuYouSeq_ten_and_eleven_bounds {n : ℕ} (hn : 1 ≤ n) :
    (-(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 n ∧
      eulerMascheroniConstant - xuYouSeq 10 n <
        -(xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11)) ∧
    ((xuYouConst 11 : ℝ) * (1 / ((n : ℝ) + 1) ^ 12) <
        xuYouSeq 11 n - eulerMascheroniConstant ∧
      xuYouSeq 11 n - eulerMascheroniConstant <
        (xuYouConst 11 : ℝ) * (1 / (n : ℝ) ^ 12)) :=
  ⟨xuYouSeq_ten_bounds hn, xuYouSeq_eleven_bounds hn⟩

/-- Combined sharp two-sided error bounds for `xuYouSeq 10 n` and `xuYouSeq 11 n` on the domain
`n ≥ 2`. -/
theorem xuYouSeq_ten_and_eleven_bounds_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (-(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 n ∧
      eulerMascheroniConstant - xuYouSeq 10 n <
        -(xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11)) ∧
    ((xuYouConst 11 : ℝ) * (1 / ((n : ℝ) + 1) ^ 12) <
        xuYouSeq 11 n - eulerMascheroniConstant ∧
      xuYouSeq 11 n - eulerMascheroniConstant <
        (xuYouConst 11 : ℝ) * (1 / (n : ℝ) ^ 12)) :=
  xuYouSeq_ten_and_eleven_bounds (by omega)

/-! ### Literal-Sign Disproofs, Strict Monotonicity, and Concrete Bracketing Witness -/

/-- Because `xuYouConst 10 < 0` whereas `γ - xuYouSeq 10 n > 0`, the unnegated double inequality
`xuYouConst 10 / (n + 1) ^ 11 < γ - xuYouSeq 10 n < xuYouConst 10 / n ^ 11` is false for every
`n ≥ 1`. -/
theorem not_literal_xuYouSeq_ten_bounds {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 n ∧
      eulerMascheroniConstant - xuYouSeq 10 n <
        (xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11)) := by
  rintro ⟨_, hhi⟩
  have hlo := (xuYouSeq_ten_bounds hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_neg : (xuYouConst 10 : ℝ) < 0 := by rw [xuYouConst_ten]; norm_num
  have hc_pos : 0 < -(xuYouConst 10 : ℝ) := neg_pos.mpr hc_neg
  have h1 : 0 < -(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) :=
    mul_pos hc_pos (by positivity)
  have h2 : (xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11) < 0 :=
    mul_neg_of_neg_of_pos hc_neg (by positivity)
  linarith

/-- Concrete counterexample at `n = 2` showing that the unnegated inequality for `xuYouSeq 10`
fails on the domain `n ≥ 2`. -/
theorem not_literal_xuYouSeq_ten_bounds_two :
    ¬ ((xuYouConst 10 : ℝ) * (1 / ((2 : ℝ) + 1) ^ 11) <
        eulerMascheroniConstant - xuYouSeq 10 2 ∧
      eulerMascheroniConstant - xuYouSeq 10 2 <
        (xuYouConst 10 : ℝ) * (1 / (2 : ℝ) ^ 11)) := by
  simpa using not_literal_xuYouSeq_ten_bounds (n := 2) (by omega)

private lemma strictMonoOn_Ici_one_of_lt_succ {u : ℕ → ℝ}
    (hstep : ∀ m : ℕ, 1 ≤ m → u m < u (m + 1)) : StrictMonoOn u (Set.Ici 1) := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a := ha
  have hadd : ∀ k : ℕ, u a < u (a + k + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hstep a ha1
    | succ k ih =>
      have hnext := hstep (a + k + 1) (by omega)
      rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]
      exact ih.trans hnext
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  exact hadd k

/-- The sequence `xuYouSeq 10` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_xuYouSeq_ten : StrictMonoOn (xuYouSeq 10) (Set.Ici 1) := by
  refine strictMonoOn_Ici_one_of_lt_succ fun m hm ↦ ?_
  have hlo := (xuYouSeq_ten_bounds hm).1
  have hhi := (xuYouSeq_ten_bounds (n := m + 1) (by omega)).2
  rw [Nat.cast_add, Nat.cast_one] at hhi
  linarith

/-- The sequence `xuYouSeq 11` is strictly decreasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_xuYouSeq_eleven : StrictAntiOn (xuYouSeq 11) (Set.Ici 1) := by
  have hmono : StrictMonoOn (fun n ↦ -xuYouSeq 11 n) (Set.Ici 1) := by
    refine strictMonoOn_Ici_one_of_lt_succ fun m hm ↦ ?_
    have hlo := (xuYouSeq_eleven_bounds hm).1
    have hhi := (xuYouSeq_eleven_bounds (n := m + 1) (by omega)).2
    rw [Nat.cast_add, Nat.cast_one] at hhi
    linarith
  intro a ha b hb hab
  exact neg_lt_neg_iff.mp (hmono ha hb hab)

/-- Concrete bracketing witness at `n = 2`: `xuYouSeq 10 2 < γ < xuYouSeq 11 2` with total width
`xuYouSeq 11 2 - xuYouSeq 10 2 < 3 / 10 ^ 6`. -/
theorem xuYouSeq_ten_two_lt_eulerMascheroni_lt_eleven_two :
    xuYouSeq 10 2 < eulerMascheroniConstant ∧
      eulerMascheroniConstant < xuYouSeq 11 2 ∧
      xuYouSeq 11 2 - xuYouSeq 10 2 < 3 / 10 ^ 6 := by
  have h10 := xuYouSeq_ten_bounds (n := 2) (by omega)
  have h11 := xuYouSeq_eleven_bounds (n := 2) (by omega)
  rw [xuYouConst_ten] at h10
  rw [xuYouConst_eleven] at h11
  norm_num at h10 h11
  exact ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_1407_3865
