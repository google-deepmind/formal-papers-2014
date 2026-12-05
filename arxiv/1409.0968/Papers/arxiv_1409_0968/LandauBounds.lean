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

public import Papers.arxiv_1409_0968.LandauAsymptotics
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Papers.arxiv_1409_0968.Lemmas
import Papers.arxiv_1409_0968.PolyEval
import Papers.arxiv_1409_0968.Watson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sharp Bounds and Strict Monotonicity for the Landau Constant Remainder

Formalizes Section 4.2 Theorem 4 and Remark 9 of `arXiv:1409.0968`:

* Explicit Brouncker rational approximants `q₅`, `q₆` (`qApprox_five_eq`, `qApprox_six_eq`,
  `q5Rat`, `q6Rat`).
* Auxiliary difference functions `fLandau`, `gLandau` bracketing `u₁(n) - u₁(n + 1)` for all
  `n : ℕ` (`gLandau_lt_u1_diff_lt_fLandau`).
* Sharp power-law envelopes `fLandau_lt_inv_pow7` (`1 ≤ x`) and `inv_pow7_lt_gLandau` (`0 ≤ x`),
  including `gLandau_pos` for all `0 ≤ x`.
* Verification of the `n = 0` case (`u1Landau_zero_eq`) and the full Theorem 4 inequalities
  `theorem4_landau_bounds` for all `n : ℕ`.
* Strict antitonicity `strictAnti_u1Landau` of `u₁(n)` on `ℕ`.

## Source correspondence

* `main.tex` (L909–992):
  - Theorem 4 (`(4.56)`, L910–918): `theorem4_landau_bounds`.
  - Remark 9 (L919–922): `strictAnti_u1Landau`.
  - Eqs. `(4.59)`–`(4.61)` (L935–947): `fLandau`, `gLandau`, `gLandau_lt_u1_diff_lt_fLandau`.
  - Eqs. `(4.62)`–`(4.65)` (L951–975): `fLandau_lt_inv_pow7`, `inv_pow7_lt_gLandau`.
  - Eqs. `(4.66)`–`(4.67)` (L976–989): telescoping bounds in `theorem4_landau_bounds`.
-/

open Filter Finset MeasureTheory Set Topology

namespace Papers.arxiv_1409_0968

public section

/-! ### Brouncker Rational Approximants `q₅` and `q₆` -/

private lemma polyEval_all_zero {p : List ℤ} {x : ℝ} (hp : p.all (· == 0) = true) :
    polyEval p x = 0 := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    simp [polyEval_cons, hp.1, ih hp.2]

private def brounckerRat (j : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | m + 1 =>
    let pq := brounckerRat (j + 1) m
    (polyScale ((2 * (j : ℤ) + 1) ^ 2) pq.2, polyAdd (polyMul [2, 8] pq.2) pq.1)

private lemma brounckerRat_spec (m j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ polyEval (brounckerRat j m).1 x ∧ 0 < polyEval (brounckerRat j m).2 x ∧
      brounckerDen j m (4 * x + 1) =
        polyEval (brounckerRat j m).1 x / polyEval (brounckerRat j m).2 x := by
  induction m generalizing j with
  | zero => simp [brounckerRat]
  | succ m ih =>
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

private def q5Num : List ℤ := [3156, 11648, 27392, 16384, 16384]
private def q5Den : List ℤ := [945, 6756, 18880, 32000, 20480, 16384]
private def q6Num : List ℤ := [30936, 167776, 272384, 417792, 163840, 131072]
private def q6Den : List ℤ := [10395, 78096, 247328, 380928, 462848, 196608, 131072]

/-- Rational extension of the fifth Brouncker approximant to `ℝ`. -/
noncomputable def q5Rat (x : ℝ) : ℝ :=
  (16384 * x ^ 4 + 16384 * x ^ 3 + 27392 * x ^ 2 + 11648 * x + 3156) /
    (16384 * x ^ 5 + 20480 * x ^ 4 + 32000 * x ^ 3 + 18880 * x ^ 2 + 6756 * x + 945)

theorem q5Rat_def (x : ℝ) : q5Rat x =
    (16384 * x ^ 4 + 16384 * x ^ 3 + 27392 * x ^ 2 + 11648 * x + 3156) /
      (16384 * x ^ 5 + 20480 * x ^ 4 + 32000 * x ^ 3 + 18880 * x ^ 2 + 6756 * x + 945) := (rfl)

/-- Rational extension of the sixth Brouncker approximant to `ℝ`. -/
noncomputable def q6Rat (x : ℝ) : ℝ :=
  (131072 * x ^ 5 + 163840 * x ^ 4 + 417792 * x ^ 3 + 272384 * x ^ 2 + 167776 * x + 30936) /
    (131072 * x ^ 6 + 196608 * x ^ 5 + 462848 * x ^ 4 + 380928 * x ^ 3 + 247328 * x ^ 2 +
      78096 * x + 10395)

theorem q6Rat_def (x : ℝ) : q6Rat x =
    (131072 * x ^ 5 + 163840 * x ^ 4 + 417792 * x ^ 3 + 272384 * x ^ 2 + 167776 * x + 30936) /
      (131072 * x ^ 6 + 196608 * x ^ 5 + 462848 * x ^ 4 + 380928 * x ^ 3 + 247328 * x ^ 2 +
        78096 * x + 10395) := (rfl)

/-- Explicit rational formula for the fifth Brouncker convergent at natural arguments. -/
theorem qApprox_five_eq (n : ℕ) : qApprox 5 n = q5Rat (n : ℝ) := by
  rw [qApprox_poly_of_check 4 q5Num q5Den (by decide) (by decide) (by decide), q5Rat_def]
  simp only [q5Num, q5Den, polyEval_cons, polyEval_nil]; ring

/-- Explicit rational formula for the sixth Brouncker convergent at natural arguments. -/
theorem qApprox_six_eq (n : ℕ) : qApprox 6 n = q6Rat (n : ℝ) := by
  rw [qApprox_poly_of_check 5 q6Num q6Den (by decide) (by decide) (by decide), q6Rat_def]
  simp only [q6Num, q6Den, polyEval_cons, polyEval_nil]; ring

/-! ### Auxiliary Difference Functions `fLandau`, `gLandau` and Derivatives -/

/-- Upper auxiliary difference function built from the sixth Brouncker convergent. -/
noncomputable def fLandau (x : ℝ) : ℝ :=
  -(1 / Real.pi) * q6Rat (x + 1) - (1 / Real.pi) * Real.log (x + 3 / 4) - eta1Landau x +
    (1 / Real.pi) * Real.log (x + 7 / 4) + eta1Landau (x + 1)

theorem fLandau_def (x : ℝ) : fLandau x =
    -(1 / Real.pi) * q6Rat (x + 1) - (1 / Real.pi) * Real.log (x + 3 / 4) - eta1Landau x +
      (1 / Real.pi) * Real.log (x + 7 / 4) + eta1Landau (x + 1) := (rfl)

/-- Lower auxiliary difference function built from the fifth Brouncker convergent. -/
noncomputable def gLandau (x : ℝ) : ℝ :=
  -(1 / Real.pi) * q5Rat (x + 1) - (1 / Real.pi) * Real.log (x + 3 / 4) - eta1Landau x +
    (1 / Real.pi) * Real.log (x + 7 / 4) + eta1Landau (x + 1)

theorem gLandau_def (x : ℝ) : gLandau x =
    -(1 / Real.pi) * q5Rat (x + 1) - (1 / Real.pi) * Real.log (x + 3 / 4) - eta1Landau x +
      (1 / Real.pi) * Real.log (x + 7 / 4) + eta1Landau (x + 1) := (rfl)

/-- Remainder power-law constant `D₁ = 89684299 / 432537600`. -/
noncomputable def D1Landau : ℝ := 89684299 / 432537600

theorem D1Landau_def : D1Landau = 89684299 / 432537600 := (rfl)

/-- Alternating Brouncker bracket for successive differences of `u₁`. -/
theorem gLandau_lt_u1_diff_lt_fLandau (n : ℕ) :
    gLandau (n : ℝ) < u1Landau n - u1Landau (n + 1) ∧
      u1Landau n - u1Landau (n + 1) < fLandau (n : ℝ) := by
  have hc := qApprox_even_lt_q_lt_qApprox_odd (j := 3) (by omega) 2 (n + 1)
  norm_num at hc
  rw [qApprox_six_eq, qApprox_five_eq] at hc
  have hG := (landauConstant_sub_prev (by omega : 1 ≤ n + 1)).2.2
  rw [Nat.add_sub_cancel] at hG
  have hu : u1Landau n - u1Landau (n + 1) =
      -(1 / Real.pi) * q (n + 1) - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) -
        eta1Landau (n : ℝ) + (1 / Real.pi) * Real.log ((n : ℝ) + 7 / 4) +
        eta1Landau ((n : ℝ) + 1) := by
    rw [u1Landau_def, u1Landau_def]; push_cast
    rw [show (n : ℝ) + 1 + 3 / 4 = (n : ℝ) + 7 / 4 by ring]; linarith
  have hpi : (0 : ℝ) < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  rw [gLandau_def, fLandau_def, hu]
  push_cast at hc
  refine ⟨?_, ?_⟩ <;> nlinarith [hc.1, hc.2]

private def polyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: cs => polyAdd cs (0 :: polyDeriv cs)

private lemma hasDerivAt_polyEval (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y ↦ polyEval p y) (polyEval (polyDeriv p) x) x := by
  induction p with
  | nil => simp [polyDeriv, hasDerivAt_const]
  | cons c cs ih =>
    refine (((hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [polyEval_cons])).congr_deriv ?_
    simp [polyDeriv, polyEval_add, polyEval_cons]

private def polyShift1 : List ℤ → List ℤ
  | [] => []
  | c :: cs => polyAdd [c] (polyMul [1, 1] (polyShift1 cs))

private lemma polyEval_polyShift1 (p : List ℤ) (t : ℝ) :
    polyEval (polyShift1 p) t = polyEval p (t + 1) := by
  induction p with
  | nil => simp [polyShift1]
  | cons c cs ih =>
    simp only [polyShift1, polyEval_add, polyEval_mul, polyEval_cons, polyEval_nil, ih]; ring

private def polyShift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => polyShift1 (polyShift k p)

private lemma polyEval_polyShift (k : ℕ) (p : List ℤ) (t : ℝ) :
    polyEval (polyShift k p) t = polyEval p (t + (k : ℝ)) := by
  induction k generalizing t with
  | zero => simp [polyShift]
  | succ k ih => rw [polyShift, polyEval_polyShift1, ih]; congr 1; push_cast; ring

private noncomputable def ratQuotDeriv (num den : List ℤ) (x : ℝ) : ℝ :=
  (polyEval (polyDeriv num) x * polyEval den x -
    polyEval num x * polyEval (polyDeriv den) x) / (polyEval den x) ^ 2

private lemma hasDerivAt_ratQuot (num den : List ℤ) {x : ℝ} (hden : polyEval den x ≠ 0) :
    HasDerivAt (fun y ↦ polyEval num y / polyEval den y) (ratQuotDeriv num den x) x :=
  (hasDerivAt_polyEval num x).div (hasDerivAt_polyEval den x) hden

private lemma ratQuotDeriv_shift_eq (k : ℕ) {num den pNum pDen : List ℤ} {t : ℝ} (ht : 0 ≤ t)
    (h1 : polyStrictPosAtNonneg (polyShift k den) = true)
    (h2 : polyStrictPosAtNonneg pDen = true)
    (hz : (polySub (polyMul (polySub (polyMul (polyShift k (polyDeriv num)) (polyShift k den))
      (polyMul (polyShift k num) (polyShift k (polyDeriv den)))) pDen)
      (polyMul pNum (polyMul (polyShift k den) (polyShift k den)))).all (· == 0) = true) :
    ratQuotDeriv num den (t + (k : ℝ)) = polyEval pNum t / polyEval pDen t := by
  have hd1 := polyEval_pos_of_polyStrictPosAtNonneg h1 ht
  have hd2 := polyEval_pos_of_polyStrictPosAtNonneg h2 ht
  rw [polyEval_polyShift] at hd1
  have hev := polyEval_all_zero hz (x := t)
  simp only [polyEval_sub, polyEval_mul, polyEval_polyShift] at hev
  dsimp [ratQuotDeriv]; rw [div_eq_div_iff (pow_ne_zero 2 hd1.ne') hd2.ne']; linarith

private noncomputable def commonDeriv (x : ℝ) : ℝ :=
  (1 / Real.pi) * (-1 / ((x + 3 / 4) * (x + 7 / 4)) +
    (11 / 192 : ℝ) * (2 * (x + 3 / 4)) / phi1Landau x ^ 2 -
    (11 / 192 : ℝ) * (2 * (x + 7 / 4)) / phi1Landau (x + 1) ^ 2)

private noncomputable def fLandauDeriv (x : ℝ) : ℝ :=
  -(1 / Real.pi) * ratQuotDeriv q6Num q6Den (x + 1) + commonDeriv x

private noncomputable def gLandauDeriv (x : ℝ) : ℝ :=
  -(1 / Real.pi) * ratQuotDeriv q5Num q5Den (x + 1) + commonDeriv x

private lemma phi1Landau_pos (x : ℝ) : 0 < phi1Landau x := by
  rw [phi1Landau_def]; positivity

private lemma hasDerivAt_eta1Landau (x : ℝ) :
    HasDerivAt eta1Landau
      (-(11 / (192 * Real.pi)) * (2 * (x + 3 / 4)) / phi1Landau x ^ 2) x := by
  have hphi : HasDerivAt phi1Landau (2 * (x + 3 / 4)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y + 3 / 4) ^ 2) (2 * (x + 3 / 4)) x :=
      (((hasDerivAt_id x).add_const (3 / 4)).fun_pow 2).congr_deriv (by dsimp; ring)
    exact (hsq.add_const (1541 / 7040 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [phi1Landau_def])
  refine (((hasDerivAt_const x C0Landau).div hphi (phi1Landau_pos x).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp; rw [eta1Landau_def])).congr_deriv ?_
  rw [C0Landau_def]; ring

private lemma hasDerivAt_commonLandau {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ -(1 / Real.pi) * Real.log (y + 3 / 4) - eta1Landau y +
      (1 / Real.pi) * Real.log (y + 7 / 4) + eta1Landau (y + 1)) (commonDeriv x) x := by
  have hlog1 : HasDerivAt (fun y : ℝ ↦ -(1 / Real.pi) * Real.log (y + 3 / 4))
      (-(1 / Real.pi) * (1 / (x + 3 / 4))) x := by
    simpa using (((hasDerivAt_id x).add_const (3 / 4)).log (by dsimp; linarith)).const_mul
      (-(1 / Real.pi))
  have hlog2 : HasDerivAt (fun y : ℝ ↦ (1 / Real.pi) * Real.log (y + 7 / 4))
      ((1 / Real.pi) * (1 / (x + 7 / 4))) x := by
    simpa using (((hasDerivAt_id x).add_const (7 / 4)).log (by dsimp; linarith)).const_mul
      (1 / Real.pi)
  have heta1 := (hasDerivAt_eta1Landau (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  refine (((hlog1.sub (hasDerivAt_eta1Landau x)).add hlog2).add heta1).congr_deriv ?_
  dsimp [commonDeriv]; rw [show x + 1 + 3 / 4 = x + 7 / 4 by ring]
  field_simp [Real.pi_ne_zero, show x + 3 / 4 ≠ 0 by linarith, show x + 7 / 4 ≠ 0 by linarith]
  ring

private lemma hasDerivAt_landauRat {num den : List ℤ} (qfn : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hden : polyStrictPosAtNonneg den = true)
    (hqfn : ∀ y, qfn y = polyEval num y / polyEval den y) :
    HasDerivAt (fun y ↦ -(1 / Real.pi) * qfn (y + 1) - (1 / Real.pi) * Real.log (y + 3 / 4) -
      eta1Landau y + (1 / Real.pi) * Real.log (y + 7 / 4) + eta1Landau (y + 1))
      (-(1 / Real.pi) * ratQuotDeriv num den (x + 1) + commonDeriv x) x := by
  have hd := polyEval_pos_of_polyStrictPosAtNonneg hden (by linarith : 0 ≤ x + 1)
  have hq : HasDerivAt (fun y : ℝ ↦ qfn (y + 1)) (ratQuotDeriv num den (x + 1)) x := by
    have h := (hasDerivAt_ratQuot num den hd.ne').comp x ((hasDerivAt_id x).add_const 1)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def, id_eq]; rw [hqfn])).congr_deriv (by ring)
  exact ((hq.const_mul (-(1 / Real.pi))).add (hasDerivAt_commonLandau hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp; ring)

private lemma hasDerivAt_fLandau {x : ℝ} (hx : 0 ≤ x) : HasDerivAt fLandau (fLandauDeriv x) x :=
  (hasDerivAt_landauRat q6Rat hx (by decide) fun y ↦ by
    rw [q6Rat_def]; simp only [q6Num, q6Den, polyEval_cons, polyEval_nil]
    ring).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [fLandau_def])

private lemma hasDerivAt_gLandau {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gLandau (gLandauDeriv x) x :=
  (hasDerivAt_landauRat q5Rat hx (by decide) fun y ↦ by
    rw [q5Rat_def]; simp only [q5Num, q5Den, polyEval_cons, polyEval_nil]
    ring).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [gLandau_def])

private def thm4Q6PNum : List ℤ :=
  [-134114559398496, -508720847721984, -880407396338688, -916245167210496,
   -635565482967040, -307321896960000, -105004887179264, -25057912946688,
   -4001298907136, -386547056640, -17179869184]

private def thm4Q6PDen : List ℤ :=
  [691109154992025, 3225346882259040, 6961269367751616, 9193622348104704,
   8279985310458880, 5360702354620416, 2559900136767488, 909043166085120,
   238396882550784, 45056891289600, 5829344362496, 463856467968, 17179869184]

private def thm4FPieceTerms : List (List ℤ × List ℤ) :=
  [ ([16], [77, 72, 16]),
    ([-29814400, -17036800], [1600968603, 3415251840, 2797175040, 1040793600, 148684800]),
    ([46851200, 17036800], [9002873883, 12726721920, 6811664640, 1635532800, 148684800]),
    (thm4Q6PNum, thm4Q6PDen) ]

private def thm4FRemTerm : List ℤ × List ℤ :=
  ([-89684299],
    [110729625600, 442918502400, 775107379200, 775107379200, 484442112000,
     193776844800, 48444211200, 6920601600, 432537600])

private def thm4G0Q5PNum : List ℤ :=
  [-5528744784, -26834350080, -58531192832, -75200266240, -62488117248,
   -34519121920, -12431917056, -2684354560, -268435456]

private def thm4G0Q5PDen : List ℤ :=
  [9109748025, 58098516840, 169293998736, 297480345600, 349905541120,
   288556482560, 169371435008, 70044876800, 19587399680, 3355443200, 268435456]

private def thm4G0PieceTerms : List (List ℤ × List ℤ) :=
  [ ([16], [21, 40, 16]),
    ([-12777600, -17036800], [90783003, 348543360, 566903040, 446054400, 148684800]),
    ([29814400, 17036800], [1600968603, 3415251840, 2797175040, 1040793600, 148684800]),
    (thm4G0Q5PNum, thm4G0Q5PDen) ]

private def thm4G0RemTerm : List ℤ × List ℤ :=
  ([-89684299],
    [11085465600, 59122483200, 137952460800, 183936614400, 153280512000,
     81749606400, 27249868800, 5190451200, 432537600])

private lemma neg_pi_mul_commonDeriv_eq {x : ℝ} :
    -Real.pi * commonDeriv x = 1 / ((x + 3 / 4) * (x + 7 / 4)) -
      (11 / 192 : ℝ) * (2 * (x + 3 / 4)) / phi1Landau x ^ 2 +
      (11 / 192 : ℝ) * (2 * (x + 7 / 4)) / phi1Landau (x + 1) ^ 2 := by
  dsimp [commonDeriv]; field_simp [Real.pi_ne_zero]; ring

private lemma neg_pi_mul_fLandauDeriv_eq_ratSumVal {t : ℝ} (ht : 0 ≤ t) :
    -Real.pi * fLandauDeriv (t + 1) = ratSumVal thm4FPieceTerms t := by
  have hpi : -Real.pi * fLandauDeriv (t + 1) =
      ratQuotDeriv q6Num q6Den (t + 2) - Real.pi * commonDeriv (t + 1) := by
    dsimp [fLandauDeriv]; rw [show t + 1 + 1 = t + 2 by ring]; field_simp [Real.pi_ne_zero]; ring
  have hq6 := ratQuotDeriv_shift_eq 2 (num := q6Num) (den := q6Den)
    (pNum := thm4Q6PNum) (pDen := thm4Q6PDen) ht (by decide) (by decide) (by decide)
  push_cast at hq6
  have hcom : -Real.pi * commonDeriv (t + 1) =
      polyEval [16] t / polyEval [77, 72, 16] t +
      polyEval [-29814400, -17036800] t /
        polyEval [1600968603, 3415251840, 2797175040, 1040793600, 148684800] t +
      polyEval [46851200, 17036800] t /
        polyEval [9002873883, 12726721920, 6811664640, 1635532800, 148684800] t := by
    rw [neg_pi_mul_commonDeriv_eq,
      show polyEval [77, 72, 16] t = 16 * ((t + 1 + 3 / 4) * (t + 1 + 7 / 4)) by simp; ring,
      show polyEval [1600968603, 3415251840, 2797175040, 1040793600, 148684800] t =
        3 * (7040 * phi1Landau (t + 1)) ^ 2 by rw [phi1Landau_def]; simp; ring,
      show polyEval [9002873883, 12726721920, 6811664640, 1635532800, 148684800] t =
        3 * (7040 * phi1Landau (t + 1 + 1)) ^ 2 by rw [phi1Landau_def]; simp; ring,
      show polyEval [16] t = 16 by simp,
      show polyEval [-29814400, -17036800] t =
        -(3 * 7040 ^ 2 : ℝ) * ((11 / 192 : ℝ) * (2 * (t + 1 + 3 / 4))) by simp; ring,
      show polyEval [46851200, 17036800] t =
        (3 * 7040 ^ 2 : ℝ) * ((11 / 192 : ℝ) * (2 * (t + 1 + 7 / 4))) by simp; ring]
    field_simp [show (t + 1 + 3 / 4) * (t + 1 + 7 / 4) ≠ 0 by positivity,
      (phi1Landau_pos (t + 1)).ne', (phi1Landau_pos (t + 1 + 1)).ne']; ring
  dsimp [thm4FPieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]; linarith

private lemma neg_pi_mul_gLandauDeriv_eq_ratSumVal {t : ℝ} (ht : 0 ≤ t) :
    -Real.pi * gLandauDeriv t = ratSumVal thm4G0PieceTerms t := by
  have hpi : -Real.pi * gLandauDeriv t =
      ratQuotDeriv q5Num q5Den (t + 1) - Real.pi * commonDeriv t := by
    dsimp [gLandauDeriv]; field_simp [Real.pi_ne_zero]; ring
  have hq5 := ratQuotDeriv_shift_eq 1 (num := q5Num) (den := q5Den)
    (pNum := thm4G0Q5PNum) (pDen := thm4G0Q5PDen) ht (by decide) (by decide) (by decide)
  push_cast at hq5
  have hcom : -Real.pi * commonDeriv t =
      polyEval [16] t / polyEval [21, 40, 16] t +
      polyEval [-12777600, -17036800] t /
        polyEval [90783003, 348543360, 566903040, 446054400, 148684800] t +
      polyEval [29814400, 17036800] t /
        polyEval [1600968603, 3415251840, 2797175040, 1040793600, 148684800] t := by
    rw [neg_pi_mul_commonDeriv_eq,
      show polyEval [21, 40, 16] t = 16 * ((t + 3 / 4) * (t + 7 / 4)) by simp; ring,
      show polyEval [90783003, 348543360, 566903040, 446054400, 148684800] t =
        3 * (7040 * phi1Landau t) ^ 2 by rw [phi1Landau_def]; simp; ring,
      show polyEval [1600968603, 3415251840, 2797175040, 1040793600, 148684800] t =
        3 * (7040 * phi1Landau (t + 1)) ^ 2 by rw [phi1Landau_def]; simp; ring,
      show polyEval [16] t = 16 by simp,
      show polyEval [-12777600, -17036800] t =
        -(3 * 7040 ^ 2 : ℝ) * ((11 / 192 : ℝ) * (2 * (t + 3 / 4))) by simp; ring,
      show polyEval [29814400, 17036800] t =
        (3 * 7040 ^ 2 : ℝ) * ((11 / 192 : ℝ) * (2 * (t + 7 / 4))) by simp; ring]
    field_simp [show (t + 3 / 4) * (t + 7 / 4) ≠ 0 by positivity,
      (phi1Landau_pos t).ne', (phi1Landau_pos (t + 1)).ne']; ring
  dsimp [thm4G0PieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]; linarith

private lemma fLandauDeriv_upper_lt {x : ℝ} (hx : 1 ≤ x) :
    -D1Landau / (Real.pi * (x + 1) ^ 8) - fLandauDeriv x < 0 := by
  have hneg := ratSumVal_neg_of_check (by decide :
    checkRatSumNeg (thm4FPieceTerms ++ [thm4FRemTerm]) = true) (by linarith : 0 ≤ x - 1)
  have hsum : ratSumVal (thm4FPieceTerms ++ [thm4FRemTerm]) (x - 1) =
      ratSumVal thm4FPieceTerms (x - 1) +
        polyEval thm4FRemTerm.1 (x - 1) / polyEval thm4FRemTerm.2 (x - 1) := by
    dsimp [thm4FPieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]; ring
  have hrem : polyEval thm4FRemTerm.1 (x - 1) / polyEval thm4FRemTerm.2 (x - 1) =
      -D1Landau / (x + 1) ^ 8 := by
    rw [D1Landau_def]; dsimp [thm4FRemTerm]
    rw [show polyEval [-89684299] (x - 1) = -89684299 by simp,
      show polyEval [110729625600, 442918502400, 775107379200, 775107379200, 484442112000,
        193776844800, 48444211200, 6920601600, 432537600] (x - 1) =
        432537600 * (x + 1) ^ 8 by simp; ring]
    field_simp [show x + 1 ≠ 0 by linarith]
  have hf := neg_pi_mul_fLandauDeriv_eq_ratSumVal (by linarith : 0 ≤ x - 1)
  rw [show (x - 1) + 1 = x by ring] at hf
  have hpi : Real.pi * (-D1Landau / (Real.pi * (x + 1) ^ 8) - fLandauDeriv x) < 0 := by
    have heq : Real.pi * (-D1Landau / (Real.pi * (x + 1) ^ 8) - fLandauDeriv x) =
        ratSumVal (thm4FPieceTerms ++ [thm4FRemTerm]) (x - 1) := by
      rw [hsum, hrem, ← hf]; field_simp [Real.pi_ne_zero]; ring
    linarith
  by_contra! h
  exact absurd hpi (not_lt.mpr (mul_nonneg Real.pi_pos.le h))

private lemma gLandauDeriv_lower_gt {x : ℝ} (hx : 0 ≤ x) :
    gLandauDeriv x + D1Landau / (Real.pi * (x + 3 / 2) ^ 8) < 0 := by
  have hpos := ratSumVal_pos_of_check (by decide :
    checkRatSumPos (thm4G0PieceTerms ++ [thm4G0RemTerm]) = true) hx
  have hsum : ratSumVal (thm4G0PieceTerms ++ [thm4G0RemTerm]) x =
      ratSumVal thm4G0PieceTerms x +
        polyEval thm4G0RemTerm.1 x / polyEval thm4G0RemTerm.2 x := by
    dsimp [thm4G0PieceTerms]; simp only [ratSumVal_cons, ratSumVal_nil, add_zero]; ring
  have hrem : polyEval thm4G0RemTerm.1 x / polyEval thm4G0RemTerm.2 x =
      -D1Landau / (x + 3 / 2) ^ 8 := by
    rw [D1Landau_def]; dsimp [thm4G0RemTerm]
    rw [show polyEval [-89684299] x = -89684299 by simp,
      show polyEval [11085465600, 59122483200, 137952460800, 183936614400, 153280512000,
        81749606400, 27249868800, 5190451200, 432537600] x =
        432537600 * (x + 3 / 2) ^ 8 by simp; ring]
    field_simp [show x + 3 / 2 ≠ 0 by linarith]
  have hg := neg_pi_mul_gLandauDeriv_eq_ratSumVal hx
  have hpi : 0 < Real.pi * -(gLandauDeriv x + D1Landau / (Real.pi * (x + 3 / 2) ^ 8)) := by
    have heq : Real.pi * -(gLandauDeriv x + D1Landau / (Real.pi * (x + 3 / 2) ^ 8)) =
        ratSumVal (thm4G0PieceTerms ++ [thm4G0RemTerm]) x := by
      rw [hsum, hrem, ← hg]; field_simp [Real.pi_ne_zero]; ring
    linarith
  linarith [pos_of_mul_pos_right hpi Real.pi_pos.le]

/-! ### Power-Law Envelopes for `fLandau` and `gLandau` -/

private lemma tendsto_polyEval_inv_real (p : List ℤ) :
    Tendsto (fun x : ℝ ↦ polyEval p x⁻¹) atTop (𝓝 (polyEval p 0)) := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    simpa [polyEval_cons] using
      (tendsto_const_nhds (x := (c : ℝ))).add (tendsto_inv_atTop_zero.mul ih)

private lemma tendsto_q6Rat_atTop : Tendsto q6Rat atTop (𝓝 0) := by
  have h := (tendsto_polyEval_inv_real (0 :: q6Num.reverse)).div
    (tendsto_polyEval_inv_real q6Den.reverse) (by simp [q6Den])
  simpa [q6Num] using h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
    simp [Pi.div_apply, q6Rat_def, q6Num, q6Den]; field_simp [show x ≠ 0 by linarith]; ring)

private lemma tendsto_q5Rat_atTop : Tendsto q5Rat atTop (𝓝 0) := by
  have h := (tendsto_polyEval_inv_real (0 :: q5Num.reverse)).div
    (tendsto_polyEval_inv_real q5Den.reverse) (by simp [q5Den])
  simpa [q5Num] using h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
    simp [Pi.div_apply, q5Rat_def, q5Num, q5Den]; field_simp [show x ≠ 0 by linarith]; ring)

private lemma tendsto_eta1Landau_atTop : Tendsto eta1Landau atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := C0Landau)).div_atTop
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (3 / 4 : ℝ))))).atTop_add
      (tendsto_const_nhds (x := (1541 / 7040 : ℝ))))).congr fun x ↦ by
    dsimp [Function.comp_def]; rw [eta1Landau_def, phi1Landau_def]

private lemma tendsto_commonLandau_atTop :
    Tendsto (fun x : ℝ ↦ -(1 / Real.pi) * Real.log (x + 3 / 4) - eta1Landau x +
      (1 / Real.pi) * Real.log (x + 7 / 4) + eta1Landau (x + 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ (1 / Real.pi) * Real.log (1 + (x + 3 / 4)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + (x + 3 / 4)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (1 / Real.pi)
  have hadd1 : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ((hlog.sub tendsto_eta1Landau_atTop).add
    (tendsto_eta1Landau_atTop.comp hadd1)).congr' ?_ |>.trans (by simp)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h3 : 0 < x + 3 / 4 := by linarith
  have h7 : 0 < x + 7 / 4 := by linarith
  dsimp only [Function.comp_def]
  rw [show 1 + (x + 3 / 4)⁻¹ = (x + 7 / 4) / (x + 3 / 4) by field_simp [h3.ne']; ring,
    Real.log_div h7.ne' h3.ne']; ring

private lemma tendsto_fLandau_atTop : Tendsto fLandau atTop (𝓝 0) := by
  have h := ((tendsto_q6Rat_atTop.comp (tendsto_id.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (-(1 / Real.pi))).add
    tendsto_commonLandau_atTop
  simpa [fLandau_def, add_assoc] using h.congr fun x ↦ by
    dsimp only [Function.comp_def, id_eq]; rw [fLandau_def]; ring

private lemma tendsto_gLandau_atTop : Tendsto gLandau atTop (𝓝 0) := by
  have h := ((tendsto_q5Rat_atTop.comp (tendsto_id.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (-(1 / Real.pi))).add
    tendsto_commonLandau_atTop
  simpa [gLandau_def, add_assoc] using h.congr fun x ↦ by
    dsimp only [Function.comp_def, id_eq]; rw [gLandau_def]; ring

private lemma hasDerivAt_shift_inv_pow7 (c : ℝ) {z : ℝ} (hz : z + c ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ D1Landau / (7 * Real.pi * (w + c) ^ 7))
      (-D1Landau / (Real.pi * (z + c) ^ 8)) z := by
  have hpow : HasDerivAt (fun w : ℝ ↦ 7 * Real.pi * (w + c) ^ 7)
      (49 * Real.pi * (z + c) ^ 6) z := by
    have h := (((hasDerivAt_id z).add_const c).fun_pow 7).const_mul (7 * Real.pi)
    refine h.congr_deriv ?_; dsimp; ring
  have hden : 7 * Real.pi * (z + c) ^ 7 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 7 hz)
  refine ((hasDerivAt_const z D1Landau).div hpow hden).congr_deriv ?_
  field_simp [Real.pi_ne_zero, hz]; ring

private lemma pos_of_neg_deriv_tendsto_zero {a : ℝ} {g g' : ℝ → ℝ} {y : ℝ} (hy : a ≤ y)
    (hd : ∀ z : ℝ, a ≤ z → HasDerivAt g (g' z) z)
    (hneg : ∀ z : ℝ, a ≤ z → g' z < 0) (ht : Tendsto g atTop (𝓝 0)) : 0 < g y := by
  have hg : StrictAntiOn g (Set.Ici a) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici a)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
    fun z hz ↦ hneg z (interior_subset hz)
  have hge0 : 0 ≤ g (y + 1) := le_of_tendsto ht <| (eventually_ge_atTop (y + 1)).mono fun _ hz ↦
    hg.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hz
  exact hge0.trans_lt (hg (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (by linarith)) (by linarith))

private lemma tendsto_D1_shift_inv_pow7 (c : ℝ) :
    Tendsto (fun z : ℝ ↦ D1Landau / (7 * Real.pi * (z + c) ^ 7)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).const_mul_atTop (by positivity))

/-- Upper power-law envelope for `fLandau` on `[1, ∞)`. -/
theorem fLandau_lt_inv_pow7 {x : ℝ} (hx : 1 ≤ x) :
    fLandau x < D1Landau / (7 * Real.pi * (x + 1) ^ 7) := by
  have hpos := pos_of_neg_deriv_tendsto_zero (a := 1) hx
    (g := fun z ↦ D1Landau / (7 * Real.pi * (z + 1) ^ 7) - fLandau z)
    (g' := fun z ↦ -D1Landau / (Real.pi * (z + 1) ^ 8) - fLandauDeriv z)
    (fun z hz ↦
      (hasDerivAt_shift_inv_pow7 1 (by linarith)).sub (hasDerivAt_fLandau (by linarith)))
    (fun z hz ↦ fLandauDeriv_upper_lt hz)
    (by simpa [sub_zero] using (tendsto_D1_shift_inv_pow7 1).sub tendsto_fLandau_atTop)
  linarith

/-- Lower power-law envelope for `gLandau` on `[0, ∞)`. -/
theorem inv_pow7_lt_gLandau {x : ℝ} (hx : 0 ≤ x) :
    D1Landau / (7 * Real.pi * (x + 3 / 2) ^ 7) < gLandau x := by
  have hpos := pos_of_neg_deriv_tendsto_zero (a := 0) hx
    (g := fun z ↦ gLandau z - D1Landau / (7 * Real.pi * (z + 3 / 2) ^ 7))
    (g' := fun z ↦ gLandauDeriv z - -D1Landau / (Real.pi * (z + 3 / 2) ^ 8))
    (fun z hz ↦ (hasDerivAt_gLandau hz).sub (hasDerivAt_shift_inv_pow7 (3 / 2) (by linarith)))
    (fun z hz ↦ by have h := gLandauDeriv_lower_gt hz; rw [neg_div]; linarith)
    (by simpa [sub_zero] using tendsto_gLandau_atTop.sub (tendsto_D1_shift_inv_pow7 (3 / 2)))
  linarith

/-- Strict positivity of `gLandau` on `[0, ∞)`. -/
theorem gLandau_pos {x : ℝ} (hx : 0 ≤ x) : 0 < gLandau x := by
  have hpos : 0 < D1Landau / (7 * Real.pi * (x + 3 / 2) ^ 7) := by
    rw [D1Landau_def]; positivity
  exact hpos.trans (inv_pow7_lt_gLandau hx)

/-! ### Integral Comparison, `n = 0` Verification, Theorem 4, and Strict Monotonicity -/

private lemma hasDerivAt_const_mul_inv_pow (c : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c * y⁻¹ ^ k) (-c * (k : ℝ) * x⁻¹ ^ (k + 1)) x := by
  refine (((hasDerivAt_pow k x⁻¹).comp x (hasDerivAt_inv hx)).const_mul c).congr_deriv ?_
  cases k with
  | zero => omega
  | succ k => simp [inv_pow]; field_simp [hx]; ring

private lemma intervalIntegrable_inv_pow7 {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x : ℝ ↦ x⁻¹ ^ 7) volume a (a + 1) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
  exact fun x hx ↦ ((continuousAt_id.inv₀ (lt_of_lt_of_le ha hx.1).ne').pow 7).continuousWithinAt

private lemma integral_inv_pow7_eq {a : ℝ} (ha : 0 < a) :
    (∫ x in a..(a + 1), x⁻¹ ^ 7) = (1 / 6 : ℝ) * (a⁻¹ ^ 6 - (a + 1)⁻¹ ^ 6) := by
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ ↦ -(1 / 6 : ℝ) * y⁻¹ ^ 6) (x⁻¹ ^ 7) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    exact (hasDerivAt_const_mul_inv_pow (-(1 / 6 : ℝ)) (by omega : 1 ≤ 6)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_inv_pow7 ha)]
  ring

private lemma inv_pow7_midpoint_lt_sub {a : ℝ} (ha : 0 < a) :
    (a + 1 / 2)⁻¹ ^ 7 < (1 / 6 : ℝ) * (a⁻¹ ^ 6 - (a + 1)⁻¹ ^ 6) := by
  have hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ 7) (-7 * x⁻¹ ^ 8) x :=
    fun x hx ↦ by simpa using (hasDerivAt_const_mul_inv_pow 1 (by omega : 1 ≤ 7)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  have hf'' : ∀ x ∈ Icc a (a + 1), HasDerivAt (fun y : ℝ ↦ -7 * y⁻¹ ^ 8) (56 * x⁻¹ ^ 9) x :=
    fun x hx ↦ (hasDerivAt_const_mul_inv_pow (-7) (by omega : 1 ≤ 8)
      (lt_of_lt_of_le ha hx.1).ne').congr_deriv (by norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ 56 * x⁻¹ ^ 9) (Icc a (a + 1)) := fun x hx ↦
    (continuousAt_const.mul ((continuousAt_id.inv₀
      (lt_of_lt_of_le ha hx.1).ne').pow 9)).continuousWithinAt
  have hl3 := lemma3 hf' hf'' hcont fun x hx ↦
    by have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1; positivity
  rwa [integral_inv_pow7_eq ha] at hl3

private lemma sub_lt_inv_pow7_left {a : ℝ} (ha : 0 < a) :
    (1 / 6 : ℝ) * (a⁻¹ ^ 6 - (a + 1)⁻¹ ^ 6) < a⁻¹ ^ 7 := by
  have hint : ContinuousOn (fun x : ℝ ↦ a⁻¹ ^ 7 - x⁻¹ ^ 7) (Icc a (a + 1)) := fun x hx ↦
    (continuousAt_const.sub ((continuousAt_id.inv₀
      (lt_of_lt_of_le ha hx.1).ne').pow 7)).continuousWithinAt
  have hpos : ∀ x ∈ Ioc a (a + 1), 0 < a⁻¹ ^ 7 - x⁻¹ ^ 7 := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans ha hx.1
    linarith [pow_lt_pow_left₀ (inv_strictAnti₀ ha hx.1) (inv_pos.mpr hx_pos).le
      (by norm_num : 7 ≠ 0)]
  have hint_pos : 0 < ∫ x in a..(a + 1), (a⁻¹ ^ 7 - x⁻¹ ^ 7) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ (hpos x hx).le)
      (hint.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr
      (lt_of_lt_of_le (by simp) (measure_mono fun x hx ↦ ⟨(hpos x hx).ne', hx⟩))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_inv_pow7 ha),
    intervalIntegral.integral_const, smul_eq_mul, integral_inv_pow7_eq ha] at hint_pos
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

private lemma tendsto_nat_const_inv_pow6 (c : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + c)⁻¹ ^ 6) atTop (𝓝 0) :=
  by simpa using (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c)))).pow 6

/-- Exact closed form of the first-correction remainder at `n = 0`. -/
theorem u1Landau_zero_eq : u1Landau 0 = 1 - (Real.log 3 + 2 * Real.log 2 +
    Real.eulerMascheroniConstant + (11 / 192 : ℝ) / ((9 / 16 : ℝ) + 1541 / 7040)) / Real.pi := by
  have hlog : Real.log ((0 : ℝ) + 3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [zero_add, Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have heta : eta1Landau (0 : ℝ) =
      ((11 / 192 : ℝ) / ((9 / 16 : ℝ) + 1541 / 7040)) / Real.pi := by
    rw [eta1Landau_def, C0Landau_def, phi1Landau_def]
    field_simp [Real.pi_ne_zero]; ring
  rw [u1Landau_def, landauConstant_zero, Nat.cast_zero, hlog, c₀_def, heta]; ring

private theorem theorem4_landau_bounds_zero :
    C1Landau / ((0 : ℝ) + 3 / 2) ^ 6 < u1Landau 0 ∧
      u1Landau 0 < C1Landau / ((0 : ℝ) + 1 / 2) ^ 6 := by
  rw [u1Landau_zero_eq, C1Landau_def]
  set r : ℝ := Real.log 3 + 2 * Real.log 2 + Real.eulerMascheroniConstant +
    (11 / 192 : ℝ) / ((9 / 16 : ℝ) + 1541 / 7040)
  have hpi : 1 - r / Real.pi = (Real.pi - r) / Real.pi := by field_simp [Real.pi_ne_zero]
  have hlo : (89684299 : ℝ) / (18166579200 * ((0 : ℝ) + 3 / 2) ^ 6) < Real.pi - r := by
    dsimp [r]
    linarith [Real.pi_gt_d6, Real.log_three_lt_d9, Real.log_two_lt_d9,
      Real.eulerMascheroniConstant_lt_d6]
  have hhi : Real.pi - r < (89684299 : ℝ) / (18166579200 * ((0 : ℝ) + 1 / 2) ^ 6) := by
    dsimp [r]
    linarith [Real.pi_lt_d6, Real.log_three_gt_d9, Real.log_two_gt_d9,
      Real.eulerMascheroniConstant_gt_d6]
  rw [hpi]
  refine ⟨?_, ?_⟩
  · calc (89684299 : ℝ) / (18166579200 * Real.pi) / ((0 : ℝ) + 3 / 2) ^ 6
        = (89684299 : ℝ) / (18166579200 * ((0 : ℝ) + 3 / 2) ^ 6) / Real.pi := by ring
      _ < (Real.pi - r) / Real.pi := div_lt_div_of_pos_right hlo Real.pi_pos
  · calc (Real.pi - r) / Real.pi
        < (89684299 : ℝ) / (18166579200 * ((0 : ℝ) + 1 / 2) ^ 6) / Real.pi :=
          div_lt_div_of_pos_right hhi Real.pi_pos
      _ = (89684299 : ℝ) / (18166579200 * Real.pi) / ((0 : ℝ) + 1 / 2) ^ 6 := by ring

private theorem theorem4_landau_bounds_pos {n : ℕ} (hn : 1 ≤ n) :
    C1Landau / ((n : ℝ) + 3 / 2) ^ 6 < u1Landau n ∧
      u1Landau n < C1Landau / ((n : ℝ) + 1 / 2) ^ 6 := by
  have hC_eq : C1Landau = D1Landau / (7 * Real.pi) * (1 / 6 : ℝ) := by
    rw [C1Landau_def, D1Landau_def]; ring
  have hD_pos : 0 < D1Landau / (7 * Real.pi) := by rw [D1Landau_def]; positivity
  have hstep_hi : ∀ m : ℕ, 1 ≤ m → -u1Landau (m + 1) - -u1Landau m <
      C1Landau * ((m : ℝ) + 1 / 2)⁻¹ ^ 6 - C1Landau * (((m + 1 : ℕ) : ℝ) + 1 / 2)⁻¹ ^ 6 :=
    fun m hm ↦ by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 := fLandau_lt_inv_pow7 hm1
      have h2 := inv_pow7_midpoint_lt_sub (a := (m : ℝ) + 1 / 2) (by linarith)
      rw [show (m : ℝ) + 1 / 2 + 1 / 2 = (m : ℝ) + 1 by ring,
        show (m : ℝ) + 1 / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at h2
      have hmul := mul_lt_mul_of_pos_left h2 hD_pos
      have hbr := (gLandau_lt_u1_diff_lt_fLandau m).2
      rw [← mul_assoc, ← hC_eq] at hmul
      rw [div_eq_mul_inv D1Landau _, mul_inv, ← inv_pow, ← mul_assoc,
        ← div_eq_mul_inv D1Landau (7 * Real.pi)] at h1
      linarith
  have hstep_lo : ∀ m : ℕ, 1 ≤ m → u1Landau (m + 1) - u1Landau m <
      (-C1Landau * ((m : ℝ) + 3 / 2)⁻¹ ^ 6) - (-C1Landau * (((m + 1 : ℕ) : ℝ) + 3 / 2)⁻¹ ^ 6) :=
    fun m hm ↦ by
      have h1 := inv_pow7_lt_gLandau (Nat.cast_nonneg m)
      have h2 := sub_lt_inv_pow7_left (a := (m : ℝ) + 3 / 2) (by positivity)
      rw [show (m : ℝ) + 3 / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring] at h2
      have hmul := mul_lt_mul_of_pos_left h2 hD_pos
      have hbr := (gLandau_lt_u1_diff_lt_fLandau m).1
      rw [← mul_assoc, ← hC_eq] at hmul
      rw [div_eq_mul_inv D1Landau _, mul_inv, ← inv_pow, ← mul_assoc,
        ← div_eq_mul_inv D1Landau (7 * Real.pi)] at h1
      linarith
  have hhi := telescope_diff_lt hn tendsto_u1Landau_atTop.neg
    (by simpa using (tendsto_nat_const_inv_pow6 (1 / 2)).const_mul C1Landau) hstep_hi
  have hlo := telescope_diff_lt hn tendsto_u1Landau_atTop
    (by simpa using (tendsto_nat_const_inv_pow6 (3 / 2)).const_mul (-C1Landau)) hstep_lo
  refine ⟨?_, ?_⟩
  · rw [show C1Landau / ((n : ℝ) + 3 / 2) ^ 6 = C1Landau * ((n : ℝ) + 3 / 2)⁻¹ ^ 6 by
      rw [div_eq_mul_inv, inv_pow]]; linarith
  · rw [show C1Landau / ((n : ℝ) + 1 / 2) ^ 6 = C1Landau * ((n : ℝ) + 1 / 2)⁻¹ ^ 6 by
      rw [div_eq_mul_inv, inv_pow]]; linarith

/-- Sharp two-sided power-law bounds on the first-correction Landau remainder `u₁(n)` for all
`n : ℕ`. -/
theorem theorem4_landau_bounds (n : ℕ) :
    C1Landau / ((n : ℝ) + 3 / 2) ^ 6 < u1Landau n ∧
      u1Landau n < C1Landau / ((n : ℝ) + 1 / 2) ^ 6 := by
  cases n with
  | zero => simpa using theorem4_landau_bounds_zero
  | succ k => exact theorem4_landau_bounds_pos (Nat.succ_pos k)

/-- The first-correction Landau remainder sequence `u₁(n)` is strictly decreasing on `ℕ`. -/
theorem strictAnti_u1Landau : StrictAnti u1Landau := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have h1 := (theorem4_landau_bounds (n + 1)).2
  have h2 := (theorem4_landau_bounds n).1
  rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 by push_cast; ring] at h1
  exact h1.trans h2

end

end Papers.arxiv_1409_0968
