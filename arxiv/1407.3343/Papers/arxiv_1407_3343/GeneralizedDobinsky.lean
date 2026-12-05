module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.QBellIdentities
public import Papers.arxiv_1407_3343.RealStirlingWord

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Generalized Dobinsky-Type Formulas (Formal and Analytic)

This module formalizes the generalized Dobinsky-type identity (Corollary 14, Eq. (31)) from
Sections 4 and 5 of Corcino, Celeste, and Gonzales (`arXiv:1407.3343v1`), proved under standard Lean
axioms, both as an algebraic identity in `PowerSeries K` over any field `K`
(`qFactorialOneSub q s j ≠ 0`) and as an analytic infinite-series identity over $\mathbb{R}$ across
all three $q^{1 - s}$ regimes (`q^{1 - s} < 1`, `q^{1 - s} = 1`, `q^{1 - s} > 1`) for general
$s \in \mathbb{R} \setminus \{1\}$ and $h \neq 0$, together with divergence and $h = 0$
counterexamples.

## Main declarations

- `Papers.arxiv_1407_3343.realQFactorialOneSub`: real-parameter generalized $q$-factorial
  $[k]_{q, 1 - s}!$, factorization, nonvanishing for `0 < q` and `s ≠ 1`, and `s : ℕ` agreement.
- `Papers.arxiv_1407_3343.wordGenQBellPoly_dobinsky_coeff`,
  `Papers.arxiv_1407_3343.wordGenQBellPoly_eq_powerSeries_mul`,
  `Papers.arxiv_1407_3343.sum_range_coeff_dobinsky_eq_wordGenQBellPoly`:
  formal `PowerSeries` generalized Dobinsky-type formula over a field `K`.
- `Papers.arxiv_1407_3343.dobFirstTermReal`, `Papers.arxiv_1407_3343.dobSecondTermReal`,
  `Papers.arxiv_1407_3343.DobFirstConverges`, `Papers.arxiv_1407_3343.DobSecondConverges`,
  `Papers.arxiv_1407_3343.summable_norm_dobFirstTermReal`,
  `Papers.arxiv_1407_3343.summable_norm_dobSecondTermReal`:
  analytic summands, convergence domains, and norm summability across all three $q^{1 - s}$
  regimes.
- `Papers.arxiv_1407_3343.realQFactorialOneSub_mul_realWordGenQStirling_eq_sum`,
  `Papers.arxiv_1407_3343.tsum_dobFirstTermReal_mul_dobSecondTermReal`,
  `Papers.arxiv_1407_3343.realWordGenQStirling_natCast_eq`,
  `Papers.arxiv_1407_3343.wordGenQBellPoly_eq_tsum_mul_real`:
  real-parameter $Q$-difference inversion via `qFactorial_mul_coeff_of_falling_sum`, Cauchy
  product identity for general $s \in \mathbb{R} \setminus \{1\}$, and the analytic Dobinsky
  formula for `wordGenQBellPoly`.
- `Papers.arxiv_1407_3343.dobcor_first_series_not_summable_counterexample`,
  `Papers.arxiv_1407_3343.dobcor_second_series_not_summable_counterexample`,
  `Papers.arxiv_1407_3343.dobcor_h_zero_counterexample`:
  divergence witnesses at $|x| = 2$ ($q = 2$ and $q = 1/2$) and the $h = 0$ counterexample.
- `Papers.arxiv_1407_3343.dobinsky_converges_nonempty_witness`:
  non-degenerate positive joint-hypothesis witnesses across all three $q^{1 - s}$ convergence
  regimes for both natural $s = 0$ and non-integer $s = 1/2$.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v1`), Section 4
  (Corollary 14, Eq. (31), lines 416--435) and Section 5 (lines 549--550).

## Formalization Notes

- In Corollary 14 (Eq. (31), `main.tex:416-435`), the analytic infinite-series identity requires
  $h \neq 0$ (as $h^j$ divides the second series and $h^{|\mathbf{s}| - j}$ enters the first; at
  $h = 0, q = 1, s = 0, n = 1, x = 1$, $B^{(1),(1)}_{0,0,1}[1] = 1 \neq 0$, witnessed by
  `dobcor_h_zero_counterexample`) as well as radius-of-convergence bounds when $q^{1 - s} > 1$
  (first factor) or $q^{1 - s} < 1$ (second factor), witnessed at $|x| = 2$ by
  `dobcor_first_series_not_summable_counterexample` ($q = 2$) and
  `dobcor_second_series_not_summable_counterexample` ($q = 1/2$).
-/

public section

namespace Papers.arxiv_1407_3343

section GeneralizedDobinsky

private lemma rpow_eq_one_iff_of_pos_ne_one {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    q ^ x = 1 ↔ x = 0 := by
  constructor
  · intro h1
    have hlog := congrArg Real.log h1
    rw [Real.log_rpow hq, Real.log_one] at hlog
    rcases mul_eq_zero.mp hlog with hx0 | hlogq
    · exact hx0
    · exfalso
      exact hq1 (Real.log_eq_zero.mp hlogq |>.resolve_left hq.ne' |>.resolve_right (by linarith))
  · intro hx
    subst hx
    simp

private lemma qIntReal_ne_zero_of_pos {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ≠ 0) :
    qIntReal q x ≠ 0 := by
  rw [qIntReal_def]
  split_ifs with hq1
  · exact hx
  · exact div_ne_zero (sub_ne_zero.mpr ((rpow_eq_one_iff_of_pos_ne_one hq hq1).not.mpr hx))
      (sub_ne_zero.mpr hq1)

/-- Real-parameter generalized $q$-factorial $[k]_{q, 1 - s}! = [k]^{(k)}_{q, 1 - s}$. -/
noncomputable def realQFactorialOneSub (q s : ℝ) (k : ℕ) : ℝ :=
  qFallingRealOneSub q s (k : ℝ) k

/-- Unapplied unfolding of `realQFactorialOneSub`. -/
lemma realQFactorialOneSub_def (q s : ℝ) :
    realQFactorialOneSub q s = fun (k : ℕ) ↦ qFallingRealOneSub q s (k : ℝ) k := by
  rfl

/-- Pointwise evaluation of `realQFactorialOneSub`. -/
lemma realQFactorialOneSub_apply (q s : ℝ) (k : ℕ) :
    realQFactorialOneSub q s k = qFallingRealOneSub q s (k : ℝ) k := by
  rfl

/-- Base case `realQFactorialOneSub q s 0 = 1`. -/
@[simp, grind =]
theorem realQFactorialOneSub_zero (q s : ℝ) : realQFactorialOneSub q s 0 = 1 := by
  rw [realQFactorialOneSub_apply, qFallingRealOneSub_apply, Finset.prod_range_zero]

/-- Inductive step `[k + 1]_{q, 1 - s}! = [k]_{q, 1 - s}! * [(k + 1)(1 - s)]_q`. -/
@[simp, grind =]
theorem realQFactorialOneSub_succ (q s : ℝ) (k : ℕ) :
    realQFactorialOneSub q s (k + 1) =
      realQFactorialOneSub q s k * qIntReal q ((k + 1 : ℝ) * (1 - s)) := by
  rw [realQFactorialOneSub_apply, realQFactorialOneSub_apply, qFallingRealOneSub_apply,
    qFallingRealOneSub_apply, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    ring
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]

/-- Factorization `[k]_{q, 1 - s}! = [1 - s]_q ^ k * [k]_{q^{1 - s}}!` for `0 < q`. -/
theorem realQFactorialOneSub_eq_rpow_mul_qFactorial {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℕ) :
    realQFactorialOneSub q s k =
      qIntReal q (1 - s) ^ k * QAnalogue.qFactorial (q ^ (1 - s)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [realQFactorialOneSub_succ, ih, QAnalogue.qFactorial_succ, pow_succ,
      mul_comm ((k + 1 : ℝ)) (1 - s), qIntReal_mul_base hq (1 - s) (k + 1),
      show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, qIntReal_natCast]
    ring

private lemma one_le_qInt_of_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (m : ℕ) :
    1 ≤ QAnalogue.qInt Q (m + 1) := by
  rw [QAnalogue.qInt_succ']
  have hnonneg : 0 ≤ QAnalogue.qInt Q m := by
    rw [QAnalogue.qInt_def]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hQ i
  linarith [mul_nonneg hQ hnonneg]

private lemma one_le_qFactorial_of_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (k : ℕ) :
    1 ≤ QAnalogue.qFactorial Q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qFactorial_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_qInt_of_nonneg hQ k)

/-- Nonvanishing of `realQFactorialOneSub q s k` for `0 < q` and `s ≠ 1`. -/
theorem realQFactorialOneSub_ne_zero {q : ℝ} (hq : 0 < q) {s : ℝ} (hs1 : s ≠ 1) (k : ℕ) :
    realQFactorialOneSub q s k ≠ 0 := by
  rw [realQFactorialOneSub_eq_rpow_mul_qFactorial hq s k]
  refine mul_ne_zero (pow_ne_zero k (qIntReal_ne_zero_of_pos hq (sub_ne_zero.mpr hs1.symm))) ?_
  have h1 : 1 ≤ QAnalogue.qFactorial (q ^ (1 - s)) k :=
    one_le_qFactorial_of_nonneg (Real.rpow_pos_of_pos hq (1 - s)).le k
  linarith

/-- Agreement between `realQFactorialOneSub q (s : ℝ) k` and
`qFactorialOneSub (Units.mk0 q hq.ne') s k` for `0 < q` and `s : ℕ`. -/
theorem realQFactorialOneSub_natCast_eq {q : ℝ} (hq : 0 < q) (s k : ℕ) :
    realQFactorialOneSub q (s : ℝ) k = qFactorialOneSub (Units.mk0 q hq.ne') s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [realQFactorialOneSub_succ, qFactorialOneSub_succ, ih]
    congr 1
    rw [← qIntReal_zpow hq (((k + 1 : ℕ) : ℤ) * (1 - (s : ℤ)))]
    push_cast
    rfl

private lemma qBinom_mul_qFactorialOneSub {K : Type*} [Field K] (q : Kˣ) (s : ℕ)
    {k j : ℕ} (hj : j ≤ k) :
    QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
        (qFactorialOneSub q s j * qFactorialOneSub q s (k - j)) =
      qFactorialOneSub q s k := by
  have hmul : QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
      (QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) j *
        QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) (k - j)) =
      QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k :=
    QAnalogue.qBinom_mul_qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) hj
  have h1 := congrArg (fun r : K ↦ QAnalogue.signedQInt q (1 - (s : ℤ)) ^ k * r) hmul
  rw [← qFactorialOneSub_eq_pow_mul_qFactorial] at h1
  calc QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
          (qFactorialOneSub q s j * qFactorialOneSub q s (k - j))
      = QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
          ((QAnalogue.signedQInt q (1 - (s : ℤ)) ^ j *
            QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) j) *
          (QAnalogue.signedQInt q (1 - (s : ℤ)) ^ (k - j) *
            QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) (k - j))) := by
          rw [qFactorialOneSub_eq_pow_mul_qFactorial, qFactorialOneSub_eq_pow_mul_qFactorial]
    _ = QAnalogue.signedQInt q (1 - (s : ℤ)) ^ (j + (k - j)) *
          (QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
            (QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) j *
              QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Kˣ) : K) (k - j))) := by
          rw [pow_add]; ring
    _ = qFactorialOneSub q s k := by rw [Nat.add_sub_cancel' hj, h1]

/-- Single-coefficient Cauchy-product identity for the formal generalized $q$-Dobinsky formula
over a field `K`. -/
theorem wordGenQBellPoly_dobinsky_coeff {K : Type*} [Field K]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) {h : K} (hh : h ≠ 0)
    (q : Kˣ) (x : K) (hfac : ∀ j : ℕ, qFactorialOneSub q s j ≠ 0) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - ((k - j : ℕ) : ℤ)) * (-1 : K) ^ (k - j) *
        ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
        (x ^ (k - j) / qFactorialOneSub q s (k - j))) *
      (wordOmega r_vec s_vec n q s (j : ℤ) *
        (x ^ j / (h ^ j * qFactorialOneSub q s j)))) =
      wordGenQStirling r_vec s_vec n s h (q : K) k * x ^ k := by
  let S : ℕ := ∑ i ∈ Finset.range n, s_vec i
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (-1 : K) ^ (k - j) *
          ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
          (x ^ (k - j) / qFactorialOneSub q s (k - j))) *
        (wordOmega r_vec s_vec n q s (j : ℤ) *
          (x ^ j / (h ^ j * qFactorialOneSub q s j))) =
        (h ^ ((S : ℤ) - (k : ℤ)) / qFactorialOneSub q s k * x ^ k) *
          ((-1 : K) ^ (k - j) *
            ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
            QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
            wordOmega r_vec s_vec n q s (j : ℤ)) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow_h : h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (h ^ j)⁻¹ = h ^ ((S : ℤ) - (k : ℤ)) := by
      rw [← zpow_natCast h j, ← zpow_neg, ← zpow_add₀ hh]
      congr 1
      have : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := Int.ofNat_sub hj_le
      omega
    have hpow_x : x ^ (k - j) * x ^ j = x ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
    have hbin : (qFactorialOneSub q s (k - j) * qFactorialOneSub q s j)⁻¹ =
        QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j / qFactorialOneSub q s k := by
      have hq := qBinom_mul_qFactorialOneSub q s hj_le
      have hk_ne : qFactorialOneSub q s k ≠ 0 := hfac k
      have hj_ne : qFactorialOneSub q s j ≠ 0 := hfac j
      have hkj_ne : qFactorialOneSub q s (k - j) ≠ 0 := hfac (k - j)
      field_simp [hk_ne, hj_ne, hkj_ne]
      rw [← hq]
      ring
    calc (h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (-1 : K) ^ (k - j) *
            ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
            (x ^ (k - j) / qFactorialOneSub q s (k - j))) *
          (wordOmega r_vec s_vec n q s (j : ℤ) *
            (x ^ j / (h ^ j * qFactorialOneSub q s j)))
        = (h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (h ^ j)⁻¹) *
            (qFactorialOneSub q s (k - j) * qFactorialOneSub q s j)⁻¹ *
            (x ^ (k - j) * x ^ j) *
            ((-1 : K) ^ (k - j) *
              ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
              wordOmega r_vec s_vec n q s (j : ℤ)) := by
            simp only [div_eq_mul_inv]
            ring
      _ = (h ^ ((S : ℤ) - (k : ℤ)) *
            (QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j / qFactorialOneSub q s k)) *
            x ^ k *
            ((-1 : K) ^ (k - j) *
              ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
              wordOmega r_vec s_vec n q s (j : ℤ)) := by rw [hpow_h, hbin, hpow_x]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases le_or_gt k S with hkS | hSk
  · have hinv := qFactorialOneSub_mul_wordGenQStirling_eq_sum r_vec s_vec n s h q k
    have hpowS : h ^ ((S : ℤ) - (k : ℤ)) = h ^ (S - k) := by
      rw [← zpow_natCast h (S - k), Int.ofNat_sub hkS]
    rw [hpowS]
    change (h ^ (S - k) / qFactorialOneSub q s k * x ^ k) * _ = _
    rw [mul_assoc, mul_comm (x ^ k), ← mul_assoc, div_mul_eq_mul_div, ← hinv]
    field_simp [hfac k]
  · have hinv1 := qFactorialOneSub_mul_wordGenQStirling_eq_sum r_vec s_vec n s (1 : K) q k
    rw [wordGenQStirling_eq_zero_of_gt _ _ n s (1 : K) (q : K) hSk, mul_zero, one_pow,
      one_mul] at hinv1
    rw [← hinv1, mul_zero, wordGenQStirling_eq_zero_of_gt _ _ n s h (q : K) hSk, zero_mul]

/-- Formal `PowerSeries` generalized Dobinsky-type identity (Eq. (31)) over a field `K`. -/
theorem wordGenQBellPoly_eq_powerSeries_mul {K : Type*} [Field K]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) {h : K} (hh : h ≠ 0)
    (q : Kˣ) (x : K) (hfac : ∀ j : ℕ, qFactorialOneSub q s j ≠ 0) :
    (PowerSeries.mk fun j ↦
        h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - (j : ℤ)) * (-1 : K) ^ j *
          ((q ^ ((j.choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
          (x ^ j / qFactorialOneSub q s j)) *
      (PowerSeries.mk fun j ↦
        wordOmega r_vec s_vec n q s (j : ℤ) * (x ^ j / (h ^ j * qFactorialOneSub q s j))) =
      PowerSeries.mk fun k ↦ wordGenQStirling r_vec s_vec n s h (q : K) k * x ^ k := by
  ext k
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  simp only [PowerSeries.coeff_mk]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - ((k + 1 - 1 - i : ℕ) : ℤ)) *
          (-1 : K) ^ (k + 1 - 1 - i) *
          ((q ^ (((k + 1 - 1 - i).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
          (x ^ (k + 1 - 1 - i) / qFactorialOneSub q s (k + 1 - 1 - i))) *
        (wordOmega r_vec s_vec n q s ((k - (k + 1 - 1 - i) : ℕ) : ℤ) *
          (x ^ (k - (k + 1 - 1 - i)) / (h ^ (k - (k + 1 - 1 - i)) *
            qFactorialOneSub q s (k - (k + 1 - 1 - i)))))) =
      ∑ j ∈ Finset.range (k + 1),
        (h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - ((k - j : ℕ) : ℤ)) * (-1 : K) ^ (k - j) *
          ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
          (x ^ (k - j) / qFactorialOneSub q s (k - j))) *
        (wordOmega r_vec s_vec n q s (j : ℤ) *
          (x ^ j / (h ^ j * qFactorialOneSub q s j))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : k + 1 - 1 - i = k - i := by omega
    have h2 : k - (k - i) = i := by omega
    rw [h1, h2]
  rw [hsum]
  exact wordGenQBellPoly_dobinsky_coeff r_vec s_vec n s hh q x hfac k

/-- Truncated sum of coefficients `0 .. |s|` of the formal Dobinsky power series equals
`wordGenQBellPoly`, and all higher coefficients `k > |s|` vanish. -/
theorem sum_range_coeff_dobinsky_eq_wordGenQBellPoly {K : Type*} [Field K]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) {h : K} (hh : h ≠ 0)
    (q : Kˣ) (x : K) (hfac : ∀ j : ℕ, qFactorialOneSub q s j ≠ 0) :
    (∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        PowerSeries.coeff k
          ((PowerSeries.mk fun j ↦
              h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - (j : ℤ)) * (-1 : K) ^ j *
                ((q ^ ((j.choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
                (x ^ j / qFactorialOneSub q s j)) *
            (PowerSeries.mk fun j ↦
              wordOmega r_vec s_vec n q s (j : ℤ) *
                (x ^ j / (h ^ j * qFactorialOneSub q s j)))) =
      wordGenQBellPoly r_vec s_vec n s h (q : K) x) ∧
      (∀ k : ℕ, (∑ i ∈ Finset.range n, s_vec i) < k →
        PowerSeries.coeff k
          ((PowerSeries.mk fun j ↦
              h ^ ((∑ i ∈ Finset.range n, s_vec i : ℕ) - (j : ℤ)) * (-1 : K) ^ j *
                ((q ^ ((j.choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
                (x ^ j / qFactorialOneSub q s j)) *
            (PowerSeries.mk fun j ↦
              wordOmega r_vec s_vec n q s (j : ℤ) *
                (x ^ j / (h ^ j * qFactorialOneSub q s j)))) = 0) := by
  have hps := wordGenQBellPoly_eq_powerSeries_mul r_vec s_vec n s hh q x hfac
  constructor
  · rw [hps, wordGenQBellPoly_apply]
    simp only [PowerSeries.coeff_mk]
  · intro k hk
    rw [hps, PowerSeries.coeff_mk, wordGenQStirling_eq_zero_of_gt _ _ n s h (q : K) hk, zero_mul]

/-- First series summand of the real-parameter generalized Dobinsky formula. -/
noncomputable def dobFirstTermReal (S : ℕ) (s h q x : ℝ) (j : ℕ) : ℝ :=
  h ^ ((S : ℤ) - (j : ℤ)) * (-1 : ℝ) ^ j * q ^ ((j.choose 2 : ℝ) * (1 - s)) *
    (x ^ j / realQFactorialOneSub q s j)

/-- Unapplied unfolding of `dobFirstTermReal`. -/
lemma dobFirstTermReal_def (S : ℕ) (s h q x : ℝ) :
    dobFirstTermReal S s h q x = fun (j : ℕ) ↦
      h ^ ((S : ℤ) - (j : ℤ)) * (-1 : ℝ) ^ j * q ^ ((j.choose 2 : ℝ) * (1 - s)) *
        (x ^ j / realQFactorialOneSub q s j) := by
  rfl

/-- Pointwise evaluation of `dobFirstTermReal`. -/
@[simp, grind =]
lemma dobFirstTermReal_apply (S : ℕ) (s h q x : ℝ) (j : ℕ) :
    dobFirstTermReal S s h q x j =
      h ^ ((S : ℤ) - (j : ℤ)) * (-1 : ℝ) ^ j * q ^ ((j.choose 2 : ℝ) * (1 - s)) *
        (x ^ j / realQFactorialOneSub q s j) := by
  rfl

/-- Second series summand of the real-parameter generalized Dobinsky formula. -/
noncomputable def dobSecondTermReal (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q x : ℝ) (j : ℕ) : ℝ :=
  wordOmegaReal r_vec s_vec n q s (j : ℝ) * (x ^ j / (h ^ j * realQFactorialOneSub q s j))

/-- Unapplied unfolding of `dobSecondTermReal`. -/
lemma dobSecondTermReal_def (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q x : ℝ) :
    dobSecondTermReal r_vec s_vec n s h q x = fun (j : ℕ) ↦
      wordOmegaReal r_vec s_vec n q s (j : ℝ) * (x ^ j / (h ^ j * realQFactorialOneSub q s j)) := by
  rfl

/-- Pointwise evaluation of `dobSecondTermReal`. -/
@[simp, grind =]
lemma dobSecondTermReal_apply (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q x : ℝ) (j : ℕ) :
    dobSecondTermReal r_vec s_vec n s h q x j =
      wordOmegaReal r_vec s_vec n q s (j : ℝ) *
        (x ^ j / (h ^ j * realQFactorialOneSub q s j)) := by
  rfl

/-- Convergence condition for the first generalized Dobinsky series (`1 < q^{1 - s}` regime). -/
def DobFirstConverges (s h q x : ℝ) : Prop :=
  1 < q ^ (1 - s) → |x| < |h * qIntReal q (1 - s)| * q ^ (1 - s) / (q ^ (1 - s) - 1)

/-- Characterization of `DobFirstConverges`. -/
@[simp, grind =]
lemma dobFirstConverges_iff (s h q x : ℝ) :
    DobFirstConverges s h q x ↔
      (1 < q ^ (1 - s) → |x| < |h * qIntReal q (1 - s)| * q ^ (1 - s) / (q ^ (1 - s) - 1)) :=
  Iff.rfl

/-- At `q = 1`, `DobFirstConverges` holds unconditionally for all `s, h, x : ℝ`. -/
lemma dobFirstConverges_one_left (s h x : ℝ) : DobFirstConverges s h 1 x := by
  rw [dobFirstConverges_iff]
  intro hlt
  simp at hlt

/-- Convergence condition for the second generalized Dobinsky series (`q^{1 - s} < 1` regime). -/
def DobSecondConverges (s h q x : ℝ) : Prop :=
  q ^ (1 - s) < 1 → |x| < |h * qIntReal q (1 - s)| / (1 - q ^ (1 - s))

/-- Characterization of `DobSecondConverges`. -/
@[simp, grind =]
lemma dobSecondConverges_iff (s h q x : ℝ) :
    DobSecondConverges s h q x ↔
      (q ^ (1 - s) < 1 → |x| < |h * qIntReal q (1 - s)| / (1 - q ^ (1 - s))) :=
  Iff.rfl

/-- At `q = 1`, `DobSecondConverges` holds unconditionally for all `s, h, x : ℝ`. -/
lemma dobSecondConverges_one_left (s h x : ℝ) : DobSecondConverges s h 1 x := by
  rw [dobSecondConverges_iff]
  intro hlt
  simp at hlt

private lemma summable_of_ratio_eventually_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hstep : ∀ j ≥ N, f (j + 1) ≤ r * f j) :
    Summable f := by
  have hbound : ∀ k : ℕ, f (N + k) ≤ f N * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ']
      calc f (N + k + 1) ≤ r * f (N + k) := hstep (N + k) (Nat.le_add_right N k)
        _ ≤ r * (f N * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = f N * (r * r ^ k) := by ring
  have htail : Summable fun k : ℕ ↦ f (N + k) :=
    Summable.of_nonneg_of_le (fun k ↦ hf (N + k)) hbound
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (f N))
  exact (summable_nat_add_iff N).mp (by simpa only [add_comm N] using htail)

/-- Norm summability of `dobFirstTermReal` across all three `q^{1 - s}` regimes when `0 < q`,
`s ≠ 1`, `h ≠ 0`, and `DobFirstConverges s h q x`. -/
theorem summable_norm_dobFirstTermReal (S : ℕ) {s h q : ℝ} (hq : 0 < q) (hs1 : s ≠ 1)
    (hh : h ≠ 0) (x : ℝ) (hconv : DobFirstConverges s h q x) :
    Summable fun j : ℕ ↦ ‖dobFirstTermReal S s h q x j‖ := by
  let Q : ℝ := q ^ (1 - s)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq (1 - s)
  have h1s : qIntReal q (1 - s) ≠ 0 := qIntReal_ne_zero_of_pos hq (sub_ne_zero.mpr hs1.symm)
  have hA_pos : 0 < |h * qIntReal q (1 - s)| := abs_pos.mpr (mul_ne_zero hh h1s)
  let y : ℝ := |x| / |h * qIntReal q (1 - s)|
  have hy_nonneg : 0 ≤ y := div_nonneg (abs_nonneg x) hA_pos.le
  let a : ℕ → ℝ := fun j ↦ Q ^ (j.choose 2) * y ^ j / QAnalogue.qFactorial Q j
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by
    have hfac := one_le_qFactorial_of_nonneg hQ_pos.le j
    dsimp only [a]
    positivity
  have hnorm_eq : (fun j : ℕ ↦ ‖dobFirstTermReal S s h q x j‖) =
      fun j ↦ |h| ^ S * a j := by
    ext j
    have hfac_pos : 0 < QAnalogue.qFactorial Q j :=
      lt_of_lt_of_le zero_lt_one (one_le_qFactorial_of_nonneg hQ_pos.le j)
    have hrpow : q ^ ((j.choose 2 : ℝ) * (1 - s)) = Q ^ (j.choose 2) := by
      dsimp only [Q]
      rw [mul_comm, Real.rpow_mul hq.le, Real.rpow_natCast]
    have hzpow : h ^ ((S : ℤ) - (j : ℤ)) = h ^ S * (h ^ j)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hh, zpow_neg, zpow_natCast, zpow_natCast]
    dsimp only [a, y]
    rw [Real.norm_eq_abs, dobFirstTermReal_apply, hzpow, hrpow,
      realQFactorialOneSub_eq_rpow_mul_qFactorial hq s j]
    simp only [abs_mul, abs_div, abs_pow, abs_inv, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos hQ_pos]
    rw [abs_of_pos (show 0 < QAnalogue.qFactorial (q ^ (1 - s)) j from hfac_pos),
      show QAnalogue.qFactorial (q ^ (1 - s)) j = QAnalogue.qFactorial Q j from rfl,
      div_pow, mul_pow]
    have hA_pow : |h| ^ j * |qIntReal q (1 - s)| ^ j ≠ 0 := by positivity
    have hfac_ne : QAnalogue.qFactorial Q j ≠ 0 := hfac_pos.ne'
    field_simp [hA_pow, hfac_ne]
  rw [hnorm_eq]
  refine Summable.mul_left _ ?_
  rcases lt_trichotomy Q 1 with hQ_lt | hQ_eq | hQ_gt
  · let b : ℕ → ℝ := fun j ↦ Q ^ (j.choose 2) * y ^ j
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by dsimp only [b]; positivity
    have ha_le_b : ∀ j, a j ≤ b j := fun j ↦ by
      dsimp only [a, b]
      exact div_le_self (hb_nonneg j) (one_le_qFactorial_of_nonneg hQ_pos.le j)
    have htend : Filter.Tendsto (fun j : ℕ ↦ Q ^ j * y) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hQ_pos.le hQ_lt).mul_const y
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hb_summable : Summable b := by
      refine summable_of_ratio_eventually_le hb_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (N := N) fun j hj ↦ ?_
      have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hstep : b (j + 1) = (Q ^ j * y) * b j := by
        dsimp only [b]
        rw [hchoose, pow_add, pow_succ]
        ring
      rw [hstep]
      exact mul_le_mul_of_nonneg_right (hN j hj).le (hb_nonneg j)
    exact Summable.of_nonneg_of_le ha_nonneg ha_le_b hb_summable
  · have ha_eq : a = fun j ↦ y ^ j / (Nat.factorial j : ℝ) := by
      ext j
      simp [a, hQ_eq, QAnalogue.qFactorial_one_left]
    rw [ha_eq]
    exact Real.summable_pow_div_factorial y
  · have hx_lt := (dobFirstConverges_iff s h q x).mp hconv hQ_gt
    have hQm1_pos : 0 < Q - 1 := sub_pos.mpr hQ_gt
    let ρ : ℝ := y * (Q - 1) / Q
    have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_lt : ρ < 1 := by
      dsimp only [ρ, y]
      rw [div_lt_one hQ_pos, div_mul_eq_mul_div, div_lt_iff₀ hA_pos]
      have := (lt_div_iff₀ hQm1_pos).mp hx_lt
      linarith
    let r : ℝ := (1 + ρ) / 2
    have hr_pos : 0 ≤ r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hdiff_pos : 0 < (r - ρ) * Q := by
      have : 0 < r - ρ := by dsimp only [r]; linarith
      exact mul_pos this hQ_pos
    have htend : Filter.Tendsto (fun j : ℕ ↦ (r - ρ) * Q * Q ^ j) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hQ_gt).const_mul_atTop hdiff_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop r)
    refine summable_of_ratio_eventually_le ha_nonneg hr_pos hr_lt (N := N) fun j hj ↦ ?_
    have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hqint_pos : 0 < QAnalogue.qInt Q (j + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_qInt_of_nonneg hQ_pos.le j)
    have hstep : a (j + 1) = (Q ^ j * y / QAnalogue.qInt Q (j + 1)) * a j := by
      dsimp only [a]
      rw [QAnalogue.qFactorial_succ, hchoose, pow_add, pow_succ]
      ring
    have hratio_le : Q ^ j * y / QAnalogue.qInt Q (j + 1) ≤ r := by
      have hqint_eq : QAnalogue.qInt Q (j + 1) * (Q - 1) = Q ^ (j + 1) - 1 :=
        QAnalogue.qInt_mul_sub_one Q (j + 1)
      have hsub_pos : 0 < Q ^ (j + 1) - 1 := sub_pos.mpr (one_lt_pow₀ hQ_gt (Nat.succ_ne_zero j))
      rw [div_le_iff₀ hqint_pos]
      have hmul_iff : Q ^ j * y ≤ r * QAnalogue.qInt Q (j + 1) ↔
          Q ^ j * y * (Q - 1) ≤ r * (QAnalogue.qInt Q (j + 1) * (Q - 1)) := by
        rw [← mul_assoc r]
        exact (mul_le_mul_iff_left₀ hQm1_pos).symm
      rw [hmul_iff, hqint_eq, pow_succ']
      have hN' : r ≤ (r - ρ) * Q * Q ^ j := hN j hj
      have hρQ : ρ * Q = y * (Q - 1) := by dsimp only [ρ]; field_simp [hQ_pos.ne']
      nlinarith
    rw [hstep]
    exact mul_le_mul_of_nonneg_right hratio_le (ha_nonneg j)

private lemma qFallingRealOneSub_bound_one (M : ℕ) (r₀ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |qFallingRealOneSub 1 s ((j : ℝ) + r₀) M| ≤ C * ((j : ℝ) + 1) ^ M := by
  induction M with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ M ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    let B : ℝ := |1 - s| + |(r₀ - (M : ℝ)) * (1 - s)|
    refine ⟨C * B, mul_nonneg hC0 (by positivity), fun j ↦ ?_⟩
    rw [qFallingRealOneSub_apply, Finset.prod_range_succ, ← qFallingRealOneSub_apply, abs_mul]
    have hfac : |qIntReal 1 (((j : ℝ) + r₀ - (M : ℝ)) * (1 - s))| ≤ B * ((j : ℝ) + 1) := by
      rw [qIntReal_one_left]
      have hsplit : ((j : ℝ) + r₀ - (M : ℝ)) * (1 - s) =
          (1 - s) * (j : ℝ) + (r₀ - (M : ℝ)) * (1 - s) := by ring
      rw [hsplit]
      have h1 : |(1 - s) * (j : ℝ) + (r₀ - (M : ℝ)) * (1 - s)| ≤
          |1 - s| * (j : ℝ) + |(r₀ - (M : ℝ)) * (1 - s)| := by
        calc |(1 - s) * (j : ℝ) + (r₀ - (M : ℝ)) * (1 - s)|
            ≤ |(1 - s) * (j : ℝ)| + |(r₀ - (M : ℝ)) * (1 - s)| := abs_add_le _ _
          _ = |1 - s| * (j : ℝ) + |(r₀ - (M : ℝ)) * (1 - s)| := by
              rw [abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
      have h2 : |1 - s| * (j : ℝ) + |(r₀ - (M : ℝ)) * (1 - s)| ≤ B * ((j : ℝ) + 1) := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        dsimp only [B]
        nlinarith [abs_nonneg (1 - s), abs_nonneg ((r₀ - (M : ℝ)) * (1 - s))]
      exact h1.trans h2
    calc |qFallingRealOneSub 1 s ((j : ℝ) + r₀) M| *
            |qIntReal 1 (((j : ℝ) + r₀ - (M : ℝ)) * (1 - s))|
        ≤ (C * ((j : ℝ) + 1) ^ M) * (B * ((j : ℝ) + 1)) :=
          mul_le_mul (hC j) hfac (abs_nonneg _) (by positivity)
      _ = (C * B) * ((j : ℝ) + 1) ^ (M + 1) := by rw [pow_succ]; ring

private lemma wordOmegaReal_bound_one (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |wordOmegaReal r_vec s_vec n 1 s (j : ℝ)| ≤
        C * ((j : ℝ) + 1) ^ (∑ i ∈ Finset.range n, s_vec i) := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    let r₀ : ℝ := -(∑ i ∈ Finset.range n, (s_vec i : ℝ)) +
      (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s)
    obtain ⟨C₂, hC₂0, hC₂⟩ := qFallingRealOneSub_bound_one (s_vec n) r₀ s
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun j ↦ ?_⟩
    rw [wordOmegaReal_apply, Finset.prod_range_succ, ← wordOmegaReal_apply, abs_mul,
      Finset.sum_range_succ, pow_add]
    have hr : (j : ℝ) - ∑ i ∈ Finset.range n, (s_vec i : ℝ) +
        (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s) = (j : ℝ) + r₀ := by
      dsimp only [r₀]; ring
    rw [hr]
    calc |wordOmegaReal r_vec s_vec n 1 s (j : ℝ)| *
            |qFallingRealOneSub 1 s ((j : ℝ) + r₀) (s_vec n)|
        ≤ (C₁ * ((j : ℝ) + 1) ^ (∑ i ∈ Finset.range n, s_vec i)) *
            (C₂ * ((j : ℝ) + 1) ^ (s_vec n)) :=
          mul_le_mul (hC₁ j) (hC₂ j) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma qIntReal_linear_bound_of_one_le {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {s c : ℝ} (hQ : 1 ≤ q ^ (1 - s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, |qIntReal q ((j : ℝ) * (1 - s) + c)| ≤ C * (q ^ (1 - s)) ^ j := by
  let Q : ℝ := q ^ (1 - s)
  refine ⟨(q ^ c + 1) / |q - 1|, by positivity, fun j ↦ ?_⟩
  rw [qIntReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq1, abs_div,
    Real.rpow_add hq, mul_comm (j : ℝ) (1 - s), Real.rpow_mul hq.le, Real.rpow_natCast]
  have hQj : 1 ≤ Q ^ j := one_le_pow₀ hQ
  have h1 : |Q ^ j * q ^ c - 1| ≤ Q ^ j * q ^ c + 1 := by
    calc |Q ^ j * q ^ c - 1| ≤ |Q ^ j * q ^ c| + |1| := abs_sub _ _
      _ = Q ^ j * q ^ c + 1 := by rw [abs_of_pos (by positivity), abs_one]
  have h2 : Q ^ j * q ^ c + 1 ≤ (q ^ c + 1) * Q ^ j := by nlinarith
  have hden : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
  calc |Q ^ j * q ^ c - 1| / |q - 1|
      ≤ ((q ^ c + 1) * Q ^ j) / |q - 1| := div_le_div_of_nonneg_right (h1.trans h2) hden.le
    _ = ((q ^ c + 1) / |q - 1|) * Q ^ j := by ring

private lemma qIntReal_linear_bound_of_le_one {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {s c : ℝ} (hQ : q ^ (1 - s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, |qIntReal q ((j : ℝ) * (1 - s) + c)| ≤ C := by
  let Q : ℝ := q ^ (1 - s)
  have hQ0 : 0 ≤ Q := (Real.rpow_pos_of_pos hq (1 - s)).le
  refine ⟨(q ^ c + 1) / |q - 1|, by positivity, fun j ↦ ?_⟩
  rw [qIntReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq1, abs_div,
    Real.rpow_add hq, mul_comm (j : ℝ) (1 - s), Real.rpow_mul hq.le, Real.rpow_natCast]
  have hQj : Q ^ j ≤ 1 := pow_le_one₀ hQ0 hQ
  have h1 : |Q ^ j * q ^ c - 1| ≤ Q ^ j * q ^ c + 1 := by
    calc |Q ^ j * q ^ c - 1| ≤ |Q ^ j * q ^ c| + |1| := abs_sub _ _
      _ = Q ^ j * q ^ c + 1 := by rw [abs_of_pos (by positivity), abs_one]
  have h2 : Q ^ j * q ^ c + 1 ≤ q ^ c + 1 := by
    have hqc : 0 ≤ q ^ c := (Real.rpow_pos_of_pos hq c).le
    nlinarith
  have hden : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
  exact div_le_div_of_nonneg_right (h1.trans h2) hden.le

private lemma qFallingRealOneSub_bound_of_one_le {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (M : ℕ) (r₀ s : ℝ) (hQ : 1 ≤ q ^ (1 - s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |qFallingRealOneSub q s ((j : ℝ) + r₀) M| ≤ C * (q ^ (1 - s)) ^ (M * j) := by
  induction M with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ M ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    obtain ⟨C₂, hC₂0, hC₂⟩ := qIntReal_linear_bound_of_one_le hq hq1 (c := (r₀ - M) * (1 - s)) hQ
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun j ↦ ?_⟩
    rw [qFallingRealOneSub_apply, Finset.prod_range_succ, ← qFallingRealOneSub_apply, abs_mul]
    have harg : (((j : ℝ) + r₀ - (M : ℝ)) * (1 - s)) = (j : ℝ) * (1 - s) + (r₀ - M) * (1 - s) := by
      ring
    rw [harg, show (M + 1) * j = M * j + j by ring, pow_add]
    calc |qFallingRealOneSub q s ((j : ℝ) + r₀) M| *
            |qIntReal q ((j : ℝ) * (1 - s) + (r₀ - M) * (1 - s))|
        ≤ (C₁ * (q ^ (1 - s)) ^ (M * j)) * (C₂ * (q ^ (1 - s)) ^ j) :=
          mul_le_mul (hC₁ j) (hC₂ j) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma wordOmegaReal_bound_of_one_le (r_vec s_vec : ℕ → ℕ) (n : ℕ) {q s : ℝ}
    (hq : 0 < q) (hq1 : q ≠ 1) (hQ : 1 ≤ q ^ (1 - s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |wordOmegaReal r_vec s_vec n q s (j : ℝ)| ≤
        C * (q ^ (1 - s)) ^ ((∑ i ∈ Finset.range n, s_vec i) * j) := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    let r₀ : ℝ := -(∑ i ∈ Finset.range n, (s_vec i : ℝ)) +
      (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s)
    obtain ⟨C₂, hC₂0, hC₂⟩ := qFallingRealOneSub_bound_of_one_le hq hq1 (s_vec n) r₀ s hQ
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun j ↦ ?_⟩
    rw [wordOmegaReal_apply, Finset.prod_range_succ, ← wordOmegaReal_apply, abs_mul,
      Finset.sum_range_succ, add_mul, pow_add]
    have hr : (j : ℝ) - ∑ i ∈ Finset.range n, (s_vec i : ℝ) +
        (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s) = (j : ℝ) + r₀ := by
      dsimp only [r₀]; ring
    rw [hr]
    calc |wordOmegaReal r_vec s_vec n q s (j : ℝ)| *
            |qFallingRealOneSub q s ((j : ℝ) + r₀) (s_vec n)|
        ≤ (C₁ * (q ^ (1 - s)) ^ ((∑ i ∈ Finset.range n, s_vec i) * j)) *
            (C₂ * (q ^ (1 - s)) ^ (s_vec n * j)) :=
          mul_le_mul (hC₁ j) (hC₂ j) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma qFallingRealOneSub_bound_of_le_one {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (M : ℕ) (r₀ s : ℝ) (hQ : q ^ (1 - s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, |qFallingRealOneSub q s ((j : ℝ) + r₀) M| ≤ C := by
  induction M with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ M ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    obtain ⟨C₂, hC₂0, hC₂⟩ := qIntReal_linear_bound_of_le_one hq hq1 (c := (r₀ - M) * (1 - s)) hQ
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun j ↦ ?_⟩
    rw [qFallingRealOneSub_apply, Finset.prod_range_succ, ← qFallingRealOneSub_apply, abs_mul]
    have harg : (((j : ℝ) + r₀ - (M : ℝ)) * (1 - s)) = (j : ℝ) * (1 - s) + (r₀ - M) * (1 - s) := by
      ring
    rw [harg]
    exact mul_le_mul (hC₁ j) (hC₂ j) (abs_nonneg _) hC₁0

private lemma wordOmegaReal_bound_of_le_one (r_vec s_vec : ℕ → ℕ) (n : ℕ) {q s : ℝ}
    (hq : 0 < q) (hq1 : q ≠ 1) (hQ : q ^ (1 - s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, |wordOmegaReal r_vec s_vec n q s (j : ℝ)| ≤ C := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun j ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    let r₀ : ℝ := -(∑ i ∈ Finset.range n, (s_vec i : ℝ)) +
      (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s)
    obtain ⟨C₂, hC₂0, hC₂⟩ := qFallingRealOneSub_bound_of_le_one hq hq1 (s_vec n) r₀ s hQ
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun j ↦ ?_⟩
    rw [wordOmegaReal_apply, Finset.prod_range_succ, ← wordOmegaReal_apply, abs_mul]
    have hr : (j : ℝ) - ∑ i ∈ Finset.range n, (s_vec i : ℝ) +
        (∑ i ∈ Finset.range n, (r_vec i : ℝ)) / (1 - s) = (j : ℝ) + r₀ := by
      dsimp only [r₀]; ring
    rw [hr]
    exact mul_le_mul (hC₁ j) (hC₂ j) (abs_nonneg _) hC₁0

private lemma qFactorial_ge_pow_choose {Q : ℝ} (hQ : 1 ≤ Q) (k : ℕ) :
    Q ^ (k.choose 2) ≤ QAnalogue.qFactorial Q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hqint : Q ^ k ≤ QAnalogue.qInt Q (k + 1) := by
      rw [QAnalogue.qInt_def, Finset.sum_range_succ]
      have h0 : 0 ≤ ∑ i ∈ Finset.range k, Q ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans hQ) i
      linarith
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [QAnalogue.qFactorial_succ, hchoose, pow_add]
    exact mul_le_mul ih hqint (pow_nonneg (zero_le_one.trans hQ) k)
      (by linarith [one_le_qFactorial_of_nonneg (zero_le_one.trans hQ) k])

/-- Norm summability of `dobSecondTermReal` across all three `q^{1 - s}` regimes when `0 < q`,
`s ≠ 1`, `h ≠ 0`, and `DobSecondConverges s h q x`. -/
theorem summable_norm_dobSecondTermReal (r_vec s_vec : ℕ → ℕ) (n : ℕ) {s h q : ℝ}
    (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0) (x : ℝ) (hconv : DobSecondConverges s h q x) :
    Summable fun j : ℕ ↦ ‖dobSecondTermReal r_vec s_vec n s h q x j‖ := by
  let S : ℕ := ∑ i ∈ Finset.range n, s_vec i
  let Q : ℝ := q ^ (1 - s)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq (1 - s)
  have h1s : qIntReal q (1 - s) ≠ 0 := qIntReal_ne_zero_of_pos hq (sub_ne_zero.mpr hs1.symm)
  have hA_pos : 0 < |h * qIntReal q (1 - s)| := abs_pos.mpr (mul_ne_zero hh h1s)
  let y : ℝ := |x| / |h * qIntReal q (1 - s)|
  have hy_nonneg : 0 ≤ y := div_nonneg (abs_nonneg x) hA_pos.le
  have hnorm_eq : ∀ j : ℕ, ‖dobSecondTermReal r_vec s_vec n s h q x j‖ =
      |wordOmegaReal r_vec s_vec n q s (j : ℝ)| * (y ^ j / QAnalogue.qFactorial Q j) := by
    intro j
    have hfac_pos : 0 < QAnalogue.qFactorial Q j :=
      lt_of_lt_of_le zero_lt_one (one_le_qFactorial_of_nonneg hQ_pos.le j)
    dsimp only [y]
    rw [Real.norm_eq_abs, dobSecondTermReal_apply,
      realQFactorialOneSub_eq_rpow_mul_qFactorial hq s j]
    simp only [abs_mul, abs_div, abs_pow]
    rw [abs_of_pos (show 0 < QAnalogue.qFactorial (q ^ (1 - s)) j from hfac_pos),
      show QAnalogue.qFactorial (q ^ (1 - s)) j = QAnalogue.qFactorial Q j from rfl,
      div_pow, mul_pow]
    have hA_pow : |h| ^ j * |qIntReal q (1 - s)| ^ j ≠ 0 := by positivity
    have hfac_ne : QAnalogue.qFactorial Q j ≠ 0 := hfac_pos.ne'
    field_simp [hA_pow, hfac_ne]
  simp_rw [hnorm_eq]
  rcases lt_trichotomy Q 1 with hQ_lt | hQ_eq | hQ_gt
  · have hq1 : q ≠ 1 := by
      intro hq1
      subst hq1
      simp [Q] at hQ_lt
    obtain ⟨C, hC0, hC⟩ := wordOmegaReal_bound_of_le_one r_vec s_vec n hq hq1 hQ_lt.le
    let a : ℕ → ℝ := fun j ↦ y ^ j / QAnalogue.qFactorial Q j
    have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by
      have hfac := one_le_qFactorial_of_nonneg hQ_pos.le j
      dsimp only [a]
      positivity
    have hle : ∀ j : ℕ, |wordOmegaReal r_vec s_vec n q s (j : ℝ)| * a j ≤ C * a j := fun j ↦
      mul_le_mul_of_nonneg_right (hC j) (ha_nonneg j)
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (abs_nonneg _) (ha_nonneg j)) hle ?_
    refine Summable.mul_left _ ?_
    have hx_lt := (dobSecondConverges_iff s h q x).mp hconv hQ_lt
    have h1Q_pos : 0 < 1 - Q := sub_pos.mpr hQ_lt
    let ρ : ℝ := y * (1 - Q)
    have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_lt : ρ < 1 := by
      dsimp only [ρ, y]
      rw [div_mul_eq_mul_div, div_lt_one hA_pos]
      exact (lt_div_iff₀ h1Q_pos).mp hx_lt
    let r : ℝ := (1 + ρ) / 2
    have hr_pos : 0 ≤ r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hdiff_pos : 0 < r - ρ := by dsimp only [r]; linarith
    have htend : Filter.Tendsto (fun j : ℕ ↦ r * Q * Q ^ j) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hQ_pos.le hQ_lt).const_mul (r * Q)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hdiff_pos))
    refine summable_of_ratio_eventually_le ha_nonneg hr_pos hr_lt (N := N) fun j hj ↦ ?_
    have hqint_pos : 0 < QAnalogue.qInt Q (j + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_qInt_of_nonneg hQ_pos.le j)
    have hstep : a (j + 1) = (y / QAnalogue.qInt Q (j + 1)) * a j := by
      dsimp only [a]
      rw [QAnalogue.qFactorial_succ, pow_succ]
      ring
    have hratio_le : y / QAnalogue.qInt Q (j + 1) ≤ r := by
      have hqint_eq : (1 - Q) * QAnalogue.qInt Q (j + 1) = 1 - Q ^ (j + 1) :=
        QAnalogue.one_sub_mul_qInt Q (j + 1)
      rw [div_le_iff₀ hqint_pos]
      have hmul_iff : y ≤ r * QAnalogue.qInt Q (j + 1) ↔
          (1 - Q) * y ≤ r * ((1 - Q) * QAnalogue.qInt Q (j + 1)) := by
        rw [mul_left_comm r (1 - Q)]
        exact (mul_le_mul_iff_right₀ h1Q_pos).symm
      rw [hmul_iff, hqint_eq, pow_succ']
      have hN' : r * Q * Q ^ j < r - ρ := hN j hj
      dsimp only [ρ] at hN'
      linarith
    rw [hstep]
    exact mul_le_mul_of_nonneg_right hratio_le (ha_nonneg j)
  · have hq1 : q = 1 := by
      by_contra hne
      have := (rpow_eq_one_iff_of_pos_ne_one hq hne).mp hQ_eq
      exact hs1 (by linarith)
    subst hq1
    have hQ1 : Q = 1 := by simp [Q]
    simp_rw [hQ1, QAnalogue.qFactorial_one_left]
    obtain ⟨C, hC0, hC⟩ := wordOmegaReal_bound_one r_vec s_vec n s
    have hle : ∀ j : ℕ, |wordOmegaReal r_vec s_vec n 1 s (j : ℝ)| *
          (y ^ j / (Nat.factorial j : ℝ)) ≤
        C * ∑ d ∈ Finset.range (S + 1), (S.choose d : ℝ) * ((j : ℝ) ^ d *
          (y ^ j / (Nat.factorial j : ℝ))) := by
      intro j
      have hadd : ((j : ℝ) + 1) ^ S =
          ∑ d ∈ Finset.range (S + 1), (S.choose d : ℝ) * (j : ℝ) ^ d := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [mul_comm]
      have h1 : |wordOmegaReal r_vec s_vec n 1 s (j : ℝ)| * (y ^ j / (Nat.factorial j : ℝ)) ≤
          C * ((j : ℝ) + 1) ^ S * (y ^ j / (Nat.factorial j : ℝ)) :=
        mul_le_mul_of_nonneg_right (hC j) (by positivity)
      rw [hadd, Finset.mul_sum, Finset.sum_mul] at h1
      rw [Finset.mul_sum]
      refine h1.trans_eq (Finset.sum_congr rfl fun d _ ↦ ?_)
      ring
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) hle ?_
    refine Summable.mul_left _ (summable_sum fun d _ ↦ ?_)
    exact (summable_pow_mul_pow_div_factorial d y).mul_left _
  · have hq1 : q ≠ 1 := by
      intro hq1
      subst hq1
      simp [Q] at hQ_gt
    obtain ⟨C, hC0, hC⟩ := wordOmegaReal_bound_of_one_le r_vec s_vec n hq hq1 hQ_gt.le
    let b : ℕ → ℝ := fun j ↦ Q ^ (S * j) * y ^ j / Q ^ (j.choose 2)
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by dsimp only [b]; positivity
    have hle : ∀ j : ℕ, |wordOmegaReal r_vec s_vec n q s (j : ℝ)| *
          (y ^ j / QAnalogue.qFactorial Q j) ≤ C * b j := by
      intro j
      have hfac_pos : 0 < QAnalogue.qFactorial Q j :=
        lt_of_lt_of_le zero_lt_one (one_le_qFactorial_of_nonneg hQ_pos.le j)
      have hfac_ge : Q ^ (j.choose 2) ≤ QAnalogue.qFactorial Q j :=
        qFactorial_ge_pow_choose hQ_gt.le j
      have hinv_le : (QAnalogue.qFactorial Q j)⁻¹ ≤ (Q ^ (j.choose 2))⁻¹ :=
        inv_anti₀ (pow_pos hQ_pos _) hfac_ge
      calc |wordOmegaReal r_vec s_vec n q s (j : ℝ)| * (y ^ j / QAnalogue.qFactorial Q j)
          ≤ (C * Q ^ (S * j)) * (y ^ j / QAnalogue.qFactorial Q j) :=
            mul_le_mul_of_nonneg_right (hC j)
              (div_nonneg (pow_nonneg hy_nonneg j) hfac_pos.le)
        _ = (C * Q ^ (S * j) * y ^ j) * (QAnalogue.qFactorial Q j)⁻¹ := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ (C * Q ^ (S * j) * y ^ j) * (Q ^ (j.choose 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = C * b j := by dsimp only [b, div_eq_mul_inv]; ring
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (abs_nonneg _)
      (div_nonneg (pow_nonneg hy_nonneg j)
        (lt_of_lt_of_le zero_lt_one (one_le_qFactorial_of_nonneg hQ_pos.le j)).le)) hle
      (Summable.mul_left _ ?_)
    have htend : Filter.Tendsto (fun j : ℕ ↦ Q ^ j) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hQ_gt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (2 * (Q ^ S * y)))
    refine summable_of_ratio_eventually_le hb_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (N := N) fun j hj ↦ ?_
    have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hstep : b (j + 1) = (Q ^ S * y / Q ^ j) * b j := by
      dsimp only [b]
      rw [hchoose, mul_add, mul_one, pow_add Q (S * j) S, pow_add Q (j.choose 2) j, pow_succ y j]
      have hQ0 : Q ^ (j.choose 2) ≠ 0 := (pow_pos hQ_pos _).ne'
      have hQj0 : Q ^ j ≠ 0 := (pow_pos hQ_pos _).ne'
      field_simp [hQ0, hQj0]
    have hratio : Q ^ S * y / Q ^ j ≤ 1 / 2 := by
      have hQj_pos : 0 < Q ^ j := pow_pos hQ_pos j
      rw [div_le_iff₀ hQj_pos]
      linarith [hN j hj]
    rw [hstep]
    exact mul_le_mul_of_nonneg_right hratio (hb_nonneg j)

/-- Denominator-cleared explicit alternating-sum formula for `realWordGenQStirling` over `ℝ`
when `s ≠ 1` and `0 < q`, proved by $Q$-difference inversion of
`realWordOmega_eq_sum_realWordGenQStirling`. -/
theorem realQFactorialOneSub_mul_realWordGenQStirling_eq_sum (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    {s : ℝ} (hs1 : s ≠ 1) (h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realQFactorialOneSub q s k * realWordGenQStirling r_vec s_vec n s h q k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) *
            q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
            QAnalogue.qBinom (q ^ (1 - s)) k j *
            wordOmegaReal r_vec s_vec n q s (j : ℝ) := by
  let S : ℕ := ∑ i ∈ Finset.range n, s_vec i
  let Q : ℝ := q ^ (1 - s)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq (1 - s)
  let Qᵤ : ℝˣ := Units.mk0 Q hQ_pos.ne'
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let c : ℕ → ℝ := fun m ↦
    if m ≤ S then realWordGenQStirling r_vec s_vec n s 1 q m * qIntReal q (1 - s) ^ m else 0
  have hP : ∀ x : ℕ, wordOmegaReal r_vec s_vec n q s (x : ℝ) =
      ∑ m ∈ Finset.range (max S k + 1),
        c m * ∏ i ∈ Finset.range m, QAnalogue.signedQInt Qᵤ ((x : ℤ) - i) := by
    intro x
    have hwo := realWordOmega_eq_sum_realWordGenQStirling r_vec s_vec n s (1 : ℝ) hq (x : ℝ)
    simp only [one_pow, one_mul] at hwo
    have hLHS : wordOmegaReal r_vec s_vec n q s (x : ℝ) =
        ∏ t ∈ Finset.range n, ∏ m ∈ Finset.range (s_vec t),
          qIntReal q (((x : ℝ) - ∑ i ∈ Finset.range t, (s_vec i : ℝ) - (m : ℝ)) * (1 - s) +
            ∑ i ∈ Finset.range t, (r_vec i : ℝ)) := by
      rw [wordOmegaReal_apply]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [qFallingRealOneSub_apply]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      congr 1
      field_simp [h1s]
      ring
    rw [hLHS, hwo]
    have hsub : (∑ m ∈ Finset.range (S + 1),
          realWordGenQStirling r_vec s_vec n s 1 q m *
            ∏ i ∈ Finset.range m, qIntReal q (((x : ℝ) - (i : ℝ)) * (1 - s))) =
        ∑ m ∈ Finset.range (max S k + 1),
          c m * ∏ i ∈ Finset.range m, QAnalogue.signedQInt Qᵤ ((x : ℤ) - i) := by
      have hsub1 : (∑ m ∈ Finset.range (S + 1),
            realWordGenQStirling r_vec s_vec n s 1 q m *
              ∏ i ∈ Finset.range m, qIntReal q (((x : ℝ) - (i : ℝ)) * (1 - s))) =
          ∑ m ∈ Finset.range (max S k + 1),
            (if m ≤ S then realWordGenQStirling r_vec s_vec n s 1 q m else 0) *
              ∏ i ∈ Finset.range m, qIntReal q (((x : ℝ) - (i : ℝ)) * (1 - s)) := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left S k)))]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmS : m ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          simp [hmS]
        · intro m _ hnot
          have hmS : ¬ m ≤ S := fun hm ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
          simp [hmS]
      rw [hsub1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hprod : (∏ i ∈ Finset.range m, qIntReal q (((x : ℝ) - (i : ℝ)) * (1 - s))) =
          qIntReal q (1 - s) ^ m *
            ∏ i ∈ Finset.range m, QAnalogue.signedQInt Qᵤ ((x : ℤ) - i) := by
        calc (∏ i ∈ Finset.range m, qIntReal q (((x : ℝ) - (i : ℝ)) * (1 - s)))
            = ∏ i ∈ Finset.range m,
                (qIntReal q (1 - s) * QAnalogue.signedQInt Qᵤ ((x : ℤ) - i)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hmul : ((x : ℝ) - (i : ℝ)) * (1 - s) = (1 - s) * (((x : ℤ) - i : ℤ) : ℝ) := by
                push_cast; ring
              rw [hmul, qIntReal_mul hq (1 - s), qIntReal_zpow hQ_pos ((x : ℤ) - i)]
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hprod]
      dsimp only [c]
      split_ifs <;> ring
    exact hsub
  have hinv := qFactorial_mul_coeff_of_falling_sum Qᵤ (max S k)
    (fun x : ℕ ↦ wordOmegaReal r_vec s_vec n q s (x : ℝ)) c hP (le_max_right S k)
  have hrhs_eq : (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (Qᵤ : ℝ) ^ ((k - j).choose 2) *
          QAnalogue.qBinom (Qᵤ : ℝ) k j * wordOmegaReal r_vec s_vec n q s (j : ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
          QAnalogue.qBinom (q ^ (1 - s)) k j * wordOmegaReal r_vec s_vec n q s (j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (Qᵤ : ℝ) ^ ((k - j).choose 2) = q ^ (((k - j).choose 2 : ℝ) * (1 - s)) := by
      dsimp only [Qᵤ, Q]
      rw [Units.val_mk0, mul_comm, Real.rpow_mul hq.le, Real.rpow_natCast]
    rw [hpow]
    rfl
  rw [hrhs_eq] at hinv
  rcases le_or_gt k S with hkS | hSk
  · have hck : c k = realWordGenQStirling r_vec s_vec n s 1 q k * qIntReal q (1 - s) ^ k := by
      simp [c, hkS]
    rw [hck] at hinv
    rw [realWordGenQStirling_eq_pow_mul_one r_vec s_vec n s h hq k,
      realQFactorialOneSub_eq_rpow_mul_qFactorial hq s k]
    change (qIntReal q (1 - s) ^ k * QAnalogue.qFactorial (Qᵤ : ℝ) k) *
        (h ^ (S - k) * realWordGenQStirling r_vec s_vec n s 1 q k) = h ^ (S - k) * _
    rw [← hinv]
    ring
  · have hck : c k = 0 := by simp [c, not_le_of_gt hSk]
    rw [hck, mul_zero] at hinv
    rw [realWordGenQStirling_eq_zero_of_gt r_vec s_vec n s h q hSk, mul_zero, ← hinv, mul_zero]

private lemma qBinom_mul_realQFactorialOneSub {q : ℝ} (hq : 0 < q) (s : ℝ)
    {k j : ℕ} (hj : j ≤ k) :
    QAnalogue.qBinom (q ^ (1 - s)) k j *
        (realQFactorialOneSub q s j * realQFactorialOneSub q s (k - j)) =
      realQFactorialOneSub q s k := by
  have hmul := QAnalogue.qBinom_mul_qFactorial (q ^ (1 - s)) hj
  have h1 := congrArg (fun r : ℝ ↦ qIntReal q (1 - s) ^ k * r) hmul
  rw [← realQFactorialOneSub_eq_rpow_mul_qFactorial hq s k] at h1
  calc QAnalogue.qBinom (q ^ (1 - s)) k j *
          (realQFactorialOneSub q s j * realQFactorialOneSub q s (k - j))
      = QAnalogue.qBinom (q ^ (1 - s)) k j *
          ((qIntReal q (1 - s) ^ j * QAnalogue.qFactorial (q ^ (1 - s)) j) *
            (qIntReal q (1 - s) ^ (k - j) * QAnalogue.qFactorial (q ^ (1 - s)) (k - j))) := by
          rw [realQFactorialOneSub_eq_rpow_mul_qFactorial hq s j,
            realQFactorialOneSub_eq_rpow_mul_qFactorial hq s (k - j)]
    _ = qIntReal q (1 - s) ^ (j + (k - j)) *
          (QAnalogue.qBinom (q ^ (1 - s)) k j *
            (QAnalogue.qFactorial (q ^ (1 - s)) j *
              QAnalogue.qFactorial (q ^ (1 - s)) (k - j))) := by
          rw [pow_add]; ring
    _ = realQFactorialOneSub q s k := by rw [Nat.add_sub_cancel' hj, h1]

/-- Analytic Cauchy-product Dobinsky identity over `ℝ` for general real parameter `s ≠ 1`,
`0 < q`, `h ≠ 0`, and convergence bounds `DobFirstConverges s h q x` and
`DobSecondConverges s h q x`. -/
theorem tsum_dobFirstTermReal_mul_dobSecondTermReal (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    {s h q : ℝ} (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0) (x : ℝ)
    (hconv1 : DobFirstConverges s h q x) (hconv2 : DobSecondConverges s h q x) :
    (∑' j : ℕ, dobFirstTermReal (∑ i ∈ Finset.range n, s_vec i) s h q x j) *
        (∑' j : ℕ, dobSecondTermReal r_vec s_vec n s h q x j) =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        realWordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  let S : ℕ := ∑ i ∈ Finset.range n, s_vec i
  have ha_norm : Summable fun j : ℕ ↦ ‖dobFirstTermReal S s h q x j‖ :=
    summable_norm_dobFirstTermReal S hq hs1 hh x hconv1
  have hb_norm : Summable fun j : ℕ ↦ ‖dobSecondTermReal r_vec s_vec n s h q x j‖ :=
    summable_norm_dobSecondTermReal r_vec s_vec n hq hs1 hh x hconv2
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  have hcoeff : ∀ k : ℕ,
      (∑ p ∈ Finset.antidiagonal k,
        dobFirstTermReal S s h q x p.1 * dobSecondTermReal r_vec s_vec n s h q x p.2) =
        realWordGenQStirling r_vec s_vec n s h q k * x ^ k := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
    have hsum_ref : (∑ i ∈ Finset.range (k + 1),
          dobFirstTermReal S s h q x (k + 1 - 1 - i) *
            dobSecondTermReal r_vec s_vec n s h q x (k - (k + 1 - 1 - i))) =
        ∑ j ∈ Finset.range (k + 1),
          dobFirstTermReal S s h q x (k - j) * dobSecondTermReal r_vec s_vec n s h q x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
    rw [hsum_ref]
    have hfac_ne : ∀ m : ℕ, realQFactorialOneSub q s m ≠ 0 :=
      realQFactorialOneSub_ne_zero hq hs1
    have hterm : ∀ j ∈ Finset.range (k + 1),
        dobFirstTermReal S s h q x (k - j) * dobSecondTermReal r_vec s_vec n s h q x j =
          (h ^ ((S : ℤ) - (k : ℤ)) / realQFactorialOneSub q s k * x ^ k) *
            ((-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
              QAnalogue.qBinom (q ^ (1 - s)) k j * wordOmegaReal r_vec s_vec n q s (j : ℝ)) := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_h : h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (h ^ j)⁻¹ = h ^ ((S : ℤ) - (k : ℤ)) := by
        rw [← zpow_natCast h j, ← zpow_neg, ← zpow_add₀ hh]
        congr 1
        have : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := Int.ofNat_sub hj_le
        omega
      have hpow_x : x ^ (k - j) * x ^ j = x ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
      have hbin : (realQFactorialOneSub q s (k - j) * realQFactorialOneSub q s j)⁻¹ =
          QAnalogue.qBinom (q ^ (1 - s)) k j / realQFactorialOneSub q s k := by
        have hqmul := qBinom_mul_realQFactorialOneSub hq s hj_le
        have hkj_ne := hfac_ne (k - j)
        have hj_ne := hfac_ne j
        have hk_ne := hfac_ne k
        field_simp [hk_ne, hj_ne, hkj_ne]
        rw [← hqmul]
        ring
      simp only [dobFirstTermReal_apply, dobSecondTermReal_apply]
      calc (h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (-1 : ℝ) ^ (k - j) *
              q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
              (x ^ (k - j) / realQFactorialOneSub q s (k - j))) *
            (wordOmegaReal r_vec s_vec n q s (j : ℝ) *
              (x ^ j / (h ^ j * realQFactorialOneSub q s j)))
          = (h ^ ((S : ℤ) - ((k - j : ℕ) : ℤ)) * (h ^ j)⁻¹) *
              (realQFactorialOneSub q s (k - j) * realQFactorialOneSub q s j)⁻¹ *
              (x ^ (k - j) * x ^ j) *
              ((-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
                wordOmegaReal r_vec s_vec n q s (j : ℝ)) := by
              simp only [div_eq_mul_inv]; ring
        _ = (h ^ ((S : ℤ) - (k : ℤ)) *
              (QAnalogue.qBinom (q ^ (1 - s)) k j / realQFactorialOneSub q s k)) * x ^ k *
              ((-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
                wordOmegaReal r_vec s_vec n q s (j : ℝ)) := by
              rw [hpow_h, hbin, hpow_x]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rcases le_or_gt k S with hkS | hSk
    · have hinv := realQFactorialOneSub_mul_realWordGenQStirling_eq_sum
        r_vec s_vec n hs1 h hq k
      have hpowS : h ^ ((S : ℤ) - (k : ℤ)) = h ^ (S - k) := by
        rw [← zpow_natCast h (S - k), Int.ofNat_sub hkS]
      rw [hpowS]
      change (h ^ (S - k) / realQFactorialOneSub q s k * x ^ k) * _ = _
      rw [mul_assoc, mul_comm (x ^ k), ← mul_assoc, div_mul_eq_mul_div, ← hinv]
      field_simp [hfac_ne k]
    · have hinv1 := realQFactorialOneSub_mul_realWordGenQStirling_eq_sum
        r_vec s_vec n hs1 (1 : ℝ) hq k
      rw [realWordGenQStirling_eq_zero_of_gt _ _ n s (1 : ℝ) q hSk, mul_zero, one_pow,
        one_mul] at hinv1
      rw [← hinv1, mul_zero, realWordGenQStirling_eq_zero_of_gt _ _ n s h q hSk, zero_mul]
  rw [hprod]
  simp_rw [hcoeff]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hSk : S < k := by
    by_contra! hle
    exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  rw [realWordGenQStirling_eq_zero_of_gt r_vec s_vec n s h q hSk, zero_mul]

/-- Agreement between `realWordGenQStirling` at `s : ℕ` and `wordGenQStirling` for all `k : ℕ`
when `0 < q`. -/
theorem realWordGenQStirling_natCast_eq (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : ℝ)
    {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realWordGenQStirling r_vec s_vec n (s : ℝ) h q k =
      wordGenQStirling r_vec s_vec n s h q k := by
  rcases le_or_gt k (∑ i ∈ Finset.range n, s_vec i) with hk | hk
  · rw [realWordGenQStirling_natCast_eq_rookNumber r_vec s_vec n s h hq hk,
      wordGenQStirling_eq_rookNumber r_vec s_vec n s h q hk]
  · rw [realWordGenQStirling_eq_zero_of_gt r_vec s_vec n (s : ℝ) h q hk,
      wordGenQStirling_eq_zero_of_gt r_vec s_vec n s h q hk]

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14, Eq. (31)) for
`wordGenQBellPoly` (`s : ℕ`, `s ≠ 1`, `0 < q`, `h ≠ 0`, under `DobFirstConverges` and
`DobSecondConverges`). -/
theorem wordGenQBellPoly_eq_tsum_mul_real (r_vec s_vec : ℕ → ℕ) (n : ℕ) {s : ℕ} (hs1 : s ≠ 1)
    {h q : ℝ} (hq : 0 < q) (hh : h ≠ 0) (x : ℝ)
    (hconv1 : DobFirstConverges (s : ℝ) h q x) (hconv2 : DobSecondConverges (s : ℝ) h q x) :
    wordGenQBellPoly r_vec s_vec n s h q x =
      (∑' j : ℕ, dobFirstTermReal (∑ i ∈ Finset.range n, s_vec i) (s : ℝ) h q x j) *
        (∑' j : ℕ, dobSecondTermReal r_vec s_vec n (s : ℝ) h q x j) := by
  have hs1' : (s : ℝ) ≠ 1 := by exact_mod_cast hs1
  rw [tsum_dobFirstTermReal_mul_dobSecondTermReal r_vec s_vec n hq hs1' hh x hconv1 hconv2,
    wordGenQBellPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realWordGenQStirling_natCast_eq r_vec s_vec n s h hq k]

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14, Eq. (31)) for
`wordGenQBell` (`x = 1`, `s : ℕ`, `s ≠ 1`, `0 < q`, `h ≠ 0`, under `DobFirstConverges` and
`DobSecondConverges`). -/
theorem wordGenQBell_eq_tsum_mul_real (r_vec s_vec : ℕ → ℕ) (n : ℕ) {s : ℕ} (hs1 : s ≠ 1)
    {h q : ℝ} (hq : 0 < q) (hh : h ≠ 0)
    (hconv1 : DobFirstConverges (s : ℝ) h q 1) (hconv2 : DobSecondConverges (s : ℝ) h q 1) :
    wordGenQBell r_vec s_vec n s h q =
      (∑' j : ℕ, dobFirstTermReal (∑ i ∈ Finset.range n, s_vec i) (s : ℝ) h q 1 j) *
        (∑' j : ℕ, dobSecondTermReal r_vec s_vec n (s : ℝ) h q 1 j) := by
  rw [wordGenQBell_def]
  exact wordGenQBellPoly_eq_tsum_mul_real r_vec s_vec n hs1 hq hh 1 hconv1 hconv2

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14) for
`genQBellPoly` (`s : ℕ`, `s ≠ 1`, `0 < q`, `h ≠ 0`, under `DobFirstConverges` and
`DobSecondConverges`). -/
theorem genQBellPoly_eq_tsum_mul_real {s : ℕ} (hs1 : s ≠ 1) {h q : ℝ} (hq : 0 < q) (hh : h ≠ 0)
    (n : ℕ) (x : ℝ)
    (hconv1 : DobFirstConverges (s : ℝ) h q x) (hconv2 : DobSecondConverges (s : ℝ) h q x) :
    genQBellPoly s h q n x =
      (∑' j : ℕ, dobFirstTermReal n (s : ℝ) h q x j) *
        (∑' j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) n (s : ℝ) h q x j) := by
  have hsum : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
  have h := wordGenQBellPoly_eq_tsum_mul_real (fun _ ↦ 1) (fun _ ↦ 1) n hs1 hq hh x
    hconv1 hconv2
  simpa only [wordGenQBellPoly_ones_eq, hsum] using h

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14) for
`genQBell` (`x = 1`, `s : ℕ`, `s ≠ 1`, `0 < q`, `h ≠ 0`, under `DobFirstConverges` and
`DobSecondConverges`). -/
theorem genQBell_eq_tsum_mul_real {s : ℕ} (hs1 : s ≠ 1) {h q : ℝ} (hq : 0 < q) (hh : h ≠ 0)
    (n : ℕ)
    (hconv1 : DobFirstConverges (s : ℝ) h q 1) (hconv2 : DobSecondConverges (s : ℝ) h q 1) :
    genQBell s h q n =
      (∑' j : ℕ, dobFirstTermReal n (s : ℝ) h q 1 j) *
        (∑' j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) n (s : ℝ) h q 1 j) := by
  have hsum : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
  have h := wordGenQBell_eq_tsum_mul_real (fun _ ↦ 1) (fun _ ↦ 1) n hs1 hq hh hconv1 hconv2
  simpa only [wordGenQBell_ones_eq, hsum] using h

private lemma choose_two_add_eq (j : ℕ) : j.choose 2 + j = ∑ m ∈ Finset.range j, (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Divergence counterexample for the first generalized Dobinsky series when `q^{1 - s} > 1`
(`(s, h, q, x) = (0, 1, 2, 2)`, where `DobFirstConverges` fails and terms satisfy
`‖term j‖ ≥ 1`). -/
theorem dobcor_first_series_not_summable_counterexample (S : ℕ) :
    ¬ Summable fun j : ℕ ↦ dobFirstTermReal S 0 1 2 2 j := by
  intro hsum
  have htend : Filter.Tendsto (fun j : ℕ ↦ ‖dobFirstTermReal S 0 1 2 2 j‖)
      Filter.atTop (nhds 0) :=
    by simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  have hfac_pos : 0 < realQFactorialOneSub 2 0 j := by
    rw [realQFactorialOneSub_eq_rpow_mul_qFactorial zero_lt_two 0 j]
    have h1 := one_le_qFactorial_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (0 : ℝ))) j
    simp only [sub_zero, Real.rpow_one, qIntReal_one_right, one_pow, one_mul] at h1 ⊢
    linarith
  have hfac_le : realQFactorialOneSub 2 0 j ≤ (2 : ℝ) ^ (j.choose 2 + j) := by
    rw [choose_two_add_eq, realQFactorialOneSub_eq_rpow_mul_qFactorial zero_lt_two 0 j]
    simp only [sub_zero, Real.rpow_one, qIntReal_one_right, one_pow, one_mul,
      QAnalogue.qFactorial_def]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) fun m _ ↦ ?_
    · have h1 := one_le_qInt_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
      linarith
    · rw [← Real.rpow_natCast (2 : ℝ), ← qIntReal_natCast, qIntReal_def]
      norm_num
  have hnorm_ge : 1 ≤ ‖dobFirstTermReal S 0 1 2 2 j‖ := by
    rw [dobFirstTermReal_apply, Real.norm_eq_abs]
    simp only [one_zpow, one_mul, sub_zero, mul_one, Real.rpow_natCast]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos zero_lt_two _), abs_div, abs_of_pos (pow_pos zero_lt_two _),
      abs_of_pos hfac_pos, mul_div_assoc', ← pow_add, le_div_iff₀ hfac_pos, one_mul]
    exact hfac_le
  linarith [hj j le_rfl]

/-- Divergence counterexample for the second generalized Dobinsky series when `q^{1 - s} < 1`
(`(r_vec, s_vec, n, s, h, q, x) = (fun _ ↦ 1, fun _ ↦ 1, 1, 0, 1, 1 / 2, 2)`, where
`DobSecondConverges` fails and terms satisfy `term j ≥ 1` for `j ≥ 1`). -/
theorem dobcor_second_series_not_summable_counterexample :
    ¬ Summable fun j : ℕ ↦
      dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) 1 0 1 (1 / 2 : ℝ) 2 j := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let j : ℕ := max N 1
  have hjN : N ≤ j := le_max_left N 1
  have hj1 : 1 ≤ j := le_max_right N 1
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hfac_pos : 0 < realQFactorialOneSub (1 / 2 : ℝ) 0 j := by
    rw [realQFactorialOneSub_eq_rpow_mul_qFactorial hq 0 j]
    have h1 := one_le_qFactorial_of_nonneg
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - (0 : ℝ))) j
    simp only [sub_zero, Real.rpow_one, qIntReal_one_right, one_pow, one_mul] at h1 ⊢
    linarith
  have hfac_le : realQFactorialOneSub (1 / 2 : ℝ) 0 j ≤ (2 : ℝ) ^ j := by
    calc realQFactorialOneSub (1 / 2 : ℝ) 0 j
        = ∏ m ∈ Finset.range j, QAnalogue.qInt (1 / 2 : ℝ) (m + 1) := by
            rw [realQFactorialOneSub_eq_rpow_mul_qFactorial hq 0 j]
            simp [QAnalogue.qFactorial_def]
      _ ≤ ∏ _m ∈ Finset.range j, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (R := ℝ) (fun m _ ↦ ?_) fun m _ ↦ ?_
            · have h1 := one_le_qInt_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
              linarith
            · rw [← qIntReal_natCast, qIntReal_def, ite_eq_right_iff.mpr (by norm_num),
                Real.rpow_natCast]
              have hpos : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
              rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, div_neg, div_eq_mul_inv]
              norm_num
              linarith
      _ = (2 : ℝ) ^ j := by simp
  have homega_ge : 1 ≤ wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2 : ℝ) 0 (j : ℝ) := by
    rw [wordOmegaReal_apply, Finset.prod_range_one, qFallingRealOneSub_apply, Finset.prod_range_one]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_div, add_zero, Nat.cast_zero,
      mul_one, qIntReal_natCast, QAnalogue.qInt_def]
    obtain ⟨j', hj_eq⟩ := Nat.exists_eq_add_of_le' hj1
    rw [hj_eq, Finset.sum_range_succ']
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range j', (1 / 2 : ℝ) ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    simp only [pow_zero]
    linarith
  have hterm_ge : 1 ≤ dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) 1 0 1 (1 / 2 : ℝ) 2 j := by
    rw [dobSecondTermReal_apply]
    simp only [one_pow, one_mul]
    have hdiv_ge : 1 ≤ (2 : ℝ) ^ j / realQFactorialOneSub (1 / 2 : ℝ) 0 j :=
      (le_div_iff₀ hfac_pos).mpr (by simpa using hfac_le)
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2 : ℝ) 0 (j : ℝ) *
          ((2 : ℝ) ^ j / realQFactorialOneSub (1 / 2 : ℝ) 0 j) :=
        mul_le_mul homega_ge hdiv_ge zero_le_one (by linarith)
  linarith [hN j hjN]

/-- Counterexample showing `h ≠ 0` cannot be omitted in Eq. (31) (Corollary 14):
at `(r_vec, s_vec, n, s, h, q, x) = (fun _ ↦ 1, fun _ ↦ 1, 1, 0, 0, 1, 1)`, the polynomial equals
`1` whereas the second Dobinsky series vanishes identically (`0 ≠ 1`). -/
theorem dobcor_h_zero_counterexample :
    wordGenQBellPoly (fun _ ↦ 1) (fun _ ↦ 1) 1 0 (0 : ℝ) (1 : ℝ) (1 : ℝ) ≠
      (∑' j : ℕ, dobFirstTermReal (∑ _i ∈ Finset.range 1, (1 : ℕ)) 0 0 1 1 j) *
        (∑' j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) 1 0 0 1 1 j) := by
  have hlhs : wordGenQBellPoly (fun _ ↦ 1) (fun _ ↦ 1) 1 0 (0 : ℝ) (1 : ℝ) (1 : ℝ) = 1 := by
    rw [wordGenQBellPoly_ones_eq, genQBellPoly_def]
    simp [Finset.sum_range_succ, genQStirlingSecond_succ_zero, genQStirlingSecond_self]
  have hsecond : ∀ j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) 1 0 0 1 1 j = 0 := by
    intro j
    rw [dobSecondTermReal_apply]
    cases j with
    | zero =>
      simp [wordOmegaReal_apply, qFallingRealOneSub_apply]
    | succ j' =>
      simp [zero_pow (Nat.succ_ne_zero j')]
  simp_rw [hsecond, tsum_zero, mul_zero, hlhs]
  exact one_ne_zero

private lemma dobConverges_nat_lt_one_witness :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) < 1 ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 (1 / 2) 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 (1 / 2) 1 := by
  have hrpow : (1 / 2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) = 1 / 2 := by
    simp only [Nat.cast_zero, sub_zero, Real.rpow_one]
  refine ⟨by norm_num, by decide, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · rw [hrpow]
    norm_num
  · rw [dobFirstConverges_iff, hrpow]
    intro hlt
    linarith
  · rw [dobSecondConverges_iff, hrpow]
    intro _
    simp only [Nat.cast_zero, sub_zero, qIntReal_one_right]
    norm_num

private lemma dobConverges_nat_eq_one_witness :
    (0 : ℝ) < 1 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) = 1 ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 1 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 1 1 := by
  refine ⟨zero_lt_one, by decide, one_ne_zero, one_ne_zero, ?_,
    dobFirstConverges_one_left _ 1 1, dobSecondConverges_one_left _ 1 1⟩
  simp

private lemma dobConverges_nat_gt_one_witness :
    (0 : ℝ) < 2 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      1 < (2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 2 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 2 1 := by
  have hrpow : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) = 2 := by
    simp only [Nat.cast_zero, sub_zero, Real.rpow_one]
  refine ⟨zero_lt_two, by decide, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · rw [hrpow]
    norm_num
  · rw [dobFirstConverges_iff, hrpow]
    intro _
    simp only [Nat.cast_zero, sub_zero, qIntReal_one_right]
    norm_num
  · rw [dobSecondConverges_iff, hrpow]
    intro hlt
    linarith

private lemma dobConverges_half_lt_one_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 / 4 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) < 1 ∧
      DobFirstConverges (1 / 2) 1 (1 / 2) (1 / 4) ∧
      DobSecondConverges (1 / 2) 1 (1 / 2) (1 / 4) := by
  have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hr_lt : (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) < 1 := by
    rw [hsub]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, one_ne_zero, by norm_num, hr_lt, ?_, ?_⟩
  · rw [dobFirstConverges_iff]
    intro hlt
    linarith
  · rw [dobSecondConverges_iff]
    intro _
    set r : ℝ := (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ))
    have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
    have hqint : qIntReal (1 / 2) (1 - (1 / 2 : ℝ)) = 2 * (1 - r) := by
      rw [qIntReal_def, ite_eq_right_iff.mpr (by norm_num)]
      dsimp only [r]
      ring
    rw [hqint, one_mul, abs_of_pos (mul_pos zero_lt_two hr1), mul_div_cancel_right₀ _ hr1.ne']
    norm_num

private lemma dobConverges_half_eq_one_witness :
    (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 ∧
      DobFirstConverges (1 / 2) 1 1 1 ∧
      DobSecondConverges (1 / 2) 1 1 1 :=
  ⟨zero_lt_one, by norm_num, one_ne_zero, one_ne_zero, Real.one_rpow _,
    dobFirstConverges_one_left (1 / 2) 1 1, dobSecondConverges_one_left (1 / 2) 1 1⟩

private lemma dobConverges_half_gt_one_witness :
    (0 : ℝ) < 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      1 < (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      DobFirstConverges (1 / 2) 1 2 1 ∧
      DobSecondConverges (1 / 2) 1 2 1 := by
  have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hr_gt : 1 < (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [hsub, Real.one_lt_rpow_iff_of_pos zero_lt_two]
    exact Or.inl ⟨by norm_num, by norm_num⟩
  refine ⟨zero_lt_two, by norm_num, one_ne_zero, one_ne_zero, hr_gt, ?_, ?_⟩
  · rw [dobFirstConverges_iff]
    intro _
    set r : ℝ := (2 : ℝ) ^ (1 - (1 / 2 : ℝ))
    have hr1 : 0 < r - 1 := sub_pos.mpr hr_gt
    have hqint : qIntReal 2 (1 - (1 / 2 : ℝ)) = r - 1 := by
      rw [qIntReal_def, ite_eq_right_iff.mpr (by norm_num)]
      dsimp only [r]
      ring
    rw [hqint, one_mul, abs_of_pos hr1, mul_div_cancel_left₀ _ hr1.ne', abs_one]
    exact hr_gt
  · rw [dobSecondConverges_iff]
    intro hlt
    linarith

/-- Non-vacuity joint-hypothesis witness across all three $q^{1 - s}$ convergence regimes
(`q^{1 - s} < 1`, `q^{1 - s} = 1`, and `q^{1 - s} > 1`) for both natural `s = 0` (`x = 1`) and
non-integer `s = 1 / 2` (`x = 1 / 4` when `q = 1 / 2`, and `x = 1` when `q = 1` or `q = 2`).
Simultaneously satisfies the hypotheses of `tsum_dobFirstTermReal_mul_dobSecondTermReal`,
`wordGenQBellPoly_eq_tsum_mul_real`, `wordGenQBell_eq_tsum_mul_real`,
`genQBellPoly_eq_tsum_mul_real`, `genQBell_eq_tsum_mul_real`, and their real-parameter
`RealBellExtension` counterparts. -/
theorem dobinsky_converges_nonempty_witness :
    ((0 : ℝ) < 1 / 2 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) < 1 ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 (1 / 2) 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 (1 / 2) 1) ∧
    ((0 : ℝ) < 1 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) = 1 ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 1 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 1 1) ∧
    ((0 : ℝ) < 2 ∧ (0 : ℕ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      1 < (2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) ∧
      DobFirstConverges ((0 : ℕ) : ℝ) 1 2 1 ∧
      DobSecondConverges ((0 : ℕ) : ℝ) 1 2 1) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 / 4 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) < 1 ∧
      DobFirstConverges (1 / 2) 1 (1 / 2) (1 / 4) ∧
      DobSecondConverges (1 / 2) 1 (1 / 2) (1 / 4)) ∧
    ((0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 ∧
      DobFirstConverges (1 / 2) 1 1 1 ∧
      DobSecondConverges (1 / 2) 1 1 1) ∧
    ((0 : ℝ) < 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      1 < (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      DobFirstConverges (1 / 2) 1 2 1 ∧
      DobSecondConverges (1 / 2) 1 2 1) :=
  ⟨dobConverges_nat_lt_one_witness, dobConverges_nat_eq_one_witness,
    dobConverges_nat_gt_one_witness,
    dobConverges_half_lt_one_witness, dobConverges_half_eq_one_witness,
    dobConverges_half_gt_one_witness⟩

end GeneralizedDobinsky

end Papers.arxiv_1407_3343

end
