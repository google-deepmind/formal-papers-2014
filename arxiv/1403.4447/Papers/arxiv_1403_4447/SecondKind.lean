module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Jong Jin Seo, "A
   note on q-analogue of Boole polynomials", arXiv:1403.4447v1, https://arxiv.org/abs/1403.4447.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_4447.FirstKind

/-!
# $q$-Boole Polynomials of the Second Kind, Binomial Inversion, and Witnesses

This module completes the formalization of Section 2 (`main.tex:341-409`) of Dae San Kim,
Taekyun Kim, and Jong Jin Seo, *A note on $q$-analogue of Boole polynomials* (`arXiv:1403.4447v1`):

1. **Reflection and generating series of the second kind (2.28)–(2.35)** (`main.tex:341-396`):
   - `higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg`: Equation (2.35),
     $\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = Bl_{n,q}^{(k)}(x \mid -\lambda)$.
   - `qBoolePolySecond_eq_qBoolePoly_neg` and `qBooleNumberSecond_eq_qBooleNumber_neg`.
   - `higherOrderQBooleSecondSeries` and `qBooleSecondSeries`, together with generating function
     equations (2.30) and (2.34) (`qBooleDenomSeries_neg_mul_qBooleSecondSeries`,
     `qBooleDenomSeries_neg_pow_mul_higherOrderQBooleSecondSeries`,
     `higherOrderQBooleSecondSeries_eq_higherOrderQBooleSeries_neg`) and the analytic $p$-adic
     integral identity `fermionicQIntegral_qPow_one_add_neg_affine`.
2. **Theorem 2.9 and higher-order Stirling expansion** (`main.tex:347-385`):
   - `qEulerPoly_neg_div_eq_sum_qBoolePolySecond_stirlingSecond` (Theorem 2.9, part 1).
   - `qBoolePolySecond_eq_sum_signedStirlingFirst_qEulerPoly` (Equation (2.29) and Theorem 2.9,
     part 2).
   - `mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst` (sharp corrected form of the
     unnumbered display equation at `main.tex:384`, restoring the order superscript $(k)$ on
     $E_{l,q}^{(k)}(-x / \lambda)$) and
     `not_mul_higherOrderQBoolePolySecond_eq_sum_qEulerPoly_of_k_eq_two` (counterexample to the
     literal display equation without $(k)$ at $k = 2$).
3. **Closing upper-negation and Chu-Vandermonde identities** (`main.tex:398-409`):
   - `neg_one_pow_mul_qBoolePoly_div_factorial_eq` and
     `neg_one_pow_mul_qInt_two_mul_qBoolePoly_div_factorial_eq` (`main.tex:398-404`).
   - `neg_one_pow_mul_qBoolePolySecond_div_factorial_eq` and
     `neg_one_pow_mul_qInt_two_mul_qBoolePolySecond_div_factorial_eq` (sharp corrected form of
     `main.tex:406-409`, with $Bl_{m,q}(-x \mid \lambda)$ on the right-hand side) and
     `not_neg_one_pow_mul_qBoolePolySecond_eq_sum_qBoolePolySecond` (counterexample to the literal
     printed right-hand side with $\widehat{Bl}_{m,q}(-x \mid \lambda)$ in `main.tex:408`).
4. **Closed-form low-degree evaluations and concrete $\mathbb{Q}_3$ non-vacuity witnesses**:
   - Explicit formulas for $E_{0,q}(x)$, $E_{1,q}(x)$, $E_{1,q}^{(2)}(0)$,
     $Bl_{0,q}^{(k)}(x \mid \lambda)$, $Bl_{1,q}(x \mid \lambda)$, and
     $\widehat{Bl}_{1,q}(x \mid \lambda)$.
   - Concrete evaluation and joint-hypothesis witnesses over $\mathbb{Q}_3$ at $q = 4 = 1 + 3$
     (`concrete_qBoole_eval_padic_three`, `joint_hypotheses_witness_padic_three`).
-/

public section

namespace Papers.arxiv_1403_4447

open scoped Nat Topology PowerSeries
open Filter Polynomial

/-! ### 1. Reflection identity (2.35), generating series (2.30) & (2.34), and Theorem 2.9 -/

section SecondKindIdentities

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (2.35)** (`main.tex:395`): for $n \ge 0$ and $k \in \mathbb{N}$,
$\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = Bl_{n,q}^{(k)}(x \mid -\lambda)$. -/
theorem higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) (n : ℕ) :
    higherOrderQBoolePolySecond hp2 hq k x lam n =
      higherOrderQBoolePoly hp2 hq k x (-lam) n := by
  rw [higherOrderQBoolePolySecond_def, higherOrderQBoolePoly_def]
  congr 2
  ext xs
  simp only [descPochhammerComp_apply, multiAffinePadicMap_apply, neg_mul,
    Finset.sum_neg_distrib]
  rfl

/-- Order-$1$ specialization of **Equation (2.35)** (`main.tex:395`):
$\widehat{Bl}_{n,q}(x \mid \lambda) = Bl_{n,q}(x \mid -\lambda)$. -/
theorem qBoolePolySecond_eq_qBoolePoly_neg (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) :
    qBoolePolySecond hp2 hq x lam n = qBoolePoly hp2 hq x (-lam) n := by
  rw [← higherOrderQBoolePolySecond_one,
    higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg, higherOrderQBoolePoly_one]

/-- Reflection identity for $q$-Boole numbers of the second kind:
$\widehat{Bl}_{n,q}(\lambda) = Bl_{n,q}(-\lambda)$. -/
theorem qBooleNumberSecond_eq_qBooleNumber_neg (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (lam : K) (n : ℕ) :
    qBooleNumberSecond hp2 hq lam n = qBooleNumber hp2 hq (-lam) n := by
  rw [qBooleNumberSecond_def, qBoolePolySecond_eq_qBoolePoly_neg, qBooleNumber_def]

/-- Exponential generating series $\sum_{n=0}^\infty \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda)
\frac{X^n}{n!} \in K\llbracket X \rrbracket$ of the higher-order $q$-Boole polynomials of the
second kind from equation (2.34) (`main.tex:388`). -/
noncomputable def higherOrderQBooleSecondSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * higherOrderQBoolePolySecond hp2 hq k x lam n

/-- Definitional unfolding of `higherOrderQBooleSecondSeries`. -/
theorem higherOrderQBooleSecondSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) :
    higherOrderQBooleSecondSeries hp2 hq k x lam =
      PowerSeries.mk fun n ↦
        (n.factorial : K)⁻¹ * higherOrderQBoolePolySecond hp2 hq k x lam n := by rfl

/-- Degree-$n$ coefficient of `higherOrderQBooleSecondSeries`. -/
@[simp] theorem coeff_higherOrderQBooleSecondSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) :
    PowerSeries.coeff n (higherOrderQBooleSecondSeries hp2 hq k x lam) =
      (n.factorial : K)⁻¹ * higherOrderQBoolePolySecond hp2 hq k x lam n := by
  rw [higherOrderQBooleSecondSeries_def, PowerSeries.coeff_mk]

/-- Exponential generating series $\sum_{n=0}^\infty \widehat{Bl}_{n,q}(x \mid \lambda)
\frac{X^n}{n!} \in K\llbracket X \rrbracket$ of the $q$-Boole polynomials of the second kind from
equation (2.30) (`main.tex:353`). -/
noncomputable def qBooleSecondSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) : K⟦X⟧ :=
  higherOrderQBooleSecondSeries hp2 hq 1 x lam

/-- Definitional unfolding of `qBooleSecondSeries`. -/
theorem qBooleSecondSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) :
    qBooleSecondSeries hp2 hq x lam = higherOrderQBooleSecondSeries hp2 hq 1 x lam := by rfl

/-- Degree-$n$ coefficient of `qBooleSecondSeries`. -/
@[simp] theorem coeff_qBooleSecondSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) :
    PowerSeries.coeff n (qBooleSecondSeries hp2 hq x lam) =
      (n.factorial : K)⁻¹ * qBoolePolySecond hp2 hq x lam n := by
  rw [qBooleSecondSeries_def, coeff_higherOrderQBooleSecondSeries,
    higherOrderQBoolePolySecond_one]

/-- **Equation (2.34) generating series reflection** (`main.tex:388-392`):
$\sum_{n=0}^\infty \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) \frac{X^n}{n!} =
\sum_{n=0}^\infty Bl_{n,q}^{(k)}(x \mid -\lambda) \frac{X^n}{n!}$ in $K\llbracket X \rrbracket$. -/
theorem higherOrderQBooleSecondSeries_eq_higherOrderQBooleSeries_neg (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) :
    higherOrderQBooleSecondSeries hp2 hq k x lam =
      higherOrderQBooleSeries hp2 hq k x (-lam) := by
  ext n
  rw [coeff_higherOrderQBooleSecondSeries, coeff_higherOrderQBooleSeries,
    higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg]

/-- **Equation (2.34) generating series product identity** (`main.tex:388-390`):
$(1 + q (1 + X)^{-\lambda})^k \sum_{n=0}^\infty \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda)
\frac{X^n}{n!} = (1 + X)^x$ in $K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_neg_pow_mul_higherOrderQBooleSecondSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) :
    (qBooleDenomSeries q (-lam)) ^ k * higherOrderQBooleSecondSeries hp2 hq k x lam =
      PowerSeries.binomialSeries K x := by
  rw [higherOrderQBooleSecondSeries_eq_higherOrderQBooleSeries_neg,
    qBooleDenomSeries_pow_mul_higherOrderQBooleSeries]

/-- **Equation (2.30) generating series product identity** (`main.tex:353-355`):
$(1 + q (1 + X)^{-\lambda}) \sum_{n=0}^\infty \widehat{Bl}_{n,q}(x \mid \lambda) \frac{X^n}{n!} =
(1 + X)^x$ in $K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_neg_mul_qBooleSecondSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBooleDenomSeries q (-lam) * qBooleSecondSeries hp2 hq x lam =
      PowerSeries.binomialSeries K x := by
  simpa only [pow_one, qBooleSecondSeries_def] using
    qBooleDenomSeries_neg_pow_mul_higherOrderQBooleSecondSeries hp2 hq 1 x lam

/-- **Equation (2.30) analytic integral** (`main.tex:353-355`): for $\lVert t \rVert < r_p$,
$\lVert x \rVert \lVert t \rVert < r_p$, and $\lVert \lambda \rVert \le 1$,
$\frac{1}{[2]_q} \int_{\mathbb{Z}_p} (1 + t)^{x - \lambda y}\,\mathrm{d}\mu_{-q}(y) =
\frac{1}{1 + q (1 + t)^{-\lambda}} (1 + t)^x$. -/
theorem fermionicQIntegral_qPow_one_add_neg_affine (hp2 : p ≠ 2) {q t x lam : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) (hlam : ‖lam‖ ≤ 1) :
    (QAnalogue.qInt q 2)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq
          (qPowOneAddAffineMap ht hx (lam := -lam) (by simpa only [norm_neg] using hlam)) =
      1 / (1 + q * Padic.qPow (1 + t) (-lam)) * Padic.qPow (1 + t) x := by
  have h1q : 1 + q ≠ 0 := by
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  rw [fermionicQIntegral_qPow_one_add_affine hp2 hq ht hx (by simpa only [norm_neg] using hlam),
    qInt_two, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1q, one_mul, one_div]

/-- **Theorem 2.9 (part 1)** (`main.tex:368-371`): for $m \ge 0$ and $\lambda \ne 0$,
$\frac{(-1)^m \lambda^m}{[2]_q} E_{m,q}(-x / \lambda) =
\sum_{n=0}^m \widehat{Bl}_{n,q}(x \mid \lambda) S_2(m, n)$. -/
theorem qEulerPoly_neg_div_eq_sum_qBoolePolySecond_stirlingSecond (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    (-1 : K) ^ m * lam ^ m / QAnalogue.qInt q 2 * qEulerPoly hp2 hq (-(x / lam)) m =
      ∑ n ∈ Finset.range (m + 1),
        qBoolePolySecond hp2 hq x lam n * (Nat.stirlingSecond m n : K) := by
  have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
  have h1 := sum_qBoolePoly_stirlingSecond_eq hp2 hq x hneg m
  have hsum : ∑ n ∈ Finset.range (m + 1),
      qBoolePolySecond hp2 hq x lam n * (Nat.stirlingSecond m n : K) =
      ∑ n ∈ Finset.range (m + 1),
        qBoolePoly hp2 hq x (-lam) n * (Nat.stirlingSecond m n : K) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [qBoolePolySecond_eq_qBoolePoly_neg]
  rw [hsum, h1, div_neg, neg_eq_neg_one_mul lam, mul_pow]
  ring

/-- **Equation (2.29) / Theorem 2.9 (part 2)** (`main.tex:347-349, 373-375`): for $m \ge 0$ and
$\lambda \ne 0$,
$\widehat{Bl}_{m,q}(x \mid \lambda) =
\frac{1}{[2]_q} \sum_{l=0}^m S_1(m, l) (-1)^l \lambda^l E_{l,q}(-x / \lambda)$. -/
theorem qBoolePolySecond_eq_sum_signedStirlingFirst_qEulerPoly (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    qBoolePolySecond hp2 hq x lam m =
      (QAnalogue.qInt q 2)⁻¹ *
        ∑ l ∈ Finset.range (m + 1),
          (Nat.signedStirlingFirst m l : K) * (-1 : K) ^ l * lam ^ l *
            qEulerPoly hp2 hq (-(x / lam)) l := by
  have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
  rw [qBoolePolySecond_eq_qBoolePoly_neg,
    qBoolePoly_eq_sum_qEulerPoly_signedStirlingFirst hp2 hq x hneg m]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [div_neg, neg_eq_neg_one_mul lam, mul_pow]
  ring

/-- **Repaired display equation at `main.tex:384`** (with the higher-order superscript $(k)$ on
$E_{l,q}^{(k)}(-x / \lambda)$ restored): for $n \ge 0$, $k \in \mathbb{N}$, and $\lambda \ne 0$,
$[2]_q^k \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) =
\sum_{l=0}^n S_1(n, l) \lambda^l (-1)^l E_{l,q}^{(k)}(-x / \lambda)$. -/
theorem mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    (QAnalogue.qInt q 2) ^ k * higherOrderQBoolePolySecond hp2 hq k x lam n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : K) * lam ^ l * (-1 : K) ^ l *
          higherOrderQEulerPoly hp2 hq k (-(x / lam)) l := by
  have h1q : QAnalogue.qInt q 2 ≠ 0 := by
    rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
  rw [higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg,
    higherOrderQBoolePoly_eq_sum_signedStirlingFirst hp2 hq k x hneg n,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h1q), one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [div_neg, neg_eq_neg_one_mul lam, mul_pow]
  ring

end SecondKindIdentities

/-! ### 2. Closing upper-negation and Chu-Vandermonde identities (`main.tex:398-409`) -/

section ClosingBinomialIdentities

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [Fact p.Prime] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
/-- Pointwise upper-negation and Chu-Vandermonde expansion for falling factorials in characteristic
zero (`main.tex:399-402`): for $n \ge 1$ and $z \in K$,
$(-1)^n \frac{(z)_n}{n!} = \sum_{m=1}^n \binom{n - 1}{m - 1} \frac{(-z)_m}{m!}$. -/
theorem neg_one_pow_mul_inv_factorial_mul_descPochhammer_eval [CharZero K]
    (z : K) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ n * ((n.factorial : K)⁻¹ * (descPochhammer K n).eval z) =
      ∑ m ∈ Finset.Icc 1 n,
        ((n - 1).choose (m - 1) : K) *
          ((m.factorial : K)⁻¹ * (descPochhammer K m).eval (-z)) := by
  rw [← ringChoose_eq_inv_factorial_mul_descPochhammer_eval]
  have hneg := Ring.choose_neg (z - (n : K) + 1) n
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  have harg1 : z - (n : K) + 1 + (n : K) - 1 = z := by ring
  have harg2 : -(z - (n : K) + 1) = -z + ((n - 1 : ℕ) : K) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [harg1, harg2] at hneg
  rw [← hneg, Ring.add_choose_eq n (Commute.all (-z) ((n - 1 : ℕ) : K)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : ∑ m ∈ Finset.range (n + 1),
      Ring.choose (-z) m * Ring.choose ((n - 1 : ℕ) : K) (n - m) =
      ∑ m ∈ Finset.Icc 1 n,
        Ring.choose (-z) m * Ring.choose ((n - 1 : ℕ) : K) (n - m) := by
    refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)).symm
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    · have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm0 : m = 0 := by
        by_contra hne
        exact hnot (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, hm_le⟩)
      subst hm0
      rw [Nat.sub_zero, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.sub_lt hn zero_lt_one),
        Nat.cast_zero, mul_zero]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  have hsub : n - m = (n - 1) - (m - 1) := by omega
  rw [Ring.choose_natCast, hsub, Nat.choose_symm (Nat.sub_le_sub_right hmn 1),
    ringChoose_eq_inv_factorial_mul_descPochhammer_eval, mul_comm]

/-- **Closing identity 1 (`main.tex:398-404`, with $[2]_q$ factor)**: for $n \ge 1$,
$(-1)^n [2]_q \frac{Bl_{n,q}(x \mid \lambda)}{n!} =
[2]_q \sum_{m=1}^n \binom{n - 1}{m - 1} \frac{\widehat{Bl}_{m,q}(-x \mid \lambda)}{m!}$. -/
theorem neg_one_pow_mul_qInt_two_mul_qBoolePoly_div_factorial_eq (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ n * QAnalogue.qInt q 2 * (qBoolePoly hp2 hq x lam n / (n.factorial : K)) =
      QAnalogue.qInt q 2 *
        ∑ m ∈ Finset.Icc 1 n,
          ((n - 1).choose (m - 1) : K) *
            (qBoolePolySecond hp2 hq (-x) lam m / (m.factorial : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hfun : ((-1 : K) ^ n * (n.factorial : K)⁻¹) •
      descPochhammerComp (affinePadicMap (p := p) x lam) n =
      ∑ m ∈ Finset.Icc 1 n,
        (((n - 1).choose (m - 1) : K) * (m.factorial : K)⁻¹) •
          descPochhammerComp (affinePadicMap (p := p) (-x) (-lam)) m := by
    ext y
    simp only [ContinuousMap.smul_apply, smul_eq_mul, descPochhammerComp_apply,
      ContinuousMap.coe_sum, Finset.sum_apply, affinePadicMap_apply]
    have hneg_y : -(x + lam * algebraMap ℚ_[p] K (y : ℚ_[p])) =
        -x + -lam * algebraMap ℚ_[p] K (y : ℚ_[p]) := by ring
    rw [mul_assoc, neg_one_pow_mul_inv_factorial_mul_descPochhammer_eval _ hn, hneg_y]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint := congrArg (PadicInt.fermionicQIntegral p hp2 q hq) hfun
  rw [map_smul, smul_eq_mul, map_sum] at hint
  have h1q : QAnalogue.qInt q 2 ≠ 0 := by
    rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hL : (-1 : K) ^ n * QAnalogue.qInt q 2 *
      (qBoolePoly hp2 hq x lam n / (n.factorial : K)) =
      (-1 : K) ^ n * (n.factorial : K)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq
          (descPochhammerComp (affinePadicMap (p := p) x lam) n) := by
    rw [qBoolePoly_def, div_eq_mul_inv]
    calc (-1 : K) ^ n * QAnalogue.qInt q 2 *
          ((QAnalogue.qInt q 2)⁻¹ *
            PadicInt.fermionicQIntegral p hp2 q hq
              (descPochhammerComp (affinePadicMap (p := p) x lam) n) * (n.factorial : K)⁻¹)
        = (QAnalogue.qInt q 2 * (QAnalogue.qInt q 2)⁻¹) *
            ((-1 : K) ^ n * (n.factorial : K)⁻¹ *
              PadicInt.fermionicQIntegral p hp2 q hq
                (descPochhammerComp (affinePadicMap (p := p) x lam) n)) := by ring
      _ = (-1 : K) ^ n * (n.factorial : K)⁻¹ *
            PadicInt.fermionicQIntegral p hp2 q hq
              (descPochhammerComp (affinePadicMap (p := p) x lam) n) := by
          rw [mul_inv_cancel₀ h1q, one_mul]
  rw [hL, hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, qBoolePolySecond_eq_qBoolePoly_neg, qBoolePoly_def, div_eq_mul_inv]
  calc ((n - 1).choose (m - 1) : K) * (m.factorial : K)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq
          (descPochhammerComp (affinePadicMap (p := p) (-x) (-lam)) m)
      = (QAnalogue.qInt q 2 * (QAnalogue.qInt q 2)⁻¹) *
          (((n - 1).choose (m - 1) : K) * (m.factorial : K)⁻¹ *
            PadicInt.fermionicQIntegral p hp2 q hq
              (descPochhammerComp (affinePadicMap (p := p) (-x) (-lam)) m)) := by
        rw [mul_inv_cancel₀ h1q, one_mul]
    _ = QAnalogue.qInt q 2 *
          (((n - 1).choose (m - 1) : K) *
            ((QAnalogue.qInt q 2)⁻¹ *
              PadicInt.fermionicQIntegral p hp2 q hq
                (descPochhammerComp (affinePadicMap (p := p) (-x) (-lam)) m) *
              (m.factorial : K)⁻¹)) := by ring

/-- **Closing identity 1 (`main.tex:398-404`, with $[2]_q$ cancelled)**: for $n \ge 1$,
$(-1)^n \frac{Bl_{n,q}(x \mid \lambda)}{n!} =
\sum_{m=1}^n \binom{n - 1}{m - 1} \frac{\widehat{Bl}_{m,q}(-x \mid \lambda)}{m!}$. -/
theorem neg_one_pow_mul_qBoolePoly_div_factorial_eq (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ n * (qBoolePoly hp2 hq x lam n / (n.factorial : K)) =
      ∑ m ∈ Finset.Icc 1 n,
        ((n - 1).choose (m - 1) : K) *
          (qBoolePolySecond hp2 hq (-x) lam m / (m.factorial : K)) := by
  have h1q : QAnalogue.qInt q 2 ≠ 0 := by
    rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  refine mul_left_cancel₀ h1q ?_
  rw [← mul_assoc, mul_comm (QAnalogue.qInt q 2) ((-1 : K) ^ n),
    neg_one_pow_mul_qInt_two_mul_qBoolePoly_div_factorial_eq hp2 hq x lam hn]

/-- **Repaired closing identity 2 (`main.tex:406-409`, with $[2]_q$ factor)**: for $n \ge 1$,
$(-1)^n [2]_q \frac{\widehat{Bl}_{n,q}(x \mid \lambda)}{n!} =
[2]_q \sum_{m=1}^n \binom{n - 1}{m - 1} \frac{Bl_{m,q}(-x \mid \lambda)}{m!}$. -/
theorem neg_one_pow_mul_qInt_two_mul_qBoolePolySecond_div_factorial_eq (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ n * QAnalogue.qInt q 2 * (qBoolePolySecond hp2 hq x lam n / (n.factorial : K)) =
      QAnalogue.qInt q 2 *
        ∑ m ∈ Finset.Icc 1 n,
          ((n - 1).choose (m - 1) : K) *
            (qBoolePoly hp2 hq (-x) lam m / (m.factorial : K)) := by
  rw [qBoolePolySecond_eq_qBoolePoly_neg,
    neg_one_pow_mul_qInt_two_mul_qBoolePoly_div_factorial_eq hp2 hq x (-lam) hn]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [qBoolePolySecond_eq_qBoolePoly_neg, neg_neg]

/-- **Repaired closing identity 2 (`main.tex:406-409`, with $[2]_q$ cancelled)**: for $n \ge 1$,
$(-1)^n \frac{\widehat{Bl}_{n,q}(x \mid \lambda)}{n!} =
\sum_{m=1}^n \binom{n - 1}{m - 1} \frac{Bl_{m,q}(-x \mid \lambda)}{m!}$. -/
theorem neg_one_pow_mul_qBoolePolySecond_div_factorial_eq (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ n * (qBoolePolySecond hp2 hq x lam n / (n.factorial : K)) =
      ∑ m ∈ Finset.Icc 1 n,
        ((n - 1).choose (m - 1) : K) *
          (qBoolePoly hp2 hq (-x) lam m / (m.factorial : K)) := by
  rw [qBoolePolySecond_eq_qBoolePoly_neg,
    neg_one_pow_mul_qBoolePoly_div_factorial_eq hp2 hq x (-lam) hn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [qBoolePolySecond_eq_qBoolePoly_neg, neg_neg]

end ClosingBinomialIdentities

/-! ### 3. Low-degree closed forms and errata counterexamples (`main.tex:384, 408`) -/

section LowDegreeAndErrataCounterexamples

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Degree-$0$ evaluation of the higher-order $q$-Euler polynomial:
$E_{0,q}^{(k)}(x) = 1$. -/
@[simp] theorem higherOrderQEulerPoly_zero_right (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) :
    higherOrderQEulerPoly hp2 hq k x 0 = 1 := by
  have hc : (1 : C(Fin k → ℤ_[p], K)) = ContinuousMap.const (Fin k → ℤ_[p]) 1 := rfl
  rw [higherOrderQEulerPoly_def, pow_zero, hc, iteratedFermionicQIntegral_const]

/-- Degree-$0$ evaluation of the $q$-Euler polynomial: $E_{0,q}(x) = 1$. -/
@[simp] theorem qEulerPoly_zero_right (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) :
    qEulerPoly hp2 hq x 0 = 1 := by
  rw [← higherOrderQEulerPoly_one, higherOrderQEulerPoly_zero_right]

/-- Degree-$0$ evaluation of the $q$-Euler number: $E_{0,q} = 1$. -/
@[simp] theorem qEulerNumber_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    qEulerNumber hp2 hq 0 = 1 := by
  rw [qEulerNumber_def, qEulerPoly_zero_right]

/-- Closed-form evaluation of the degree-$1$ $q$-Euler number:
$E_{1,q} = -\frac{q}{1 + q}$. -/
theorem qEulerNumber_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    qEulerNumber hp2 hq 1 = -(q / (1 + q)) := by
  have h1q : 1 + q ≠ 0 := by
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hstep := qEulerPoly_add_one hp2 hq 0 1
  rw [zero_add, pow_one, mul_zero, qEulerPoly_eq_sum_qEulerNumber hp2 hq 1 1,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul, Nat.sub_zero, pow_one, mul_one, Nat.sub_self, pow_zero,
    mul_one, qEulerNumber_zero, ← qEulerNumber_def] at hstep
  refine mul_left_cancel₀ h1q ?_
  rw [mul_neg, mul_div_cancel₀ _ h1q]
  linear_combination hstep

/-- Closed-form evaluation of the degree-$1$ $q$-Euler polynomial:
$E_{1,q}(x) = x - \frac{q}{1 + q}$. -/
theorem qEulerPoly_one_right (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    qEulerPoly hp2 hq x 1 = x - q / (1 + q) := by
  rw [qEulerPoly_eq_sum_qEulerNumber hp2 hq x 1, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_zero,
    pow_one, Nat.sub_self, pow_zero, mul_one, qEulerNumber_zero, qEulerNumber_one]
  ring

/-- Closed-form evaluation of the order-$2$, degree-$1$ $q$-Euler number:
$E_{1,q}^{(2)} = -2 \frac{q}{1 + q}$. -/
theorem higherOrderQEulerNumber_two_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    higherOrderQEulerNumber hp2 hq 2 1 = -2 * (q / (1 + q)) := by
  rw [higherOrderQEulerNumber_succ hp2 hq 1 1, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_zero,
    Nat.sub_self, higherOrderQEulerNumber_one, higherOrderQEulerNumber_one,
    qEulerNumber_zero, qEulerNumber_one]
  ring

/-- Degree-$0$ evaluation of the higher-order $q$-Boole polynomial of the first kind:
$Bl_{0,q}^{(k)}(x \mid \lambda) = ([2]_q^k)^{-1}$. -/
@[simp] theorem higherOrderQBoolePoly_zero_right (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) :
    higherOrderQBoolePoly hp2 hq k x lam 0 = ((QAnalogue.qInt q 2) ^ k)⁻¹ := by
  have hconst : descPochhammerComp (multiAffinePadicMap (p := p) k x lam) 0 =
      ContinuousMap.const (Fin k → ℤ_[p]) 1 := by
    ext xs; simp [descPochhammerComp_apply, descPochhammer_zero]
  rw [higherOrderQBoolePoly_def, hconst, iteratedFermionicQIntegral_const, mul_one]

/-- Degree-$0$ evaluation of the $q$-Boole polynomial of the first kind:
$Bl_{0,q}(x \mid \lambda) = ([2]_q)^{-1}$. -/
@[simp] theorem qBoolePoly_zero_right (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBoolePoly hp2 hq x lam 0 = (QAnalogue.qInt q 2)⁻¹ := by
  rw [← higherOrderQBoolePoly_one, higherOrderQBoolePoly_zero_right, pow_one]

/-- Degree-$1$ evaluation of the $q$-Boole polynomial of the first kind:
$Bl_{1,q}(x \mid \lambda) = \frac{1}{[2]_q} \left(x - \frac{q}{1 + q} \lambda\right)$. -/
theorem qBoolePoly_one_deg (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBoolePoly hp2 hq x lam 1 =
      (QAnalogue.qInt q 2)⁻¹ * (x - q / (1 + q) * lam) := by
  rw [← higherOrderQBoolePoly_one,
    higherOrderQBoolePoly_eq_sum_choose_descPochhammer hp2 hq 1 x lam 1,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul, Nat.sub_zero, Nat.sub_self,
    higherOrderQBooleNumber_def hp2 hq 1 lam 0, higherOrderQBoolePoly_zero_right, pow_one,
    descPochhammer_zero, Polynomial.eval_one, descPochhammer_one, Polynomial.eval_X,
    higherOrderQBooleNumber_eq_sum_signedStirlingFirst hp2 hq 1 lam 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs10 : Nat.signedStirlingFirst 1 0 = 0 := by decide
  have hs11 : Nat.signedStirlingFirst 1 1 = 1 := by decide
  rw [hs10, hs11, Int.cast_zero, zero_mul, zero_mul, zero_add, Int.cast_one, one_mul,
    pow_one, pow_one, higherOrderQEulerNumber_one, qEulerNumber_one]
  ring

/-- Degree-$1$ evaluation of the $q$-Boole polynomial of the second kind:
$\widehat{Bl}_{1,q}(x \mid \lambda) = \frac{1}{[2]_q} \left(x + \frac{q}{1 + q} \lambda\right)$. -/
theorem qBoolePolySecond_one_deg (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBoolePolySecond hp2 hq x lam 1 =
      (QAnalogue.qInt q 2)⁻¹ * (x + q / (1 + q) * lam) := by
  rw [qBoolePolySecond_eq_qBoolePoly_neg, qBoolePoly_one_deg]
  ring

/-- **Counterexample to the literal display equation at `main.tex:384`**:
When $k = 2$, $q = 1$, $x = 0$, $\lambda = 1$, and $n = 1$, the left-hand side
$[2]_q^k \widehat{Bl}_{1,q}^{(2)}(0 \mid 1)$ equals $1$, whereas the literal right-hand side
$\sum_{l=0}^1 S_1(1, l) \lambda^l (-1)^l E_{l,q}(-x / \lambda)$ (with the order superscript $(k)$
omitted from $E_{l,q}^{(k)}$) equals $1/2 \ne 1$. -/
theorem not_mul_higherOrderQBoolePolySecond_eq_sum_qEulerPoly_of_k_eq_two
    (hp2 : p ≠ 2) {h1 : ‖(1 : K) - 1‖ < 1} :
    (QAnalogue.qInt (1 : K) 2) ^ 2 *
        higherOrderQBoolePolySecond hp2 h1 2 (0 : K) (1 : K) 1 ≠
      ∑ l ∈ Finset.range (1 + 1),
        (Nat.signedStirlingFirst 1 l : K) * (1 : K) ^ l * (-1 : K) ^ l *
          qEulerPoly hp2 h1 (-((0 : K) / (1 : K))) l := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hs10 : Nat.signedStirlingFirst 1 0 = 0 := by decide
  have hs11 : Nat.signedStirlingFirst 1 1 = 1 := by decide
  rw [mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst hp2 h1 2 0 one_ne_zero 1,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hs10, hs11, Int.cast_zero, Int.cast_one]
  simp only [zero_mul, zero_add, one_pow, pow_one, one_mul, zero_div, neg_zero,
    ← higherOrderQEulerNumber_def, ← qEulerNumber_def,
    higherOrderQEulerNumber_two_one, qEulerNumber_one]
  intro hEq
  have htwo : (1 + (1 : K)) ≠ 0 := by norm_num
  have hsub : (-1 : K) * (-2 * (1 / (1 + 1))) - (-1 : K) * -(1 / (1 + 1)) = 0 :=
    sub_eq_zero.mpr hEq
  have hhalf : (1 : K) / (1 + 1) = 0 := by linear_combination hsub
  exact one_ne_zero ((div_eq_zero_iff.mp hhalf).resolve_right htwo)

/-- **Counterexample to the literal display equation at `main.tex:408`**:
At $n = 1$, $q = 1$, $x = 0$, and $\lambda = 1$,
$(-1)^1 [2]_1 \frac{\widehat{Bl}_{1,1}(0 \mid 1)}{1!}$ equals $-1/2$, whereas the literal printed
right-hand side $[2]_1 \sum_{m=1}^1 \binom{0}{m - 1} \frac{\widehat{Bl}_{m,1}(0 \mid 1)}{m!}$
(with $\widehat{Bl}_{m,q}$ copy-pasted in place of $Bl_{m,q}$) equals $+1/2 \ne -1/2$. -/
theorem not_neg_one_pow_mul_qBoolePolySecond_eq_sum_qBoolePolySecond
    (hp2 : p ≠ 2) {h1 : ‖(1 : K) - 1‖ < 1} :
    (-1 : K) ^ 1 * QAnalogue.qInt (1 : K) 2 *
        (qBoolePolySecond hp2 h1 (0 : K) (1 : K) 1 / (Nat.factorial 1 : K)) ≠
      QAnalogue.qInt (1 : K) 2 *
        ∑ m ∈ Finset.Icc 1 1,
          ((1 - 1).choose (m - 1) : K) *
            (qBoolePolySecond hp2 h1 (-(0 : K)) (1 : K) m / (m.factorial : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h1q : QAnalogue.qInt (1 : K) 2 ≠ 0 := by
    rw [qInt_two]; norm_num
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    Nat.factorial_one, div_one, one_mul, neg_zero, pow_one, qBoolePolySecond_one_deg, zero_add,
    mul_one]
  rw [mul_assoc (-1 : K), ← mul_assoc (QAnalogue.qInt (1 : K) 2),
    mul_inv_cancel₀ h1q, one_mul]
  intro hEq
  have htwo : (1 + (1 : K)) ≠ 0 := by norm_num
  have hsub : (1 : K) / (1 + 1) - (-1 : K) * (1 / (1 + 1)) = 0 :=
    sub_eq_zero.mpr hEq.symm
  have h10 : (1 : K) = 0 := by
    have h2 : (1 + (1 : K)) * ((1 : K) / (1 + 1)) = 0 := by linear_combination hsub
    rwa [mul_div_cancel₀ _ htwo] at h2
  exact one_ne_zero h10

end LowDegreeAndErrataCounterexamples

/-! ### 4. Concrete $\mathbb{Q}_3$ non-vacuity and joint-hypothesis witnesses -/

section ConcretePadicThreeWitnesses

private lemma norm_four_sub_one_lt_one_padic_three :
    ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

private lemma norm_three_lt_expRadius_three :
    ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := by
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  exact Padic.inv_lt_expRadius (p := 3) (by decide)

/-- Concrete evaluation of $E_{1,4}(2)$, $Bl_{1,4}(2 \mid 3)$, and $\widehat{Bl}_{1,4}(2 \mid 3)$
in $\mathbb{Q}_3$, confirming that all three are nonzero and that the first and second kind
$q$-Boole polynomials take distinct values. -/
theorem concrete_qBoole_eval_padic_three :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      qEulerPoly (p := 3) (by decide) hq (2 : ℚ_[3]) 1 = 6 / 5 ∧
      qBoolePoly (p := 3) (by decide) hq (2 : ℚ_[3]) (3 : ℚ_[3]) 1 = -2 / 25 ∧
      qBoolePolySecond (p := 3) (by decide) hq (2 : ℚ_[3]) (3 : ℚ_[3]) 1 = 22 / 25 ∧
      qBoolePoly (p := 3) (by decide) hq (2 : ℚ_[3]) (3 : ℚ_[3]) 1 ≠
        qBoolePolySecond (p := 3) (by decide) hq (2 : ℚ_[3]) (3 : ℚ_[3]) 1 := by
  refine ⟨norm_four_sub_one_lt_one_padic_three, ?_, ?_, ?_, ?_⟩
  · rw [qEulerPoly_one_right]; norm_num
  · rw [qBoolePoly_one_deg, qInt_two]; norm_num
  · rw [qBoolePolySecond_one_deg, qInt_two]; norm_num
  · rw [qBoolePoly_one_deg, qBoolePolySecond_one_deg, qInt_two]; norm_num

/-- Joint non-vacuity witness on $K = \mathbb{Q}_3$ at $p = 3 \ne 2$, $q = 4$ ($\lVert q - 1 \rVert
= 1/3 < 1$, $q \ne 1$), $t = 3$ ($\lVert t \rVert < r_3$), $x = 2$, $\lambda = 3 \ne 0$
($\lVert \lambda \rVert \le 1$), $k = 2$, and $n = 2$, simultaneously instantiating the analytic
integral identities (2.1) and (2.18), Theorem 2.8, and the closing binomial-inversion identity. -/
theorem joint_hypotheses_witness_padic_three :
    ∃ (hq : ‖(4 : ℚ_[3]) - 1‖ < 1)
      (ht : ‖(3 : ℚ_[3])‖ < Padic.expRadius 3)
      (hx : ‖(2 : ℚ_[3])‖ * ‖(3 : ℚ_[3])‖ < Padic.expRadius 3)
      (hlam : ‖(3 : ℚ_[3])‖ ≤ 1),
      PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          (qPowOneAddAffineMap ht hx hlam) =
        (1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) * Padic.qPow (1 + (3 : ℚ_[3])) (3 : ℚ_[3])) *
          Padic.qPow (1 + (3 : ℚ_[3])) (2 : ℚ_[3]) ∧
      iteratedFermionicQIntegral (p := 3) (by decide) (4 : ℚ_[3]) hq 2
          (expMultiAffineMap 2 ht hx) =
        (QAnalogue.qInt (4 : ℚ_[3]) 2 / ((4 : ℚ_[3]) * Padic.exp (3 : ℚ_[3]) + 1)) ^ 2 *
          Padic.exp ((2 : ℚ_[3]) * (3 : ℚ_[3])) ∧
      higherOrderQBoolePoly (p := 3) (by decide) hq 2 (2 : ℚ_[3]) (3 : ℚ_[3]) 2 =
        ((QAnalogue.qInt (4 : ℚ_[3]) 2) ^ 2)⁻¹ *
          ∑ l ∈ Finset.range 3,
            (Nat.signedStirlingFirst 2 l : ℚ_[3]) * (3 : ℚ_[3]) ^ l *
              higherOrderQEulerPoly (p := 3) (by decide) hq 2 ((2 : ℚ_[3]) / (3 : ℚ_[3])) l ∧
      (-1 : ℚ_[3]) ^ 2 *
          (qBoolePolySecond (p := 3) (by decide) hq (2 : ℚ_[3]) (3 : ℚ_[3]) 2 /
            (Nat.factorial 2 : ℚ_[3])) =
        ∑ m ∈ Finset.Icc 1 2,
          ((2 - 1).choose (m - 1) : ℚ_[3]) *
            (qBoolePoly (p := 3) (by decide) hq (-(2 : ℚ_[3])) (3 : ℚ_[3]) m /
              (m.factorial : ℚ_[3])) := by
  have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := norm_four_sub_one_lt_one_padic_three
  have ht : ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := norm_three_lt_expRadius_three
  have hx : ‖(2 : ℚ_[3])‖ * ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := by
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt ht
    simpa only [Nat.cast_ofNat] using IsUltrametricDist.norm_natCast_le_one ℚ_[3] 2
  have hlam : ‖(3 : ℚ_[3])‖ ≤ 1 := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  have hlam0 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  refine ⟨hq, ht, hx, hlam,
    fermionicQIntegral_qPow_one_add_affine (p := 3) (by decide) hq ht hx hlam,
    iteratedFermionicQIntegral_exp_multiAffine_mul (p := 3) (by decide) hq 2 ht hx,
    higherOrderQBoolePoly_eq_sum_signedStirlingFirst (p := 3) (by decide) hq 2 (2 : ℚ_[3]) hlam0 2,
    neg_one_pow_mul_qBoolePolySecond_div_factorial_eq (p := 3) (by decide) hq (2 : ℚ_[3])
      (3 : ℚ_[3]) (by decide)⟩

end ConcretePadicThreeWitnesses

end Papers.arxiv_1403_4447
