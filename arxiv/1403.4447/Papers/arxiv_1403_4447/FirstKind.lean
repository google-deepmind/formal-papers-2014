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

public import Papers.arxiv_1403_4447.Defs

/-!
# First-Kind $q$-Boole, $q$-Changhee, and Higher-Order $q$-Boole Identities

This module formalizes equations (2.1)–(2.27), Theorems 2.1, 2.2, Corollary 2.3, and Theorems 2.4,
2.5, 2.6, 2.7, and 2.8 of Dae San Kim, Taekyun Kim, and Jong Jin Seo,
*A note on $q$-analogue of Boole polynomials* (`arXiv:1403.4447v1`):

1. **Generating functions and moment identities for $q$-Euler and $q$-Boole polynomials
   (equations (2.1)–(2.8) and (2.18))**:
   - Analytic $p$-adic fermionic $q$-integrals of $(1 + t)^{x + \lambda y}$ (equation (2.1)),
     $e^{(x + y) t}$ (equation (2.6)), and $e^{(x_1 + \cdots + x_k + x) t}$ (equation (2.18)),
     together with formal power series generating identities in $K\llbracket X \rrbracket$ for
     `qBooleSeries`, `qEulerSeries`, `higherOrderQEulerSeries`, `higherOrderQBooleNumberSeries`,
     and `higherOrderQBooleSeries`.
   - Classical limit $\lim_{q \to 1} E_{n,q}(x) = E_n(x)$ (`main.tex:152`,
     `tendsto_qEulerPoly_one`).
2. **Theorem 2.1** (`qBoolePoly_eq_sum_qEulerPoly_signedStirlingFirst` and
   `fermionicQIntegral_choose_eq_qBoolePoly`): Stirling-first expansion of
   $Bl_{n,q}(x \mid \lambda)$ in terms of $E_{m,q}(x / \lambda)$ and the binomial-coefficient
   integral (2.3).
3. **$q$-Changhee polynomials (equations (2.9)–(2.13))**: generating series, falling-factorial
   integral representation, and the relation $Bl_{n,q}(x \mid 1) = \frac{1}{[2]_q} Ch_{n,q}(x)$
   (`qBoolePoly_one_eq_inv_qInt_two_mul_qChangheePoly`).
4. **Theorem 2.2** (`sum_qBoolePoly_stirlingSecond_eq`): Stirling-second inversion expressing
   $\frac{1}{[2]_q} E_{m,q}(x / \lambda) \lambda^m$ via $Bl_{n,q}(x \mid \lambda)$.
5. **Corollary 2.3** (`higherOrderQBooleNumber_eq_sum_multinomial`): multinomial convolution
   expansion of $Bl_{n,q}^{(k)}(\lambda)$ in terms of products $Bl_{l_1, q}(\lambda)\cdots
   Bl_{l_k, q}(\lambda)$.
6. **Theorem 2.4** (`higherOrderQBooleNumber_eq_sum_signedStirlingFirst`) and **Theorem 2.5**
   (`sum_higherOrderQBooleNumber_stirlingSecond_eq`): Stirling-first and Stirling-second identities
   between $Bl_{n,q}^{(k)}(\lambda)$ and $E_{m,q}^{(k)}$.
7. **Theorem 2.6** (`higherOrderQBoolePoly_eq_sum_choose_descPochhammer`): falling-factorial
   expansion $Bl_{n,q}^{(k)}(x \mid \lambda) = \sum_{m=0}^n \binom{n}{m} Bl_{n-m,q}^{(k)}(\lambda)
   (x)_m$.
8. **Theorem 2.7** (`sum_higherOrderQBoolePoly_stirlingSecond_eq`) and **Theorem 2.8**
   (`higherOrderQBoolePoly_eq_sum_signedStirlingFirst`): Stirling-second and Stirling-first
   identities between $Bl_{n,q}^{(k)}(x \mid \lambda)$ and $E_{m,q}^{(k)}(x / \lambda)$.
-/

public section

namespace Papers.arxiv_1403_4447

open Filter Topology Finset
open scoped Nat PowerSeries

/-! ### 1. Falling-factorial, binomial-coefficient, and Stirling expansion lemmas -/

section FallingFactorialHelpers

variable {K : Type*} [Field K]

/-- Over any field $K$, $(z)_n = \sum_{l=0}^n S_1(n, l) z^l$. -/
theorem descPochhammer_eval_eq_sum_signedStirlingFirst (z : K) (n : ℕ) :
    (descPochhammer K n).eval z =
      ∑ l ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n l : K) * z ^ l := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst K n, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Over any field $K$, $z^m = \sum_{n=0}^m S_2(m, n) (z)_n$. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer_eval (z : K) (m : ℕ) :
    z ^ m = ∑ n ∈ Finset.range (m + 1),
      (Nat.stirlingSecond m n : K) * (descPochhammer K n).eval z := by
  have h := congrArg (Polynomial.evalRingHom z) (X_pow_eq_sum_stirlingSecond_descPochhammer K m)
  rw [map_pow, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  refine h.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
  simp only [Polynomial.eval_smul, smul_eq_mul]

private lemma descPochhammer_int_smeval_eq_eval (z : K) (n : ℕ) :
    (descPochhammer ℤ n).smeval z = (descPochhammer K n).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    simp

/-- Over any characteristic-zero binomial field $K$, $(z)_n = n! \binom{z}{n}$. -/
theorem descPochhammer_eval_eq_factorial_mul_choose [BinomialRing K] (z : K) (n : ℕ) :
    (descPochhammer K n).eval z = (n.factorial : K) * Ring.choose z n := by
  rw [← descPochhammer_int_smeval_eq_eval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul]

/-- Over any characteristic-zero binomial field $K$, $\binom{z}{n} = (n!)^{-1} (z)_n$. -/
theorem ringChoose_eq_inv_factorial_mul_descPochhammer_eval [BinomialRing K] [CharZero K]
    (z : K) (n : ℕ) :
    Ring.choose z n = (n.factorial : K)⁻¹ * (descPochhammer K n).eval z := by
  rw [descPochhammer_eval_eq_factorial_mul_choose,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- **Chu–Vandermonde identity for falling factorials**:
$(a + b)_n = \sum_{m=0}^n \binom{n}{m} (a)_{n - m} (b)_m$. -/
theorem descPochhammer_eval_add (a b : K) (n : ℕ) :
    (descPochhammer K n).eval (a + b) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * (descPochhammer K (n - m)).eval a * (descPochhammer K m).eval b := by
  have h := Ring.descPochhammer_smeval_add (r := a) (s := b) n (Commute.all a b)
  rw [descPochhammer_int_smeval_eq_eval, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_flip] at h
  refine h.trans (Finset.sum_congr rfl fun m hm ↦ ?_)
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [descPochhammer_int_smeval_eq_eval, descPochhammer_int_smeval_eq_eval,
    Nat.sub_sub_self hle, Nat.choose_symm hle, mul_assoc]

end FallingFactorialHelpers

/-! ### 2. Scaling and recurrence properties of $E_{n,q}(x)$ and $E_{n,q}^{(k)}(x)$ -/

section QEulerProperties

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (2.7)** (`main.tex:161`): $\int_{\mathbb{Z}_p} (x + y)^n\,\mathrm{d}\mu_{-q}(y) =
E_{n,q}(x)$. -/
theorem fermionicQIntegral_add_pow_eq_qEulerPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
            PadicInt.isEmbedding_coe_ringHom.continuous)).pow n⟩ =
      qEulerPoly hp2 hq x n := by
  rw [qEulerPoly_def]; congr 1; ext y; simp; rfl

/-- **Equation (2.18) moment formula** (`main.tex:250`):
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p}
(x_1 + \cdots + x_k + x)^n\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k) =
E_{n,q}^{(k)}(x)$. -/
theorem iteratedFermionicQIntegral_add_pow_eq_higherOrderQEulerPoly (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) (n : ℕ) :
    iteratedFermionicQIntegral hp2 q hq k
        ⟨fun xs : Fin k → ℤ_[p] ↦
            ((∑ i : Fin k, algebraMap ℚ_[p] K (xs i : ℚ_[p])) + x) ^ n,
          ((continuous_finsetSum _ fun i _ ↦
            ((continuous_algebraMap ℚ_[p] K).comp
              PadicInt.isEmbedding_coe_ringHom.continuous).comp (continuous_apply i)).add
            continuous_const).pow n⟩ =
      higherOrderQEulerPoly hp2 hq k x n := by
  rw [higherOrderQEulerPoly_def]; congr 1; ext xs; simp; rfl

/-- Multivariate moment scaling at $x = 0$: for any $\lambda \in K$ (including $\lambda = 0$),
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (\lambda(x_1 + \cdots + x_k))^m
\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k) = \lambda^m E_{m,q}^{(k)}$. -/
theorem iteratedFermionicQIntegral_multiAffinePadicMap_zero_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (lam : K) (m : ℕ) :
    iteratedFermionicQIntegral hp2 q hq k ((multiAffinePadicMap k 0 lam) ^ m) =
      lam ^ m * higherOrderQEulerNumber hp2 hq k m := by
  have hfun : (multiAffinePadicMap (p := p) k 0 lam) ^ m =
      (lam ^ m) • ((multiAffinePadicMap (p := p) k 0 1) ^ m) := by
    ext xs
    simp only [ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul,
      multiAffinePadicMap_apply, add_zero, one_mul, ← Finset.mul_sum, mul_pow]
  rw [hfun, map_smul, smul_eq_mul, higherOrderQEulerNumber_def, higherOrderQEulerPoly_def]

/-- Multivariate moment scaling for $\lambda \ne 0$:
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (\lambda x_1 + \cdots + \lambda x_k + x)^m
\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k) =
\lambda^m E_{m,q}^{(k)}(x / \lambda)$. -/
theorem iteratedFermionicQIntegral_multiAffinePadicMap_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    iteratedFermionicQIntegral hp2 q hq k ((multiAffinePadicMap k x lam) ^ m) =
      lam ^ m * higherOrderQEulerPoly hp2 hq k (x / lam) m := by
  have hfun : (multiAffinePadicMap (p := p) k x lam) ^ m =
      (lam ^ m) • ((multiAffinePadicMap (p := p) k (x / lam) 1) ^ m) := by
    ext xs
    simp only [ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul,
      multiAffinePadicMap_apply, one_mul, ← Finset.mul_sum, ← mul_pow]
    congr 1
    rw [mul_add, mul_div_cancel₀ x hlam]
  rw [hfun, map_smul, smul_eq_mul, higherOrderQEulerPoly_def]

/-- Single-variable moment scaling for $\lambda \ne 0$ (equation (2.8), `main.tex:165-166`):
$\int_{\mathbb{Z}_p} (x + \lambda y)^m\,\mathrm{d}\mu_{-q}(y) =
\lambda^m E_{m,q}(x / \lambda)$. -/
theorem fermionicQIntegral_affinePadicMap_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq ((affinePadicMap x lam) ^ m) =
      lam ^ m * qEulerPoly hp2 hq (x / lam) m := by
  have h := iteratedFermionicQIntegral_multiAffinePadicMap_pow hp2 hq 1 x hlam m
  rw [higherOrderQEulerPoly_one, iteratedFermionicQIntegral_one] at h
  rw [← h]; congr 1; ext y; simp [add_comm]

/-- Binomial expansion
$E_{n,q}^{(k)}(x + z) = \sum_{m=0}^n \binom{n}{m} E_{m,q}^{(k)}(x) z^{n-m}$. -/
theorem higherOrderQEulerPoly_add (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x z : K) (n : ℕ) :
    higherOrderQEulerPoly hp2 hq k (x + z) n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * higherOrderQEulerPoly hp2 hq k x m * z ^ (n - m) := by
  have hfun : (multiAffinePadicMap (p := p) k (x + z) 1) ^ n =
      ∑ m ∈ Finset.range (n + 1), ((n.choose m : K) * z ^ (n - m)) •
        ((multiAffinePadicMap (p := p) k x 1) ^ m) := by
    ext xs
    simp only [ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, multiAffinePadicMap_apply, ← add_assoc]
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [higherOrderQEulerPoly_def, hfun, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← higherOrderQEulerPoly_def]; ring

/-- Binomial expansion $E_{n,q}(x) = \sum_{m=0}^n \binom{n}{m} E_{m,q} x^{n-m}$. -/
theorem qEulerPoly_eq_sum_qEulerNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    qEulerPoly hp2 hq x n =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : K) * qEulerNumber hp2 hq m * x ^ (n - m) := by
  simpa only [higherOrderQEulerPoly_one, zero_add, qEulerNumber_def] using
    higherOrderQEulerPoly_add hp2 hq 1 0 x n

/-- $q$-difference equation for $E_{n,q}(x)$:
$q E_{n,q}(x + 1) + E_{n,q}(x) = [2]_q x^n$. -/
theorem qEulerPoly_add_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    q * qEulerPoly hp2 hq (x + 1) n + qEulerPoly hp2 hq x n =
      QAnalogue.qInt q 2 * x ^ n := by
  have hshift := fermionicQIntegral_one_shift_add hp2 hq ((affinePadicMap x 1) ^ n)
  have hcomp : ((affinePadicMap (p := p) x 1) ^ n).comp ⟨fun y ↦ y + 1, by fun_prop⟩ =
      (affinePadicMap (p := p) (x + 1) 1) ^ n := by
    ext y
    simp only [ContinuousMap.comp_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk,
      affinePadicMap_apply, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one]
    congr 1; ring
  have h0 : ((affinePadicMap (p := p) x 1) ^ n) 0 = x ^ n := by simp
  rw [hcomp, h0, ← qEulerPoly_def, ← qEulerPoly_def] at hshift
  exact hshift

/-- At $q = 1$, $E_{n,1}(x) = E_n(x)$ agrees with `Polynomial.euler n`. -/
theorem qEulerPoly_one_q [Algebra ℚ K] (hp2 : p ≠ 2) {h1 : ‖(1 : K) - 1‖ < 1}
    (x : K) (n : ℕ) :
    qEulerPoly hp2 h1 x n = Polynomial.aeval x (Polynomial.euler n) := by
  rw [qEulerPoly_def, ← PadicInt.fermionicIntegral_def hp2,
    ← PadicInt.fermionicIntegral_add_pow hp2 x n]
  congr 1; ext y; simp; rfl

/-- **Classical limit** $\lim_{q \to 1} E_{n,q}(x) = E_n(x)$ (`main.tex:152`). -/
theorem tendsto_qEulerPoly_one [Algebra ℚ K] (hp2 : p ≠ 2) (x : K) (n : ℕ) :
    Tendsto (fun q : K ↦ if hq : ‖q - 1‖ < 1 then qEulerPoly hp2 hq x n else 0)
      (𝓝 1) (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
  have h1 : ‖(1 : K) - 1‖ < 1 := by simp
  have hnum : ∀ m : ℕ,
      Tendsto (fun q : K ↦ if hq : ‖q - 1‖ < 1 then qEulerNumber hp2 hq m else 0)
        (𝓝 1) (𝓝 (qEulerNumber hp2 h1 m)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Metric.ball_mem_nhds (1 : K) zero_lt_one] with q hq
        have hq' : ‖q - 1‖ < 1 := by simpa [dist_eq_norm] using hq
        simp only [hq', ↓reduceDIte, qEulerNumber_def, qEulerPoly_def, pow_zero]
        have hc : (1 : C(ℤ_[p], K)) = ContinuousMap.const ℤ_[p] 1 := rfl
        rw [hc, PadicInt.fermionicQIntegral_const, PadicInt.fermionicQIntegral_const]
      · have hrec : ∀ {q : K} (hq : ‖q - 1‖ < 1),
            qEulerNumber hp2 hq m =
              -(q / (1 + q)) * ∑ j ∈ Finset.range m,
                (m.choose j : K) * qEulerNumber hp2 hq j := fun {q} hq ↦ by
          have h1step := qEulerPoly_add_one hp2 hq 0 m
          rw [zero_add, zero_pow hm0, mul_zero, qEulerPoly_eq_sum_qEulerNumber hp2 hq 1 m,
            Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
            pow_zero, mul_one, ← qEulerNumber_def] at h1step
          have h1q : 1 + q ≠ 0 := by
            simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
          have hsum1 : ∑ x ∈ Finset.range m,
              (m.choose x : K) * qEulerNumber hp2 hq x * (1 : K) ^ (m - x) =
              ∑ j ∈ Finset.range m, (m.choose j : K) * qEulerNumber hp2 hq j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]
          rw [hsum1] at h1step
          refine mul_left_cancel₀ h1q ?_
          rw [← mul_assoc, mul_neg, mul_div_cancel₀ _ h1q]
          linear_combination h1step
        have htwo : (1 + (1 : K)) ≠ 0 := by
          simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 h1 1
        have hlim : Tendsto (fun q : K ↦ -(q / (1 + q)) * ∑ j ∈ Finset.range m,
            (m.choose j : K) * (if hq : ‖q - 1‖ < 1 then qEulerNumber hp2 hq j else 0))
            (𝓝 1) (𝓝 (-(1 / (1 + 1)) * ∑ j ∈ Finset.range m,
              (m.choose j : K) * qEulerNumber hp2 h1 j)) :=
          ((tendsto_id.div (tendsto_const_nhds.add tendsto_id) htwo).neg).mul
            (tendsto_finsetSum (Finset.range m) fun j hj ↦
              (ih j (Finset.mem_range.mp hj)).const_mul (m.choose j : K))
        rw [← hrec h1] at hlim
        refine hlim.congr' ?_
        filter_upwards [Metric.ball_mem_nhds (1 : K) zero_lt_one] with q hq
        have hq' : ‖q - 1‖ < 1 := by simpa [dist_eq_norm] using hq
        simp only [hq', ↓reduceDIte, ← hrec hq']
  rw [← qEulerPoly_one_q hp2 (h1 := h1) x n, qEulerPoly_eq_sum_qEulerNumber hp2 h1 x n]
  have hsum : Tendsto (fun q : K ↦ ∑ m ∈ Finset.range (n + 1),
      (n.choose m : K) *
        (if hq : ‖q - 1‖ < 1 then qEulerNumber hp2 hq m else 0) * x ^ (n - m))
      (𝓝 1) (𝓝 (∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * qEulerNumber hp2 h1 m * x ^ (n - m))) :=
    tendsto_finsetSum (Finset.range (n + 1)) fun m _ ↦
      ((hnum m).const_mul (n.choose m : K)).mul_const (x ^ (n - m))
  refine hsum.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (1 : K) zero_lt_one] with q hq
  have hq' : ‖q - 1‖ < 1 := by simpa [dist_eq_norm] using hq
  simp only [hq', ↓reduceDIte, qEulerPoly_eq_sum_qEulerNumber hp2 hq' x n]

end QEulerProperties

/-! ### 3. Generating series and analytic $p$-adic integrals (2.1)–(2.6), (2.17)–(2.26) -/

section GeneratingSeries

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Continuous integrand $y \mapsto (1 + t)^{x + \lambda y}$ on $\mathbb{Z}_p$ for
$\lVert t \rVert < r_p$, $\lVert x \rVert \lVert t \rVert < r_p$, and $\lVert \lambda \rVert \le 1$.
-/
noncomputable def qPowOneAddAffineMap {t x lam : K} (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) (hlam : ‖lam‖ ≤ 1) : C(ℤ_[p], K) :=
  have ht1 : ‖1 - (1 + t)‖ < Padic.expRadius p := by
    simpa only [sub_add_cancel_left, norm_neg] using ht
  have hlamt : ‖lam‖ * ‖1 - (1 + t)‖ < Padic.expRadius p := by
    rw [show (1 : K) - (1 + t) = -t by ring, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg t) hlam).trans_lt ht
  ⟨fun y : ℤ_[p] ↦ Padic.qPow (1 + t) (affinePadicMap x lam y),
    by
      have hcont := (Padic.continuous_qPow_mul_padicInt ht1 hlamt).const_mul
        (Padic.qPow (1 + t) x)
      refine hcont.congr fun y ↦ ?_
      have hy : ‖lam * algebraMap ℚ_[p] K (y : ℚ_[p])‖ * ‖1 - (1 + t)‖ <
          Padic.expRadius p := by
        rw [norm_mul, mul_right_comm]
        have hy1 : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
          rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y
        exact (mul_le_of_le_one_right (by positivity) hy1).trans_lt hlamt
      have hx' : ‖x‖ * ‖1 - (1 + t)‖ < Padic.expRadius p := by
        simpa only [show (1 : K) - (1 + t) = -t by ring, norm_neg] using hx
      simp only [affinePadicMap_apply, Padic.qPow_add ht1 hx' hy]⟩

/-- Pointwise evaluation of `qPowOneAddAffineMap`. -/
@[simp] theorem qPowOneAddAffineMap_apply {t x lam : K} (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) (hlam : ‖lam‖ ≤ 1) (y : ℤ_[p]) :
    qPowOneAddAffineMap ht hx hlam y = Padic.qPow (1 + t) (affinePadicMap x lam y) := by rfl

/-- **Equation (2.1)** (`main.tex:129-130`): analytic $p$-adic fermionic $q$-integral of
$y \mapsto (1 + t)^{x + \lambda y}$ for $\lVert t \rVert < r_p$, $\lVert x \rVert \lVert t \rVert
< r_p$, and $\lVert \lambda \rVert \le 1$:
$\int_{\mathbb{Z}_p} (1 + t)^{x + \lambda y}\,\mathrm{d}\mu_{-q}(y) =
\frac{1 + q}{1 + q (1 + t)^\lambda} (1 + t)^x$. -/
theorem fermionicQIntegral_qPow_one_add_affine (hp2 : p ≠ 2) {q t x lam : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) (hlam : ‖lam‖ ≤ 1) :
    PadicInt.fermionicQIntegral p hp2 q hq (qPowOneAddAffineMap ht hx hlam) =
      (1 + q) / (1 + q * Padic.qPow (1 + t) lam) * Padic.qPow (1 + t) x := by
  have ht1 : ‖1 - (1 + t)‖ < Padic.expRadius p := by
    simpa only [sub_add_cancel_left, norm_neg] using ht
  have hlamt : ‖lam‖ * ‖1 - (1 + t)‖ < Padic.expRadius p := by
    rw [show (1 : K) - (1 + t) = -t by ring, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg t) hlam).trans_lt ht
  have hc1 : ‖Padic.qPow (1 + t) lam - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact (Padic.norm_one_sub_qPow_lt_expRadius ht1 hlamt).trans Padic.expRadius_lt_one
  have hrew : qPowOneAddAffineMap ht hx hlam =
      (Padic.qPow (1 + t) x) • PadicInt.padicQPow p (Padic.qPow (1 + t) lam) hc1 := by
    ext y
    have hy : ‖lam * algebraMap ℚ_[p] K (y : ℚ_[p])‖ * ‖1 - (1 + t)‖ <
        Padic.expRadius p := by
      rw [norm_mul, mul_right_comm]
      have hy1 : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y
      exact (mul_le_of_le_one_right (by positivity) hy1).trans_lt hlamt
    have hx' : ‖x‖ * ‖1 - (1 + t)‖ < Padic.expRadius p := by
      simpa only [show (1 : K) - (1 + t) = -t by ring, norm_neg] using hx
    simp only [qPowOneAddAffineMap_apply, ContinuousMap.smul_apply, smul_eq_mul,
      affinePadicMap_apply, Padic.qPow_add ht1 hx' hy]
    congr 1
    rw [← Padic.qPow_qPow ht1 hlamt,
      Padic.qPow_eq_padicQPow (Padic.norm_one_sub_qPow_lt_expRadius ht1 hlamt) y]
  rw [hrew, map_smul, smul_eq_mul, PadicInt.fermionicQIntegral_padicQPow hp2 hq hc1, mul_comm]

/-- **Equation (2.6)** (`main.tex:155-158`): analytic $p$-adic fermionic $q$-integral of
$y \mapsto \exp((x + y) t)$ for $\lVert t \rVert < r_p$ and $\lVert x \rVert \lVert t \rVert < r_p$:
$\int_{\mathbb{Z}_p} e^{(x + y) t}\,\mathrm{d}\mu_{-q}(y) = \frac{[2]_q}{q e^t + 1} e^{x t}$. -/
theorem fermionicQIntegral_exp_add_mul (hp2 : p ≠ 2) {q t x : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦ Padic.exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t),
          (Padic.contDiffOne_exp_add (p := p) (x := x) (t := t) (by
            rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul]
            exact max_lt ht hx)).continuous⟩ =
      QAnalogue.qInt q 2 / (q * Padic.exp t + 1) * Padic.exp (x * t) := by
  have hct : ‖Padic.exp t - 1‖ < 1 :=
    (Padic.norm_exp_sub_one_eq ht).trans_lt (ht.trans Padic.expRadius_lt_one)
  have hfun : (⟨fun y : ℤ_[p] ↦ Padic.exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t),
      (Padic.contDiffOne_exp_add (p := p) (x := x) (t := t) (by
        rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul]
        exact max_lt ht hx)).continuous⟩ : C(ℤ_[p], K)) =
      (Padic.exp (x * t)) • PadicInt.padicQPow p (Padic.exp t) hct := by
    ext y
    have hy1 : ‖algebraMap ℚ_[p] K (y : ℚ_[p]) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      have hy_le : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y
      exact (mul_le_of_le_one_left (norm_nonneg t) hy_le).trans_lt ht
    have hxt : ‖x * t‖ < Padic.expRadius p := by rwa [norm_mul]
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, add_mul,
      Padic.exp_add hxt hy1]
    congr 1
    have hdense : ∀ n : ℕ, Padic.exp (algebraMap ℚ_[p] K ((n : ℤ_[p]) : ℚ_[p]) * t) =
        PadicInt.padicQPow p (Padic.exp t) hct (n : ℤ_[p]) := fun n ↦ by
      rw [PadicInt.coe_natCast, map_natCast, PadicInt.padicQPow_natCast]
      induction n with
      | zero => simp
      | succ n ih =>
        have hnt : ‖(n : K) * t‖ < Padic.expRadius p := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg t)
            (IsUltrametricDist.norm_natCast_le_one K n)).trans_lt ht
        rw [Nat.cast_succ, add_mul, one_mul, Padic.exp_add hnt ht, ih, pow_succ]
    exact congrFun (PadicInt.denseRange_natCast.equalizer
      (by
        simpa only [zero_add] using (Padic.contDiffOne_exp_add (p := p) (x := (0 : K)) (t := t)
          (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)).continuous)
      (PadicInt.padicQPow p (Padic.exp t) hct).continuous
      (funext fun n ↦ by dsimp only [Function.comp_apply]; exact hdense n)) y
  rw [hfun, map_smul, smul_eq_mul, PadicInt.fermionicQIntegral_padicQPow hp2 hq hct,
    qInt_two, add_comm 1 (q * Padic.exp t), mul_comm]

omit [CompleteSpace K] in
private lemma norm_sum_padicInt_mul_lt {k : ℕ} {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (xs : Fin k → ℤ_[p]) (s : Finset (Fin k)) :
    ‖(∑ i ∈ s, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t‖ < Padic.expRadius p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_mul, norm_zero] using Padic.expRadius_pos (p := p)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mul]
    have ha' : ‖algebraMap ℚ_[p] K (xs a : ℚ_[p]) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      have hle : ‖algebraMap ℚ_[p] K (xs a : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one (xs a)
      exact (mul_le_of_le_one_left (norm_nonneg t) hle).trans_lt ht
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' ih)

private lemma exp_sum_padicInt_mul_eq_prod {k : ℕ} {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (xs : Fin k → ℤ_[p]) (s : Finset (Fin k)) :
    Padic.exp ((∑ i ∈ s, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t) =
      ∏ i ∈ s, Padic.exp (algebraMap ℚ_[p] K (xs i : ℚ_[p]) * t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mul, Finset.prod_insert ha]
    have ha' : ‖algebraMap ℚ_[p] K (xs a : ℚ_[p]) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      have hle : ‖algebraMap ℚ_[p] K (xs a : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one (xs a)
      exact (mul_le_of_le_one_left (norm_nonneg t) hle).trans_lt ht
    rw [Padic.exp_add ha' (norm_sum_padicInt_mul_lt ht xs s), ih]

/-- Continuous multivariate exponential integrand
$(x_1, \dots, x_k) \mapsto \exp((x_1 + \cdots + x_k + x) t)$ on $\mathbb{Z}_p^k$ for
$\lVert t \rVert < r_p$ and $\lVert x \rVert \lVert t \rVert < r_p$. -/
noncomputable def expMultiAffineMap (k : ℕ) {t x : K} (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) : C(Fin k → ℤ_[p], K) :=
  ⟨fun xs : Fin k → ℤ_[p] ↦ Padic.exp (multiAffinePadicMap k x 1 xs * t),
    by
      have h1 : Continuous fun y : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (y : ℚ_[p]) * t) := by
        simpa only [zero_add] using (Padic.contDiffOne_exp_add (p := p) (x := (0 : K)) (t := t)
          (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)).continuous
      have hcont : Continuous fun xs : Fin k → ℤ_[p] ↦
          (∏ j : Fin k, Padic.exp (algebraMap ℚ_[p] K (xs j : ℚ_[p]) * t)) * Padic.exp (x * t) :=
        (continuous_finsetProd _ fun j _ ↦ h1.comp (continuous_apply j)).mul continuous_const
      refine hcont.congr fun xs ↦ ?_
      have hxt : ‖x * t‖ < Padic.expRadius p := by rwa [norm_mul]
      simp only [multiAffinePadicMap_apply, one_mul, add_mul,
        Padic.exp_add (norm_sum_padicInt_mul_lt ht xs Finset.univ) hxt,
        exp_sum_padicInt_mul_eq_prod ht xs Finset.univ]⟩

/-- Pointwise evaluation of `expMultiAffineMap`. -/
@[simp] theorem expMultiAffineMap_apply (k : ℕ) {t x : K} (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) (xs : Fin k → ℤ_[p]) :
    expMultiAffineMap k ht hx xs = Padic.exp (multiAffinePadicMap k x 1 xs * t) := by rfl

/-- **Equation (2.18) analytic $k$-fold integral** (`main.tex:244-246`): for $\lVert t \rVert <
r_p$ and $\lVert x \rVert \lVert t \rVert < r_p$,
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} e^{(x_1 + \cdots + x_k + x) t}\,
\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k) =
\left(\frac{[2]_q}{q e^t + 1}\right)^k e^{x t}$. -/
theorem iteratedFermionicQIntegral_exp_multiAffine_mul (hp2 : p ≠ 2) {q t x : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖t‖ < Padic.expRadius p) :
    iteratedFermionicQIntegral hp2 q hq k (expMultiAffineMap k ht hx) =
      (QAnalogue.qInt q 2 / (q * Padic.exp t + 1)) ^ k * Padic.exp (x * t) := by
  let g0 : C(ℤ_[p], K) :=
    ⟨fun y : ℤ_[p] ↦ Padic.exp ((0 + algebraMap ℚ_[p] K (y : ℚ_[p])) * t),
      (Padic.contDiffOne_exp_add (p := p) (x := (0 : K)) (t := t) (by
        simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)).continuous⟩
  have hrew : expMultiAffineMap k ht hx =
      (Padic.exp (x * t)) •
        ⟨fun xs : Fin k → ℤ_[p] ↦ ∏ j : Fin k, g0 (xs j),
          continuous_finsetProd _ fun j _ ↦ g0.continuous.comp (continuous_apply j)⟩ := by
    ext xs
    have hxt : ‖x * t‖ < Padic.expRadius p := by rwa [norm_mul]
    simp only [expMultiAffineMap_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk,
      g0, zero_add, multiAffinePadicMap_apply, one_mul, add_mul,
      Padic.exp_add (norm_sum_padicInt_mul_lt ht xs Finset.univ) hxt,
      exp_sum_padicInt_mul_eq_prod ht xs Finset.univ]
    exact mul_comm _ _
  have h0x : ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p := by
    simpa only [norm_zero, zero_mul] using Padic.expRadius_pos (p := p)
  have hg0 : PadicInt.fermionicQIntegral p hp2 q hq g0 =
      QAnalogue.qInt q 2 / (q * Padic.exp t + 1) := by
    simpa only [g0, zero_mul, Padic.exp_zero, mul_one] using
      fermionicQIntegral_exp_add_mul hp2 hq ht h0x
  rw [hrew, map_smul, smul_eq_mul, iteratedFermionicQIntegral_prod hp2 hq k (fun _ ↦ g0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg0, mul_comm]

/-- Exponential generating series $\sum_{n=0}^\infty E_{n,q}^{(k)}(x) \frac{X^n}{n!} \in
K\llbracket X \rrbracket$ of the higher-order $q$-Euler polynomials from equation (2.18)
(`main.tex:246`). -/
noncomputable def higherOrderQEulerSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * higherOrderQEulerPoly hp2 hq k x n

/-- Definitional unfolding of `higherOrderQEulerSeries`. -/
theorem higherOrderQEulerSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) :
    higherOrderQEulerSeries hp2 hq k x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * higherOrderQEulerPoly hp2 hq k x n := by rfl

/-- Degree-$n$ coefficient of `higherOrderQEulerSeries`. -/
@[simp] theorem coeff_higherOrderQEulerSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) (n : ℕ) :
    PowerSeries.coeff n (higherOrderQEulerSeries hp2 hq k x) =
      (n.factorial : K)⁻¹ * higherOrderQEulerPoly hp2 hq k x n := by
  rw [higherOrderQEulerSeries_def, PowerSeries.coeff_mk]

/-- Exponential generating series $\sum_{n=0}^\infty E_{n,q}(x) \frac{X^n}{n!} \in
K\llbracket X \rrbracket$ of the $q$-Euler polynomials from equation (2.5) (`main.tex:150`). -/
noncomputable def qEulerSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) : K⟦X⟧ :=
  higherOrderQEulerSeries hp2 hq 1 x

/-- Definitional unfolding of `qEulerSeries`. -/
theorem qEulerSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    qEulerSeries hp2 hq x = higherOrderQEulerSeries hp2 hq 1 x := by rfl

/-- Degree-$n$ coefficient of `qEulerSeries`. -/
@[simp] theorem coeff_qEulerSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    PowerSeries.coeff n (qEulerSeries hp2 hq x) =
      (n.factorial : K)⁻¹ * qEulerPoly hp2 hq x n := by
  rw [qEulerSeries_def, coeff_higherOrderQEulerSeries, higherOrderQEulerPoly_one]

/-- **Equation (2.5)** (`main.tex:150`):
$(q e^X + 1) \sum_{n=0}^\infty E_{n,q}(x) \frac{X^n}{n!} = [2]_q e^{x X}$ in
$K\llbracket X \rrbracket$. -/
theorem q_mul_exp_add_one_mul_qEulerSeries [Algebra ℚ K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) :
    (q • PowerSeries.exp K + 1) * qEulerSeries hp2 hq x =
      QAnalogue.qInt q 2 • PowerSeries.rescale x (PowerSeries.exp K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ext n
  rw [add_mul, map_add, one_mul, smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, coeff_qEulerSeries, smul_eq_mul,
    smul_eq_mul, one_div, map_inv₀, map_natCast]
  have hmul : PowerSeries.coeff n (PowerSeries.exp K * qEulerSeries hp2 hq x) =
      (n.factorial : K)⁻¹ * qEulerPoly hp2 hq (x + 1) n := by
    have hadd := higherOrderQEulerPoly_add hp2 hq 1 x 1 n
    simp only [higherOrderQEulerPoly_one, one_pow, mul_one] at hadd
    rw [PowerSeries.coeff_mul, hadd, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : (n.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    dsimp only
    rw [PowerSeries.coeff_exp, coeff_qEulerSeries, one_div, map_inv₀,
      map_natCast, Nat.sub_sub_self hle, ← Nat.choose_mul_factorial_mul_factorial hle,
      Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
    calc ((n - m).factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * qEulerPoly hp2 hq x m)
        = 1 * ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹ * qEulerPoly hp2 hq x m) := by ring
      _ = ((n.choose m : K) * (n.choose m : K)⁻¹) *
            ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹ * qEulerPoly hp2 hq x m) := by
          rw [mul_inv_cancel₀ hch]
      _ = ((n.choose m : K)⁻¹ * (m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹) *
            ((n.choose m : K) * qEulerPoly hp2 hq x m) := by ring
  rw [hmul, ← mul_left_comm (n.factorial : K)⁻¹, ← mul_add, qEulerPoly_add_one hp2 hq x n]
  ring

/-- Order-addition convolution for the higher-order $q$-Euler numbers:
$E_{n,q}^{(k + 1)} = \sum_{m=0}^n \binom{n}{m} E_{m,q} E_{n - m, q}^{(k)}$. -/
theorem higherOrderQEulerNumber_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k n : ℕ) :
    higherOrderQEulerNumber hp2 hq (k + 1) n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * qEulerNumber hp2 hq m *
          higherOrderQEulerNumber hp2 hq k (n - m) := by
  rw [higherOrderQEulerNumber_def, higherOrderQEulerPoly_def, iteratedFermionicQIntegral_succ]
  have hslice : ∀ x : ℤ_[p],
      (((multiAffinePadicMap (p := p) (k + 1) (0 : K) (1 : K)) ^ n).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
          continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩) =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : K) * ((affinePadicMap (p := p) (0 : K) (1 : K)) ^ m) x) •
          ((multiAffinePadicMap (p := p) k (0 : K) (1 : K)) ^ (n - m)) := fun x ↦ by
    ext xs
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.pow_apply,
      multiAffinePadicMap_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
      add_zero, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      affinePadicMap_apply, zero_add]
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hinner : PadicInt.fermionicQIntegral p hp2 q hq
      ⟨fun x : ℤ_[p] ↦ iteratedFermionicQIntegral hp2 q hq k
        ((((multiAffinePadicMap (p := p) (k + 1) (0 : K) (1 : K)) ^ n).comp
          ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
            continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩)),
        (iteratedFermionicQIntegral hp2 q hq k).continuous.comp
          ((((multiAffinePadicMap (p := p) (k + 1) (0 : K) (1 : K)) ^ n).comp
            ⟨fun z : ℤ_[p] × (Fin k → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2,
              continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩).curry.continuous)⟩ =
      PadicInt.fermionicQIntegral p hp2 q hq
        (∑ m ∈ Finset.range (n + 1),
          ((n.choose m : K) * iteratedFermionicQIntegral hp2 q hq k
            ((multiAffinePadicMap (p := p) k (0 : K) (1 : K)) ^ (n - m))) •
            ((affinePadicMap (p := p) (0 : K) (1 : K)) ^ m)) := by
    refine congrArg _ (ContinuousMap.ext fun x ↦ ?_)
    simp only [ContinuousMap.coe_mk, hslice x, map_sum, map_smul, smul_eq_mul,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, qEulerNumber_def, qEulerPoly_def,
    higherOrderQEulerNumber_def, higherOrderQEulerPoly_def]
  ring

/-- Appell factorization of `higherOrderQEulerSeries`:
$\sum_{n=0}^\infty E_{n,q}^{(k)}(x) \frac{X^n}{n!} =
\left(\sum_{m=0}^\infty E_{m,q}^{(k)} \frac{X^m}{m!}\right) e^{x X}$. -/
theorem higherOrderQEulerSeries_eq_zero_mul_exp [Algebra ℚ K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) :
    higherOrderQEulerSeries hp2 hq k x =
      higherOrderQEulerSeries hp2 hq k 0 * PowerSeries.rescale x (PowerSeries.exp K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ext n
  have hadd := higherOrderQEulerPoly_add hp2 hq k 0 x n
  rw [zero_add] at hadd
  rw [coeff_higherOrderQEulerSeries, hadd, Finset.mul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (n.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  dsimp only
  rw [coeff_higherOrderQEulerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div,
    map_inv₀, map_natCast, ← Nat.choose_mul_factorial_mul_factorial hle, Nat.cast_mul,
    Nat.cast_mul, mul_inv, mul_inv]
  calc ((n.choose m : K)⁻¹ * (m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹) *
        ((n.choose m : K) * higherOrderQEulerPoly hp2 hq k 0 m * x ^ (n - m))
      = ((n.choose m : K) * (n.choose m : K)⁻¹) *
          ((m.factorial : K)⁻¹ * higherOrderQEulerPoly hp2 hq k 0 m *
            (x ^ (n - m) * ((n - m).factorial : K)⁻¹)) := by ring
    _ = (m.factorial : K)⁻¹ * higherOrderQEulerPoly hp2 hq k 0 m *
          (x ^ (n - m) * ((n - m).factorial : K)⁻¹) := by rw [mul_inv_cancel₀ hch, one_mul]

/-- Order-$k$ power factorization for the $q$-Euler number generating series:
$\sum_{n=0}^\infty E_{n,q}^{(k)} \frac{X^n}{n!} =
\left(\sum_{m=0}^\infty E_{m,q} \frac{X^m}{m!}\right)^k$. -/
theorem higherOrderQEulerSeries_zero_eq_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) :
    higherOrderQEulerSeries hp2 hq k 0 = (qEulerSeries hp2 hq 0) ^ k := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  induction k with
  | zero =>
    ext n
    rw [pow_zero, coeff_higherOrderQEulerSeries, higherOrderQEulerPoly_def,
      iteratedFermionicQIntegral_zero, ContinuousMap.pow_apply, multiAffinePadicMap_apply,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp [zero_pow hn]
  | succ k ih =>
    ext n
    rw [pow_succ', ← ih, PowerSeries.coeff_mul, coeff_higherOrderQEulerSeries,
      ← higherOrderQEulerNumber_def, higherOrderQEulerNumber_succ, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : (n.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    dsimp only
    rw [coeff_qEulerSeries, coeff_higherOrderQEulerSeries, ← qEulerNumber_def,
      ← higherOrderQEulerNumber_def, ← Nat.choose_mul_factorial_mul_factorial hle,
      Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
    calc ((n.choose m : K)⁻¹ * (m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹) *
          ((n.choose m : K) * qEulerNumber hp2 hq m * higherOrderQEulerNumber hp2 hq k (n - m))
        = ((n.choose m : K) * (n.choose m : K)⁻¹) *
            ((m.factorial : K)⁻¹ * qEulerNumber hp2 hq m *
              (((n - m).factorial : K)⁻¹ * higherOrderQEulerNumber hp2 hq k (n - m))) := by ring
      _ = (m.factorial : K)⁻¹ * qEulerNumber hp2 hq m *
            (((n - m).factorial : K)⁻¹ * higherOrderQEulerNumber hp2 hq k (n - m)) := by
          rw [mul_inv_cancel₀ hch, one_mul]

/-- **Equation (2.18) formal generating function** (`main.tex:246`): for all $k \in \mathbb{N}$,
$(q e^X + 1)^k \sum_{n=0}^\infty E_{n,q}^{(k)}(x) \frac{X^n}{n!} = [2]_q^k e^{x X}$ in
$K\llbracket X \rrbracket$. -/
theorem q_mul_exp_add_one_pow_mul_higherOrderQEulerSeries [Algebra ℚ K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) :
    (q • PowerSeries.exp K + 1) ^ k * higherOrderQEulerSeries hp2 hq k x =
      (QAnalogue.qInt q 2) ^ k • PowerSeries.rescale x (PowerSeries.exp K) := by
  have hres0 : PowerSeries.rescale (0 : K) (PowerSeries.exp K) = 1 := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp [zero_pow hn]
  have hbase : (q • PowerSeries.exp K + 1) * qEulerSeries hp2 hq 0 =
      QAnalogue.qInt q 2 • (1 : K⟦X⟧) := by
    simpa only [hres0] using q_mul_exp_add_one_mul_qEulerSeries hp2 hq 0
  rw [higherOrderQEulerSeries_eq_zero_mul_exp, higherOrderQEulerSeries_zero_eq_pow,
    ← mul_assoc, ← mul_pow, hbase, smul_pow, one_pow, smul_mul_assoc, one_mul]

/-- Exponential generating series $\sum_{n=0}^\infty Bl_{n,q}^{(k)}(x \mid \lambda) \frac{X^n}{n!}
\in K\llbracket X \rrbracket$ of the higher-order $q$-Boole polynomials of the first kind from
equation (2.23) (`main.tex:293`). -/
noncomputable def higherOrderQBooleSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * higherOrderQBoolePoly hp2 hq k x lam n

/-- Definitional unfolding of `higherOrderQBooleSeries`. -/
theorem higherOrderQBooleSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) :
    higherOrderQBooleSeries hp2 hq k x lam =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * higherOrderQBoolePoly hp2 hq k x lam n := by rfl

/-- Degree-$n$ coefficient of `higherOrderQBooleSeries`. -/
@[simp] theorem coeff_higherOrderQBooleSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) :
    PowerSeries.coeff n (higherOrderQBooleSeries hp2 hq k x lam) =
      (n.factorial : K)⁻¹ * higherOrderQBoolePoly hp2 hq k x lam n := by
  rw [higherOrderQBooleSeries_def, PowerSeries.coeff_mk]

/-- Exponential generating series $\sum_{n=0}^\infty Bl_{n,q}^{(k)}(\lambda) \frac{X^n}{n!} \in
K\llbracket X \rrbracket$ of the higher-order $q$-Boole numbers of the first kind from equation
(2.17) (`main.tex:230`). -/
noncomputable def higherOrderQBooleNumberSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) : K⟦X⟧ :=
  higherOrderQBooleSeries hp2 hq k 0 lam

/-- Definitional unfolding of `higherOrderQBooleNumberSeries`. -/
theorem higherOrderQBooleNumberSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) :
    higherOrderQBooleNumberSeries hp2 hq k lam = higherOrderQBooleSeries hp2 hq k 0 lam := by rfl

/-- Degree-$n$ coefficient of `higherOrderQBooleNumberSeries`. -/
@[simp] theorem coeff_higherOrderQBooleNumberSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) (n : ℕ) :
    PowerSeries.coeff n (higherOrderQBooleNumberSeries hp2 hq k lam) =
      (n.factorial : K)⁻¹ * higherOrderQBooleNumber hp2 hq k lam n := by
  rw [higherOrderQBooleNumberSeries_def, coeff_higherOrderQBooleSeries,
    higherOrderQBooleNumber_def]

/-- Exponential generating series $\sum_{n=0}^\infty Bl_{n,q}(x \mid \lambda) \frac{X^n}{n!} \in
K\llbracket X \rrbracket$ of the $q$-Boole polynomials from equation (2.2) (`main.tex:134`). -/
noncomputable def qBooleSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) : K⟦X⟧ :=
  higherOrderQBooleSeries hp2 hq 1 x lam

/-- Definitional unfolding of `qBooleSeries`. -/
theorem qBooleSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBooleSeries hp2 hq x lam = higherOrderQBooleSeries hp2 hq 1 x lam := by rfl

/-- Degree-$n$ coefficient of `qBooleSeries`. -/
@[simp] theorem coeff_qBooleSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) :
    PowerSeries.coeff n (qBooleSeries hp2 hq x lam) =
      (n.factorial : K)⁻¹ * qBoolePoly hp2 hq x lam n := by
  rw [qBooleSeries_def, coeff_higherOrderQBooleSeries, higherOrderQBoolePoly_one]

/-- Exponential generating series $\sum_{n=0}^\infty Ch_{n,q}(x) \frac{X^n}{n!} \in
K\llbracket X \rrbracket$ of the $q$-Changhee polynomials from equation (2.10) (`main.tex:190`). -/
noncomputable def qChangheeSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n

/-- Definitional unfolding of `qChangheeSeries`. -/
theorem qChangheeSeries_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    qChangheeSeries hp2 hq x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n := by rfl

/-- Degree-$n$ coefficient of `qChangheeSeries`. -/
@[simp] theorem coeff_qChangheeSeries (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    PowerSeries.coeff n (qChangheeSeries hp2 hq x) =
      (n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n := by
  rw [qChangheeSeries_def, PowerSeries.coeff_mk]

end GeneratingSeries

/-! ### 4. Theorems 2.1–2.8 and Corollary 2.3 -/

section MainFirstKindTheorems

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (2.3) / Theorem 2.1 (part 2)** (`main.tex:138, 176`):
$\int_{\mathbb{Z}_p} \binom{x + \lambda y}{n}\,\mathrm{d}\mu_{-q}(y) =
\frac{[2]_q}{n!} Bl_{n,q}(x \mid \lambda)$. -/
theorem fermionicQIntegral_choose_eq_qBoolePoly (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        (((n.factorial : K)⁻¹) • descPochhammerComp (affinePadicMap x lam) n) =
      QAnalogue.qInt q 2 / (n.factorial : K) * qBoolePoly hp2 hq x lam n := by
  have h1q : QAnalogue.qInt q 2 ≠ 0 := by
    rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  rw [map_smul, smul_eq_mul, qBoolePoly_def, div_mul_eq_mul_div, ← mul_assoc,
    mul_inv_cancel₀ h1q, one_mul, div_eq_inv_mul]

/-- Continuous binomial-coefficient integrand $y \mapsto \binom{x + \lambda y}{n}$ on
$\mathbb{Z}_p$. -/
noncomputable def ringChooseAffineMap [BinomialRing K] (x lam : K) (n : ℕ) : C(ℤ_[p], K) :=
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ⟨fun y : ℤ_[p] ↦ Ring.choose (affinePadicMap x lam y) n,
    by
      have hcont := ((((n.factorial : K)⁻¹) •
        descPochhammerComp (affinePadicMap (p := p) x lam) n) : C(ℤ_[p], K)).continuous
      refine hcont.congr fun y ↦ ?_
      rw [ContinuousMap.smul_apply, smul_eq_mul, descPochhammerComp_apply,
        ringChoose_eq_inv_factorial_mul_descPochhammer_eval]⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Pointwise evaluation of `ringChooseAffineMap`. -/
@[simp] theorem ringChooseAffineMap_apply [BinomialRing K] (x lam : K) (n : ℕ) (y : ℤ_[p]) :
    ringChooseAffineMap x lam n y = Ring.choose (affinePadicMap x lam y) n := by rfl

/-- Pointwise form of **Equation (2.3) / Theorem 2.1 (part 2)** (`main.tex:138, 176`) using
`Ring.choose`:
$\int_{\mathbb{Z}_p} \binom{x + \lambda y}{n}\,\mathrm{d}\mu_{-q}(y) =
\frac{[2]_q}{n!} Bl_{n,q}(x \mid \lambda)$. -/
theorem fermionicQIntegral_ringChoose_eq_qBoolePoly [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq (ringChooseAffineMap x lam n) =
      QAnalogue.qInt q 2 / (n.factorial : K) * qBoolePoly hp2 hq x lam n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [← fermionicQIntegral_choose_eq_qBoolePoly hp2 hq x lam n]
  congr 1; ext y
  rw [ringChooseAffineMap_apply, ContinuousMap.smul_apply, smul_eq_mul, descPochhammerComp_apply,
    ringChoose_eq_inv_factorial_mul_descPochhammer_eval]

/-- **Theorem 2.8** (`main.tex:335-339`): for $n \ge 0$, $k \in \mathbb{N}$, and $\lambda \ne 0$,
$Bl_{n,q}^{(k)}(x \mid \lambda) =
\frac{1}{[2]_q^k} \sum_{l=0}^n S_1(n, l) \lambda^l E_{l,q}^{(k)}(x / \lambda)$. -/
theorem higherOrderQBoolePoly_eq_sum_signedStirlingFirst (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x : K) {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    higherOrderQBoolePoly hp2 hq k x lam n =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : K) * lam ^ l *
            higherOrderQEulerPoly hp2 hq k (x / lam) l := by
  have hfun : descPochhammerComp (multiAffinePadicMap (p := p) k x lam) n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : K) • ((multiAffinePadicMap (p := p) k x lam) ^ l) := by
    ext xs
    simp only [descPochhammerComp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, ContinuousMap.pow_apply, smul_eq_mul,
      descPochhammer_eval_eq_sum_signedStirlingFirst]
  rw [higherOrderQBoolePoly_def, hfun, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul,
    iteratedFermionicQIntegral_multiAffinePadicMap_pow hp2 hq k x hlam l, mul_assoc]

/-- **Theorem 2.1 (part 1)** (`main.tex:170-174`): for $n \ge 0$ and $\lambda \ne 0$,
$Bl_{n,q}(x \mid \lambda) =
\frac{1}{[2]_q} \sum_{m=0}^n \lambda^m E_{m,q}(x / \lambda) S_1(n, m)$. -/
theorem qBoolePoly_eq_sum_qEulerPoly_signedStirlingFirst (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    qBoolePoly hp2 hq x lam n =
      (QAnalogue.qInt q 2)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          lam ^ m * qEulerPoly hp2 hq (x / lam) m * (Nat.signedStirlingFirst n m : K) := by
  rw [← higherOrderQBoolePoly_one,
    higherOrderQBoolePoly_eq_sum_signedStirlingFirst hp2 hq 1 x hlam n, pow_one]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [higherOrderQEulerPoly_one]; ring

/-- **Equation (2.9)** (`main.tex:185-187`): when $\lambda = 1$,
$Bl_{n,q}(x \mid 1) = \frac{1}{[2]_q} \int_{\mathbb{Z}_p} (x + y)_n\,\mathrm{d}\mu_{-q}(y)$. -/
theorem qBoolePoly_one_right (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    qBoolePoly hp2 hq x 1 n =
      (QAnalogue.qInt q 2)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq (descPochhammerComp (affinePadicMap x 1) n) :=
  qBoolePoly_def hp2 hq x 1 n

/-- **Equation (2.13)** (`main.tex:202-204`):
$Bl_{n,q}(x \mid 1) = \frac{1}{[2]_q} Ch_{n,q}(x)$. -/
theorem qBoolePoly_one_eq_inv_qInt_two_mul_qChangheePoly (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    qBoolePoly hp2 hq x 1 n = (QAnalogue.qInt q 2)⁻¹ * qChangheePoly hp2 hq x n := by
  rw [qBoolePoly_def, qChangheePoly_def]

/-- **Theorem 2.7** (`main.tex:321-325`): for $m \ge 0$, $k \in \mathbb{N}$, and $\lambda \ne 0$,
$\sum_{n=0}^m Bl_{n,q}^{(k)}(x \mid \lambda) S_2(m, n) =
\frac{1}{[2]_q^k} \lambda^m E_{m,q}^{(k)}(x / \lambda)$. -/
theorem sum_higherOrderQBoolePoly_stirlingSecond_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        higherOrderQBoolePoly hp2 hq k x lam n * (Nat.stirlingSecond m n : K) =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ * (lam ^ m * higherOrderQEulerPoly hp2 hq k (x / lam) m) := by
  have hfun : (multiAffinePadicMap (p := p) k x lam) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m n : K) •
          descPochhammerComp (multiAffinePadicMap (p := p) k x lam) n := by
    ext xs
    simp only [ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, descPochhammerComp_apply,
      pow_eq_sum_stirlingSecond_descPochhammer_eval]
  rw [← iteratedFermionicQIntegral_multiAffinePadicMap_pow hp2 hq k x hlam m,
    hfun, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul, higherOrderQBoolePoly_def]; ring

/-- **Theorem 2.2** (`main.tex:218-222`): for $m \ge 0$ and $\lambda \ne 0$,
$\sum_{n=0}^m Bl_{n,q}(x \mid \lambda) S_2(m, n) =
\frac{1}{[2]_q} E_{m,q}(x / \lambda) \lambda^m$. -/
theorem sum_qBoolePoly_stirlingSecond_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) {lam : K} (hlam : lam ≠ 0) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), qBoolePoly hp2 hq x lam n * (Nat.stirlingSecond m n : K) =
      (QAnalogue.qInt q 2)⁻¹ * qEulerPoly hp2 hq (x / lam) m * lam ^ m := by
  have h := sum_higherOrderQBoolePoly_stirlingSecond_eq hp2 hq 1 x hlam m
  simp only [higherOrderQBoolePoly_one, pow_one, higherOrderQEulerPoly_one] at h
  rw [h]; ring

/-- **Theorem 2.4** (`main.tex:261-265`): for $n \ge 0$, $k \in \mathbb{N}$, and any
$\lambda \in K$,
$Bl_{n,q}^{(k)}(\lambda) = \frac{1}{[2]_q^k} \sum_{l=0}^n S_1(n, l) \lambda^l E_{l,q}^{(k)}$. -/
theorem higherOrderQBooleNumber_eq_sum_signedStirlingFirst (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (lam : K) (n : ℕ) :
    higherOrderQBooleNumber hp2 hq k lam n =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : K) * lam ^ l * higherOrderQEulerNumber hp2 hq k l := by
  have hfun : descPochhammerComp (multiAffinePadicMap (p := p) k 0 lam) n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : K) • ((multiAffinePadicMap (p := p) k 0 lam) ^ l) := by
    ext xs
    simp only [descPochhammerComp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, ContinuousMap.pow_apply, smul_eq_mul,
      descPochhammer_eval_eq_sum_signedStirlingFirst]
  rw [higherOrderQBooleNumber_def, higherOrderQBoolePoly_def, hfun, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul,
    iteratedFermionicQIntegral_multiAffinePadicMap_zero_pow hp2 hq k lam l, mul_assoc]

/-- **Theorem 2.5** (`main.tex:279-283`): for $m \ge 0$, $k \in \mathbb{N}$, and any
$\lambda \in K$,
$\sum_{n=0}^m Bl_{n,q}^{(k)}(\lambda) S_2(m, n) =
\frac{1}{[2]_q^k} E_{m,q}^{(k)} \lambda^m$. -/
theorem sum_higherOrderQBooleNumber_stirlingSecond_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        higherOrderQBooleNumber hp2 hq k lam n * (Nat.stirlingSecond m n : K) =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ * higherOrderQEulerNumber hp2 hq k m * lam ^ m := by
  have hfun : (multiAffinePadicMap (p := p) k 0 lam) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m n : K) •
          descPochhammerComp (multiAffinePadicMap (p := p) k 0 lam) n := by
    ext xs
    simp only [ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, descPochhammerComp_apply,
      pow_eq_sum_stirlingSecond_descPochhammer_eval]
  have hint := iteratedFermionicQIntegral_multiAffinePadicMap_zero_pow hp2 hq k lam m
  rw [hfun, map_sum] at hint
  have hmul := congrArg (fun z : K ↦ ((QAnalogue.qInt q 2) ^ k)⁻¹ * z) hint
  change ((QAnalogue.qInt q 2) ^ k)⁻¹ * ∑ n ∈ Finset.range (m + 1), _ =
    ((QAnalogue.qInt q 2) ^ k)⁻¹ * (lam ^ m * higherOrderQEulerNumber hp2 hq k m) at hmul
  rw [Finset.mul_sum] at hmul
  refine Eq.trans ?_ (hmul.trans (by ring))
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul, higherOrderQBooleNumber_def, higherOrderQBoolePoly_def]; ring

/-- **Theorem 2.6** (`main.tex:304-308`): for $n \ge 0$, $k \in \mathbb{N}$, and $x, \lambda \in K$,
$Bl_{n,q}^{(k)}(x \mid \lambda) =
\sum_{m=0}^n \binom{n}{m} Bl_{n - m, q}^{(k)}(\lambda) (x)_m$. -/
theorem higherOrderQBoolePoly_eq_sum_choose_descPochhammer (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) (n : ℕ) :
    higherOrderQBoolePoly hp2 hq k x lam n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * higherOrderQBooleNumber hp2 hq k lam (n - m) *
          (descPochhammer K m).eval x := by
  have hfun : descPochhammerComp (multiAffinePadicMap (p := p) k x lam) n =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : K) * (descPochhammer K m).eval x) •
          descPochhammerComp (multiAffinePadicMap (p := p) k 0 lam) (n - m) := by
    ext xs
    simp only [descPochhammerComp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, multiAffinePadicMap_apply, add_zero]
    rw [descPochhammer_eval_add]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [higherOrderQBoolePoly_def, hfun, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, higherOrderQBooleNumber_def, higherOrderQBoolePoly_def]; ring

/-- Order-addition convolution recurrence for $Bl_{n,q}^{(k)}(\lambda)$:
$Bl_{n,q}^{(k + 1)}(\lambda) =
\sum_{m=0}^n \binom{n}{m} Bl_{m,q}(\lambda) Bl_{n - m, q}^{(k)}(\lambda)$. -/
theorem higherOrderQBooleNumber_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) (n : ℕ) :
    higherOrderQBooleNumber hp2 hq (k + 1) lam n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) * qBooleNumber hp2 hq lam m *
          higherOrderQBooleNumber hp2 hq k lam (n - m) := by
  rw [higherOrderQBooleNumber_def, higherOrderQBoolePoly_def,
    iteratedFermionicQIntegral_succ]
  have hslice : ∀ x : ℤ_[p],
      (descPochhammerComp (multiAffinePadicMap (p := p) (k + 1) 0 lam) n).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
          continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩ =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : K) *
          descPochhammerComp (affinePadicMap (p := p) 0 lam) m x) •
          descPochhammerComp (multiAffinePadicMap (p := p) k 0 lam) (n - m) := fun x ↦ by
    ext xs
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, descPochhammerComp_apply,
      multiAffinePadicMap_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_zero,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      affinePadicMap_apply, zero_add]
    rw [add_comm (lam * algebraMap ℚ_[p] K (x : ℚ_[p])), descPochhammer_eval_add]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hinner : PadicInt.fermionicQIntegral p hp2 q hq
      ⟨fun x : ℤ_[p] ↦ iteratedFermionicQIntegral hp2 q hq k
        ((descPochhammerComp (multiAffinePadicMap (p := p) (k + 1) 0 lam) n).comp
          ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
            continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩),
        (iteratedFermionicQIntegral hp2 q hq k).continuous.comp
          ((descPochhammerComp (multiAffinePadicMap (p := p) (k + 1) 0 lam) n).comp
            ⟨fun z : ℤ_[p] × (Fin k → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2,
              continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩).curry.continuous⟩ =
      PadicInt.fermionicQIntegral p hp2 q hq
        (∑ m ∈ Finset.range (n + 1),
          ((n.choose m : K) * iteratedFermionicQIntegral hp2 q hq k
            (descPochhammerComp (multiAffinePadicMap (p := p) k 0 lam) (n - m))) •
            descPochhammerComp (affinePadicMap (p := p) 0 lam) m) := by
    refine congrArg _ (ContinuousMap.ext fun x ↦ ?_)
    simp only [ContinuousMap.coe_mk, hslice x, map_sum, map_smul, smul_eq_mul,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hinner, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, qBooleNumber_def, qBoolePoly_def,
    higherOrderQBooleNumber_def, higherOrderQBoolePoly_def, pow_succ', mul_inv]
  ring

/-- **Equation (2.17) generating power identity** (`main.tex:233`):
$\sum_{n=0}^\infty Bl_{n,q}^{(k)}(\lambda) \frac{X^n}{n!} =
\left(\sum_{l=0}^\infty Bl_{l,q}(\lambda) \frac{X^l}{l!}\right)^k$ in $K\llbracket X \rrbracket$. -/
theorem higherOrderQBooleNumberSeries_eq_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (lam : K) :
    higherOrderQBooleNumberSeries hp2 hq k lam =
      (qBooleSeries hp2 hq 0 lam) ^ k := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  induction k with
  | zero =>
    ext n
    rw [pow_zero, coeff_higherOrderQBooleNumberSeries, higherOrderQBooleNumber_def,
      higherOrderQBoolePoly_def, pow_zero, inv_one, one_mul, iteratedFermionicQIntegral_zero,
      descPochhammerComp_apply, multiAffinePadicMap_apply, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add, descPochhammer_eval_zero, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  | succ k ih =>
    ext n
    rw [pow_succ', ← ih, PowerSeries.coeff_mul, coeff_higherOrderQBooleNumberSeries,
      higherOrderQBooleNumber_succ, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : (n.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [coeff_qBooleSeries, coeff_higherOrderQBooleNumberSeries, ← qBooleNumber_def,
      ← Nat.choose_mul_factorial_mul_factorial hle, Nat.cast_mul, Nat.cast_mul,
      mul_inv, mul_inv]
    calc ((n.choose m : K)⁻¹ * (m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹) *
          ((n.choose m : K) * qBooleNumber hp2 hq lam m *
            higherOrderQBooleNumber hp2 hq k lam (n - m))
        = ((n.choose m : K) * (n.choose m : K)⁻¹) *
            ((m.factorial : K)⁻¹ * qBooleNumber hp2 hq lam m *
              (((n - m).factorial : K)⁻¹ * higherOrderQBooleNumber hp2 hq k lam (n - m))) := by
          ring
      _ = (m.factorial : K)⁻¹ * qBooleNumber hp2 hq lam m *
            (((n - m).factorial : K)⁻¹ * higherOrderQBooleNumber hp2 hq k lam (n - m)) := by
          rw [mul_inv_cancel₀ hch, one_mul]

/-- **Corollary 2.3** (`main.tex:237-241`): for $n \ge 0$ and $k \in \mathbb{N}$,
$Bl_{n,q}^{(k)}(\lambda) = \sum_{l_1 + \cdots + l_k = n} \binom{n}{l_1, \dots, l_k}
Bl_{l_1, q}(\lambda)\cdots Bl_{l_k, q}(\lambda)$. -/
theorem higherOrderQBooleNumber_eq_sum_multinomial [Algebra ℚ K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (k : ℕ) (lam : K) (n : ℕ) :
    higherOrderQBooleNumber hp2 hq k lam n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : K) *
          ∏ i : Fin k, qBooleNumber hp2 hq lam (l i) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hpow := PowerSeries.factorial_smul_coeff_pow_mk
    (a := fun m ↦ qBooleNumber hp2 hq lam m) k n
  have hmk : (PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • qBooleNumber hp2 hq lam m) =
      qBooleSeries hp2 hq 0 lam := by
    ext m
    rw [PowerSeries.coeff_mk, coeff_qBooleSeries, ← qBooleNumber_def, Algebra.smul_def,
      map_inv₀, map_natCast]
  rw [hmk, ← higherOrderQBooleNumberSeries_eq_pow hp2 hq k lam,
    coeff_higherOrderQBooleNumberSeries, Algebra.smul_def, map_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hpow
  exact hpow

/-- **Equation (2.12)** (`main.tex:197-198`):
$\int_{\mathbb{Z}_p} \binom{x + y}{n}\,\mathrm{d}\mu_{-q}(y) = \frac{1}{n!} Ch_{n,q}(x)$. -/
theorem fermionicQIntegral_ringChoose_eq_qChangheePoly [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq (ringChooseAffineMap x 1 n) =
      (n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n := by
  have h1q : QAnalogue.qInt q 2 ≠ 0 := by
    rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  rw [fermionicQIntegral_ringChoose_eq_qBoolePoly hp2 hq x 1 n,
    qBoolePoly_one_eq_inv_qInt_two_mul_qChangheePoly, div_eq_mul_inv]
  calc QAnalogue.qInt q 2 * (n.factorial : K)⁻¹ *
        ((QAnalogue.qInt q 2)⁻¹ * qChangheePoly hp2 hq x n)
      = (QAnalogue.qInt q 2 * (QAnalogue.qInt q 2)⁻¹) *
          ((n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n) := by ring
    _ = (n.factorial : K)⁻¹ * qChangheePoly hp2 hq x n := by rw [mul_inv_cancel₀ h1q, one_mul]

/-- Shift recurrence for the $q$-Boole polynomials:
$q Bl_{n,q}(x + \lambda \mid \lambda) + Bl_{n,q}(x \mid \lambda) = (x)_n$. -/
theorem qBoolePoly_add_lam (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) :
    q * qBoolePoly hp2 hq (x + lam) lam n + qBoolePoly hp2 hq x lam n =
      (descPochhammer K n).eval x := by
  have hshift := congrArg (fun z : K ↦ (QAnalogue.qInt q 2)⁻¹ * z)
    (PadicInt.fermionicQIntegral_shift_eq hp2 hq
      (descPochhammerComp (affinePadicMap (p := p) x lam) n))
  simp only [smul_eq_mul] at hshift
  have hcomp : (descPochhammerComp (affinePadicMap (p := p) x lam) n).comp
      ⟨fun y : ℤ_[p] ↦ y + 1, continuous_id.add continuous_const⟩ =
      descPochhammerComp (affinePadicMap (p := p) (x + lam) lam) n := by
    ext y
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, descPochhammerComp_apply,
      affinePadicMap_apply, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one]
    congr 1; ring
  have h0 : descPochhammerComp (affinePadicMap (p := p) x lam) n 0 =
      (descPochhammer K n).eval x := by
    simp [descPochhammerComp_apply, affinePadicMap_apply]
  have h1q : 1 + q ≠ 0 := by
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  rw [hcomp, h0, mul_add, mul_left_comm (QAnalogue.qInt q 2)⁻¹ q,
    ← qBoolePoly_def, ← qBoolePoly_def, qInt_two, ← mul_assoc,
    inv_mul_cancel₀ h1q, one_mul] at hshift
  exact hshift

/-- **Equation (2.24)** (`main.tex:296-297`):
$\sum_{n=0}^\infty Bl_{n,q}^{(k)}(x \mid \lambda) \frac{X^n}{n!} =
(1 + X)^x \sum_{m=0}^\infty Bl_{m,q}^{(k)}(\lambda) \frac{X^m}{m!}$ in
$K\llbracket X \rrbracket$. -/
theorem higherOrderQBooleSeries_eq_binomialSeries_mul [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) :
    higherOrderQBooleSeries hp2 hq k x lam =
      PowerSeries.binomialSeries K x * higherOrderQBooleNumberSeries hp2 hq k lam := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ext n
  rw [coeff_higherOrderQBooleSeries, PowerSeries.coeff_mul,
    higherOrderQBoolePoly_eq_sum_choose_descPochhammer, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (n.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  dsimp only
  rw [PowerSeries.binomialSeries_coeff, coeff_higherOrderQBooleNumberSeries, smul_eq_mul,
    mul_one, ringChoose_eq_inv_factorial_mul_descPochhammer_eval,
    ← Nat.choose_mul_factorial_mul_factorial hle, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
  calc ((n.choose m : K)⁻¹ * (m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹) *
        ((n.choose m : K) * higherOrderQBooleNumber hp2 hq k lam (n - m) *
          (descPochhammer K m).eval x)
      = ((n.choose m : K) * (n.choose m : K)⁻¹) *
          ((m.factorial : K)⁻¹ * (descPochhammer K m).eval x *
            (((n - m).factorial : K)⁻¹ * higherOrderQBooleNumber hp2 hq k lam (n - m))) := by
        ring
    _ = (m.factorial : K)⁻¹ * (descPochhammer K m).eval x *
          (((n - m).factorial : K)⁻¹ * higherOrderQBooleNumber hp2 hq k lam (n - m)) := by
        rw [mul_inv_cancel₀ hch, one_mul]

/-- Generating series relation $(1 + q (1 + X)^\lambda) \sum_{n=0}^\infty Bl_{n,q}(\lambda)
\frac{X^n}{n!} = 1$ in $K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_mul_qBooleSeries_zero [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (lam : K) :
    qBooleDenomSeries q lam * qBooleSeries hp2 hq 0 lam = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hmul : PowerSeries.binomialSeries K lam * qBooleSeries hp2 hq 0 lam =
      qBooleSeries hp2 hq lam lam := by
    rw [qBooleSeries_def, qBooleSeries_def, ← higherOrderQBooleNumberSeries_def,
      ← higherOrderQBooleSeries_eq_binomialSeries_mul hp2 hq 1 lam lam]
  rw [qBooleDenomSeries_def, add_mul, one_mul, smul_mul_assoc, hmul]
  ext n
  rw [map_add, PowerSeries.coeff_smul, coeff_qBooleSeries, coeff_qBooleSeries, smul_eq_mul,
    ← mul_left_comm (n.factorial : K)⁻¹ q, ← mul_add, add_comm (qBoolePoly hp2 hq 0 lam n)]
  have hrec := qBoolePoly_add_lam hp2 hq 0 lam n
  rw [zero_add] at hrec
  rw [hrec, descPochhammer_eval_zero, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- **Equation (2.2)** (`main.tex:133-134`):
$(1 + q (1 + X)^\lambda) \sum_{n=0}^\infty Bl_{n,q}(x \mid \lambda) \frac{X^n}{n!} = (1 + X)^x$
in $K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_mul_qBooleSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) :
    qBooleDenomSeries q lam * qBooleSeries hp2 hq x lam =
      PowerSeries.binomialSeries K x := by
  rw [qBooleSeries_def, higherOrderQBooleSeries_eq_binomialSeries_mul,
    higherOrderQBooleNumberSeries_def, ← qBooleSeries_def, mul_left_comm,
    qBooleDenomSeries_mul_qBooleSeries_zero, mul_one]

/-- **Equation (2.10)** (`main.tex:190`):
$(1 + q (1 + X)) \sum_{n=0}^\infty Ch_{n,q}(x) \frac{X^n}{n!} = [2]_q (1 + X)^x$ in
$K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_one_mul_qChangheeSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    qBooleDenomSeries q 1 * qChangheeSeries hp2 hq x =
      QAnalogue.qInt q 2 • PowerSeries.binomialSeries K x := by
  have hch : qChangheeSeries hp2 hq x = QAnalogue.qInt q 2 • qBooleSeries hp2 hq x 1 := by
    have h1q : QAnalogue.qInt q 2 ≠ 0 := by
      rw [qInt_two]; simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
    ext n
    rw [coeff_qChangheeSeries, PowerSeries.coeff_smul, coeff_qBooleSeries,
      qBoolePoly_one_eq_inv_qInt_two_mul_qChangheePoly, smul_eq_mul,
      ← mul_left_comm (n.factorial : K)⁻¹, ← mul_assoc (QAnalogue.qInt q 2),
      mul_inv_cancel₀ h1q, one_mul]
  rw [hch, mul_smul_comm, qBooleDenomSeries_mul_qBooleSeries]

/-- **Equation (2.17)** (`main.tex:230`):
$(1 + q (1 + X)^\lambda)^k \sum_{n=0}^\infty Bl_{n,q}^{(k)}(\lambda) \frac{X^n}{n!} = 1$ in
$K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_pow_mul_higherOrderQBooleNumberSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (k : ℕ) (lam : K) :
    (qBooleDenomSeries q lam) ^ k * higherOrderQBooleNumberSeries hp2 hq k lam = 1 := by
  rw [higherOrderQBooleNumberSeries_eq_pow, ← mul_pow,
    qBooleDenomSeries_mul_qBooleSeries_zero, one_pow]

/-- **Equation (2.23)** (`main.tex:293`):
$(1 + q (1 + X)^\lambda)^k \sum_{n=0}^\infty Bl_{n,q}^{(k)}(x \mid \lambda) \frac{X^n}{n!} =
(1 + X)^x$ in $K\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_pow_mul_higherOrderQBooleSeries [BinomialRing K]
    (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (k : ℕ) (x lam : K) :
    (qBooleDenomSeries q lam) ^ k * higherOrderQBooleSeries hp2 hq k x lam =
      PowerSeries.binomialSeries K x := by
  rw [higherOrderQBooleSeries_eq_binomialSeries_mul, mul_left_comm,
    qBooleDenomSeries_pow_mul_higherOrderQBooleNumberSeries, mul_one]

end MainFirstKindTheorems

end Papers.arxiv_1403_4447
