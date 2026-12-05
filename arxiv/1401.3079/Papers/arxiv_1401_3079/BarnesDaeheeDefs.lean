module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   Jong-Jin Seo, "Barnes-type Daehee polynomials", arXiv:1401.3079,
   https://arxiv.org/abs/1401.3079. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_3079.ShefferSequences
public import Papers.arxiv_1401_3079.SpecialPolynomials

import Mathlib.Algebra.Polynomial.Roots

/-!
# Barnes-type Daehee Polynomials, Generating Functions, and Sheffer Characterizations

This module defines the Barnes-type Daehee polynomials and numbers of the first and second kind,
$D_n(x \mid a_1, \dots, a_r)$, $D_n(a_1, \dots, a_r)$, $\widehat{D}_n(x \mid a_1, \dots, a_r)$,
and $\widehat{D}_n(a_1, \dots, a_r)$, as well as the higher-order Daehee polynomials
$D_n^{(r)}(x)$ and $\widehat{D}_n^{(r)}(x)$, following Section 1 and Section 3 of Kim, Kim,
Komatsu, and Seo, *Barnes-type Daehee polynomials* (`arXiv:1401.3079`).

It establishes:
1. Their defining exponential generating functions and cleared-denominator forms.
2. The specialization to order-$r$ Daehee polynomials at $(1, \dots, 1)$ and the bridge to
   `daeheeNumber` from `PaperLib.Combinatorics.Enumerative.DegenerateStirling`.
3. The shift relation $\widehat{D}_n(x \mid a) = D_n(x + \sum_j a_j \mid a)$.
4. Umbral pairing identities for the Daehee kernels, logarithmic powers $(\ln(1+t))^m$, and
   Cauchy-number operators.
5. Sheffer-sequence characterizations for $D_n(x \mid a)$, $\widehat{D}_n(x \mid a)$, Barnes'
   multiple Bernoulli polynomials $B_n(x \mid a)$, higher-order Frobenius-Euler polynomials
   $H_n^{(s)}(x \mid \lambda)$, and higher-order Bernoulli polynomials $\mathfrak{B}_n^{(s)}(x)$.

## Main declarations

- `daeheeFirstPoly`, `daeheeFirst`, `daeheeFirstNum`: Barnes-type Daehee polynomials and numbers
  of the first kind.
- `daeheeSecondPoly`, `daeheeSecond`, `daeheeSecondNum`: Barnes-type Daehee polynomials and
  numbers of the second kind.
- `daeheeFirstOrderPoly`, `daeheeFirstOrder`, `daeheeSecondOrderPoly`, `daeheeSecondOrder`:
  order-$r$ Daehee polynomials of the first and second kind and their $(1, \dots, 1)$
  specializations.
- `daeheeFirst_generating`, `daeheeSecond_generating`, `daeheeFirstNum_one_eq_daeheeNumber`:
  exponential generating functions and bridge to `daeheeNumber`.
- `daeheeSecondPoly_eq_comp_add`, `daeheeSecond_eq_daeheeFirst_add`: shift identity linking second
  and first kinds.
- `umbralOp_log_pow_X_pow`, `umbralPair_mul_log_pow_X_pow`, `umbralOp_cauchyNumber_X_pow`,
  `umbralOp_cauchyOrder_X_pow`: umbral operator and pairing formulas for logarithmic powers and
  Cauchy numbers.
- `isShefferFor_daeheeFirst`, `isShefferFor_daeheeSecond`, `isShefferFor_barnesBernoulli`,
  `isShefferFor_frobeniusEuler`, `isShefferFor_higherBernoulli`: Sheffer characterizations used
  throughout Section 3.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 1, Eqs. (1)–(2) (lines 101–116):
  `daeheeFirstPoly`, `daeheeFirst`, `daeheeFirstNum`, `daeheeSecondPoly`, `daeheeSecond`,
  `daeheeSecondNum`, `daeheeFirstOrderPoly`, `daeheeFirstOrder`, `daeheeSecondOrderPoly`,
  `daeheeSecondOrder`, `daeheeFirst_generating`, `daeheeSecond_generating`,
  `daeheeFirstOrder_eq_daeheeFirst_ones`, `daeheeSecondOrder_eq_daeheeSecond_ones`.
- Section 3, Eqs. (13)–(14) (lines 206–226):
  `isShefferFor_daeheeFirst`, `isShefferFor_daeheeSecond`.
- Section 3.9, Eq. (45) (line 900): `isShefferFor_frobeniusEuler`.
- Section 3.10, Eq. (48) (line 959): `isShefferFor_higherBernoulli`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-! ### 1. Definitions of Barnes-type and higher-order Daehee polynomials -/

/-- The Barnes-type Daehee polynomial of the first kind $D_n(X \mid a_1, \dots, a_r) \in
\mathbb{C}[X]$, defined directly as $n!\, [t^n]$ of
$\left(\prod_{j=1}^r \frac{\ln(1+t)}{(1+t)^{a_j}-1}\right) (1+t)^X \in (\mathbb{C}[X])\llbracket t
\rrbracket$. -/
noncomputable def daeheeFirstPoly (n : ℕ) {r : ℕ} (a : Fin r → ℂ) : ℂ[X] :=
  (n.factorial : ℂ) •
    PowerSeries.coeff n
      (PowerSeries.map Polynomial.C (daeheeFirstKernel a) *
        PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X]))

/-- Definitional unfolding of `daeheeFirstPoly`. -/
theorem daeheeFirstPoly_def (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirstPoly n a =
      (n.factorial : ℂ) •
        PowerSeries.coeff n
          (PowerSeries.map Polynomial.C (daeheeFirstKernel a) *
            PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) := by
  rfl

/-- The Barnes-type Daehee polynomial of the first kind $D_n(x \mid a_1, \dots, a_r)$ evaluated
at $x \in \mathbb{C}$. -/
noncomputable def daeheeFirst (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) : ℂ :=
  (daeheeFirstPoly n a).eval x

/-- Definitional unfolding of `daeheeFirst`. -/
theorem daeheeFirst_def (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirst n x a = (daeheeFirstPoly n a).eval x := by
  rfl

/-- Evaluating `daeheeFirstPoly n a` at `x` yields `daeheeFirst n x a`. -/
@[simp, grind =]
theorem eval_daeheeFirstPoly (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    (daeheeFirstPoly n a).eval x = daeheeFirst n x a := by
  rfl

/-- The Barnes-type Daehee number of the first kind $D_n(a_1, \dots, a_r) =
D_n(0 \mid a_1, \dots, a_r)$. -/
noncomputable def daeheeFirstNum (n : ℕ) {r : ℕ} (a : Fin r → ℂ) : ℂ :=
  daeheeFirst n 0 a

/-- Definitional unfolding of `daeheeFirstNum`. -/
theorem daeheeFirstNum_def (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirstNum n a = daeheeFirst n 0 a := by
  rfl

/-- The Barnes-type Daehee polynomial of the second kind
$\widehat{D}_n(X \mid a_1, \dots, a_r) \in \mathbb{C}[X]$, defined directly as $n!\, [t^n]$ of
$\left(\prod_{j=1}^r \frac{(1+t)^{a_j}\ln(1+t)}{(1+t)^{a_j}-1}\right) (1+t)^X \in
(\mathbb{C}[X])\llbracket t \rrbracket$. -/
noncomputable def daeheeSecondPoly (n : ℕ) {r : ℕ} (a : Fin r → ℂ) : ℂ[X] :=
  (n.factorial : ℂ) •
    PowerSeries.coeff n
      (PowerSeries.map Polynomial.C (daeheeSecondKernel a) *
        PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X]))

/-- Definitional unfolding of `daeheeSecondPoly`. -/
theorem daeheeSecondPoly_def (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondPoly n a =
      (n.factorial : ℂ) •
        PowerSeries.coeff n
          (PowerSeries.map Polynomial.C (daeheeSecondKernel a) *
            PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) := by
  rfl

/-- The Barnes-type Daehee polynomial of the second kind $\widehat{D}_n(x \mid a_1, \dots, a_r)$
evaluated at $x \in \mathbb{C}$. -/
noncomputable def daeheeSecond (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) : ℂ :=
  (daeheeSecondPoly n a).eval x

/-- Definitional unfolding of `daeheeSecond`. -/
theorem daeheeSecond_def (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecond n x a = (daeheeSecondPoly n a).eval x := by
  rfl

/-- Evaluating `daeheeSecondPoly n a` at `x` yields `daeheeSecond n x a`. -/
@[simp, grind =]
theorem eval_daeheeSecondPoly (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    (daeheeSecondPoly n a).eval x = daeheeSecond n x a := by
  rfl

/-- The Barnes-type Daehee number of the second kind $\widehat{D}_n(a_1, \dots, a_r) =
\widehat{D}_n(0 \mid a_1, \dots, a_r)$. -/
noncomputable def daeheeSecondNum (n : ℕ) {r : ℕ} (a : Fin r → ℂ) : ℂ :=
  daeheeSecond n 0 a

/-- Definitional unfolding of `daeheeSecondNum`. -/
theorem daeheeSecondNum_def (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondNum n a = daeheeSecond n 0 a := by
  rfl

/-- The order-$r$ Daehee polynomial of the first kind $D_n^{(r)}(X) \in \mathbb{C}[X]$, defined
by $\left(\frac{\ln(1+t)}{t}\right)^r (1+t)^X = \sum_{n=0}^\infty D_n^{(r)}(X) \frac{t^n}{n!}$. -/
noncomputable def daeheeFirstOrderPoly (r n : ℕ) : ℂ[X] :=
  (n.factorial : ℂ) •
    PowerSeries.coeff n
      (PowerSeries.map Polynomial.C (logDivX ^ r) *
        PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X]))

/-- Definitional unfolding of `daeheeFirstOrderPoly`. -/
theorem daeheeFirstOrderPoly_def (r n : ℕ) :
    daeheeFirstOrderPoly r n =
      (n.factorial : ℂ) •
        PowerSeries.coeff n
          (PowerSeries.map Polynomial.C (logDivX ^ r) *
            PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) := by
  rfl

/-- The order-$r$ Daehee polynomial of the first kind $D_n^{(r)}(x)$ evaluated at
$x \in \mathbb{C}$. -/
noncomputable def daeheeFirstOrder (r n : ℕ) (x : ℂ) : ℂ :=
  (daeheeFirstOrderPoly r n).eval x

/-- Definitional unfolding of `daeheeFirstOrder`. -/
theorem daeheeFirstOrder_def (r n : ℕ) (x : ℂ) :
    daeheeFirstOrder r n x = (daeheeFirstOrderPoly r n).eval x := by
  rfl

/-- Evaluating `daeheeFirstOrderPoly r n` at `x` yields `daeheeFirstOrder r n x`. -/
@[simp, grind =]
theorem eval_daeheeFirstOrderPoly (r n : ℕ) (x : ℂ) :
    (daeheeFirstOrderPoly r n).eval x = daeheeFirstOrder r n x := by
  rfl

/-- The order-$r$ Daehee polynomial of the second kind $\widehat{D}_n^{(r)}(X) \in \mathbb{C}[X]$,
defined by $\left(\frac{(1+t)\ln(1+t)}{t}\right)^r (1+t)^X =
\sum_{n=0}^\infty \widehat{D}_n^{(r)}(X) \frac{t^n}{n!}$. -/
noncomputable def daeheeSecondOrderPoly (r n : ℕ) : ℂ[X] :=
  (n.factorial : ℂ) •
    PowerSeries.coeff n
      (PowerSeries.map Polynomial.C ((PowerSeries.binomialSeries ℂ (1 : ℂ) * logDivX) ^ r) *
        PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X]))

/-- Definitional unfolding of `daeheeSecondOrderPoly`. -/
theorem daeheeSecondOrderPoly_def (r n : ℕ) :
    daeheeSecondOrderPoly r n =
      (n.factorial : ℂ) •
        PowerSeries.coeff n
          (PowerSeries.map Polynomial.C ((PowerSeries.binomialSeries ℂ (1 : ℂ) * logDivX) ^ r) *
            PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) := by
  rfl

/-- The order-$r$ Daehee polynomial of the second kind $\widehat{D}_n^{(r)}(x)$ evaluated at
$x \in \mathbb{C}$. -/
noncomputable def daeheeSecondOrder (r n : ℕ) (x : ℂ) : ℂ :=
  (daeheeSecondOrderPoly r n).eval x

/-- Definitional unfolding of `daeheeSecondOrder`. -/
theorem daeheeSecondOrder_def (r n : ℕ) (x : ℂ) :
    daeheeSecondOrder r n x = (daeheeSecondOrderPoly r n).eval x := by
  rfl

/-- Evaluating `daeheeSecondOrderPoly r n` at `x` yields `daeheeSecondOrder r n x`. -/
@[simp, grind =]
theorem eval_daeheeSecondOrderPoly (r n : ℕ) (x : ℂ) :
    (daeheeSecondOrderPoly r n).eval x = daeheeSecondOrder r n x := by
  rfl

/-! ### 2. Generating functions, specializations, and upstream bridge -/

private lemma descPochhammer_eval_X (k : ℕ) :
    (descPochhammer ℂ[X] k).eval (Polynomial.X : ℂ[X]) = descPochhammer ℂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]

private lemma map_evalRingHom_binomialSeries (x : ℂ) :
    PowerSeries.map (Polynomial.evalRingHom x)
        (PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) =
      PowerSeries.binomialSeries ℂ x := by
  ext k
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hk0
  have h1 := congrArg (Polynomial.eval x)
    (PowerSeries.factorial_mul_coeff_binomialSeries (R := ℂ[X]) Polynomial.X k)
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, descPochhammer_eval_X] at h1
  rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, h1,
    PowerSeries.factorial_mul_coeff_binomialSeries]

private lemma eval_coeff_map_C_mul_binomialSeries (K : ℂ⟦X⟧) (x : ℂ) (n : ℕ) :
    (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C K *
          PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X]))).eval x =
      PowerSeries.coeff n (K * PowerSeries.binomialSeries ℂ x) := by
  have hK : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.map Polynomial.C K) = K := by
    ext k
    simp [PowerSeries.coeff_map]
  have hmap :
      PowerSeries.map (Polynomial.evalRingHom x)
          (PowerSeries.map Polynomial.C K *
            PowerSeries.binomialSeries ℂ[X] (Polynomial.X : ℂ[X])) =
        K * PowerSeries.binomialSeries ℂ x := by
    rw [map_mul, hK, map_evalRingHom_binomialSeries]
  have h := congrArg (PowerSeries.coeff n) hmap
  rwa [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] at h

/-- Exponential generating function of the Barnes-type Daehee polynomials of the first kind:
$\prod_{j=1}^r \left(\frac{\ln(1+t)}{(1+t)^{a_j}-1}\right) (1+t)^x =
\sum_{n=0}^\infty D_n(x \mid a_1, \dots, a_r) \frac{t^n}{n!}$. -/
theorem daeheeFirst_generating {r : ℕ} (a : Fin r → ℂ) (x : ℂ) :
    daeheeFirstKernel a * PowerSeries.binomialSeries ℂ x =
      PowerSeries.mk fun n ↦ daeheeFirst n x a / (n.factorial : ℂ) := by
  ext n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, daeheeFirst_def, daeheeFirstPoly_def, Polynomial.eval_smul,
    smul_eq_mul, eval_coeff_map_C_mul_binomialSeries, mul_div_cancel_left₀ _ hn0]

/-- Exponential generating function of the Barnes-type Daehee polynomials of the second kind:
$\prod_{j=1}^r \left(\frac{(1+t)^{a_j}\ln(1+t)}{(1+t)^{a_j}-1}\right) (1+t)^x =
\sum_{n=0}^\infty \widehat{D}_n(x \mid a_1, \dots, a_r) \frac{t^n}{n!}$. -/
theorem daeheeSecond_generating {r : ℕ} (a : Fin r → ℂ) (x : ℂ) :
    daeheeSecondKernel a * PowerSeries.binomialSeries ℂ x =
      PowerSeries.mk fun n ↦ daeheeSecond n x a / (n.factorial : ℂ) := by
  ext n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, daeheeSecond_def, daeheeSecondPoly_def, Polynomial.eval_smul,
    smul_eq_mul, eval_coeff_map_C_mul_binomialSeries, mul_div_cancel_left₀ _ hn0]

/-- Exponential generating function of the Barnes-type Daehee numbers of the first kind:
$\prod_{j=1}^r \frac{\ln(1+t)}{(1+t)^{a_j}-1} =
\sum_{n=0}^\infty D_n(a_1, \dots, a_r) \frac{t^n}{n!}$. -/
theorem daeheeFirstNum_generating {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirstKernel a = PowerSeries.mk fun n ↦ daeheeFirstNum n a / (n.factorial : ℂ) := by
  simpa [daeheeFirstNum_def] using daeheeFirst_generating a 0

/-- Exponential generating function of the Barnes-type Daehee numbers of the second kind:
$\prod_{j=1}^r \frac{(1+t)^{a_j}\ln(1+t)}{(1+t)^{a_j}-1} =
\sum_{n=0}^\infty \widehat{D}_n(a_1, \dots, a_r) \frac{t^n}{n!}$. -/
theorem daeheeSecondNum_generating {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondKernel a = PowerSeries.mk fun n ↦ daeheeSecondNum n a / (n.factorial : ℂ) := by
  simpa [daeheeSecondNum_def] using daeheeSecond_generating a 0

/-- Cleared-denominator generating function of $D_n(x \mid a_1, \dots, a_r)$ for
$a_1, \dots, a_r \neq 0$:
$\left(\prod_{j=1}^r ((1+t)^{a_j} - 1)\right) \sum_{n=0}^\infty D_n(x \mid a) \frac{t^n}{n!}
= (\ln(1+t))^r (1+t)^x$. -/
theorem daeheeFirst_generating_mul {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (x : ℂ) :
    (∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) - 1)) *
        (PowerSeries.mk fun n ↦ daeheeFirst n x a / (n.factorial : ℂ)) =
      (PowerSeries.log ℂ) ^ r * PowerSeries.binomialSeries ℂ x := by
  rw [← daeheeFirst_generating, daeheeFirstKernel_def]
  simp_rw [← X_mul_binomDivX]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hfac :
      (∏ j : Fin r, (PowerSeries.X * binomDivX (a j)) * (logDivX * (binomDivX (a j))⁻¹)) =
        (PowerSeries.log ℂ) ^ r := by
    calc
      (∏ j : Fin r, (PowerSeries.X * binomDivX (a j)) * (logDivX * (binomDivX (a j))⁻¹))
          = ∏ j : Fin r, (PowerSeries.X * logDivX) * (binomDivX (a j) * (binomDivX (a j))⁻¹) :=
            Finset.prod_congr rfl fun j _ ↦ by ring
      _ = ∏ _j : Fin r, PowerSeries.log ℂ :=
            Finset.prod_congr rfl fun j _ ↦ by rw [X_mul_logDivX, binomDivX_mul_inv (ha j), mul_one]
      _ = (PowerSeries.log ℂ) ^ r := by simp
  rw [hfac]

/-- Cleared-denominator generating function of $\widehat{D}_n(x \mid a_1, \dots, a_r)$ for
$a_1, \dots, a_r \neq 0$:
$\left(\prod_{j=1}^r ((1+t)^{a_j} - 1)\right)
\sum_{n=0}^\infty \widehat{D}_n(x \mid a) \frac{t^n}{n!}
= \left(\prod_{j=1}^r (1+t)^{a_j}\right) (\ln(1+t))^r (1+t)^x$. -/
theorem daeheeSecond_generating_mul {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (x : ℂ) :
    (∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) - 1)) *
        (PowerSeries.mk fun n ↦ daeheeSecond n x a / (n.factorial : ℂ)) =
      (∏ j : Fin r, PowerSeries.binomialSeries ℂ (a j)) *
        (PowerSeries.log ℂ) ^ r * PowerSeries.binomialSeries ℂ x := by
  have h1 := daeheeFirst_generating_mul ha x
  rw [← daeheeFirst_generating] at h1
  calc
    (∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) - 1)) *
        (PowerSeries.mk fun n ↦ daeheeSecond n x a / (n.factorial : ℂ))
        = (∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) - 1)) *
            (daeheeSecondKernel a * PowerSeries.binomialSeries ℂ x) := by
          rw [daeheeSecond_generating]
    _ = (∏ j : Fin r, PowerSeries.binomialSeries ℂ (a j)) *
          ((∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) - 1)) *
            (daeheeFirstKernel a * PowerSeries.binomialSeries ℂ x)) := by
          rw [daeheeSecondKernel_eq_mul_binomialSeries, binomialSeries_sum]; ring
    _ = (∏ j : Fin r, PowerSeries.binomialSeries ℂ (a j)) *
          (PowerSeries.log ℂ) ^ r * PowerSeries.binomialSeries ℂ x := by
          rw [h1]; ring

/-- Exponential generating function of the order-$r$ Daehee polynomials of the first kind:
$\left(\frac{\ln(1+t)}{t}\right)^r (1+t)^x = \sum_{n=0}^\infty D_n^{(r)}(x) \frac{t^n}{n!}$. -/
theorem daeheeFirstOrder_generating (r : ℕ) (x : ℂ) :
    logDivX ^ r * PowerSeries.binomialSeries ℂ x =
      PowerSeries.mk fun n ↦ daeheeFirstOrder r n x / (n.factorial : ℂ) := by
  ext n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, daeheeFirstOrder_def, daeheeFirstOrderPoly_def, Polynomial.eval_smul,
    smul_eq_mul, eval_coeff_map_C_mul_binomialSeries, mul_div_cancel_left₀ _ hn0]

/-- Exponential generating function of the order-$r$ Daehee polynomials of the second kind:
$\left(\frac{(1+t)\ln(1+t)}{t}\right)^r (1+t)^x =
\sum_{n=0}^\infty \widehat{D}_n^{(r)}(x) \frac{t^n}{n!}$. -/
theorem daeheeSecondOrder_generating (r : ℕ) (x : ℂ) :
    (PowerSeries.binomialSeries ℂ (1 : ℂ) * logDivX) ^ r * PowerSeries.binomialSeries ℂ x =
      PowerSeries.mk fun n ↦ daeheeSecondOrder r n x / (n.factorial : ℂ) := by
  ext n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, daeheeSecondOrder_def, daeheeSecondOrderPoly_def, Polynomial.eval_smul,
    smul_eq_mul, eval_coeff_map_C_mul_binomialSeries, mul_div_cancel_left₀ _ hn0]

/-- Specialization $D_n^{(r)}(X) = D_n(X \mid 1, \dots, 1)$. -/
theorem daeheeFirstOrderPoly_eq_daeheeFirstPoly_ones (r n : ℕ) :
    daeheeFirstOrderPoly r n = daeheeFirstPoly n (fun _ : Fin r ↦ (1 : ℂ)) := by
  rw [daeheeFirstOrderPoly_def, daeheeFirstPoly_def, daeheeFirstKernel_ones]

/-- Pointwise specialization $D_n^{(r)}(x) = D_n(x \mid 1, \dots, 1)$. -/
theorem daeheeFirstOrder_eq_daeheeFirst_ones (r n : ℕ) (x : ℂ) :
    daeheeFirstOrder r n x = daeheeFirst n x (fun _ : Fin r ↦ (1 : ℂ)) := by
  rw [daeheeFirstOrder_def, daeheeFirst_def, daeheeFirstOrderPoly_eq_daeheeFirstPoly_ones]

/-- Specialization $\widehat{D}_n^{(r)}(X) = \widehat{D}_n(X \mid 1, \dots, 1)$. -/
theorem daeheeSecondOrderPoly_eq_daeheeSecondPoly_ones (r n : ℕ) :
    daeheeSecondOrderPoly r n = daeheeSecondPoly n (fun _ : Fin r ↦ (1 : ℂ)) := by
  rw [daeheeSecondOrderPoly_def, daeheeSecondPoly_def, daeheeSecondKernel_ones]

/-- Pointwise specialization $\widehat{D}_n^{(r)}(x) = \widehat{D}_n(x \mid 1, \dots, 1)$. -/
theorem daeheeSecondOrder_eq_daeheeSecond_ones (r n : ℕ) (x : ℂ) :
    daeheeSecondOrder r n x = daeheeSecond n x (fun _ : Fin r ↦ (1 : ℂ)) := by
  rw [daeheeSecondOrder_def, daeheeSecond_def, daeheeSecondOrderPoly_eq_daeheeSecondPoly_ones]

/-- Upstream bridge: at $r = 1$ and $a_1 = 1$, the Barnes-type Daehee number $D_n(1)$ agrees with
the canonical rational Daehee number `daeheeNumber n`. -/
theorem daeheeFirstNum_one_eq_daeheeNumber (n : ℕ) :
    daeheeFirstNum n (fun _ : Fin 1 ↦ (1 : ℂ)) = algebraMap ℚ ℂ (daeheeNumber n) := by
  have hgen := daeheeFirstNum_generating (fun _ : Fin 1 ↦ (1 : ℂ))
  rw [daeheeFirstKernel_ones, pow_one, logDivX_eq_daehee, PowerSeries.daehee_def] at hgen
  have hc := congrArg (PowerSeries.coeff n) hgen
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_div₀, map_natCast] at hc
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hc.symm

/-- Pointwise shift relation between second-kind and first-kind Barnes-type Daehee polynomials:
$\widehat{D}_n(x \mid a_1, \dots, a_r) = D_n(x + a_1 + \cdots + a_r \mid a_1, \dots, a_r)$. -/
theorem daeheeSecond_eq_daeheeFirst_add (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecond n x a = daeheeFirst n (x + ∑ j : Fin r, a j) a := by
  have hgen :
      (PowerSeries.mk fun k ↦ daeheeSecond k x a / (k.factorial : ℂ)) =
        PowerSeries.mk fun k ↦ daeheeFirst k (x + ∑ j : Fin r, a j) a / (k.factorial : ℂ) := by
    rw [← daeheeSecond_generating, ← daeheeFirst_generating,
      daeheeSecondKernel_eq_mul_binomialSeries, mul_assoc, ← PowerSeries.binomialSeries_add,
      add_comm (∑ j : Fin r, a j) x]
  have hc := congrArg (PowerSeries.coeff n) hgen
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hc

/-- Polynomial shift relation
$\widehat{D}_n(X \mid a_1, \dots, a_r) = D_n(X + \sum_{j=1}^r a_j \mid a_1, \dots, a_r)$. -/
theorem daeheeSecondPoly_eq_comp_add (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondPoly n a =
      (daeheeFirstPoly n a).comp (Polynomial.X + Polynomial.C (∑ j : Fin r, a j)) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_daeheeSecondPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, eval_daeheeFirstPoly, daeheeSecond_eq_daeheeFirst_add]

/-- Degree-zero evaluation $D_0(x \mid a_1, \dots, a_r) = \prod_{j=1}^r a_j^{-1}$. -/
@[simp]
theorem daeheeFirst_zero (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirst 0 x a = ∏ j : Fin r, (a j)⁻¹ := by
  have hc := congrArg PowerSeries.constantCoeff (daeheeFirst_generating a x)
  rw [map_mul, constantCoeff_daeheeFirstKernel, PowerSeries.binomialSeries_constantCoeff, mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk] at hc
  simpa using hc.symm

/-- Degree-zero evaluation $\widehat{D}_0(x \mid a_1, \dots, a_r) = \prod_{j=1}^r a_j^{-1}$. -/
@[simp]
theorem daeheeSecond_zero (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecond 0 x a = ∏ j : Fin r, (a j)⁻¹ := by
  rw [daeheeSecond_eq_daeheeFirst_add, daeheeFirst_zero]

/-! ### 3. Umbral pairing and operator identities for Daehee kernels, log powers, and Cauchy -/

/-- Pairing `daeheeFirstKernel a` against $x^n$ yields $D_n(a_1, \dots, a_r)$. -/
theorem umbralPair_daeheeFirstKernel_X_pow {r : ℕ} (a : Fin r → ℂ) (n : ℕ) :
    umbralPair (daeheeFirstKernel a) (Polynomial.X ^ n) = daeheeFirstNum n a := by
  rw [umbralPair_X_pow, daeheeFirstNum_generating, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Pairing `daeheeSecondKernel a` against $x^n$ yields $\widehat{D}_n(a_1, \dots, a_r)$. -/
theorem umbralPair_daeheeSecondKernel_X_pow {r : ℕ} (a : Fin r → ℂ) (n : ℕ) :
    umbralPair (daeheeSecondKernel a) (Polynomial.X ^ n) = daeheeSecondNum n a := by
  rw [umbralPair_X_pow, daeheeSecondNum_generating, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Pairing `daeheeFirstKernel a * (1 + t)^y` against $x^n$ yields
$D_n(y \mid a_1, \dots, a_r)$. -/
theorem umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow {r : ℕ} (a : Fin r → ℂ)
    (y : ℂ) (n : ℕ) :
    umbralPair (daeheeFirstKernel a * PowerSeries.binomialSeries ℂ y) (Polynomial.X ^ n) =
      daeheeFirst n y a := by
  rw [umbralPair_X_pow, daeheeFirst_generating, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Pairing `daeheeSecondKernel a * (1 + t)^y` against $x^n$ yields
$\widehat{D}_n(y \mid a_1, \dots, a_r)$. -/
theorem umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow {r : ℕ} (a : Fin r → ℂ)
    (y : ℂ) (n : ℕ) :
    umbralPair (daeheeSecondKernel a * PowerSeries.binomialSeries ℂ y) (Polynomial.X ^ n) =
      daeheeSecond n y a := by
  rw [umbralPair_X_pow, daeheeSecond_generating, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Action of the umbral operator $(\ln(1 + t))^m$ on $x^n$:
$(\ln(1 + t))^m x^n = m! \sum_{l=0}^n \binom{n}{l} S_1(l, m) x^{n - l}$. -/
theorem umbralOp_log_pow_X_pow (m n : ℕ) :
    umbralOp ((PowerSeries.log ℂ) ^ m) (Polynomial.X ^ n) =
      ∑ l ∈ Finset.range (n + 1),
        ((m.factorial : ℂ) * (n.choose l : ℂ) * (Nat.signedStirlingFirst l m : ℂ)) •
          (Polynomial.X : ℂ[X]) ^ (n - l) := by
  rw [umbralOp_X_pow_monomial]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hl0 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hdesc : (n.descFactorial l : ℂ) = (l.factorial : ℂ) * (n.choose l : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n l
  rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, smul_smul, map_div₀, map_intCast,
    map_natCast, hdesc]
  congr 1
  field_simp [hl0]

/-- Umbral pairing with a logarithmic power factor $(\ln(1 + t))^m$ for $m \le n$:
$\langle K(t) (\ln(1 + t))^m \mid x^n \rangle =
m! \sum_{l=0}^{n - m} \binom{n}{l} S_1(n - l, m) \langle K(t) \mid x^l \rangle$. -/
theorem umbralPair_mul_log_pow_X_pow (K : ℂ⟦X⟧) {m n : ℕ} (hmn : m ≤ n) :
    umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ n) =
      (m.factorial : ℂ) *
        ∑ l ∈ Finset.range (n - m + 1),
          (n.choose l : ℂ) * (Nat.signedStirlingFirst (n - l) m : ℂ) *
            umbralPair K (Polynomial.X ^ l) := by
  rw [umbralPair_mul, umbralOp_log_pow_X_pow, umbralPair_sum_right, ← Finset.sum_range_reflect]
  have hsub :
      ∑ l ∈ Finset.range (n + 1),
        umbralPair K
          (((m.factorial : ℂ) * (n.choose (n + 1 - 1 - l) : ℂ) *
              (Nat.signedStirlingFirst (n + 1 - 1 - l) m : ℂ)) •
            (Polynomial.X : ℂ[X]) ^ (n - (n + 1 - 1 - l))) =
        ∑ l ∈ Finset.range (n - m + 1),
          umbralPair K
            (((m.factorial : ℂ) * (n.choose (n + 1 - 1 - l) : ℂ) *
                (Nat.signedStirlingFirst (n + 1 - 1 - l) m : ℂ)) •
              (Polynomial.X : ℂ[X]) ^ (n - (n + 1 - 1 - l))) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega : n - m + 1 ≤ n + 1)) ?_).symm
    intro l hl hlm
    simp only [Finset.mem_range] at hl hlm
    have hlt : n + 1 - 1 - l < m := by omega
    rw [Nat.signedStirlingFirst_eq_zero_of_lt hlt, Int.cast_zero, mul_zero, zero_smul,
      umbralPair_zero_right]
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  rw [show n + 1 - 1 - l = n - l by omega, Nat.sub_sub_self hln, Nat.choose_symm hln,
    umbralPair_smul_right]
  ring

/-- Action of the classical Cauchy operator $\frac{t}{\ln(1 + t)}$ on $x^n$:
$\frac{t}{\ln(1 + t)} x^n = \sum_{l=0}^n \binom{n}{l} c_l x^{n - l}$. -/
theorem umbralOp_cauchyNumber_X_pow (n : ℕ) :
    umbralOp logDivX⁻¹ (Polynomial.X ^ n) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℂ) * cauchyNumber l) • (Polynomial.X : ℂ[X]) ^ (n - l) := by
  rw [umbralOp_X_pow_monomial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl0 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hdesc : (n.descFactorial l : ℂ) = (l.factorial : ℂ) * (n.choose l : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n l
  rw [coeff_logDivX_inv, smul_smul, hdesc]
  congr 1
  field_simp [hl0]

/-- Action of the higher-order Cauchy operator $\left(\frac{t}{\ln(1 + t)}\right)^s$ on $x^n$:
$\left(\frac{t}{\ln(1 + t)}\right)^s x^n =
\sum_{i=0}^n \binom{n}{i} \mathfrak{C}_i^{(s)} x^{n - i}$. -/
theorem umbralOp_cauchyOrder_X_pow (s n : ℕ) :
    umbralOp (logDivX⁻¹ ^ s) (Polynomial.X ^ n) =
      ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℂ) * cauchyOrder s i) • (Polynomial.X : ℂ[X]) ^ (n - i) := by
  rw [umbralOp_X_pow_monomial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hdesc : (n.descFactorial i : ℂ) = (i.factorial : ℂ) * (n.choose i : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n i
  rw [coeff_logDivX_inv_pow, smul_smul, hdesc]
  congr 1
  field_simp [hi0]

/-! ### 4. Sheffer-sequence characterizations -/

private lemma subst_prod_of_hasSubst {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) {b : ℂ⟦X⟧}
    (hb : PowerSeries.HasSubst b) :
    (∏ i ∈ s, f i).subst b = ∏ i ∈ s, (f i).subst b := by
  rw [← PowerSeries.coe_substAlgHom hb (R := ℂ), map_prod]

private lemma inv_prod_of_constantCoeff_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  have hc : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hf
  refine (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi ↦ PowerSeries.inv_mul_cancel _ (hf i hi)

/-- Sheffer characterization of Barnes-type Daehee polynomials of the first kind:
$D_n(x \mid a_1, \dots, a_r) \sim \left(\prod_{j=1}^r \frac{e^{a_j t} - 1}{t}, e^t - 1\right)$
for $a_1, \dots, a_r \neq 0$. -/
theorem isShefferFor_daeheeFirst {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    IsShefferFor (fun n ↦ daeheeFirstPoly n a)
      (∏ j : Fin r, expDivX (a j)) (PowerSeries.exp ℂ - 1) := by
  have hg : IsInvertibleSeries (∏ j : Fin r, expDivX (a j)) := by
    rw [isInvertibleSeries_iff, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j
  rw [isShefferFor_iff_generatingFunction hg isDeltaSeries_exp_sub_one]
  intro y
  rw [compInv_exp_sub_one, PowerSeries.subst_exp_C_mul_log,
    subst_prod_of_hasSubst Finset.univ (fun j ↦ expDivX (a j)) PowerSeries.HasSubst.log]
  have hsub_ne : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      PowerSeries.constantCoeff ((expDivX (a j)).subst (PowerSeries.log ℂ)) ≠ 0 := by
    intro j _
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa using ha j
  rw [inv_prod_of_constantCoeff_ne_zero Finset.univ _ hsub_ne]
  have hprod :
      (∏ j : Fin r, ((expDivX (a j)).subst (PowerSeries.log ℂ))⁻¹) = daeheeFirstKernel a := by
    rw [daeheeFirstKernel_def]
    exact Finset.prod_congr rfl fun j _ ↦ inv_subst_expDivX_log (ha j)
  rw [hprod]
  simpa using daeheeFirst_generating a y

/-- Sheffer characterization of Barnes-type Daehee polynomials of the second kind:
$\widehat{D}_n(x \mid a_1, \dots, a_r) \sim
\left(\prod_{j=1}^r \frac{e^{a_j t} - 1}{t e^{a_j t}}, e^t - 1\right)$
for $a_1, \dots, a_r \neq 0$. -/
theorem isShefferFor_daeheeSecond {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    IsShefferFor (fun n ↦ daeheeSecondPoly n a)
      (∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹))
      (PowerSeries.exp ℂ - 1) := by
  have hg :
      IsInvertibleSeries
        (∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)) := by
    rw [isInvertibleSeries_iff, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      simp [constantCoeff_rescale_exp, ha j]
  rw [isShefferFor_iff_generatingFunction hg isDeltaSeries_exp_sub_one]
  intro y
  rw [compInv_exp_sub_one, PowerSeries.subst_exp_C_mul_log,
    subst_prod_of_hasSubst Finset.univ _ PowerSeries.HasSubst.log]
  have hsub_ne : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      PowerSeries.constantCoeff
        ((expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹).subst
          (PowerSeries.log ℂ)) ≠ 0 := by
    intro j _
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa [constantCoeff_rescale_exp] using ha j
  rw [inv_prod_of_constantCoeff_ne_zero Finset.univ _ hsub_ne]
  have hprod :
      (∏ j : Fin r,
          ((expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹).subst
            (PowerSeries.log ℂ))⁻¹) =
        daeheeSecondKernel a := by
    rw [daeheeSecondKernel_def]
    exact Finset.prod_congr rfl fun j _ ↦ inv_subst_expDivX_mul_exp_log (ha j)
  rw [hprod]
  simpa using daeheeSecond_generating a y

/-- Sheffer characterization of Barnes' multiple Bernoulli polynomials:
$B_n(x \mid a_1, \dots, a_r) \sim \left(\prod_{j=1}^r \frac{e^{a_j t} - 1}{t}, t\right)$
for $a_1, \dots, a_r \neq 0$. -/
theorem isShefferFor_barnesBernoulli {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    IsShefferFor (fun n ↦ barnesBernoulliPoly n a)
      (∏ j : Fin r, expDivX (a j)) PowerSeries.X := by
  have hg : IsInvertibleSeries (∏ j : Fin r, expDivX (a j)) := by
    rw [isInvertibleSeries_iff, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j
  rw [isShefferFor_iff_generatingFunction hg isDeltaSeries_X]
  intro y
  rw [compInv_X, PowerSeries.X_subst,
    inv_prod_of_constantCoeff_ne_zero Finset.univ (fun j ↦ expDivX (a j))
      (fun j _ ↦ by simpa using ha j)]
  have hexp :
      (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X) =
        PowerSeries.rescale y (PowerSeries.exp ℂ) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  rw [hexp]
  simpa using barnesBernoulli_generating a y

/-- Sheffer characterization of higher-order Frobenius-Euler polynomials:
$H_n^{(s)}(x \mid \lambda) \sim \left(\left(\frac{e^t - \lambda}{1 - \lambda}\right)^s, t\right)$
for $\lambda \neq 1$. -/
theorem isShefferFor_frobeniusEuler {lam : ℂ} (hlam : lam ≠ 1) (s : ℕ) :
    IsShefferFor (fun n ↦ frobeniusEulerPoly s n lam)
      (((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ^ s)
      PowerSeries.X := by
  have h1lam : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hbase_c0 :
      PowerSeries.constantCoeff
        ((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ≠ 0 := by
    simp [h1lam]
  have hg :
      IsInvertibleSeries
        (((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ^ s) := by
    rw [isInvertibleSeries_iff, map_pow]
    exact pow_ne_zero s hbase_c0
  rw [isShefferFor_iff_generatingFunction hg isDeltaSeries_X]
  intro y
  rw [compInv_X, PowerSeries.X_subst]
  have hinv_base :
      ((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹)⁻¹ =
        PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹ := by
    refine (PowerSeries.inv_eq_iff_mul_eq_one hbase_c0).mpr ?_
    have hexp_c0 : PowerSeries.constantCoeff (PowerSeries.exp ℂ - PowerSeries.C lam) ≠ 0 := by
      simp [h1lam]
    calc
      PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹ *
          ((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹)
          = (PowerSeries.C (1 - lam) * PowerSeries.C (1 - lam)⁻¹) *
              ((PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹ *
                (PowerSeries.exp ℂ - PowerSeries.C lam)) := by ring
      _ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h1lam, map_one, PowerSeries.inv_mul_cancel _ hexp_c0,
              mul_one]
  have hinv_pow :
      (((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ^ s)⁻¹ =
        (PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) ^ s := by
    rw [← PowerSeries.inv_pow, hinv_base]
  have hexp :
      (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X) =
        PowerSeries.rescale y (PowerSeries.exp ℂ) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  rw [hinv_pow, hexp]
  simpa using frobeniusEuler_generating s y lam

/-- Sheffer characterization of higher-order Bernoulli polynomials:
$\mathfrak{B}_n^{(s)}(x) \sim \left(\left(\frac{e^t - 1}{t}\right)^s, t\right)$. -/
theorem isShefferFor_higherBernoulli (s : ℕ) :
    IsShefferFor (fun n ↦ higherBernoulliPoly s n) (expDivX 1 ^ s) PowerSeries.X := by
  have h := isShefferFor_barnesBernoulli (r := s) (a := fun _ ↦ (1 : ℂ)) (fun _ ↦ one_ne_zero)
  simpa [higherBernoulliPoly_def] using h

end Papers.arxiv_1401_3079
