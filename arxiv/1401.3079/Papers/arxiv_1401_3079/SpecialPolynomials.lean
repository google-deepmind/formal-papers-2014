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

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Divided Generating Kernels and Auxiliary Special Polynomials

This module formalizes the divided formal power series kernels and auxiliary polynomial and number
families appearing in Kim, Kim, Komatsu, and Seo, *Barnes-type Daehee polynomials*
(`arXiv:1401.3079`):

1. Divided formal power series kernels `expDivX` ($\frac{e^{at} - 1}{t}$), `logDivX`
   ($\frac{\ln(1+t)}{t}$, bridged to `PowerSeries.daehee ℂ`), `binomDivX`
   ($\frac{(1+t)^a - 1}{t}$), `daeheeFirstKernel`, and `daeheeSecondKernel`, together with their
   logarithmic derivatives and formal compositional substitution bridges.
2. Barnes' multiple Bernoulli polynomials $B_n(x \mid a_1, \dots, a_r)$ (`barnesBernoulliPoly`,
   `barnesBernoulli`).
3. Classical Cauchy numbers $c_n$ and higher-order Cauchy numbers $\mathfrak{C}_n^{(s)}$
   (`cauchyOrder`, `cauchyNumber`).
4. Higher-order Frobenius-Euler polynomials $H_n^{(s)}(x \mid \lambda)$ (`frobeniusEulerPoly`,
   `frobeniusEuler`).
5. Higher-order Bernoulli polynomials $\mathfrak{B}_n^{(s)}(x)$ (`higherBernoulliPoly`,
   `higherBernoulli`) and their classical $s = 1$ bridge to `Polynomial.bernoulli`.

## Main declarations

- `expDivX`, `logDivX`, `logDivX_eq_daehee`, `binomDivX`: divided formal power series for
  $\frac{e^{at} - 1}{t}$, $\frac{\ln(1+t)}{t}$, and $\frac{(1+t)^a - 1}{t}$.
- `subst_expDivX_log_mul_logDivX`, `inv_subst_expDivX_log`, `inv_subst_expDivX_mul_exp_log`:
  compositional substitution identities linking exponential Sheffer kernels to logarithmic Daehee
  kernels.
- `daeheeFirstKernel`, `daeheeSecondKernel`, `X_mul_derivative_daeheeFirstKernel`,
  `X_mul_derivative_daeheeSecondKernel`: multi-parameter Barnes-type Daehee generating kernels and
  their formal differential identities.
- `barnesBernoulliPoly`, `barnesBernoulli`, `barnesBernoulli_generating`,
  `barnesBernoulli_generating_mul`: Barnes' multiple Bernoulli polynomials and their exponential
  generating series.
- `cauchyOrder`, `cauchyNumber`, `cauchyOrder_generating`, `cauchyNumber_generating`: Cauchy
  numbers of order $s$ and classical Cauchy numbers.
- `frobeniusEulerPoly`, `frobeniusEuler`, `frobeniusEuler_generating`,
  `frobeniusEuler_generating_mul`: higher-order Frobenius-Euler polynomials and their exponential
  generating series.
- `higherBernoulliPoly`, `higherBernoulli`, `higherBernoulli_generating`,
  `higherBernoulliPoly_one`: higher-order Bernoulli polynomials and comparison with classical
  Bernoulli polynomials at order $1$.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):

- Section 1, Eqs. (1)–(2) (lines 101–116) and Section 3, Eqs. (13)–(14) (lines 206–226):
  `expDivX`, `logDivX`, `binomDivX`, `subst_expDivX_log_mul_logDivX`, `inv_subst_expDivX_log`,
  `inv_subst_expDivX_mul_exp_log`, `daeheeFirstKernel`, `daeheeSecondKernel`,
  `daeheeSecondKernel_eq_mul_binomialSeries`, `daeheeFirstKernel_ones`, `daeheeSecondKernel_ones`.
- Section 3.1, Eq. (15) (lines 233–238): `barnesBernoulliPoly`, `barnesBernoulli`,
  `barnesBernoulli_generating`, `barnesBernoulli_generating_mul`.
- Section 3.4, Theorem 4 and Eq. (32) (lines 438–468): `coeff_exp_mul_C_mul_inv_expDivX`,
  `X_mul_derivative_prod_expDivX_mul_inv`.
- Section 3.6, Theorem 6 (lines 549–553, 581–609, 629–637): `cauchyNumber`,
  `cauchyNumber_generating`, `log_mul_cauchyNumber_generating`,
  `X_mul_derivative_daeheeFirstKernel`, `X_mul_derivative_daeheeSecondKernel`,
  `constantCoeff_sub_kernel_factor`.
- Section 3.9, Eq. (45) (lines 878–882): `frobeniusEulerPoly`, `frobeniusEuler`,
  `frobeniusEuler_generating`, `frobeniusEuler_generating_mul`.
- Section 3.10, Eq. (48) (lines 934–943): `higherBernoulliPoly`, `higherBernoulli`,
  `higherBernoulli_generating`, `higherBernoulliPoly_one`, `cauchyOrder`,
  `cauchyOrder_generating`, `log_pow_mul_cauchyOrder_generating`.
-/

public section

open scoped PowerSeries Polynomial

namespace Papers.arxiv_1401_3079

/-! ### Divided exponential, logarithmic, and binomial power series -/

/-- The divided exponential formal power series
$\frac{e^{a X} - 1}{X} = \sum_{k=0}^{\infty} \frac{a^{k+1}}{(k+1)!} X^k
\in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def expDivX (a : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ a ^ (k + 1) / ((k + 1).factorial : ℂ)

/-- Definitional unfolding of `expDivX`. -/
theorem expDivX_def (a : ℂ) :
    expDivX a = PowerSeries.mk fun k ↦ a ^ (k + 1) / ((k + 1).factorial : ℂ) := by rfl

/-- Coefficient of $X^k$ in `expDivX a`. -/
@[simp, grind =]
theorem coeff_expDivX (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (expDivX a) = a ^ (k + 1) / ((k + 1).factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `expDivX a`. -/
@[simp]
theorem constantCoeff_expDivX (a : ℂ) : PowerSeries.constantCoeff (expDivX a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expDivX]; simp

/-- Constant term of $e^{a X}$ is $1$. -/
theorem constantCoeff_rescale_exp (a : ℂ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a (PowerSeries.exp ℂ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp

/-- Clearing the denominator of `expDivX a` recovers $e^{a X} - 1$. -/
theorem X_mul_expDivX (a : ℂ) :
    PowerSeries.X * expDivX a = PowerSeries.rescale a (PowerSeries.exp ℂ) - 1 := by
  ext n
  cases n with
  | zero => simp [constantCoeff_rescale_exp]
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      div_eq_mul_inv]

/-- Right inverse identity for `expDivX a` when $a \neq 0$. -/
theorem expDivX_mul_inv {a : ℂ} (ha : a ≠ 0) : expDivX a * (expDivX a)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simpa using ha)

/-- Left inverse identity for `expDivX a` when $a \neq 0$. -/
theorem inv_mul_expDivX {a : ℂ} (ha : a ≠ 0) : (expDivX a)⁻¹ * expDivX a = 1 :=
  PowerSeries.inv_mul_cancel _ (by simpa using ha)

private lemma coeff_inv_expDivX_one (m : ℕ) :
    PowerSeries.coeff m (expDivX 1)⁻¹ =
      algebraMap ℚ ℂ (_root_.bernoulli m) / (m.factorial : ℂ) := by
  have hgen := Polynomial.bernoulli_generating_function (A := ℂ) (0 : ℂ)
  rw [PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one,
    mul_one] at hgen
  have hexp1 : PowerSeries.exp ℂ - 1 = PowerSeries.X * expDivX 1 := by
    simpa [PowerSeries.rescale_one] using (X_mul_expDivX 1).symm
  set B : ℂ⟦X⟧ := PowerSeries.mk fun n ↦
    Polynomial.aeval (0 : ℂ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
  have hmul : PowerSeries.X * (B * expDivX 1) = PowerSeries.X * 1 := by
    calc
      PowerSeries.X * (B * expDivX 1) = B * (PowerSeries.X * expDivX 1) := by ring
      _ = PowerSeries.X := by rw [← hexp1, hgen]
      _ = PowerSeries.X * 1 := (mul_one _).symm
  have hinv : (expDivX 1)⁻¹ = B :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (mul_left_cancel₀ PowerSeries.X_ne_zero hmul)
  rw [hinv, PowerSeries.coeff_mk]
  have h0 : Polynomial.aeval (0 : ℂ) ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m) =
      algebraMap ℚ ℂ (((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m).eval 0) := by
    rw [← map_zero (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  rw [h0, Polynomial.eval_smul, Polynomial.bernoulli_eval_zero, smul_eq_mul, map_mul]
  simp only [eq_ratCast]; push_cast; ring

/-- Coefficient expansion
$[X^m] \frac{a X e^{a X}}{e^{a X} - 1} = \frac{B_m (-a)^m}{m!}$ in terms of Mathlib's Bernoulli
numbers `_root_.bernoulli` when $a \neq 0$. -/
theorem coeff_exp_mul_C_mul_inv_expDivX {a : ℂ} (ha : a ≠ 0) (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.C a * (expDivX a)⁻¹) =
      algebraMap ℚ ℂ (_root_.bernoulli m) * (-a) ^ m / (m.factorial : ℂ) := by
  have hgen :=
    congrArg (PowerSeries.rescale a) (Polynomial.bernoulli_generating_function (A := ℂ) (1 : ℂ))
  rw [PowerSeries.rescale_one, RingHom.id_apply, map_mul, map_sub, map_one, ← X_mul_expDivX a,
    map_mul] at hgen
  have hX : PowerSeries.rescale a (PowerSeries.X : ℂ⟦X⟧) = PowerSeries.X * PowerSeries.C a := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_X]
      split_ifs with hn <;> simp [hn]
  rw [hX] at hgen
  set S : ℂ⟦X⟧ := PowerSeries.rescale a (PowerSeries.mk fun n ↦
    Polynomial.aeval (1 : ℂ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))
  have hcancel : S * expDivX a = PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.C a := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
    calc
      PowerSeries.X * (S * expDivX a) = S * (PowerSeries.X * expDivX a) := by ring
      _ = PowerSeries.X * PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp ℂ) := hgen
      _ = PowerSeries.X * (PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.C a) := by ring
  have hS : PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.C a * (expDivX a)⁻¹ = S := by
    rw [← hcancel, mul_assoc, expDivX_mul_inv ha, mul_one]
  rw [hS]; dsimp [S]; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  have h1 : Polynomial.aeval (1 : ℂ) ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m) =
      algebraMap ℚ ℂ (((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m).eval 1) := by
    rw [← map_one (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have heval1 : (Polynomial.bernoulli m).eval 1 = (-1 : ℚ) ^ m * _root_.bernoulli m := by
    simpa using Polynomial.bernoulli_eval_one_sub m 0
  rw [h1, Polynomial.eval_smul, heval1, smul_eq_mul]
  simp only [eq_ratCast]; push_cast
  have hneg : (-a) ^ m = a ^ m * (-1 : ℂ) ^ m := by rw [← mul_pow]; ring_nf
  rw [hneg]; ring

/-- Formal derivative of $e^{a X}$ is $a e^{a X}$. -/
theorem derivative_rescale_exp (a : ℂ) :
    d⁄dX (PowerSeries.rescale a (PowerSeries.exp ℂ)) =
      PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_derivative, mul_comm _ (PowerSeries.C a), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_exp]
  have hcast : ((n : ℂ) + 1) = algebraMap ℚ ℂ ((n : ℚ) + 1) := by simp
  rw [pow_succ, hcast, Nat.factorial_succ]
  simp only [eq_ratCast]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

private lemma derivative_prod_mul_inv {r : ℕ} (f : Fin r → ℂ⟦X⟧)
    (hf : ∀ j, PowerSeries.constantCoeff (f j) ≠ 0) :
    d⁄dX (∏ j : Fin r, f j) * (∏ j : Fin r, f j)⁻¹ =
      ∑ j : Fin r, d⁄dX (f j) * (f j)⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.mul_inv_rev]
    have h0 : f 0 * (f 0)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (hf 0)
    have hP_ne : PowerSeries.constantCoeff (∏ i : Fin r, f i.succ) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i.succ
    have hP : (∏ i : Fin r, f i.succ) * (∏ i : Fin r, f i.succ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ hP_ne
    calc
      (f 0 * d⁄dX (∏ i : Fin r, f i.succ) + (∏ i : Fin r, f i.succ) * d⁄dX (f 0)) *
          ((∏ i : Fin r, f i.succ)⁻¹ * (f 0)⁻¹)
          = (∏ i : Fin r, f i.succ) * (∏ i : Fin r, f i.succ)⁻¹ * (d⁄dX (f 0) * (f 0)⁻¹) +
              f 0 * (f 0)⁻¹ * (d⁄dX (∏ i : Fin r, f i.succ) * (∏ i : Fin r, f i.succ)⁻¹) := by
            ring
      _ = d⁄dX (f 0) * (f 0)⁻¹ + ∑ i : Fin r, d⁄dX (f i.succ) * (f i.succ)⁻¹ := by
            rw [hP, h0, one_mul, one_mul, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

/-- Logarithmic derivative identity
$X \frac{g'(X)}{g(X)} = \sum_{j=1}^r \frac{a_j X e^{a_j X}}{e^{a_j X} - 1} - r$ for
$g(X) = \prod_{j=1}^r \frac{e^{a_j X} - 1}{X}$ when $a_1, \dots, a_r \neq 0$. -/
theorem X_mul_derivative_prod_expDivX_mul_inv {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    PowerSeries.X * d⁄dX (∏ j : Fin r, expDivX (a j)) * (∏ j : Fin r, expDivX (a j))⁻¹ =
      (∑ j : Fin r,
          PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
            (expDivX (a j))⁻¹) -
        PowerSeries.C (r : ℂ) := by
  have hsingle : ∀ j : Fin r,
      PowerSeries.X * (d⁄dX (expDivX (a j)) * (expDivX (a j))⁻¹) =
        PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
          (expDivX (a j))⁻¹ - 1 := by
    intro j
    have hd := congrArg d⁄dX (X_mul_expDivX (a j))
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      map_sub, derivative_rescale_exp, PowerSeries.derivative_one, sub_zero] at hd
    have hd' : PowerSeries.X * d⁄dX (expDivX (a j)) =
        PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) - expDivX (a j) :=
      eq_sub_of_add_eq hd
    rw [← mul_assoc, hd', sub_mul, expDivX_mul_inv (ha j)]
  rw [mul_assoc, derivative_prod_mul_inv (fun j ↦ expDivX (a j)) (by simpa using ha),
    Finset.mul_sum]
  simp_rw [hsingle, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one, map_natCast]

/-- The divided logarithmic formal power series
$\frac{\ln(1 + X)}{X} = \sum_{k=0}^{\infty} \frac{(-1)^k}{k + 1} X^k
\in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def logDivX : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)

/-- Definitional unfolding of `logDivX`. -/
theorem logDivX_def : logDivX = PowerSeries.mk fun k ↦ (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) := by rfl

/-- Coefficient of $X^k$ in `logDivX`. -/
@[simp, grind =]
theorem coeff_logDivX (k : ℕ) :
    PowerSeries.coeff k logDivX = (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `logDivX`. -/
@[simp]
theorem constantCoeff_logDivX : PowerSeries.constantCoeff logDivX = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logDivX]; simp

/-- Clearing the denominator of `logDivX` recovers $\ln(1 + X)$. -/
theorem X_mul_logDivX : PowerSeries.X * logDivX = PowerSeries.log ℂ := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, coeff_logDivX, PowerSeries.coeff_log,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eq_ratCast]
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpow]
    push_cast
    rfl

/-- `logDivX` agrees with the canonical Daehee power series `PowerSeries.daehee ℂ`. -/
theorem logDivX_eq_daehee : logDivX = PowerSeries.daehee ℂ := by
  ext n
  rw [coeff_logDivX, PowerSeries.coeff_daehee, daeheeNumber_div_factorial]
  simp only [eq_ratCast]
  push_cast
  rfl

/-- Right inverse identity for `logDivX`. -/
theorem logDivX_mul_inv : logDivX * logDivX⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- Left inverse identity for `logDivX`. -/
theorem inv_mul_logDivX : logDivX⁻¹ * logDivX = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

/-- The divided binomial formal power series
$\frac{(1 + X)^a - 1}{X} = \sum_{k=0}^{\infty} \binom{a}{k+1} X^k
\in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def binomDivX (a : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (PowerSeries.binomialSeries ℂ a)

/-- Definitional unfolding of `binomDivX`. -/
theorem binomDivX_def (a : ℂ) :
    binomDivX a =
      PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (PowerSeries.binomialSeries ℂ a) := by rfl

/-- Coefficient of $X^k$ in `binomDivX a`. -/
@[simp, grind =]
theorem coeff_binomDivX (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (binomDivX a) =
      PowerSeries.coeff (k + 1) (PowerSeries.binomialSeries ℂ a) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `binomDivX a`. -/
@[simp]
theorem constantCoeff_binomDivX (a : ℂ) : PowerSeries.constantCoeff (binomDivX a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_binomDivX, zero_add,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer]
  simp [descPochhammer_succ_right]

/-- Clearing the denominator of `binomDivX a` recovers $(1 + X)^a - 1$. -/
theorem X_mul_binomDivX (a : ℂ) :
    PowerSeries.X * binomDivX a = PowerSeries.binomialSeries ℂ a - 1 := by
  ext n; cases n with | zero => simp | succ n => simp [PowerSeries.coeff_succ_X_mul]

/-- At $a = 1$, $\frac{(1 + X)^1 - 1}{X} = 1$. -/
@[simp]
theorem binomDivX_one : binomDivX 1 = 1 := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
  have h1 : PowerSeries.binomialSeries ℂ (1 : ℂ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1
  rw [X_mul_binomDivX, h1, add_sub_cancel_left, mul_one]

/-- Right inverse identity for `binomDivX a` when $a \neq 0$. -/
theorem binomDivX_mul_inv {a : ℂ} (ha : a ≠ 0) : binomDivX a * (binomDivX a)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simpa using ha)

/-- Left inverse identity for `binomDivX a` when $a \neq 0$. -/
theorem inv_mul_binomDivX {a : ℂ} (ha : a ≠ 0) : (binomDivX a)⁻¹ * binomDivX a = 1 :=
  PowerSeries.inv_mul_cancel _ (by simpa using ha)

/-- Formal substitution of $\ln(1 + X)$ into $e^{a X}$ yields $(1 + X)^a$. -/
theorem subst_rescale_exp_log (a : ℂ) :
    (PowerSeries.rescale a (PowerSeries.exp ℂ)).subst (PowerSeries.log ℂ) =
      PowerSeries.binomialSeries ℂ a := by
  have hsub1 : PowerSeries.HasSubst (a • (PowerSeries.X : ℂ⟦X⟧)) :=
    PowerSeries.HasSubst.smul_X' a
  rw [PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hsub1 PowerSeries.HasSubst.log,
    PowerSeries.subst_smul PowerSeries.HasSubst.log,
    PowerSeries.subst_X PowerSeries.HasSubst.log,
    PowerSeries.smul_eq_C_mul, PowerSeries.subst_exp_C_mul_log]

/-- Formal substitution bridge
$\frac{e^{a \ln(1 + X)} - 1}{\ln(1 + X)} \cdot \frac{\ln(1 + X)}{X} = \frac{(1 + X)^a - 1}{X}$. -/
theorem subst_expDivX_log_mul_logDivX (a : ℂ) :
    (expDivX a).subst (PowerSeries.log ℂ) * logDivX = binomDivX a := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
  have h1 : (1 : ℂ⟦X⟧).subst (PowerSeries.log ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) PowerSeries.HasSubst.log, map_one]
  calc
    PowerSeries.X * ((expDivX a).subst (PowerSeries.log ℂ) * logDivX)
        = (PowerSeries.X * logDivX) * (expDivX a).subst (PowerSeries.log ℂ) := by ring
    _ = (PowerSeries.X : ℂ⟦X⟧).subst (PowerSeries.log ℂ) *
          (expDivX a).subst (PowerSeries.log ℂ) := by
          rw [X_mul_logDivX, PowerSeries.subst_X PowerSeries.HasSubst.log]
    _ = (PowerSeries.X * expDivX a).subst (PowerSeries.log ℂ) := by
          rw [← PowerSeries.subst_mul PowerSeries.HasSubst.log]
    _ = (PowerSeries.rescale a (PowerSeries.exp ℂ) - 1).subst (PowerSeries.log ℂ) := by
          rw [X_mul_expDivX]
    _ = PowerSeries.binomialSeries ℂ a - 1 := by
          rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, subst_rescale_exp_log, h1]
    _ = PowerSeries.X * binomDivX a := (X_mul_binomDivX a).symm

/-- Inverse formal substitution identity
$\left(\frac{e^{a \ln(1 + X)} - 1}{\ln(1 + X)}\right)^{-1} = \frac{\ln(1 + X)}{(1 + X)^a - 1}$
for $a \neq 0$. -/
theorem inv_subst_expDivX_log {a : ℂ} (ha : a ≠ 0) :
    ((expDivX a).subst (PowerSeries.log ℂ))⁻¹ = logDivX * (binomDivX a)⁻¹ := by
  have hc0 : MvPowerSeries.constantCoeff (PowerSeries.log ℂ) = 0 := PowerSeries.constantCoeff_log
  have hconst : PowerSeries.constantCoeff ((expDivX a).subst (PowerSeries.log ℂ)) ≠ 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc0]
    simpa using ha
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst]
  calc
    logDivX * (binomDivX a)⁻¹ * (expDivX a).subst (PowerSeries.log ℂ)
        = (expDivX a).subst (PowerSeries.log ℂ) * logDivX * (binomDivX a)⁻¹ := by ring
    _ = binomDivX a * (binomDivX a)⁻¹ := by rw [subst_expDivX_log_mul_logDivX]
    _ = 1 := binomDivX_mul_inv ha

/-- Second-kind inverse formal substitution identity
$\left(\frac{e^{a \ln(1 + X)} - 1}{e^{a \ln(1 + X)} \ln(1 + X)}\right)^{-1}
= \frac{(1 + X)^a \ln(1 + X)}{(1 + X)^a - 1}$ for $a \neq 0$. -/
theorem inv_subst_expDivX_mul_exp_log {a : ℂ} (ha : a ≠ 0) :
    ((expDivX a * (PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹).subst (PowerSeries.log ℂ))⁻¹ =
      PowerSeries.binomialSeries ℂ a * logDivX * (binomDivX a)⁻¹ := by
  have hc0 : MvPowerSeries.constantCoeff (PowerSeries.log ℂ) = 0 := PowerSeries.constantCoeff_log
  have hexp_inv :
      PowerSeries.rescale a (PowerSeries.exp ℂ) *
          (PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_rescale_exp])
  have hsub_one : (1 : ℂ⟦X⟧).subst (PowerSeries.log ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) PowerSeries.HasSubst.log, map_one]
  have hbinom_inv :
      PowerSeries.binomialSeries ℂ a *
          ((PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹).subst (PowerSeries.log ℂ) = 1 := by
    have h := congrArg (PowerSeries.subst (PowerSeries.log ℂ)) hexp_inv
    rwa [PowerSeries.subst_mul PowerSeries.HasSubst.log, subst_rescale_exp_log, hsub_one] at h
  have hconst :
      PowerSeries.constantCoeff
          ((expDivX a * (PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹).subst
            (PowerSeries.log ℂ)) ≠ 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc0]
    simpa [constantCoeff_rescale_exp] using ha
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst, PowerSeries.subst_mul PowerSeries.HasSubst.log]
  calc
    PowerSeries.binomialSeries ℂ a * logDivX * (binomDivX a)⁻¹ *
        ((expDivX a).subst (PowerSeries.log ℂ) *
          ((PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹).subst (PowerSeries.log ℂ))
        = ((expDivX a).subst (PowerSeries.log ℂ) * logDivX * (binomDivX a)⁻¹) *
            (PowerSeries.binomialSeries ℂ a *
              ((PowerSeries.rescale a (PowerSeries.exp ℂ))⁻¹).subst (PowerSeries.log ℂ)) := by
          ring
    _ = binomDivX a * (binomDivX a)⁻¹ * 1 := by rw [subst_expDivX_log_mul_logDivX, hbinom_inv]
    _ = 1 := by rw [mul_one, binomDivX_mul_inv ha]

/-! ### Barnes-type Daehee generating kernels -/

/-- The generating kernel
$\prod_{j=1}^r \frac{\ln(1 + X)}{(1 + X)^{a_j} - 1} \in \mathbb{C}\llbracket X \rrbracket$ of the
Barnes-type Daehee polynomials of the first kind. -/
noncomputable def daeheeFirstKernel {r : ℕ} (a : Fin r → ℂ) : ℂ⟦X⟧ :=
  ∏ j : Fin r, (logDivX * (binomDivX (a j))⁻¹)

/-- Definitional unfolding of `daeheeFirstKernel`. -/
theorem daeheeFirstKernel_def {r : ℕ} (a : Fin r → ℂ) :
    daeheeFirstKernel a = ∏ j : Fin r, (logDivX * (binomDivX (a j))⁻¹) := by rfl

/-- Constant term of `daeheeFirstKernel a`. -/
@[simp]
theorem constantCoeff_daeheeFirstKernel {r : ℕ} (a : Fin r → ℂ) :
    PowerSeries.constantCoeff (daeheeFirstKernel a) = ∏ j : Fin r, (a j)⁻¹ := by
  simp [daeheeFirstKernel_def]

/-- The generating kernel
$\prod_{j=1}^r \frac{(1 + X)^{a_j} \ln(1 + X)}{(1 + X)^{a_j} - 1}
\in \mathbb{C}\llbracket X \rrbracket$ of the Barnes-type Daehee polynomials of the second kind. -/
noncomputable def daeheeSecondKernel {r : ℕ} (a : Fin r → ℂ) : ℂ⟦X⟧ :=
  ∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) * logDivX * (binomDivX (a j))⁻¹)

/-- Definitional unfolding of `daeheeSecondKernel`. -/
theorem daeheeSecondKernel_def {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondKernel a =
      ∏ j : Fin r, (PowerSeries.binomialSeries ℂ (a j) * logDivX * (binomDivX (a j))⁻¹) := by rfl

/-- Constant term of `daeheeSecondKernel a`. -/
@[simp]
theorem constantCoeff_daeheeSecondKernel {r : ℕ} (a : Fin r → ℂ) :
    PowerSeries.constantCoeff (daeheeSecondKernel a) = ∏ j : Fin r, (a j)⁻¹ := by
  simp [daeheeSecondKernel_def]

/-- Multiplicative splitting of the binomial power series $(1 + X)^{\sum_j a_j}$. -/
theorem binomialSeries_sum {r : ℕ} (a : Fin r → ℂ) :
    PowerSeries.binomialSeries ℂ (∑ j : Fin r, a j) =
      ∏ j : Fin r, PowerSeries.binomialSeries ℂ (a j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, PowerSeries.binomialSeries_add, ih]

/-- Factorization relating the second-kind Daehee kernel to the first-kind Daehee kernel via
$(1 + X)^{a_1 + \cdots + a_r}$. -/
theorem daeheeSecondKernel_eq_mul_binomialSeries {r : ℕ} (a : Fin r → ℂ) :
    daeheeSecondKernel a =
      daeheeFirstKernel a * PowerSeries.binomialSeries ℂ (∑ j : Fin r, a j) := by
  rw [daeheeSecondKernel_def, daeheeFirstKernel_def, binomialSeries_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Appending one parameter `b` multiplies `daeheeFirstKernel` by an additional factor
$\frac{\ln(1 + X)}{(1 + X)^b - 1}$. -/
theorem daeheeFirstKernel_snoc {r : ℕ} (a : Fin r → ℂ) (b : ℂ) :
    daeheeFirstKernel (Fin.snoc a b) = daeheeFirstKernel a * (logDivX * (binomDivX b)⁻¹) := by
  simp [daeheeFirstKernel_def, Fin.prod_univ_castSucc]

/-- Appending one parameter `b` multiplies `daeheeSecondKernel` by an additional factor
$\frac{(1 + X)^b \ln(1 + X)}{(1 + X)^b - 1}$. -/
theorem daeheeSecondKernel_snoc {r : ℕ} (a : Fin r → ℂ) (b : ℂ) :
    daeheeSecondKernel (Fin.snoc a b) =
      daeheeSecondKernel a * (PowerSeries.binomialSeries ℂ b * logDivX * (binomDivX b)⁻¹) := by
  simp [daeheeSecondKernel_def, Fin.prod_univ_castSucc]

/-- Specialization of `daeheeFirstKernel` at $(1, \dots, 1)$ to
$\left(\frac{\ln(1+X)}{X}\right)^r$. -/
theorem daeheeFirstKernel_ones (r : ℕ) :
    daeheeFirstKernel (fun _ : Fin r ↦ (1 : ℂ)) = logDivX ^ r := by
  simp [daeheeFirstKernel_def]

/-- Specialization of `daeheeSecondKernel` at $(1, \dots, 1)$ to
$\left(\frac{(1+X)\ln(1+X)}{X}\right)^r$. -/
theorem daeheeSecondKernel_ones (r : ℕ) :
    daeheeSecondKernel (fun _ : Fin r ↦ (1 : ℂ)) =
      (PowerSeries.binomialSeries ℂ (1 : ℂ) * logDivX) ^ r := by
  simp [daeheeSecondKernel_def]

private lemma binomialSeries_neg_one_mul_one_add_X :
    PowerSeries.binomialSeries ℂ (-1 : ℂ) * (1 + PowerSeries.X) = 1 := by
  have h1 : (1 + PowerSeries.X : ℂ⟦X⟧) = PowerSeries.binomialSeries ℂ (1 : ℂ) := by
    simpa using (PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1).symm
  rw [h1, ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

private lemma X_mul_derivative_daeheeFactor {b : ℂ} (hb : b ≠ 0) :
    PowerSeries.X *
        (d⁄dX (logDivX * (binomDivX b)⁻¹) * (logDivX * (binomDivX b)⁻¹)⁻¹) =
      PowerSeries.binomialSeries ℂ (-1 : ℂ) *
        (logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b *
          (logDivX * (binomDivX b)⁻¹) * logDivX⁻¹) := by
  have hlog_d : (1 + PowerSeries.X) * (PowerSeries.X * d⁄dX logDivX * logDivX⁻¹) =
      logDivX⁻¹ - (1 + PowerSeries.X) := by
    have hd := congrArg d⁄dX X_mul_logDivX
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one] at hd
    have hd' : PowerSeries.X * d⁄dX logDivX = d⁄dX (PowerSeries.log ℂ) - logDivX :=
      eq_sub_of_add_eq hd
    calc
      (1 + PowerSeries.X) * (PowerSeries.X * d⁄dX logDivX * logDivX⁻¹)
          = (1 + PowerSeries.X) * (d⁄dX (PowerSeries.log ℂ) - logDivX) * logDivX⁻¹ := by
            rw [hd', mul_assoc]
      _ = d⁄dX (PowerSeries.log ℂ) * (1 + PowerSeries.X) * logDivX⁻¹ -
            (1 + PowerSeries.X) * (logDivX * logDivX⁻¹) := by ring
      _ = logDivX⁻¹ - (1 + PowerSeries.X) := by
            rw [PowerSeries.derivative_log_mul_one_add_X, one_mul, logDivX_mul_inv, mul_one]
  have hbin_d :
      (1 + PowerSeries.X) * (PowerSeries.X * d⁄dX (binomDivX b) * (binomDivX b)⁻¹) =
        PowerSeries.C b * PowerSeries.binomialSeries ℂ b * (binomDivX b)⁻¹ -
          (1 + PowerSeries.X) := by
    have hd := congrArg d⁄dX (X_mul_binomDivX b)
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, map_sub,
      PowerSeries.derivative_one, sub_zero] at hd
    have hd' : PowerSeries.X * d⁄dX (binomDivX b) =
        d⁄dX (PowerSeries.binomialSeries ℂ b) - binomDivX b :=
      eq_sub_of_add_eq hd
    calc
      (1 + PowerSeries.X) * (PowerSeries.X * d⁄dX (binomDivX b) * (binomDivX b)⁻¹)
          = ((1 + PowerSeries.X) * d⁄dX (PowerSeries.binomialSeries ℂ b) -
              (1 + PowerSeries.X) * binomDivX b) * (binomDivX b)⁻¹ := by
            rw [← mul_assoc _ _ (binomDivX b)⁻¹, hd', mul_sub]
      _ = PowerSeries.C b * PowerSeries.binomialSeries ℂ b * (binomDivX b)⁻¹ -
            (1 + PowerSeries.X) * (binomDivX b * (binomDivX b)⁻¹) := by
            rw [PowerSeries.derivative_binomialSeries, sub_mul, mul_assoc (1 + PowerSeries.X)]
      _ = PowerSeries.C b * PowerSeries.binomialSeries ℂ b * (binomDivX b)⁻¹ -
            (1 + PowerSeries.X) := by
            rw [binomDivX_mul_inv hb, mul_one]
  have hquot :
      d⁄dX (logDivX * (binomDivX b)⁻¹) * (logDivX * (binomDivX b)⁻¹)⁻¹ =
        d⁄dX logDivX * logDivX⁻¹ - d⁄dX (binomDivX b) * (binomDivX b)⁻¹ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_inv',
      PowerSeries.mul_inv_rev]
    calc
      (logDivX * (-((binomDivX b)⁻¹ ^ 2) * d⁄dX (binomDivX b)) +
          (binomDivX b)⁻¹ * d⁄dX logDivX) * ((binomDivX b)⁻¹⁻¹ * logDivX⁻¹)
          = ((binomDivX b)⁻¹ * (binomDivX b)⁻¹⁻¹) * (d⁄dX logDivX * logDivX⁻¹) -
              (logDivX * logDivX⁻¹) * ((binomDivX b)⁻¹ * (binomDivX b)⁻¹⁻¹) *
                (d⁄dX (binomDivX b) * (binomDivX b)⁻¹) := by ring
      _ = d⁄dX logDivX * logDivX⁻¹ - d⁄dX (binomDivX b) * (binomDivX b)⁻¹ := by
            have hinv_inv : (binomDivX b)⁻¹ * (binomDivX b)⁻¹⁻¹ = 1 :=
              PowerSeries.mul_inv_cancel _ (by simp [hb])
            rw [hinv_inv, logDivX_mul_inv, one_mul, one_mul, one_mul]
  have hmul :
      (1 + PowerSeries.X) *
          (PowerSeries.X *
            (d⁄dX (logDivX * (binomDivX b)⁻¹) * (logDivX * (binomDivX b)⁻¹)⁻¹)) =
        logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b *
          (logDivX * (binomDivX b)⁻¹) * logDivX⁻¹ := by
    rw [hquot, mul_sub, mul_sub, ← mul_assoc PowerSeries.X, ← mul_assoc PowerSeries.X,
      hlog_d, hbin_d]
    calc
      logDivX⁻¹ - (1 + PowerSeries.X) -
          (PowerSeries.C b * PowerSeries.binomialSeries ℂ b * (binomDivX b)⁻¹ -
            (1 + PowerSeries.X))
          = logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b * (binomDivX b)⁻¹ *
              (logDivX * logDivX⁻¹) := by
            rw [logDivX_mul_inv, mul_one]
            ring
      _ = logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b *
            (logDivX * (binomDivX b)⁻¹) * logDivX⁻¹ := by ring
  calc
    PowerSeries.X * (d⁄dX (logDivX * (binomDivX b)⁻¹) * (logDivX * (binomDivX b)⁻¹)⁻¹)
        = PowerSeries.binomialSeries ℂ (-1 : ℂ) * (1 + PowerSeries.X) *
            (PowerSeries.X *
              (d⁄dX (logDivX * (binomDivX b)⁻¹) * (logDivX * (binomDivX b)⁻¹)⁻¹)) := by
          rw [binomialSeries_neg_one_mul_one_add_X, one_mul]
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) *
          (logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b *
            (logDivX * (binomDivX b)⁻¹) * logDivX⁻¹) := by
          rw [mul_assoc, hmul]

/-- Formal differential identity for `daeheeFirstKernel` when $a_1, \dots, a_r \neq 0$. -/
theorem X_mul_derivative_daeheeFirstKernel {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    PowerSeries.X * d⁄dX (daeheeFirstKernel a) =
      PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeFirstKernel a *
        ∑ j : Fin r,
          (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
            (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) := by
  have hk_ne : PowerSeries.constantCoeff (daeheeFirstKernel a) ≠ 0 := by
    rw [constantCoeff_daeheeFirstKernel]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (ha j)
  have hk_inv : (daeheeFirstKernel a)⁻¹ * daeheeFirstKernel a = 1 :=
    PowerSeries.inv_mul_cancel _ hk_ne
  have hfac_ne : ∀ j : Fin r, PowerSeries.constantCoeff (logDivX * (binomDivX (a j))⁻¹) ≠ 0 := by
    intro j
    simp [ha j]
  have hlogd := derivative_prod_mul_inv (fun j ↦ logDivX * (binomDivX (a j))⁻¹) hfac_ne
  rw [← daeheeFirstKernel_def] at hlogd
  calc
    PowerSeries.X * d⁄dX (daeheeFirstKernel a)
        = PowerSeries.X * (d⁄dX (daeheeFirstKernel a) *
            ((daeheeFirstKernel a)⁻¹ * daeheeFirstKernel a)) := by
          rw [hk_inv, mul_one]
    _ = daeheeFirstKernel a *
          (PowerSeries.X * (d⁄dX (daeheeFirstKernel a) * (daeheeFirstKernel a)⁻¹)) := by ring
    _ = daeheeFirstKernel a *
          ∑ j : Fin r,
            PowerSeries.X *
              (d⁄dX (logDivX * (binomDivX (a j))⁻¹) *
                (logDivX * (binomDivX (a j))⁻¹)⁻¹) := by
          rw [hlogd, Finset.mul_sum]
    _ = daeheeFirstKernel a *
          ∑ j : Fin r,
            PowerSeries.binomialSeries ℂ (-1 : ℂ) *
              (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
                (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) := by
          simp_rw [X_mul_derivative_daeheeFactor (ha _)]
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeFirstKernel a *
          ∑ j : Fin r,
            (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
              (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) := by
          rw [← Finset.mul_sum]
          ring

/-- Formal differential identity for `daeheeSecondKernel` when $a_1, \dots, a_r \neq 0$. -/
theorem X_mul_derivative_daeheeSecondKernel {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    PowerSeries.X * d⁄dX (daeheeSecondKernel a) =
      PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a *
          ∑ j : Fin r,
            (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
              (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) +
        PowerSeries.C (∑ j : Fin r, a j) * PowerSeries.X *
          PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a := by
  set S : ℂ := ∑ j : Fin r, a j
  have hd_binom :
      d⁄dX (PowerSeries.binomialSeries ℂ S) =
        PowerSeries.C S * PowerSeries.binomialSeries ℂ (-1 : ℂ) *
          PowerSeries.binomialSeries ℂ S := by
    calc
      d⁄dX (PowerSeries.binomialSeries ℂ S)
          = PowerSeries.binomialSeries ℂ (-1 : ℂ) * (1 + PowerSeries.X) *
              d⁄dX (PowerSeries.binomialSeries ℂ S) := by
            rw [binomialSeries_neg_one_mul_one_add_X, one_mul]
      _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) *
            ((1 + PowerSeries.X) * d⁄dX (PowerSeries.binomialSeries ℂ S)) := by ring
      _ = PowerSeries.C S * PowerSeries.binomialSeries ℂ (-1 : ℂ) *
            PowerSeries.binomialSeries ℂ S := by
            rw [PowerSeries.derivative_binomialSeries]
            ring
  conv_lhs => rw [daeheeSecondKernel_eq_mul_binomialSeries]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
  calc
    PowerSeries.X * (daeheeFirstKernel a * d⁄dX (PowerSeries.binomialSeries ℂ S)) +
        PowerSeries.X * (PowerSeries.binomialSeries ℂ S * d⁄dX (daeheeFirstKernel a))
        = PowerSeries.binomialSeries ℂ S * (PowerSeries.X * d⁄dX (daeheeFirstKernel a)) +
            PowerSeries.X * daeheeFirstKernel a * d⁄dX (PowerSeries.binomialSeries ℂ S) := by
          ring
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) *
            (daeheeFirstKernel a * PowerSeries.binomialSeries ℂ S) *
            ∑ j : Fin r,
              (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
                (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) +
          PowerSeries.C S * PowerSeries.X * PowerSeries.binomialSeries ℂ (-1 : ℂ) *
            (daeheeFirstKernel a * PowerSeries.binomialSeries ℂ S) := by
          rw [X_mul_derivative_daeheeFirstKernel ha, hd_binom]
          ring
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a *
            ∑ j : Fin r,
              (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
                (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹) +
          PowerSeries.C S * PowerSeries.X * PowerSeries.binomialSeries ℂ (-1 : ℂ) *
            daeheeSecondKernel a := by
          rw [← daeheeSecondKernel_eq_mul_binomialSeries]

/-- Vanishing constant term of the logarithmic-derivative summand
$\frac{X}{\ln(1 + X)} - \frac{b X (1 + X)^b}{(1 + X)^b - 1}$ for $b \neq 0$. -/
theorem constantCoeff_sub_kernel_factor {b : ℂ} (hb : b ≠ 0) :
    PowerSeries.constantCoeff
        (logDivX⁻¹ - PowerSeries.C b * PowerSeries.binomialSeries ℂ b *
          (logDivX * (binomDivX b)⁻¹) * logDivX⁻¹) = 0 := by
  simp [hb]

/-! ### Barnes' multiple Bernoulli polynomials -/

private lemma kernel_mul_rescale_exp (K : ℂ⟦X⟧) (x : ℂ) :
    K * PowerSeries.rescale x (PowerSeries.exp ℂ) =
      PowerSeries.mk fun n ↦
        (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) * ((n - j).factorial : ℂ) * PowerSeries.coeff (n - j) K) •
              (Polynomial.X : ℂ[X]) ^ j).eval x /
          (n.factorial : ℂ) := by
  ext n
  rw [mul_comm K, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have hchoose : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, eq_ratCast]
  push_cast
  field_simp [hn_ne, hj_ne]
  rw [← hchoose]
  ring

/-- Barnes' multiple Bernoulli polynomial $B_n(X \mid a_1, \dots, a_r) \in \mathbb{C}[X]$. -/
noncomputable def barnesBernoulliPoly (n : ℕ) {r : ℕ} (a : Fin r → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    ((n.choose j : ℂ) * ((n - j).factorial : ℂ) *
      PowerSeries.coeff (n - j) (∏ i : Fin r, (expDivX (a i))⁻¹)) •
      (Polynomial.X : ℂ[X]) ^ j

/-- Definitional unfolding of `barnesBernoulliPoly`. -/
theorem barnesBernoulliPoly_def (n : ℕ) {r : ℕ} (a : Fin r → ℂ) :
    barnesBernoulliPoly n a =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * ((n - j).factorial : ℂ) *
          PowerSeries.coeff (n - j) (∏ i : Fin r, (expDivX (a i))⁻¹)) •
          (Polynomial.X : ℂ[X]) ^ j := by
  rfl

/-- Barnes' multiple Bernoulli polynomial $B_n(x \mid a_1, \dots, a_r)$ evaluated at
$x \in \mathbb{C}$. -/
noncomputable def barnesBernoulli (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) : ℂ :=
  (barnesBernoulliPoly n a).eval x

/-- Definitional unfolding of `barnesBernoulli`. -/
theorem barnesBernoulli_def (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    barnesBernoulli n x a = (barnesBernoulliPoly n a).eval x := by rfl

/-- Evaluating `barnesBernoulliPoly n a` at `x` yields `barnesBernoulli n x a`. -/
@[simp, grind =]
theorem eval_barnesBernoulliPoly (n : ℕ) (x : ℂ) {r : ℕ} (a : Fin r → ℂ) :
    (barnesBernoulliPoly n a).eval x = barnesBernoulli n x a := by rfl

/-- Exponential generating function
$\prod_{j=1}^r \left(\frac{e^{a_j X} - 1}{X}\right)^{-1} e^{x X}
= \sum_{n=0}^{\infty} B_n(x \mid a_1, \dots, a_r) \frac{X^n}{n!}$ of Barnes' multiple Bernoulli
polynomials. -/
theorem barnesBernoulli_generating {r : ℕ} (a : Fin r → ℂ) (x : ℂ) :
    (∏ j : Fin r, (expDivX (a j))⁻¹) * PowerSeries.rescale x (PowerSeries.exp ℂ) =
      PowerSeries.mk fun n ↦ barnesBernoulli n x a / (n.factorial : ℂ) :=
  kernel_mul_rescale_exp (∏ j : Fin r, (expDivX (a j))⁻¹) x

/-- Cleared-denominator exponential generating identity
$\left(\prod_{j=1}^r (e^{a_j X} - 1)\right) \sum_{n=0}^{\infty} B_n(x \mid a_1, \dots, a_r)
\frac{X^n}{n!} = X^r e^{x X}$ for $a_1, \dots, a_r \neq 0$. -/
theorem barnesBernoulli_generating_mul {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (x : ℂ) :
    (∏ j : Fin r, (PowerSeries.rescale (a j) (PowerSeries.exp ℂ) - 1)) *
        (PowerSeries.mk fun n ↦ barnesBernoulli n x a / (n.factorial : ℂ)) =
      PowerSeries.X ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  rw [← barnesBernoulli_generating]
  simp_rw [← X_mul_expDivX]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ j : Fin r, expDivX (a j)) * (∏ j : Fin r, (expDivX (a j))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ expDivX_mul_inv (ha j)
  calc
    PowerSeries.X ^ r * (∏ x : Fin r, expDivX (a x)) *
        ((∏ j : Fin r, (expDivX (a j))⁻¹) * PowerSeries.rescale x (PowerSeries.exp ℂ))
        = PowerSeries.X ^ r *
            ((∏ j : Fin r, expDivX (a j)) * (∏ j : Fin r, (expDivX (a j))⁻¹)) *
            PowerSeries.rescale x (PowerSeries.exp ℂ) := by ring
    _ = PowerSeries.X ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
          rw [hprod, mul_one]

/-! ### Cauchy numbers and higher-order Cauchy numbers -/

/-- The Cauchy number $\mathfrak{C}_n^{(s)} \in \mathbb{C}$ of the first kind of order $s$,
defined by $\left(\frac{X}{\ln(1 + X)}\right)^s = \sum_{n=0}^{\infty} \mathfrak{C}_n^{(s)}
\frac{X^n}{n!}$. -/
noncomputable def cauchyOrder (s n : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (logDivX⁻¹ ^ s)

/-- Definitional unfolding of `cauchyOrder`. -/
theorem cauchyOrder_def (s n : ℕ) :
    cauchyOrder s n = (n.factorial : ℂ) * PowerSeries.coeff n (logDivX⁻¹ ^ s) := by
  rfl

/-- The classical Cauchy number $c_n = \mathfrak{C}_n^{(1)} \in \mathbb{C}$, defined by
$\frac{X}{\ln(1 + X)} = \sum_{n=0}^{\infty} c_n \frac{X^n}{n!}$. -/
noncomputable def cauchyNumber (n : ℕ) : ℂ :=
  cauchyOrder 1 n

/-- Definitional unfolding of `cauchyNumber`. -/
theorem cauchyNumber_def (n : ℕ) : cauchyNumber n = cauchyOrder 1 n := by rfl

/-- Coefficient of $X^n$ in `logDivX⁻¹ ^ s` in terms of `cauchyOrder s n`. -/
@[grind =]
theorem coeff_logDivX_inv_pow (s n : ℕ) :
    PowerSeries.coeff n (logDivX⁻¹ ^ s) = cauchyOrder s n / (n.factorial : ℂ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [cauchyOrder_def, mul_div_cancel_left₀ _ hn]

/-- Simp-normal-form coefficient of $X^n$ in `(logDivX ^ s)⁻¹` in terms of `cauchyOrder s n`. -/
@[simp, grind =]
theorem coeff_logDivX_pow_inv (s n : ℕ) :
    PowerSeries.coeff n (logDivX ^ s)⁻¹ = cauchyOrder s n / (n.factorial : ℂ) := by
  rw [← PowerSeries.inv_pow, coeff_logDivX_inv_pow]

/-- Coefficient of $X^n$ in `logDivX⁻¹` in terms of `cauchyNumber n`. -/
@[simp, grind =]
theorem coeff_logDivX_inv (n : ℕ) :
    PowerSeries.coeff n logDivX⁻¹ = cauchyNumber n / (n.factorial : ℂ) := by
  simpa [cauchyNumber_def] using coeff_logDivX_inv_pow 1 n

/-- Exponential generating series
$\left(\frac{X}{\ln(1 + X)}\right)^s = \sum_{n=0}^{\infty} \mathfrak{C}_n^{(s)} \frac{X^n}{n!}$
of the higher-order Cauchy numbers. -/
theorem cauchyOrder_generating (s : ℕ) :
    logDivX⁻¹ ^ s = PowerSeries.mk fun n ↦ cauchyOrder s n / (n.factorial : ℂ) := by
  ext n; simp

/-- Exponential generating series
$\frac{X}{\ln(1 + X)} = \sum_{n=0}^{\infty} c_n \frac{X^n}{n!}$ of the classical Cauchy
numbers. -/
theorem cauchyNumber_generating :
    logDivX⁻¹ = PowerSeries.mk fun n ↦ cauchyNumber n / (n.factorial : ℂ) := by
  simpa [cauchyNumber_def] using cauchyOrder_generating 1

/-- Cleared-denominator generating identity
$\ln(1 + X) \sum_{n=0}^{\infty} c_n \frac{X^n}{n!} = X$ for classical Cauchy numbers. -/
theorem log_mul_cauchyNumber_generating :
    PowerSeries.log ℂ * (PowerSeries.mk fun n ↦ cauchyNumber n / (n.factorial : ℂ)) =
      PowerSeries.X := by
  rw [← cauchyNumber_generating, ← X_mul_logDivX, mul_assoc, logDivX_mul_inv, mul_one]

/-- Cleared-denominator generating identity
$(\ln(1 + X))^s \sum_{n=0}^{\infty} \mathfrak{C}_n^{(s)} \frac{X^n}{n!} = X^s$ for higher-order
Cauchy numbers. -/
theorem log_pow_mul_cauchyOrder_generating (s : ℕ) :
    (PowerSeries.log ℂ) ^ s * (PowerSeries.mk fun n ↦ cauchyOrder s n / (n.factorial : ℂ)) =
      PowerSeries.X ^ s := by
  rw [← cauchyOrder_generating, ← X_mul_logDivX, mul_pow, mul_assoc, ← mul_pow, logDivX_mul_inv,
    one_pow, mul_one]

/-- At order $s = 0$, $\mathfrak{C}_n^{(0)} = \delta_{n, 0}$. -/
@[simp]
theorem cauchyOrder_zero_left (n : ℕ) : cauchyOrder 0 n = if n = 0 then 1 else 0 := by
  rw [cauchyOrder_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with hn <;> simp [hn]

/-- Zeroth higher-order Cauchy number $\mathfrak{C}_0^{(s)} = 1$. -/
@[simp]
theorem cauchyOrder_zero_right (s : ℕ) : cauchyOrder s 0 = 1 := by
  rw [cauchyOrder_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_inv,
    constantCoeff_logDivX, inv_one, one_pow]

/-- Zeroth classical Cauchy number $c_0 = 1$. -/
@[simp]
theorem cauchyNumber_zero : cauchyNumber 0 = 1 := by
  rw [cauchyNumber_def, cauchyOrder_zero_right]

/-- First classical Cauchy number $c_1 = \frac{1}{2}$. -/
theorem cauchyNumber_one : cauchyNumber 1 = 1 / 2 := by
  have h1 := congrArg (PowerSeries.coeff 1) logDivX_mul_inv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, tsub_self, coeff_logDivX, coeff_logDivX_inv, cauchyNumber_zero,
    Nat.factorial_zero, Nat.factorial_one, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h1
  norm_num at h1
  linear_combination h1

/-- Second classical Cauchy number $c_2 = -\frac{1}{6}$. -/
theorem cauchyNumber_two : cauchyNumber 2 = -1 / 6 := by
  have h2 := congrArg (PowerSeries.coeff 2) logDivX_mul_inv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [Nat.sub_zero, tsub_self, show 2 - 1 = 1 from rfl, coeff_logDivX, coeff_logDivX_inv,
    cauchyNumber_zero, cauchyNumber_one, Nat.factorial_zero, Nat.factorial_one,
    show (2 : ℕ).factorial = 2 from rfl, PowerSeries.coeff_one, OfNat.ofNat_ne_zero,
    ↓reduceIte] at h2
  norm_num at h2
  linear_combination 2 * h2

/-! ### Higher-order Frobenius-Euler polynomials -/

/-- The Frobenius-Euler polynomial $H_n^{(s)}(X \mid \lambda) \in \mathbb{C}[X]$ of order $s$. -/
noncomputable def frobeniusEulerPoly (s n : ℕ) (lam : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    ((n.choose j : ℂ) * ((n - j).factorial : ℂ) *
      PowerSeries.coeff (n - j)
        ((PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) ^ s)) •
      (Polynomial.X : ℂ[X]) ^ j

/-- Definitional unfolding of `frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_def (s n : ℕ) (lam : ℂ) :
    frobeniusEulerPoly s n lam =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * ((n - j).factorial : ℂ) *
          PowerSeries.coeff (n - j)
            ((PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) ^ s)) •
          (Polynomial.X : ℂ[X]) ^ j := by
  rfl

/-- The Frobenius-Euler polynomial $H_n^{(s)}(x \mid \lambda)$ of order $s$ evaluated at
$x \in \mathbb{C}$. -/
noncomputable def frobeniusEuler (s n : ℕ) (x lam : ℂ) : ℂ :=
  (frobeniusEulerPoly s n lam).eval x

/-- Definitional unfolding of `frobeniusEuler`. -/
theorem frobeniusEuler_def (s n : ℕ) (x lam : ℂ) :
    frobeniusEuler s n x lam = (frobeniusEulerPoly s n lam).eval x := by rfl

/-- Evaluating `frobeniusEulerPoly s n lam` at `x` yields `frobeniusEuler s n x lam`. -/
@[simp, grind =]
theorem eval_frobeniusEulerPoly (s n : ℕ) (x lam : ℂ) :
    (frobeniusEulerPoly s n lam).eval x = frobeniusEuler s n x lam := by rfl

/-- Exponential generating series
$\left(\frac{1 - \lambda}{e^X - \lambda}\right)^s e^{x X}
= \sum_{n=0}^{\infty} H_n^{(s)}(x \mid \lambda) \frac{X^n}{n!}$ of the higher-order
Frobenius-Euler polynomials. -/
theorem frobeniusEuler_generating (s : ℕ) (x lam : ℂ) :
    (PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) ^ s *
        PowerSeries.rescale x (PowerSeries.exp ℂ) =
      PowerSeries.mk fun n ↦ frobeniusEuler s n x lam / (n.factorial : ℂ) :=
  kernel_mul_rescale_exp
    ((PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) ^ s) x

/-- Cleared-denominator exponential generating identity
$(e^X - \lambda)^s \sum_{n=0}^{\infty} H_n^{(s)}(x \mid \lambda) \frac{X^n}{n!}
= (1 - \lambda)^s e^{x X}$ for $\lambda \neq 1$. -/
theorem frobeniusEuler_generating_mul {lam : ℂ} (hlam : lam ≠ 1) (s : ℕ) (x : ℂ) :
    (PowerSeries.exp ℂ - PowerSeries.C lam) ^ s *
        (PowerSeries.mk fun n ↦ frobeniusEuler s n x lam / (n.factorial : ℂ)) =
      PowerSeries.C ((1 - lam) ^ s) * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  rw [← frobeniusEuler_generating, ← mul_assoc, ← mul_pow]
  have hc : PowerSeries.constantCoeff (PowerSeries.exp ℂ - PowerSeries.C lam) ≠ 0 := by
    simp [sub_ne_zero, hlam.symm]
  have hinv := PowerSeries.mul_inv_cancel (PowerSeries.exp ℂ - PowerSeries.C lam) hc
  have hmul : (PowerSeries.exp ℂ - PowerSeries.C lam) *
      (PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) =
      PowerSeries.C (1 - lam) := by
    calc
      (PowerSeries.exp ℂ - PowerSeries.C lam) *
          (PowerSeries.C (1 - lam) * (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹)
          = PowerSeries.C (1 - lam) *
              ((PowerSeries.exp ℂ - PowerSeries.C lam) *
                (PowerSeries.exp ℂ - PowerSeries.C lam)⁻¹) := by ring
      _ = PowerSeries.C (1 - lam) := by rw [hinv, mul_one]
  rw [hmul, ← map_pow]

/-! ### Higher-order Bernoulli polynomials -/

/-- The Bernoulli polynomial $\mathfrak{B}_n^{(s)}(X) \in \mathbb{C}[X]$ of order $s$, defined as
the $(1, \dots, 1)$-specialization of Barnes' multiple Bernoulli polynomial. -/
noncomputable def higherBernoulliPoly (s n : ℕ) : ℂ[X] :=
  barnesBernoulliPoly n (fun _ : Fin s ↦ (1 : ℂ))

/-- Definitional unfolding of `higherBernoulliPoly`. -/
theorem higherBernoulliPoly_def (s n : ℕ) :
    higherBernoulliPoly s n = barnesBernoulliPoly n (fun _ : Fin s ↦ (1 : ℂ)) := by rfl

/-- The Bernoulli polynomial $\mathfrak{B}_n^{(s)}(x)$ of order $s$ evaluated at
$x \in \mathbb{C}$. -/
noncomputable def higherBernoulli (s n : ℕ) (x : ℂ) : ℂ :=
  (higherBernoulliPoly s n).eval x

/-- Definitional unfolding of `higherBernoulli`. -/
theorem higherBernoulli_def (s n : ℕ) (x : ℂ) :
    higherBernoulli s n x = (higherBernoulliPoly s n).eval x := by rfl

/-- Evaluating `higherBernoulliPoly s n` at `x` yields `higherBernoulli s n x`. -/
@[simp, grind =]
theorem eval_higherBernoulliPoly (s n : ℕ) (x : ℂ) :
    (higherBernoulliPoly s n).eval x = higherBernoulli s n x := by rfl

/-- Exponential generating series
$\left(\frac{X}{e^X - 1}\right)^s e^{x X} = \sum_{n=0}^{\infty} \mathfrak{B}_n^{(s)}(x)
\frac{X^n}{n!}$ of the higher-order Bernoulli polynomials. -/
theorem higherBernoulli_generating (s : ℕ) (x : ℂ) :
    ((expDivX 1)⁻¹) ^ s * PowerSeries.rescale x (PowerSeries.exp ℂ) =
      PowerSeries.mk fun n ↦ higherBernoulli s n x / (n.factorial : ℂ) := by
  simpa [higherBernoulli_def, higherBernoulliPoly_def] using
    barnesBernoulli_generating (fun _ : Fin s ↦ (1 : ℂ)) x

/-- At order $s = 1$, `higherBernoulliPoly 1 n` agrees with the classical Bernoulli polynomial
`Polynomial.bernoulli n` mapped into $\mathbb{C}[X]$. -/
theorem higherBernoulliPoly_one (n : ℕ) :
    higherBernoulliPoly 1 n = (Polynomial.bernoulli n).map (algebraMap ℚ ℂ) := by
  rw [higherBernoulliPoly_def, barnesBernoulliPoly_def, Polynomial.bernoulli_def,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (∏ _ : Fin 1, (expDivX 1)⁻¹) = (expDivX 1)⁻¹ := Fin.prod_univ_one _
  have hfac_ne : ((n - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  rw [hprod, coeff_inv_expDivX_one, Polynomial.map_monomial, ← Polynomial.smul_X_eq_monomial]
  congr 1
  rw [map_mul, map_natCast]
  simp only [eq_ratCast]
  field_simp [hfac_ne]

end Papers.arxiv_1401_3079
