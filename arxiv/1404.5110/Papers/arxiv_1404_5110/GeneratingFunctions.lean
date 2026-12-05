module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Fakhri, B. Mojaveri, "Generalized
   Coherent States for the Spherical Harmonics $Y_{m}^{m}(\theta,\phi)$", arXiv:1404.5110v1,
   https://arxiv.org/abs/1404.5110, DOI: https://doi.org/10.1142/S0217751X10048226. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_1404_5110.Defs

import PaperLib.Analysis.Polynomial.BernsteinEnvelope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Generating Functions for Associated Legendre Functions

Complete formalization of the generating function derivations in Section 2 of `arXiv:1404.5110v1`
under standard Lean axioms:

* **Equation (4)** (`evenGenFun`): convergence on all of $\mathbb{C}$, Rodrigues series expansion,
  term-by-term Cauchy contour integral representation, uniform-convergence contour integral of the
  exponential kernel, complex and real $2k$-th derivative closed forms, and the $k = 0$ identity
  $G_0^{\mathrm{even}}(x, t) = \exp(t\sqrt{1 - x^2})$.
* **Equation (5)** (`oddGenFun`): convergence on all of $\mathbb{C}$, Rodrigues series expansion,
  term-by-term Cauchy contour integral representation, contour integral of the exponential kernel,
  complex and real $(2k + 1)$-th derivative closed forms, and the $k = 0$ evaluation.
* **Polynomial multiplier structure**: explicit bivariate polynomials `evenGenMultiplierPoly` and
  `oddGenMultiplierPoly` exhibiting $G_k^{\mathrm{even}}(x, t)$ and $G_k^{\mathrm{odd}}(x, t)$ as
  multipliers of $\exp(t\sqrt{1 - x^2})$.
* **Equation (6)** (`fixedOrderGenFun`): convergence for $|t| < 1$, closed-form generating function
  for fixed nonnegative order $m$ via Cauchy contour integration on the unit circle, rationalized
  continuous extension across $t = 0$, and the $m = 0$ classical Legendre polynomial generating
  function.

## Main declarations

* `Papers.«arxiv-1404.5110».summable_evenGenTerm`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_rod_tsum`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_tsum_circleIntegral`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_circleIntegral_exp`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_iteratedDeriv_complex`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_iteratedDeriv_real`,
  `Papers.«arxiv-1404.5110».evenGenFun_zero`.
* `Papers.«arxiv-1404.5110».summable_oddGenTerm`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_rod_tsum`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_tsum_circleIntegral`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_circleIntegral_exp`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_iteratedDeriv_complex`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_iteratedDeriv_real`,
  `Papers.«arxiv-1404.5110».oddGenFun_zero`.
* `Papers.«arxiv-1404.5110».expKernelPoly`,
  `Papers.«arxiv-1404.5110».evenGenMultiplierPoly`,
  `Papers.«arxiv-1404.5110».oddGenMultiplierPoly`,
  `Papers.«arxiv-1404.5110».evenGenFun_eq_mul_exp`,
  `Papers.«arxiv-1404.5110».oddGenFun_eq_mul_exp`.
* `Papers.«arxiv-1404.5110».summable_fixedOrderGenTerm`,
  `Papers.«arxiv-1404.5110».fixedOrderGenFun_eq`,
  `Papers.«arxiv-1404.5110».fixedOrderGenFun_eq_rationalized`,
  `Papers.«arxiv-1404.5110».fixedOrderGenFun_zero`,
  `Papers.«arxiv-1404.5110».summable_pow_mul_legendre_eval`,
  `Papers.«arxiv-1404.5110».legendre_generating_function`.

## Source correspondence

* `main.tex` (`arXiv:1404.5110v1`):
  - Section 2, Equation (4) (lines 120–132, 147–150): `summable_evenGenTerm`,
    `evenGenFun_eq_rod_tsum`, `evenGenFun_eq_tsum_circleIntegral`,
    `evenGenFun_eq_circleIntegral_exp`, `evenGenFun_eq_iteratedDeriv_complex`,
    `evenGenFun_eq_iteratedDeriv_real`, `evenGenFun_zero`.
  - Section 2, Equation (5) (lines 133–150): `summable_oddGenTerm`, `oddGenFun_eq_rod_tsum`,
    `oddGenFun_eq_tsum_circleIntegral`, `oddGenFun_eq_circleIntegral_exp`,
    `oddGenFun_eq_iteratedDeriv_complex`, `oddGenFun_eq_iteratedDeriv_real`, `oddGenFun_zero`.
  - Section 2, multiplier remark (lines 153–155): `expKernelPoly`, `evenGenMultiplierPoly`,
    `oddGenMultiplierPoly`, `evenGenFun_eq_mul_exp`, `oddGenFun_eq_mul_exp`.
  - Section 2, Equation (6) and $m = 0$ specialization (lines 159–170):
    `summable_fixedOrderGenTerm`, `fixedOrderGenFun_eq`, `fixedOrderGenFun_eq_rationalized`,
    `fixedOrderGenFun_zero`, `summable_pow_mul_legendre_eval`, `legendre_generating_function`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set
open scoped Polynomial Real Topology

namespace Papers.arxiv_1404_5110

/-! ## Local Rodrigues Quotient and Complex-Contour Helpers -/

private lemma one_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma choose_descFactorial_symm_nat {l k r : ℕ} (hk : k ≤ l) (hr : r ≤ l - k) :
    (l - k).factorial * ((l + k).choose (k + r) * l.descFactorial (l - r) *
      l.descFactorial (k + r)) =
    (l + k).factorial * ((l - k).choose r * l.descFactorial (l - k - r) *
      l.descFactorial r) := by
  have h1 : (l + k).choose (k + r) * (k + r).factorial * (l - r).factorial =
      (l + k).factorial := by
    have hsub : l + k - (k + r) = l - r := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : k + r ≤ l + k)
  have h2 : (l - k).choose r * r.factorial * (l - k - r).factorial = (l - k).factorial :=
    Nat.choose_mul_factorial_mul_factorial hr
  have hd1 : r.factorial * l.descFactorial (l - r) = l.factorial := by
    have hsub : l - (l - r) = r := by omega
    simpa [hsub] using Nat.factorial_mul_descFactorial (by omega : l - r ≤ l)
  have hd2 : (l - k - r).factorial * l.descFactorial (k + r) = l.factorial := by
    have hsub : l - (k + r) = l - k - r := by omega
    simpa [hsub] using Nat.factorial_mul_descFactorial (by omega : k + r ≤ l)
  have hd3 : (k + r).factorial * l.descFactorial (l - k - r) = l.factorial := by
    have hsub : l - (l - k - r) = k + r := by omega
    simpa [hsub] using Nat.factorial_mul_descFactorial (by omega : l - k - r ≤ l)
  have hd4 : (l - r).factorial * l.descFactorial r = l.factorial :=
    Nat.factorial_mul_descFactorial (by omega : r ≤ l)
  have hpos : 0 < (k + r).factorial * (l - r).factorial * r.factorial *
      (l - k - r).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (l - k).factorial * ((l + k).choose (k + r) * l.descFactorial (l - r) *
        l.descFactorial (k + r)) *
      ((k + r).factorial * (l - r).factorial * r.factorial * (l - k - r).factorial)
      = (l - k).factorial * ((l + k).choose (k + r) * (k + r).factorial * (l - r).factorial) *
          (r.factorial * l.descFactorial (l - r)) *
          ((l - k - r).factorial * l.descFactorial (k + r)) := by ring
    _ = (l - k).factorial * (l + k).factorial * l.factorial * l.factorial := by
        rw [h1, hd1, hd2]
    _ = (l + k).factorial * ((l - k).choose r * r.factorial * (l - k - r).factorial) *
          ((k + r).factorial * l.descFactorial (l - k - r)) *
          ((l - r).factorial * l.descFactorial r) := by
        rw [h2, hd3, hd4]; ring
    _ = (l + k).factorial * ((l - k).choose r * l.descFactorial (l - k - r) *
          l.descFactorial r) *
        ((k + r).factorial * (l - r).factorial * r.factorial * (l - k - r).factorial) := by
        ring

private lemma X_sq_sub_one_pow_mul_iterate_derivative {l k : ℕ} (hk : k ≤ l) :
    (l - k).factorial •
      ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k *
        Polynomial.derivative^[l + k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ l)) =
    (l + k).factorial •
      Polynomial.derivative^[l - k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ l) := by
  set P : ℝ[X] := Polynomial.X + Polynomial.C 1
  set Q : ℝ[X] := Polynomial.X - Polynomial.C 1
  have hPQ : (Polynomial.X ^ 2 - 1 : ℝ[X]) = P * Q := by
    simp [P, Q]; ring
  rw [hPQ, mul_pow, mul_pow, Polynomial.iterate_derivative_mul, Polynomial.iterate_derivative_mul]
  have hIco : Finset.Ico k (l + 1) ⊆ Finset.range (l + k + 1) := fun j hj ↦
    Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega)
  have htrim : (∑ j ∈ Finset.range (l + k + 1),
      (l + k).choose j • (Polynomial.derivative^[l + k - j] (P ^ l) *
        Polynomial.derivative^[j] (Q ^ l))) =
      ∑ j ∈ Finset.Ico k (l + 1),
        (l + k).choose j • (Polynomial.derivative^[l + k - j] (P ^ l) *
          Polynomial.derivative^[j] (Q ^ l)) := by
    refine (Finset.sum_subset hIco fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
    simp only [P, Q, Polynomial.iterate_derivative_X_add_pow,
      Polynomial.iterate_derivative_X_sub_pow]
    rcases hnot with hjk | hlj
    · have h0 : l.descFactorial (l + k - j) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
    · have h0 : l.descFactorial j = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  rw [htrim, Finset.sum_Ico_eq_sum_range, show l + 1 - k = l - k + 1 by omega,
    Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  simp only [P, Q, Polynomial.iterate_derivative_X_add_pow,
    Polynomial.iterate_derivative_X_sub_pow]
  have hsub1 : l + k - (k + r) = l - r := by omega
  have hsub2 : l - (l - r) = r := by omega
  have hsub3 : l - (k + r) = l - k - r := by omega
  have hsub4 : l - (l - k - r) = k + r := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hpow : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ k *
      (Polynomial.X - Polynomial.C (1 : ℝ)) ^ k *
      ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ r *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (l - k - r)) =
      (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (k + r) *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (l - r) := by
    have he1 : k + (l - k - r) = l - r := by omega
    calc
      (Polynomial.X + Polynomial.C (1 : ℝ)) ^ k *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ k *
          ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ r *
            (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (l - k - r))
        = ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ k *
            (Polynomial.X + Polynomial.C (1 : ℝ)) ^ r) *
          ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ k *
            (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (l - k - r)) := by ring
      _ = (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (k + r) *
            (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (l - r) := by
          rw [← pow_add, ← pow_add, he1]
  rw [hpow]
  congr 1
  simpa [mul_assoc, mul_comm, mul_left_comm] using choose_descFactorial_symm_nat hk (by omega)

private lemma one_sub_X_sq_pow_rodrigues_eval {l k : ℕ} (hk : k ≤ l) (x : ℝ) :
    (1 - x ^ 2) ^ k *
      (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x =
    (-1 : ℝ) ^ k * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
      (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x := by
  have hneg : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ l =
      Polynomial.C ((-1 : ℝ) ^ l) * (1 - Polynomial.X ^ 2 : ℝ[X]) ^ l := by
    rw [map_pow, map_neg, map_one, ← mul_pow]; ring
  have hnegk : (x ^ 2 - 1) ^ k = (-1 : ℝ) ^ k * (1 - x ^ 2) ^ k := by
    rw [show x ^ 2 - 1 = (-1 : ℝ) * (1 - x ^ 2) by ring, mul_pow]
  have hev := congr_arg (Polynomial.eval x) (X_sq_sub_one_pow_mul_iterate_derivative hk)
  simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
  rw [hneg, Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, hnegk] at hev
  have hfac : ((l - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsignl : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have hsignk : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hev' : ((l - k).factorial : ℝ) * ((-1 : ℝ) ^ k *
      ((1 - x ^ 2) ^ k *
        (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x)) *
      (-1 : ℝ) ^ l =
      ((l + k).factorial : ℝ) *
        (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x *
        (-1 : ℝ) ^ l := by
    linear_combination hev
  have hev'' := mul_right_cancel₀ hsignl hev'
  have htarget : ((1 - x ^ 2) ^ k *
      (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x) *
      ((l - k).factorial : ℝ) =
      (-1 : ℝ) ^ k * ((l + k).factorial : ℝ) *
        (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x := by
    calc
      ((1 - x ^ 2) ^ k *
          (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x) *
          ((l - k).factorial : ℝ)
        = (-1 : ℝ) ^ k * (((l - k).factorial : ℝ) * ((-1 : ℝ) ^ k *
            ((1 - x ^ 2) ^ k *
              (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x))) := by
          linear_combination ((1 - x ^ 2) ^ k *
            (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x) *
            ((l - k).factorial : ℝ) * hsignk.symm
      _ = (-1 : ℝ) ^ k * ((l + k).factorial : ℝ) *
            (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x := by
          rw [hev'']; ring
  calc
    (1 - x ^ 2) ^ k *
        (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x
      = (((1 - x ^ 2) ^ k *
          (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x) *
          ((l - k).factorial : ℝ)) / ((l - k).factorial : ℝ) := by
        rw [mul_div_cancel_right₀ _ hfac]
    _ = (-1 : ℝ) ^ k * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
          (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x := by
        rw [htarget]; ring

private lemma iterate_derivative_legendre_eq_one_sub_X_sq (l k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.legendre l) =
      Polynomial.C ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l) := by
  have hneg : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ l =
      Polynomial.C ((-1 : ℝ) ^ l) * (1 - Polynomial.X ^ 2 : ℝ[X]) ^ l := by
    rw [map_pow, map_neg, map_one, ← mul_pow]; ring
  rw [Polynomial.legendre_eq_rodrigues_real, hneg, Polynomial.iterate_derivative_C_mul,
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_C_mul,
    ← Function.iterate_add_apply, ← mul_assoc, ← Polynomial.C_mul, Nat.add_comm k l,
    div_eq_inv_mul]

private lemma assocLegendre_div_rodriguesNormCoeff {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ))
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.assocLegendre l m x / rodriguesNormCoeff l m =
      (1 - x ^ 2) ^ (-(m : ℝ) / 2) *
        iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have hpoly (d : ℕ) : iteratedDeriv d (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x =
      (Polynomial.derivative^[d] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x := by
    have hfun : (fun u : ℝ ↦ (1 - u ^ 2) ^ l) =
        fun u : ℝ ↦ ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l).eval u := by
      ext u; simp
    rw [hfun, Polynomial.iteratedDeriv]
  have hc0 : (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero l (by norm_num))
      (mul_ne_zero (pow_ne_zero l (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)))
  rw [rodriguesNormCoeff_of_abs_le hm]
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hkl : k ≤ l := by rw [abs_of_nonneg hm0] at hm; exact Int.ofNat_le.mp hm
    have htoNat1 : ((l : ℤ) + (k : ℤ)).toNat = l + k := by omega
    have htoNat2 : ((l : ℤ) - (k : ℤ)).toNat = l - k := by omega
    rw [htoNat1, htoNat2, hpoly, Real.assocLegendre_natCast,
      iterate_derivative_legendre_eq_one_sub_X_sq, Polynomial.eval_mul, Polynomial.eval_C]
    have hrpow : (1 - x ^ 2) ^ ((k : ℝ) / 2) =
        (1 - x ^ 2) ^ (-(k : ℝ) / 2) * (1 - x ^ 2) ^ k := by
      rw [← Real.rpow_natCast (1 - x ^ 2) k, ← Real.rpow_add hpos]
      congr 1; ring
    have hf1 : ((l + k).factorial : ℝ) / ((l - k).factorial : ℝ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hsignk : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [Int.cast_natCast, hrpow]
    set c := (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))
    set f := ((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)
    set Dlk := (Polynomial.derivative^[l - k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x
    have hrod := one_sub_X_sq_pow_rodrigues_eval hkl x
    calc
      (-1 : ℝ) ^ k * ((1 - x ^ 2) ^ (-(k : ℝ) / 2) * (1 - x ^ 2) ^ k) *
          (c * (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x) /
          (c * f)
        = (c * ((-1 : ℝ) ^ k * ((1 - x ^ 2) ^ (-(k : ℝ) / 2) *
            ((1 - x ^ 2) ^ k *
              (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x)))) /
            (c * f) := by ring
      _ = (c * ((-1 : ℝ) ^ k * ((1 - x ^ 2) ^ (-(k : ℝ) / 2) * ((-1 : ℝ) ^ k * f * Dlk)))) /
            (c * f) := by rw [hrod]
      _ = ((c * f) * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((1 - x ^ 2) ^ (-(k : ℝ) / 2) * Dlk))) /
            (c * f) := by ring
      _ = (1 - x ^ 2) ^ (-(k : ℝ) / 2) * Dlk := by
          rw [hsignk, one_mul, mul_div_cancel_left₀ _ (mul_ne_zero hc0 hf1)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hkl : k ≤ l := by rw [abs_le] at hm; omega
    have htoNat1 : ((l : ℤ) + -(k : ℤ)).toNat = l - k := by omega
    have htoNat2 : ((l : ℤ) - -(k : ℤ)).toNat = l + k := by omega
    rw [htoNat1, htoNat2, hpoly, Real.assocLegendre_neg_natCast,
      iterate_derivative_legendre_eq_one_sub_X_sq, Polynomial.eval_mul, Polynomial.eval_C]
    have hf2 : ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    set c := (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ))
    set f := ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)
    set Dlk := (Polynomial.derivative^[l + k] ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ l)).eval x
    rw [Int.cast_neg, Int.cast_natCast, neg_neg]
    calc
      f * (1 - x ^ 2) ^ ((k : ℝ) / 2) * (c * Dlk) / (c * f)
        = ((c * f) * ((1 - x ^ 2) ^ ((k : ℝ) / 2) * Dlk)) / (c * f) := by ring
      _ = (1 - x ^ 2) ^ ((k : ℝ) / 2) * Dlk :=
          mul_div_cancel_left₀ _ (mul_ne_zero hc0 hf2)

private lemma iteratedDeriv_comp_ofReal (n : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ F (u : ℂ)) x = iteratedDeriv n F (x : ℂ) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun u : ℝ ↦ F (u : ℂ)) = fun u : ℝ ↦ deriv F (u : ℂ) :=
      funext fun u ↦ (hF (u : ℂ)).hasDerivAt.comp_ofReal.deriv
    have hdF : Differentiable ℂ (deriv F) := by
      simpa using ContDiff.differentiable_iteratedDeriv 1 (hF.contDiff (n := (⊤ : ℕ∞)))
        (by simp)
    rw [iteratedDeriv_succ', hderiv, ih hdF, ← iteratedDeriv_succ']

private lemma ofReal_iteratedDeriv_one_sub_sq_pow (d N : ℕ) (x : ℝ) :
    ((iteratedDeriv d (fun u : ℝ ↦ (1 - u ^ 2) ^ N) x : ℝ) : ℂ) =
      iteratedDeriv d (fun z : ℂ ↦ (1 - z ^ 2) ^ N) (x : ℂ) := by
  have hR : (fun u : ℝ ↦ (1 - u ^ 2) ^ N) =
      fun u : ℝ ↦ ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ N).eval u := by
    ext u; simp
  have hC : (fun z : ℂ ↦ (1 - z ^ 2) ^ N) =
      fun z : ℂ ↦ (((1 - Polynomial.X ^ 2 : ℝ[X]) ^ N).map (algebraMap ℝ ℂ)).eval z := by
    ext z; simp
  rw [hR, hC, Polynomial.iteratedDeriv, Polynomial.iteratedDeriv]
  dsimp only
  rw [Polynomial.iterate_derivative_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range]
  push_cast
  rfl

private lemma two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma iteratedDeriv_one_sub_sq_pow_eq_circleIntegral (d N : ℕ) (x : ℝ) (c : ℂ)
    {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    ((iteratedDeriv d (fun u : ℝ ↦ (1 - u ^ 2) ^ N) x : ℝ) : ℂ) =
      ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(c, R), (1 - z ^ 2) ^ N / (z - (x : ℂ)) ^ (d + 1) := by
  rw [ofReal_iteratedDeriv_one_sub_sq_pow]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (1 - z ^ 2) ^ N) := by fun_prop
  have hcauchy := (hdiff.diffContOnCl (s := ball c R)).circleIntegral_one_div_sub_pow_smul d hxC
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hint : (∮ z in C(c, R), (1 - z ^ 2) ^ N / (z - (x : ℂ)) ^ (d + 1)) =
      ∮ z in C(c, R), (1 / (z - (x : ℂ)) ^ (d + 1)) • (1 - z ^ 2) ^ N := by
    congr 1; ext z; simp [div_eq_mul_inv, mul_comm]
  rw [hint, hcauchy, smul_eq_mul]
  field_simp [two_pi_I_ne_zero, hfac]

private lemma hasSum_circleIntegral_of_norm_le {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hu : Summable u) (hcont : ∀ n, ContinuousOn (f n) (sphere c R))
    (hbound : ∀ n, ∀ z ∈ sphere c R, ‖f n z‖ ≤ u n) :
    HasSum (fun n ↦ ∮ z in C(c, R), f n z) (∮ z in C(c, R), ∑' n, f n z) := by
  have hsum : Summable (fun n ↦ ∮ z in C(c, R), f n z) :=
    Summable.of_norm_bounded (hu.mul_left (2 * Real.pi * R)) fun n ↦ by
      simpa [mul_assoc] using circleIntegral.norm_integral_le_of_norm_le_const hR (hbound n)
  rw [hsum.hasSum_iff_tendsto_nat]
  have hsum_cont : ∀ N, ContinuousOn (fun z ↦ ∑ n ∈ Finset.range N, f n z) (sphere c R) := by
    intro N
    induction N with
    | zero => simp [continuousOn_const]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hcont N)
  have hunif := tendstoUniformlyOn_tsum_nat hu hbound
  have htend := hunif.tendsto_circleIntegral_of_continuousOn hR
    (Filter.Eventually.of_forall hsum_cont)
  refine htend.congr fun N ↦ ?_
  exact circleIntegral.integral_fun_sum fun n _ ↦ (hcont n).circleIntegrable hR

/-! ## Unified Contour-Exponential-Derivative Engine for Equations (4) and (5) -/

private def rodParitySeriesTerm (d p k : ℕ) (x : ℝ) (t : ℂ) (m : ℕ) : ℂ :=
  t ^ m / (m.factorial : ℂ) *
    (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) *
      iteratedDeriv d (fun u : ℝ ↦ (1 - u ^ 2) ^ (p + m)) x : ℝ) : ℂ)

private lemma rpow_sub_div_two_eq {a : ℝ} (ha : 0 < a) (k m : ℕ) :
    (((a ^ (((k : ℝ) - (m : ℝ)) / 2) : ℝ)) : ℂ) =
      ((a ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt a : ℂ)⁻¹ ^ m) := by
  have hsqrt : (Real.sqrt a)⁻¹ ^ m = a ^ (-(m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) m,
      ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1; ring
  have hadd : a ^ (((k : ℝ) - (m : ℝ)) / 2) = a ^ ((k : ℝ) / 2) * a ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [hadd, Complex.ofReal_mul, ← hsqrt]
  push_cast; rfl

private lemma rodParitySeriesTerm_eq_circleIntegral (d p k : ℕ) (x : ℝ) (t c : ℂ) {R : ℝ}
    (hxC : (x : ℂ) ∈ ball c R) (m : ℕ) :
    rodParitySeriesTerm d p k x t m =
      t ^ m / (m.factorial : ℂ) *
        (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) *
        (((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R), (1 - z ^ 2) ^ (p + m) / (z - (x : ℂ)) ^ (d + 1)) := by
  simp only [rodParitySeriesTerm, Complex.ofReal_mul,
    iteratedDeriv_one_sub_sq_pow_eq_circleIntegral d (p + m) x c hxC]
  ring

private lemma hasSum_rodParitySeriesTerm_circleIntegral_exp (d p k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    HasSum (rodParitySeriesTerm d p k x t)
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        (((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R),
            ((1 - z ^ 2) ^ p *
              Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))) /
              (z - (x : ℂ)) ^ (d + 1))) := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.mp hxC)).le
  have hne : ∀ z ∈ sphere c R, z - (x : ℂ) ≠ 0 := by
    intro z hz hsub
    have hzx : z = (x : ℂ) := sub_eq_zero.mp hsub
    rw [hzx, mem_sphere] at hz
    exact (mem_ball.mp hxC).ne hz
  set s : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)
  set K : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ p / (z - (x : ℂ)) ^ (d + 1)
  set W : ℂ → ℂ := fun z ↦ t * (1 - z ^ 2) / s
  have hKcont : ContinuousOn K (sphere c R) :=
    (Continuous.continuousOn (by fun_prop)).div
      (Continuous.continuousOn (by fun_prop))
      (fun z hz ↦ pow_ne_zero _ (hne z hz))
  have hWcont : ContinuousOn W (sphere c R) := by fun_prop
  obtain ⟨BK, hBK⟩ := isCompact_sphere c R |>.exists_bound_of_continuousOn hKcont
  obtain ⟨BW, hBW⟩ := isCompact_sphere c R |>.exists_bound_of_continuousOn hWcont
  set B1 : ℝ := max BK 0
  set B2 : ℝ := max BW 0
  have hB1 : 0 ≤ B1 := le_max_right _ _
  set f : ℕ → ℂ → ℂ := fun m z ↦ K z * (W z ^ m / (m.factorial : ℂ))
  have hfcont : ∀ m, ContinuousOn (f m) (sphere c R) := fun m ↦
    hKcont.mul ((hWcont.pow m).div_const _)
  have hfbound : ∀ m, ∀ z ∈ sphere c R, ‖f m z‖ ≤ B1 * (B2 ^ m / (m.factorial : ℝ)) := by
    intro m z hz
    simp only [f, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hKz : ‖K z‖ ≤ B1 := (hBK z hz).trans (le_max_left _ _)
    have hWz : ‖W z‖ ≤ B2 := (hBW z hz).trans (le_max_left _ _)
    exact mul_le_mul hKz
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hWz m)
        (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)) hB1
  have hu : Summable (fun m : ℕ ↦ B1 * (B2 ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial B2).mul_left B1
  have hsumInt := hasSum_circleIntegral_of_norm_le hR hu hfcont hfbound
  have hterm : ∀ m, rodParitySeriesTerm d p k x t m =
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) *
        ∮ z in C(c, R), f m z := by
    intro m
    rw [rodParitySeriesTerm_eq_circleIntegral d p k x t c hxC m, rpow_sub_div_two_eq hpos k m]
    set a : ℂ := t ^ m / (m.factorial : ℂ) * (s⁻¹ ^ m)
    have hint : a * (∮ z in C(c, R), (1 - z ^ 2) ^ (p + m) / (z - (x : ℂ)) ^ (d + 1)) =
        ∮ z in C(c, R), f m z := by
      rw [← circleIntegral.integral_const_mul]
      congr 1; ext z
      simp only [a, f, K, W, pow_add, div_pow, mul_pow]
      ring
    calc
      t ^ m / (m.factorial : ℂ) * ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * s⁻¹ ^ m) *
          (((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
            ∮ z in C(c, R), (1 - z ^ 2) ^ (p + m) / (z - (x : ℂ)) ^ (d + 1))
        = ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) *
          (a * ∮ z in C(c, R), (1 - z ^ 2) ^ (p + m) / (z - (x : ℂ)) ^ (d + 1)) := by
          simp only [a]; ring
      _ = ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) *
          ∮ z in C(c, R), f m z := by rw [hint]
  have htsum_eq : (∮ z in C(c, R), ∑' m, f m z) =
      ∮ z in C(c, R),
        ((1 - z ^ 2) ^ p * Complex.exp (t * (1 - z ^ 2) / s)) / (z - (x : ℂ)) ^ (d + 1) := by
    congr 1; ext z
    simp only [f, tsum_mul_left, K, W]
    have hexp : (∑' m : ℕ, (t * (1 - z ^ 2) / s) ^ m / (m.factorial : ℂ)) =
        Complex.exp (t * (1 - z ^ 2) / s) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp, div_mul_eq_mul_div]
  rw [show rodParitySeriesTerm d p k x t = fun m ↦
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) *
        ∮ z in C(c, R), f m z from funext hterm]
  rw [← mul_assoc]
  simpa [htsum_eq, mul_assoc] using
    hsumInt.mul_left
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)))

private lemma circleIntegral_exp_eq_iteratedDeriv_complex (d p k : ℕ) (x : ℝ)
    (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      (((d.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(c, R),
          ((1 - z ^ 2) ^ p *
            Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))) /
            (z - (x : ℂ)) ^ (d + 1)) =
    (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      iteratedDeriv d
        (fun z : ℂ ↦ (1 - z ^ 2) ^ p *
          Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ)))
        (x : ℂ) := by
  set F : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ p *
    Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))
  have hF : Differentiable ℂ F := by
    dsimp [F]; fun_prop
  have hcauchy := (hF.diffContOnCl (s := ball c R)).circleIntegral_one_div_sub_pow_smul d hxC
  have hint : (∮ z in C(c, R), F z / (z - (x : ℂ)) ^ (d + 1)) =
      ∮ z in C(c, R), (1 / (z - (x : ℂ)) ^ (d + 1)) • F z := by
    congr 1; ext z; simp [div_eq_mul_inv, mul_comm]
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [hint, hcauchy, smul_eq_mul]
  congr 1
  field_simp [two_pi_I_ne_zero, hfac]

/-! ## Section 2, Equation (4): Even-Parity Generating Function `evenGenFun` -/

private lemma evenGenTerm_sectorIndexEquiv_eq (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) (m : ℕ) :
    evenGenTerm k x t (sectorIndexEquiv k m) = rodParitySeriesTerm (2 * k) k k x t m := by
  rw [evenGenTerm_def, rodParitySeriesTerm]
  have hm1 : (sectorIndexEquiv k m : ℤ) = (m : ℤ) - k := sectorIndexEquiv_apply_coe k m
  have hto1 : ((k : ℤ) + ((m : ℤ) - k)).toNat = m := by omega
  have hto2 : (2 * (k : ℤ) + ((m : ℤ) - k)).toNat = k + m := by omega
  have hto3 : ((k + m : ℕ) - ((m : ℤ) - k)).toNat = 2 * k := by omega
  have habs : |(m : ℤ) - k| ≤ ((k + m : ℕ) : ℤ) := by rw [abs_le]; omega
  rw [hm1, hto1, hto2, assocLegendre_div_rodriguesNormCoeff habs hx, hto3]
  have hexp : -(((m : ℤ) - (k : ℤ) : ℤ) : ℝ) / 2 = ((k : ℝ) - (m : ℝ)) / 2 := by
    push_cast; ring
  rw [hexp]

/-- Convergence of the even-parity exponential generating series `evenGenTerm k x t` on all of
`ℂ` for `-1 < x < 1` (`arXiv:1404.5110v1`, Section 2, Equation (4), lines 120 and 147). -/
theorem summable_evenGenTerm (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    Summable (evenGenTerm k x t) := by
  rw [← (sectorIndexEquiv k).summable_iff]
  have heq : evenGenTerm k x t ∘ sectorIndexEquiv k = rodParitySeriesTerm (2 * k) k k x t :=
    funext (evenGenTerm_sectorIndexEquiv_eq k hx t)
  rw [heq]
  exact (hasSum_rodParitySeriesTerm_circleIntegral_exp (2 * k) k k hx t (x : ℂ)
    (mem_ball_self zero_lt_one)).summable

/-- Rodrigues series expansion of `evenGenFun k x t` (`arXiv:1404.5110v1`, Section 2,
Equation (4), lines 122–123). -/
theorem evenGenFun_eq_rod_tsum (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    evenGenFun k x t =
      ∑' m : ℕ, t ^ m / (m.factorial : ℂ) *
        (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) *
          iteratedDeriv (2 * k) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + m)) x : ℝ) : ℂ) := by
  rw [evenGenFun_eq_tsum_nat]
  exact tsum_congr (evenGenTerm_sectorIndexEquiv_eq k hx t)

/-- Term-by-term Cauchy contour integral series for `evenGenFun k x t` around any circle `C(c, R)`
enclosing `x` (`arXiv:1404.5110v1`, Section 2, Equation (4), lines 125–126 and 148–150). -/
theorem evenGenFun_eq_tsum_circleIntegral (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    evenGenFun k x t =
      ∑' m : ℕ, t ^ m / (m.factorial : ℂ) *
        (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) *
        ((((2 * k).factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R), (1 - z ^ 2) ^ (k + m) / (z - (x : ℂ)) ^ (2 * k + 1)) := by
  rw [evenGenFun_eq_rod_tsum k hx t]
  exact tsum_congr (rodParitySeriesTerm_eq_circleIntegral (2 * k) k k x t c hxC)

/-- Contour integral representation of `evenGenFun k x t` with the exponential kernel on any
circle `C(c, R)` enclosing `x` (`arXiv:1404.5110v1`, Section 2, Equation (4), lines 128–129). -/
theorem evenGenFun_eq_circleIntegral_exp (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    evenGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * k).factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R),
            ((1 - z ^ 2) ^ k *
              Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))) /
              (z - (x : ℂ)) ^ (2 * k + 1)) := by
  rw [evenGenFun_eq_rod_tsum k hx t]
  exact (hasSum_rodParitySeriesTerm_circleIntegral_exp (2 * k) k k hx t c hxC).tsum_eq

/-- Closed-form complex $2k$-th derivative representation of `evenGenFun k x t` at `z = x`
(`arXiv:1404.5110v1`, Section 2, Equation (4), lines 131–132). -/
theorem evenGenFun_eq_iteratedDeriv_complex (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) :
    evenGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        iteratedDeriv (2 * k)
          (fun z : ℂ ↦ (1 - z ^ 2) ^ k *
            Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ)))
          (x : ℂ) := by
  rw [evenGenFun_eq_circleIntegral_exp k hx t (x : ℂ) (mem_ball_self zero_lt_one),
    circleIntegral_exp_eq_iteratedDeriv_complex (2 * k) k k x t (x : ℂ)
      (mem_ball_self zero_lt_one)]

/-- Real-variable $2k$-th derivative representation of `evenGenFun k x t` at `x ∈ (-1, 1)`
(`arXiv:1404.5110v1`, Section 2, Equation (4), lines 131–132). -/
theorem evenGenFun_eq_iteratedDeriv_real (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) :
    evenGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        iteratedDeriv (2 * k)
          (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
            Complex.exp (t * ((1 - u ^ 2 : ℝ) : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ)))
          x := by
  rw [evenGenFun_eq_iteratedDeriv_complex k hx t]
  set F : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ k *
    Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hrestrict : (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
      Complex.exp (t * ((1 - u ^ 2 : ℝ) : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ))) =
      fun u : ℝ ↦ F (u : ℂ) := by
    ext u; simp [F]
  rw [hrestrict, iteratedDeriv_comp_ofReal (2 * k) hF x]

/-- Lowest even sector $k = 0$: $G_0^{\mathrm{even}}(x, t) = \exp(t\sqrt{1 - x^2})$ for
`-1 < x < 1` and all `t : ℂ`. -/
theorem evenGenFun_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    evenGenFun 0 x t = Complex.exp (t * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  rw [evenGenFun_eq_iteratedDeriv_complex 0 hx t]
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have hs : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (1 - (x : ℂ) ^ 2) = (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 := by
    have hR : 1 - x ^ 2 = Real.sqrt (1 - x ^ 2) ^ 2 := (Real.sq_sqrt hpos.le).symm
    exact_mod_cast hR
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul, mul_zero,
    iteratedDeriv_zero, pow_zero, hsq]
  congr 1
  field_simp [hs]

/-! ## Section 2, Equation (5): Odd-Parity Generating Function `oddGenFun` -/

private lemma oddGenTerm_sectorIndexEquiv_eq (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) (m : ℕ) :
    oddGenTerm k x t (sectorIndexEquiv k m) = rodParitySeriesTerm (2 * k + 1) (k + 1) k x t m := by
  rw [oddGenTerm_def, rodParitySeriesTerm]
  have hm1 : (sectorIndexEquiv k m : ℤ) = (m : ℤ) - k := sectorIndexEquiv_apply_coe k m
  have hto1 : ((k : ℤ) + ((m : ℤ) - k)).toNat = m := by omega
  have hto2 : (2 * (k : ℤ) + ((m : ℤ) - k) + 1).toNat = k + 1 + m := by omega
  have hto3 : ((k + 1 + m : ℕ) - ((m : ℤ) - k)).toNat = 2 * k + 1 := by omega
  have habs : |(m : ℤ) - k| ≤ ((k + 1 + m : ℕ) : ℤ) := by rw [abs_le]; omega
  rw [hm1, hto1, hto2, assocLegendre_div_rodriguesNormCoeff habs hx, hto3]
  have hexp : -(((m : ℤ) - (k : ℤ) : ℤ) : ℝ) / 2 = ((k : ℝ) - (m : ℝ)) / 2 := by
    push_cast; ring
  rw [hexp]

/-- Convergence of the odd-parity exponential generating series `oddGenTerm k x t` on all of `ℂ`
for `-1 < x < 1` (`arXiv:1404.5110v1`, Section 2, Equation (5), lines 133 and 147). -/
theorem summable_oddGenTerm (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    Summable (oddGenTerm k x t) := by
  rw [← (sectorIndexEquiv k).summable_iff]
  have heq : oddGenTerm k x t ∘ sectorIndexEquiv k =
      rodParitySeriesTerm (2 * k + 1) (k + 1) k x t :=
    funext (oddGenTerm_sectorIndexEquiv_eq k hx t)
  rw [heq]
  exact (hasSum_rodParitySeriesTerm_circleIntegral_exp (2 * k + 1) (k + 1) k hx t (x : ℂ)
    (mem_ball_self zero_lt_one)).summable

/-- Rodrigues series expansion of `oddGenFun k x t` (`arXiv:1404.5110v1`, Section 2,
Equation (5), lines 135–136). -/
theorem oddGenFun_eq_rod_tsum (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    oddGenFun k x t =
      ∑' m : ℕ, t ^ m / (m.factorial : ℂ) *
        (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) *
          iteratedDeriv (2 * k + 1) (fun u : ℝ ↦ (1 - u ^ 2) ^ (k + m + 1)) x : ℝ) : ℂ) := by
  rw [oddGenFun_eq_tsum_nat]
  refine tsum_congr fun m ↦ ?_
  rw [oddGenTerm_sectorIndexEquiv_eq k hx t m, rodParitySeriesTerm,
    show k + 1 + m = k + m + 1 by omega]

/-- Term-by-term Cauchy contour integral series for `oddGenFun k x t` around any circle `C(c, R)`
enclosing `x` (`arXiv:1404.5110v1`, Section 2, Equation (5), lines 138–139 and 148–150). -/
theorem oddGenFun_eq_tsum_circleIntegral (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    oddGenFun k x t =
      ∑' m : ℕ, t ^ m / (m.factorial : ℂ) *
        (((1 - x ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) *
        ((((2 * k + 1).factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R), (1 - z ^ 2) ^ (k + m + 1) / (z - (x : ℂ)) ^ (2 * k + 2)) := by
  rw [oddGenFun_eq_tsum_nat]
  refine tsum_congr fun m ↦ ?_
  rw [oddGenTerm_sectorIndexEquiv_eq k hx t m,
    rodParitySeriesTerm_eq_circleIntegral (2 * k + 1) (k + 1) k x t c hxC m,
    show k + 1 + m = k + m + 1 by omega]

/-- Contour integral representation of `oddGenFun k x t` with the exponential kernel on any
circle `C(c, R)` enclosing `x` (`arXiv:1404.5110v1`, Section 2, Equation (5), lines 141–142). -/
theorem oddGenFun_eq_circleIntegral_exp (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t c : ℂ) {R : ℝ} (hxC : (x : ℂ) ∈ ball c R) :
    oddGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * k + 1).factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(c, R),
            ((1 - z ^ 2) ^ (k + 1) *
              Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))) /
              (z - (x : ℂ)) ^ (2 * k + 2)) := by
  rw [oddGenFun_eq_tsum_nat,
    show (fun n ↦ oddGenTerm k x t (sectorIndexEquiv k n)) =
      rodParitySeriesTerm (2 * k + 1) (k + 1) k x t from
      funext (oddGenTerm_sectorIndexEquiv_eq k hx t)]
  exact (hasSum_rodParitySeriesTerm_circleIntegral_exp (2 * k + 1) (k + 1) k hx t c hxC).tsum_eq

/-- Closed-form complex $(2k + 1)$-th derivative representation of `oddGenFun k x t` at `z = x`
(`arXiv:1404.5110v1`, Section 2, Equation (5), lines 144–145). -/
theorem oddGenFun_eq_iteratedDeriv_complex (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) :
    oddGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        iteratedDeriv (2 * k + 1)
          (fun z : ℂ ↦ (1 - z ^ 2) ^ (k + 1) *
            Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ)))
          (x : ℂ) := by
  rw [oddGenFun_eq_circleIntegral_exp k hx t (x : ℂ) (mem_ball_self zero_lt_one),
    circleIntegral_exp_eq_iteratedDeriv_complex (2 * k + 1) (k + 1) k x t (x : ℂ)
      (mem_ball_self zero_lt_one)]

/-- Real-variable $(2k + 1)$-th derivative representation of `oddGenFun k x t` at `x ∈ (-1, 1)`
(`arXiv:1404.5110v1`, Section 2, Equation (5), lines 144–145). -/
theorem oddGenFun_eq_iteratedDeriv_real (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℂ) :
    oddGenFun k x t =
      (((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        iteratedDeriv (2 * k + 1)
          (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ (k + 1) *
            Complex.exp (t * ((1 - u ^ 2 : ℝ) : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ)))
          x := by
  rw [oddGenFun_eq_iteratedDeriv_complex k hx t]
  set F : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (k + 1) *
    Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ))
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hrestrict : (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ (k + 1) *
      Complex.exp (t * ((1 - u ^ 2 : ℝ) : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ))) =
      fun u : ℝ ↦ F (u : ℂ) := by
    ext u; simp [F]
  rw [hrestrict, iteratedDeriv_comp_ofReal (2 * k + 1) hF x]

/-! ## Section 2, Multiplier Remark: Polynomial Multipliers of `exp(t √(1 - x^2))` -/

/-- Recursive bivariate polynomial sequence $Q_{p, d}(z, w) \in \mathbb{C}[z, w]$ satisfying
$\frac{d^d}{dz^d}\left((1 - z^2)^p e^{w(1 - z^2)}\right) = Q_{p, d}(z, w) e^{w(1 - z^2)}$. -/
def expKernelPoly (p : ℕ) : ℕ → MvPolynomial (Fin 2) ℂ
  | 0 => (1 - MvPolynomial.X 0 ^ 2) ^ p
  | d + 1 =>
    MvPolynomial.pderiv 0 (expKernelPoly p d) -
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * expKernelPoly p d

@[simp, grind =]
theorem expKernelPoly_zero (p : ℕ) :
    expKernelPoly p 0 = (1 - MvPolynomial.X 0 ^ 2) ^ p := by rfl

@[simp, grind =]
theorem expKernelPoly_succ (p d : ℕ) :
    expKernelPoly p (d + 1) =
      MvPolynomial.pderiv 0 (expKernelPoly p d) -
        2 * MvPolynomial.X 0 * MvPolynomial.X 1 * expKernelPoly p d := by rfl

/-- Bivariate polynomial multiplier $P_k^{\mathrm{even}}(z, w) = Q_{k, 2k}(z, w)$ for the
even-parity generating function (`arXiv:1404.5110v1`, Section 2, lines 153–155). -/
def evenGenMultiplierPoly (k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  expKernelPoly k (2 * k)

lemma evenGenMultiplierPoly_def (k : ℕ) :
    evenGenMultiplierPoly k = expKernelPoly k (2 * k) := by rfl

/-- Bivariate polynomial multiplier $P_k^{\mathrm{odd}}(z, w) = Q_{k + 1, 2k + 1}(z, w)$ for the
odd-parity generating function (`arXiv:1404.5110v1`, Section 2, lines 153–155). -/
def oddGenMultiplierPoly (k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  expKernelPoly (k + 1) (2 * k + 1)

lemma oddGenMultiplierPoly_def (k : ℕ) :
    oddGenMultiplierPoly k = expKernelPoly (k + 1) (2 * k + 1) := by rfl

private lemma iteratedDeriv_expKernel_eq_eval (p d : ℕ) (z w : ℂ) :
    iteratedDeriv d (fun u : ℂ ↦ (1 - u ^ 2) ^ p * Complex.exp (w * (1 - u ^ 2))) z =
      MvPolynomial.eval ![z, w] (expKernelPoly p d) * Complex.exp (w * (1 - z ^ 2)) := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ, funext fun u ↦ ih u]
    have hupd : ∀ u : ℂ, (![u, w] : Fin 2 → ℂ) = Function.update (![0, w] : Fin 2 → ℂ) 0 u := by
      intro u; ext i; fin_cases i <;> simp
    have hpoly : HasDerivAt (fun u : ℂ ↦ MvPolynomial.eval ![u, w] (expKernelPoly p d))
        (MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 0 (expKernelPoly p d))) z := by
      simpa [← hupd] using
        MvPolynomial.hasDerivAt_eval_update (expKernelPoly p d) (![0, w] : Fin 2 → ℂ) 0 z
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (0 - 2 * z ^ (2 - 1)) z :=
      (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow 2 z)
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (w * (1 - u ^ 2)))
        (Complex.exp (w * (1 - z ^ 2)) * (w * (0 - 2 * z ^ (2 - 1)))) z :=
      (h1.const_mul w).cexp
    have hprod_eq : (fun u : ℂ ↦ MvPolynomial.eval ![u, w] (expKernelPoly p d) *
        Complex.exp (w * (1 - u ^ 2))) =
        (fun u : ℂ ↦ MvPolynomial.eval ![u, w] (expKernelPoly p d)) *
          (fun u : ℂ ↦ Complex.exp (w * (1 - u ^ 2))) := rfl
    rw [hprod_eq, (hpoly.mul hexp).deriv, expKernelPoly_succ]
    simp only [map_sub, map_mul, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub]
    ring

private lemma iteratedDeriv_one_sub_sq_mul_exp_at_real (p d : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    iteratedDeriv d
      (fun z : ℂ ↦ (1 - z ^ 2) ^ p *
        Complex.exp (t * (1 - z ^ 2) / (Real.sqrt (1 - x ^ 2) : ℂ)))
      (x : ℂ) =
    MvPolynomial.eval ![(x : ℂ), t / (Real.sqrt (1 - x ^ 2) : ℂ)] (expKernelPoly p d) *
      Complex.exp (t * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  set s : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : 1 - (x : ℂ) ^ 2 = s ^ 2 := by
    dsimp only [s]; exact_mod_cast (Real.sq_sqrt hpos.le).symm
  have hfun : (fun z : ℂ ↦ (1 - z ^ 2) ^ p * Complex.exp (t * (1 - z ^ 2) / s)) =
      fun z : ℂ ↦ (1 - z ^ 2) ^ p * Complex.exp ((t / s) * (1 - z ^ 2)) := by
    ext z; congr 2; ring
  rw [hfun, iteratedDeriv_expKernel_eq_eval p d (x : ℂ) (t / s), hsq,
    show (t / s) * s ^ 2 = t * s by field_simp [hs]]

/-- Factorization of `evenGenFun k x t` as an explicit multiplier times $\exp(t\sqrt{1 - x^2})$
(`arXiv:1404.5110v1`, Section 2, lines 153–155). -/
theorem evenGenFun_eq_mul_exp (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    evenGenFun k x t =
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        MvPolynomial.eval ![(x : ℂ), t / (Real.sqrt (1 - x ^ 2) : ℂ)]
          (evenGenMultiplierPoly k)) *
        Complex.exp (t * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  rw [evenGenFun_eq_iteratedDeriv_complex k hx t, evenGenMultiplierPoly_def,
    iteratedDeriv_one_sub_sq_mul_exp_at_real k (2 * k) hx t, mul_assoc]

/-- Factorization of `oddGenFun k x t` as an explicit multiplier times $\exp(t\sqrt{1 - x^2})$
(`arXiv:1404.5110v1`, Section 2, lines 153–155). -/
theorem oddGenFun_eq_mul_exp (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    oddGenFun k x t =
      ((((1 - x ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        MvPolynomial.eval ![(x : ℂ), t / (Real.sqrt (1 - x ^ 2) : ℂ)]
          (oddGenMultiplierPoly k)) *
        Complex.exp (t * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  rw [oddGenFun_eq_iteratedDeriv_complex k hx t, oddGenMultiplierPoly_def,
    iteratedDeriv_one_sub_sq_mul_exp_at_real (k + 1) (2 * k + 1) hx t, mul_assoc]

/-- Lowest odd sector $k = 0$:
$G_0^{\mathrm{odd}}(x, t) = -2x(1 + t\sqrt{1 - x^2})\exp(t\sqrt{1 - x^2})$ for `-1 < x < 1` and
all `t : ℂ`. -/
theorem oddGenFun_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℂ) :
    oddGenFun 0 x t =
      -2 * (x : ℂ) * (1 + t * (Real.sqrt (1 - x ^ 2) : ℂ)) *
        Complex.exp (t * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  rw [oddGenFun_eq_mul_exp 0 hx t, oddGenMultiplierPoly_def]
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  set s : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : 1 - (x : ℂ) ^ 2 = s ^ 2 := by
    dsimp only [s]; exact_mod_cast (Real.sq_sqrt hpos.le).symm
  have hpderiv : MvPolynomial.pderiv 0 (1 - MvPolynomial.X (0 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℂ) = -2 * MvPolynomial.X 0 := by
    rw [map_sub, MvPolynomial.pderiv_one, sq, Derivation.leibniz, MvPolynomial.pderiv_X_self]
    simp; ring
  congr 1
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul, zero_add,
    mul_zero, expKernelPoly_succ, expKernelPoly_zero, pow_one, hpderiv, map_sub, map_mul,
    map_neg, map_pow, map_one, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, hsq]
  field_simp [hs]
  ring

/-! ## Section 2, Equation (6): Fixed-Order Generating Function `fixedOrderGenFun` -/

private lemma fixedOrderGenTerm_orderIndexEquiv_eq (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℝ) (n : ℕ) :
    fixedOrderGenTerm m x t (orderIndexEquiv m n) =
      (2 * Real.sqrt (1 - x ^ 2))⁻¹ ^ m * ((t / 2) ^ n / (n.factorial : ℝ)) *
        iteratedDeriv n (fun u : ℝ ↦ (1 - u ^ 2) ^ (n + m)) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  rw [fixedOrderGenTerm_def]
  have hcoe : (orderIndexEquiv m n : ℕ) = n + m := orderIndexEquiv_apply_coe m n
  have hsub1 : n + m - m = n := by omega
  have hsub2 : ((n + m : ℕ) - (m : ℤ)).toNat = n := by omega
  have habs : |(m : ℤ)| ≤ ((n + m : ℕ) : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
  have hrpow : (1 - x ^ 2) ^ (-(m : ℝ) / 2) = (Real.sqrt (1 - x ^ 2))⁻¹ ^ m := by
    rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast ((1 - x ^ 2) ^ (1 / 2 : ℝ)) m,
      ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 1; ring
  have hrod := assocLegendre_div_rodriguesNormCoeff habs hx
  rw [hsub2, Int.cast_natCast, hrpow] at hrod
  rw [hcoe, hsub1, div_mul_eq_div_div_swap, hrod, pow_add (2 : ℝ) n m, div_pow, inv_pow, inv_pow,
    mul_pow]
  have hs0 : Real.sqrt (1 - x ^ 2) ^ m ≠ 0 := pow_ne_zero m (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs0]

private lemma fixedOrderGenTerm_eq_unitCircleIntegral (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (t : ℝ) (n : ℕ) :
    ((fixedOrderGenTerm m x t (orderIndexEquiv m n) : ℝ) : ℂ) =
      (((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, 1),
          ((1 - z ^ 2) ^ m / (z - (x : ℂ))) *
            ((t : ℂ) * (1 - z ^ 2) / (2 * (z - (x : ℂ)))) ^ n := by
  have hxB : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hx.1, hx.2⟩
  rw [fixedOrderGenTerm_orderIndexEquiv_eq m hx t n]
  push_cast
  rw [iteratedDeriv_one_sub_sq_pow_eq_circleIntegral n (n + m) x 0 hxB]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  set a : ℂ := ((t : ℂ) / 2) ^ n
  have hint : a * (∮ z in C(0, 1), (1 - z ^ 2) ^ (n + m) / (z - (x : ℂ)) ^ (n + 1)) =
      ∮ z in C(0, 1),
        ((1 - z ^ 2) ^ m / (z - (x : ℂ))) *
          ((t : ℂ) * (1 - z ^ 2) / (2 * (z - (x : ℂ)))) ^ n := by
    rw [← circleIntegral.integral_const_mul]
    congr 1; ext z
    dsimp only [a]
    rw [div_pow, div_pow, mul_pow, mul_pow, div_mul_div_comm, div_mul_div_comm,
      pow_add (1 - z ^ 2) n m, pow_succ' (z - (x : ℂ)) n]
    congr 1 <;> ring
  calc
    (2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m * (((t : ℂ) / 2) ^ n / (n.factorial : ℂ)) *
        (((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(0, 1), (1 - z ^ 2) ^ (n + m) / (z - (x : ℂ)) ^ (n + 1))
      = (((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)) *
          (((n.factorial : ℂ) / (n.factorial : ℂ)) *
            (a * ∮ z in C(0, 1), (1 - z ^ 2) ^ (n + m) / (z - (x : ℂ)) ^ (n + 1))) := by
        simp only [a]; ring
    _ = (((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ z in C(0, 1),
            ((1 - z ^ 2) ^ m / (z - (x : ℂ))) *
              ((t : ℂ) * (1 - z ^ 2) / (2 * (z - (x : ℂ)))) ^ n := by
        rw [div_self hfac, one_mul, hint]

private lemma norm_one_sub_sq_div_two_sub_le_one (x : ℝ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖1 - z ^ 2‖ ≤ ‖2 * (z - (x : ℂ))‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hz
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at h
  have hdiff : ‖2 * (z - (x : ℂ))‖ ^ 2 - ‖1 - z ^ 2‖ ^ 2 = 4 * (z.re - x) ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sq, mul_re, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero]
    linear_combination (1 - z.re * z.re - z.im * z.im) * hzsq
  have hle_sq : ‖1 - z ^ 2‖ ^ 2 ≤ ‖2 * (z - (x : ℂ))‖ ^ 2 := by
    linarith [sq_nonneg (z.re - x)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hle_sq)

private lemma hasSum_fixedOrderGenTerm_circleIntegral (m : ℕ) {x t : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ ((fixedOrderGenTerm m x t (orderIndexEquiv m n) : ℝ) : ℂ))
      ((((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, 1),
          (1 - z ^ 2) ^ m / (z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2))) := by
  have hxB : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hx.1, hx.2⟩
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, z - (x : ℂ) ≠ 0 := by
    intro z hz h0
    have hzx : z = (x : ℂ) := sub_eq_zero.mp h0
    rw [hzx, mem_sphere] at hz
    exact (mem_ball.mp hxB).ne hz
  set K : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ m / (z - (x : ℂ))
  set Q : ℂ → ℂ := fun z ↦ (t : ℂ) * (1 - z ^ 2) / (2 * (z - (x : ℂ)))
  have hKcont : ContinuousOn K (sphere (0 : ℂ) 1) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) hne
  have hQcont : ContinuousOn Q (sphere (0 : ℂ) 1) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      (fun z hz ↦ mul_ne_zero two_ne_zero (hne z hz))
  have hQle : ∀ z ∈ sphere (0 : ℂ) 1, ‖Q z‖ ≤ |t| := by
    intro z hz
    have hQ_eq : ‖Q z‖ = |t| * (‖1 - z ^ 2‖ / ‖2 * (z - (x : ℂ))‖) := by
      simp only [Q, mul_div_assoc, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hden : 0 < ‖2 * (z - (x : ℂ))‖ :=
      norm_pos_iff.mpr (mul_ne_zero two_ne_zero (hne z hz))
    rw [hQ_eq]
    exact mul_le_of_le_one_right (abs_nonneg t)
      ((div_le_one hden).mpr (norm_one_sub_sq_div_two_sub_le_one x hz))
  obtain ⟨BK, hBK⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn hKcont
  set B1 : ℝ := max BK 0
  have hB1 : 0 ≤ B1 := le_max_right _ _
  set f : ℕ → ℂ → ℂ := fun n z ↦ K z * Q z ^ n
  have hfcont : ∀ n, ContinuousOn (f n) (sphere (0 : ℂ) 1) := fun n ↦ hKcont.mul (hQcont.pow n)
  have hfbound : ∀ n, ∀ z ∈ sphere (0 : ℂ) 1, ‖f n z‖ ≤ B1 * |t| ^ n := by
    intro n z hz
    simp only [f, norm_mul, norm_pow]
    exact mul_le_mul ((hBK z hz).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) (hQle z hz) n)
      (pow_nonneg (norm_nonneg _) _) hB1
  have hu : Summable (fun n : ℕ ↦ B1 * |t| ^ n) :=
    (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left B1
  have hsumInt := hasSum_circleIntegral_of_norm_le zero_le_one hu hfcont hfbound
  have hcongr : EqOn (fun z ↦ ∑' n, f n z)
      (fun z ↦ (1 - z ^ 2) ^ m / (z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2)))
      (sphere (0 : ℂ) 1) := by
    intro z hz
    have hQz : ‖Q z‖ < 1 := (hQle z hz).trans_lt ht
    simp only [f, tsum_mul_left, tsum_geometric_of_norm_lt_one hQz, K, Q]
    have hzx := hne z hz
    have hden : 2 * (z - (x : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hzx
    have h1Q : 1 - (t : ℂ) * (1 - z ^ 2) / (2 * (z - (x : ℂ))) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ by
        have hn := congr_arg norm h.symm
        simp only [norm_one] at hn
        exact hQz.ne hn)
    field_simp [hzx, hden, h1Q]
  have hint_eq : (∮ z in C(0, 1), ∑' n, f n z) =
      ∮ z in C(0, 1), (1 - z ^ 2) ^ m / (z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2)) :=
    circleIntegral.integral_congr zero_le_one hcongr
  rw [show (fun n : ℕ ↦ ((fixedOrderGenTerm m x t (orderIndexEquiv m n) : ℝ) : ℂ)) =
      fun n ↦ (((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, 1), f n z from funext (fixedOrderGenTerm_eq_unitCircleIntegral m hx t)]
  simpa [hint_eq] using
    hsumInt.mul_left
      ((((2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m) / (2 * (Real.pi : ℂ) * Complex.I)))

/-- Convergence of the fixed-order generating series `fixedOrderGenTerm m x t` for
`-1 < x < 1` and `|t| < 1` (`arXiv:1404.5110v1`, Section 2, Equation (6), lines 164–167). -/
theorem summable_fixedOrderGenTerm (m : ℕ) {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : |t| < 1) :
    Summable (fixedOrderGenTerm m x t) := by
  rw [← (orderIndexEquiv m).summable_iff]
  have hC := (hasSum_fixedOrderGenTerm_circleIntegral m hx ht).summable
  exact Complex.summable_ofReal.mp hC

private lemma legendre_discriminant_bounds {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    (1 - |t|) ^ 2 < t ^ 2 + 2 * x * t + 1 ∧ t ^ 2 + 2 * x * t + 1 < (1 + |t|) ^ 2 := by
  have htpos : 0 < |t| := abs_pos.mpr ht0
  have hxt : -|t| < x * t ∧ x * t < |t| := by
    rw [← abs_lt, abs_mul]
    have hxabs : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
    nlinarith
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  constructor <;> nlinarith

/-- Closed-form fixed-order generating function $G_m(x, t)$ for $m \ge 0$, `-1 < x < 1`,
`|t| < 1`, and `t ≠ 0` (`arXiv:1404.5110v1`, Section 2, Equation (6), lines 164–167). -/
theorem fixedOrderGenFun_eq (m : ℕ) {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : |t| < 1) (ht0 : t ≠ 0) :
    fixedOrderGenFun m x t =
      ((-1 - x * t + Real.sqrt (t ^ 2 + 2 * x * t + 1)) /
        (t ^ 2 * Real.sqrt (1 - x ^ 2))) ^ m /
        Real.sqrt (t ^ 2 + 2 * x * t + 1) := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have htpos : 0 < |t| := abs_pos.mpr ht0
  obtain ⟨hΔ_lo, hΔ_hi⟩ := legendre_discriminant_bounds hx ht0
  set Δ : ℝ := t ^ 2 + 2 * x * t + 1
  set S : ℝ := Real.sqrt Δ
  have h1t : 0 < 1 - |t| := sub_pos.mpr ht
  have hΔ_pos : 0 < Δ := lt_trans (sq_pos_of_pos h1t) hΔ_lo
  have _hS_pos : 0 < S := Real.sqrt_pos.mpr hΔ_pos
  have hS_lo : 1 - |t| < S := by
    simpa [Real.sqrt_sq h1t.le] using Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_lo
  have hS_hi : S < 1 + |t| := by
    have h1tp : 0 ≤ 1 + |t| := by positivity
    simpa [Real.sqrt_sq h1tp] using Real.sqrt_lt_sqrt hΔ_pos.le hΔ_hi
  have hS_sq : S ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  set z_plus : ℝ := (-1 + S) / t
  set z_minus : ℝ := (-1 - S) / t
  have hz_plus_lt : |z_plus| < 1 := by
    rw [abs_div, div_lt_one htpos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hz_minus_gt : 1 < |z_minus| := by
    rw [abs_div, one_lt_div htpos, show |-1 - S| = 1 + S by
      rw [show -1 - S = -(1 + S) by ring, abs_neg, abs_of_pos (by linarith)]]
    linarith
  have hz_plus_ball : (z_plus : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hz_minus_ne : ∀ z ∈ closedBall (0 : ℂ) 1, z - (z_minus : ℂ) ≠ 0 := by
    intro z hz hsub
    have hzz : z = (z_minus : ℂ) := sub_eq_zero.mp hsub
    rw [hzz, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  set g : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ m / (((t : ℂ) / 2) * (z - (z_minus : ℂ)))
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    (DifferentiableOn.pow (by fun_prop) m).div
      (by fun_prop)
      (fun z hz ↦ mul_ne_zero (div_ne_zero htC two_ne_zero) (hz_minus_ne z hz))
  have hquad : ∀ z : ℂ, z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2) =
      (z - (z_plus : ℂ)) * (((t : ℂ) / 2) * (z - (z_minus : ℂ))) := by
    intro z
    have hsum_roots : z_plus + z_minus = -2 / t := by
      dsimp [z_plus, z_minus]; field_simp [ht0]; ring
    have hprod_roots : z_plus * z_minus = -(2 * x + t) / t := by
      dsimp [z_plus, z_minus]
      calc
        ((-1 + S) / t) * ((-1 - S) / t) = (1 - S ^ 2) / t ^ 2 := by ring
        _ = (1 - (t ^ 2 + 2 * x * t + 1)) / t ^ 2 := by rw [hS_sq]
        _ = -(2 * x + t) / t := by field_simp [ht0]; ring
    have hsumC : (z_plus : ℂ) + (z_minus : ℂ) = -2 / (t : ℂ) := by exact_mod_cast hsum_roots
    have hprodC : (z_plus : ℂ) * (z_minus : ℂ) = -(2 * (x : ℂ) + (t : ℂ)) / (t : ℂ) := by
      exact_mod_cast hprod_roots
    calc
      z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2)
        = ((t : ℂ) / 2) * (z ^ 2 - (-2 / (t : ℂ)) * z +
            (-(2 * (x : ℂ) + (t : ℂ)) / (t : ℂ))) := by
          field_simp [htC]; ring
      _ = ((t : ℂ) / 2) * (z ^ 2 - ((z_plus : ℂ) + (z_minus : ℂ)) * z +
            (z_plus : ℂ) * (z_minus : ℂ)) := by
          rw [← hsumC, ← hprodC]
      _ = (z - (z_plus : ℂ)) * (((t : ℂ) / 2) * (z - (z_minus : ℂ))) := by ring
  have hint : (∮ z in C(0, 1), (1 - z ^ 2) ^ m / (z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2))) =
      (2 * (Real.pi : ℂ) * Complex.I) * g (z_plus : ℂ) := by
    have hcongr : (∮ z in C(0, 1),
        (1 - z ^ 2) ^ m / (z - (x : ℂ) - ((t : ℂ) / 2) * (1 - z ^ 2))) =
        ∮ z in C(0, 1), (z - (z_plus : ℂ))⁻¹ • g z := by
      congr 1; ext z
      rw [hquad z, smul_eq_mul, div_mul_eq_div_div_swap, inv_mul_eq_div]
    rw [hcongr, hg_diff.circleIntegral_sub_inv_smul hz_plus_ball, smul_eq_mul]
  have htsumC : ((fixedOrderGenFun m x t : ℝ) : ℂ) =
      (2 * (Real.sqrt (1 - x ^ 2) : ℂ))⁻¹ ^ m * g (z_plus : ℂ) := by
    rw [fixedOrderGenFun_eq_tsum_nat, Complex.ofReal_tsum,
      (hasSum_fixedOrderGenTerm_circleIntegral m hx ht).tsum_eq, hint]
    field_simp [two_pi_I_ne_zero]
  have h1z : 1 - z_plus ^ 2 = 2 * (-1 - x * t + S) / t ^ 2 := by
    dsimp [z_plus]
    calc
      1 - ((-1 + S) / t) ^ 2 = (t ^ 2 - (1 - 2 * S + S ^ 2)) / t ^ 2 := by
        field_simp [ht0]; ring
      _ = (t ^ 2 - (1 - 2 * S + (t ^ 2 + 2 * x * t + 1))) / t ^ 2 := by rw [hS_sq]
      _ = 2 * (-1 - x * t + S) / t ^ 2 := by ring
  have hdiff_roots : (t / 2) * (z_plus - z_minus) = S := by
    dsimp [z_plus, z_minus]; field_simp [ht0]; ring
  have hg_real : g (z_plus : ℂ) =
      (((1 - z_plus ^ 2) ^ m / ((t / 2) * (z_plus - z_minus)) : ℝ) : ℂ) := by
    dsimp [g]; push_cast; rfl
  rw [hg_real] at htsumC
  have hR_eq : fixedOrderGenFun m x t =
      (2 * Real.sqrt (1 - x ^ 2))⁻¹ ^ m *
        ((1 - z_plus ^ 2) ^ m / ((t / 2) * (z_plus - z_minus))) := by
    exact_mod_cast htsumC
  rw [hR_eq, h1z, hdiff_roots]
  have hs0 : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hbase : (2 * Real.sqrt (1 - x ^ 2))⁻¹ * (2 * (-1 - x * t + S) / t ^ 2) =
      (-1 - x * t + S) / (t ^ 2 * Real.sqrt (1 - x ^ 2)) := by
    field_simp [ht0, hs0]
  rw [← mul_div_assoc, ← mul_pow, hbase]

/-- Rationalized continuous form of `fixedOrderGenFun m x t` valid for all `|t| < 1` (including
`t = 0`), removing the removable singularity at `t = 0` in Equation (6). -/
theorem fixedOrderGenFun_eq_rationalized (m : ℕ) {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : |t| < 1) :
    fixedOrderGenFun m x t =
      (Real.sqrt (1 - x ^ 2) /
        (1 + x * t + Real.sqrt (t ^ 2 + 2 * x * t + 1))) ^ m /
        Real.sqrt (t ^ 2 + 2 * x * t + 1) := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  by_cases ht0 : t = 0
  · subst ht0
    rw [fixedOrderGenFun_eq_tsum_nat, tsum_eq_single 0]
    · rw [fixedOrderGenTerm_orderIndexEquiv_eq m hx 0 0]
      have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
      have h0_eval : Real.sqrt (0 ^ 2 + 2 * x * 0 + 1) = 1 := by norm_num
      have hbase : (2 * Real.sqrt (1 - x ^ 2))⁻¹ * (1 - x ^ 2) =
          Real.sqrt (1 - x ^ 2) / 2 := by
        field_simp [hs_pos.ne']
        nlinarith [hs2]
      rw [h0_eval]
      simp only [zero_div, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        zero_add, iteratedDeriv_zero, mul_zero]
      rw [show (1 + 0 + 1 : ℝ) = 2 by ring, ← mul_pow, hbase]
    · intro n hn
      rw [fixedOrderGenTerm_orderIndexEquiv_eq m hx 0 n, zero_div, zero_pow hn, zero_div,
        mul_zero, zero_mul]
  · rw [fixedOrderGenFun_eq m hx ht ht0]
    obtain ⟨hΔ_lo, _⟩ := legendre_discriminant_bounds hx ht0
    set Δ : ℝ := t ^ 2 + 2 * x * t + 1
    set S : ℝ := Real.sqrt Δ
    have hΔ_pos : 0 < Δ := lt_trans (sq_pos_of_pos (sub_pos.mpr ht)) hΔ_lo
    have hS_sq : S ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have h1xt_lt_S : -(1 + x * t) < S := by
      have hsq_le : (1 + x * t) ^ 2 < Δ := by
        dsimp [Δ]
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        nlinarith
      have habs_lt : |1 + x * t| < S := by
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg _) hsq_le
      linarith [neg_le_abs (1 + x * t)]
    have hden_pos : 0 < 1 + x * t + S := by linarith
    have hrat : (-1 - x * t + S) / (t ^ 2 * Real.sqrt (1 - x ^ 2)) =
        Real.sqrt (1 - x ^ 2) / (1 + x * t + S) := by
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht0) hs_pos.ne') hden_pos.ne']
      calc
        (-1 - x * t + S) * (1 + x * t + S) = S ^ 2 - (1 + x * t) ^ 2 := by ring
        _ = (t ^ 2 + 2 * x * t + 1) - (1 + x * t) ^ 2 := by rw [hS_sq]
        _ = t ^ 2 * (1 - x ^ 2) := by ring
        _ = t ^ 2 * Real.sqrt (1 - x ^ 2) ^ 2 := by rw [Real.sq_sqrt hpos.le]
        _ = Real.sqrt (1 - x ^ 2) * (t ^ 2 * Real.sqrt (1 - x ^ 2)) := by ring
    rw [hrat]

/-- Special case $m = 0$ of Equation (6):
$G_0(x, t) = \frac{1}{\sqrt{t^2 + 2xt + 1}}$ for `-1 < x < 1` and `|t| < 1`
(`arXiv:1404.5110v1`, Section 2, line 169). -/
theorem fixedOrderGenFun_zero {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : |t| < 1) :
    fixedOrderGenFun 0 x t = 1 / Real.sqrt (t ^ 2 + 2 * x * t + 1) := by
  simpa using fixedOrderGenFun_eq_rationalized 0 hx ht

private lemma fixedOrderGenTerm_zero_neg_eq (x u : ℝ) (l : ℕ) :
    fixedOrderGenTerm 0 x (-u) (orderIndexEquiv 0 l) =
      u ^ l * (Polynomial.legendre l).eval x := by
  rw [fixedOrderGenTerm_def, orderIndexEquiv_apply_coe, add_zero, Nat.sub_zero,
    Nat.cast_zero, Real.assocLegendre_zero_right, rodriguesNormCoeff_zero_right]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h2 : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have hsign : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  calc
    (-u) ^ l / (l.factorial : ℝ) *
        ((Polynomial.legendre l).eval x /
          ((2 : ℝ) ^ l * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)))))
      = ((-u) ^ l / (-1 : ℝ) ^ l) * (Polynomial.legendre l).eval x := by
        field_simp [hfac, h2, hsign]
    _ = u ^ l * (Polynomial.legendre l).eval x := by
        congr 1
        rw [div_eq_iff hsign, ← mul_pow]
        congr 1; ring

/-- Summability of the classical Legendre polynomial generating series $\sum_{l=0}^{\infty} u^l
P_l(x)$ for `-1 < x < 1` and `|u| < 1`. -/
theorem summable_pow_mul_legendre_eval {x u : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : |u| < 1) :
    Summable (fun l : ℕ ↦ u ^ l * (Polynomial.legendre l).eval x) := by
  have hneg : |-u| < 1 := by simpa using hu
  have hs := (orderIndexEquiv 0).summable_iff.mpr (summable_fixedOrderGenTerm 0 hx hneg)
  exact hs.congr (fixedOrderGenTerm_zero_neg_eq x u)

/-- Classical generating function of the Legendre polynomials
$\sum_{l = 0}^{\infty} u^l P_l(x) = \frac{1}{\sqrt{1 - 2xu + u^2}}$ for `-1 < x < 1` and
`|u| < 1`, recovered as the $m = 0$ specialization of Equation (6) under $t = -u$
(`arXiv:1404.5110v1`, Section 2, line 169). -/
theorem legendre_generating_function {x u : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : |u| < 1) :
    (∑' l : ℕ, u ^ l * (Polynomial.legendre l).eval x) =
      1 / Real.sqrt (1 - 2 * x * u + u ^ 2) := by
  have hneg : |-u| < 1 := by simpa using hu
  have h0 := fixedOrderGenFun_zero hx hneg
  rw [fixedOrderGenFun_eq_tsum_nat, tsum_congr (fixedOrderGenTerm_zero_neg_eq x u)] at h0
  rw [h0]
  congr 2
  ring

end Papers.arxiv_1404_5110
