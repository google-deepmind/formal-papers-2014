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

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_1404_5110.Defs

import PaperLib.Analysis.Polynomial.BernsteinEnvelope
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Rodrigues Formula, Negative-Order Symmetry, Linear Independence, and Equation (2) Errata

Formalizes the associated Legendre properties in Section 2 of `arXiv:1404.5110v1`:

1. The classical Jacobi–Rodrigues derivative symmetry relating $(d/dX)^{l - m}(1 - X^2)^l$ and
   $(d/dX)^{l + m}(1 - X^2)^l$ in $\mathbb{R}[X]$ and via `iteratedDeriv` on $\mathbb{R}$.
2. Equation (1) (`assocLegendre_eq_rodrigues`) and its normalized quotient form
   (`assocLegendre_div_rodriguesNormCoeff`) for all $l \in \mathbb{N}$, $|m| \le l$, and
   $x \in (-1, 1)$ using the unified Condon–Shortley coefficient `rodriguesNormCoeff`, together
   with agreement of `printedAssocLegendre` on the nonnegative branch $0 \le m \le l$.
3. Equation (3) (`assocLegendre_neg_symm`) for all $|m| \le l$ and $x \in \mathbb{R}$, linear
   independence of distinct associated Legendre functions sharing fixed $l - m$ or fixed $l + m$
   on $(-1, 1)$, strict monotonicity and lowest-index characterizations $(k, -k)$ for $l - m = 2k$
   and $(k + 1, -k)$ for $l - m = 2k + 1$, and the Equation (3) reduction and bounded-below
   finiteness of fixed-$(l + m)$ index sets.
4. Genuine-carrier counterexamples (`printedAssocLegendre_counterexample_eq_three` and
   `printedAssocLegendre_one_neg_one_eq_neg_two_mul`) demonstrating that the negative-order branch
   printed in Equation (2) violates Equation (3) and differs from `Real.assocLegendre 1 (-1)` by a
   factor of $-2$ throughout $(-1, 1)$.

## Main declarations

* `Papers.«arxiv-1404.5110».iterate_derivative_one_sub_X_sq_pow_sub`,
  `Papers.«arxiv-1404.5110».iteratedDeriv_one_sub_sq_pow_eq_eval`,
  `Papers.«arxiv-1404.5110».iteratedDeriv_one_sub_sq_pow_sub`.
* `Papers.«arxiv-1404.5110».assocLegendre_eq_rodrigues`,
  `Papers.«arxiv-1404.5110».assocLegendre_div_rodriguesNormCoeff`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_eq_assocLegendre_of_nonneg`.
* `Papers.«arxiv-1404.5110».assocLegendre_neg_symm`,
  `Papers.«arxiv-1404.5110».linearIndependent_assocLegendre_of_injective_degree`,
  `Papers.«arxiv-1404.5110».linearIndependent_assocLegendre_pair_of_sub_eq`,
  `Papers.«arxiv-1404.5110».linearIndependent_assocLegendre_pair_of_add_eq`,
  `Papers.«arxiv-1404.5110».linearIndependent_assocLegendre_fixed_diff`,
  `Papers.«arxiv-1404.5110».linearIndependent_assocLegendre_fixed_sum`.
* `Papers.«arxiv-1404.5110».strictMono_evenSector_degree_and_order`,
  `Papers.«arxiv-1404.5110».strictMono_oddSector_degree_and_order`,
  `Papers.«arxiv-1404.5110».lowest_validPair_even_diff`,
  `Papers.«arxiv-1404.5110».lowest_validPair_odd_diff`,
  `Papers.«arxiv-1404.5110».assocLegendre_fixed_sum_eq_mul_fixed_diff`,
  `Papers.«arxiv-1404.5110».finite_validPairs_fixed_sum_bddBelow`,
  `Papers.«arxiv-1404.5110».finite_nonneg_validPairs_fixed_sum`,
  `Papers.«arxiv-1404.5110».validPairs_fixed_sum_eq_empty_of_neg`,
  `Papers.«arxiv-1404.5110».not_monotone_order_of_strictMono_degree_fixed_sum`.
* `Papers.«arxiv-1404.5110».printedAssocLegendre_neg_eq_self_of_nonneg`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_one_one_zero`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_one_neg_one_zero`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_counterexample_eq_three`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_one_neg_one_eq_neg_two_mul`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre_one_neg_one_ne_assocLegendre`.

## Source correspondence

* `main.tex` (`arXiv:1404.5110v1`):
  - Section 2, Eq. (1) (lines 86–91): `assocLegendre_eq_rodrigues`,
    `assocLegendre_div_rodriguesNormCoeff`.
  - Section 2, Eq. (2) (lines 93–98): `printedAssocLegendre_eq_assocLegendre_of_nonneg`,
    `printedAssocLegendre_neg_eq_self_of_nonneg`, `printedAssocLegendre_counterexample_eq_three`,
    `printedAssocLegendre_one_neg_one_eq_neg_two_mul`.
  - Section 2, Eq. (3) and independence remark (lines 100–105): `assocLegendre_neg_symm`,
    `linearIndependent_assocLegendre_pair_of_sub_eq`,
    `linearIndependent_assocLegendre_pair_of_add_eq`,
    `linearIndependent_assocLegendre_fixed_diff`, `linearIndependent_assocLegendre_fixed_sum`.
  - Section 2, monotonicity and lowest-state remarks (lines 107–116):
    `strictMono_evenSector_degree_and_order`, `strictMono_oddSector_degree_and_order`,
    `lowest_validPair_even_diff`, `lowest_validPair_odd_diff`.
  - Section 2, fixed-$(l + m)$ remark (lines 155–156): `assocLegendre_fixed_sum_eq_mul_fixed_diff`,
    `finite_validPairs_fixed_sum_bddBelow`, `finite_nonneg_validPairs_fixed_sum`,
    `validPairs_fixed_sum_eq_empty_of_neg`,
    `not_monotone_order_of_strictMono_degree_fixed_sum`.

## Formalization notes

See `Papers/arxiv-1404.5110/README.md` (`## Formalization Notes`) for the negative-order
normalization discrepancy in Section 2, Equation (2) (`main.tex`, line 96), witnessed under all
standing assumptions by `printedAssocLegendre_counterexample_eq_three`.
-/

public section

noncomputable section

open Polynomial Set
open scoped Nat

namespace Papers.arxiv_1404_5110

/-! ## Jacobi–Rodrigues Polynomial Derivative Symmetry -/

private lemma leibniz_coeff_rodrigues {l m i : ℕ} (hm : m ≤ l) (hi : i ≤ l - m) :
    (l + m).factorial * (l - m).choose i * l.descFactorial (l - m - i) * l.descFactorial i =
      (l - m).factorial * (l + m).choose (m + i) * l.descFactorial (l - i) *
        l.descFactorial (m + i) := by
  have h1 : l - m - i ≤ l := by omega
  have h2 : i ≤ l := by omega
  have h3 : m + i ≤ l + m := by omega
  have h4 : l - i ≤ l := by omega
  have h5 : m + i ≤ l := by omega
  set D := i.factorial * (l - m - i).factorial * (m + i).factorial * (l - i).factorial
  have hD : 0 < D := by positivity
  apply Nat.mul_right_cancel hD
  have ha1 : (l - m).choose i * i.factorial * (l - m - i).factorial = (l - m).factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have ha2 : (m + i).factorial * l.descFactorial (l - m - i) = l.factorial := by
    simpa [show l - (l - m - i) = m + i by omega] using Nat.factorial_mul_descFactorial h1
  have ha3 : (l - i).factorial * l.descFactorial i = l.factorial :=
    Nat.factorial_mul_descFactorial h2
  have hb1 :
      (l + m).choose (m + i) * (m + i).factorial * (l - i).factorial = (l + m).factorial := by
    simpa [show l + m - (m + i) = l - i by omega] using Nat.choose_mul_factorial_mul_factorial h3
  have hb2 : i.factorial * l.descFactorial (l - i) = l.factorial := by
    simpa [show l - (l - i) = i by omega] using Nat.factorial_mul_descFactorial h4
  have hb3 : (l - m - i).factorial * l.descFactorial (m + i) = l.factorial := by
    simpa [show l - (m + i) = l - m - i by omega] using Nat.factorial_mul_descFactorial h5
  calc
    (l + m).factorial * (l - m).choose i * l.descFactorial (l - m - i) * l.descFactorial i * D
      = (l + m).factorial * ((l - m).choose i * i.factorial * (l - m - i).factorial) *
          ((m + i).factorial * l.descFactorial (l - m - i)) *
          ((l - i).factorial * l.descFactorial i) := by
        dsimp [D]; ring
    _ = (l + m).factorial * (l - m).factorial * l.factorial * l.factorial := by
        rw [ha1, ha2, ha3]
    _ = (l - m).factorial * (l + m).factorial * l.factorial * l.factorial := by ring
    _ = (l - m).factorial * ((l + m).choose (m + i) * (m + i).factorial * (l - i).factorial) *
          (i.factorial * l.descFactorial (l - i)) *
          ((l - m - i).factorial * l.descFactorial (m + i)) := by
        rw [hb1, hb2, hb3]
    _ = (l - m).factorial * (l + m).choose (m + i) * l.descFactorial (l - i) *
          l.descFactorial (m + i) * D := by
        dsimp [D]; ring

private lemma iterate_derivative_X_sq_sub_one_pow_sub {l m : ℕ} (hm : m ≤ l) :
    C ((l + m).factorial : ℝ) * derivative^[l - m] ((X ^ 2 - 1 : ℝ[X]) ^ l) =
      C ((l - m).factorial : ℝ) * (X ^ 2 - 1) ^ m *
        derivative^[l + m] ((X ^ 2 - 1 : ℝ[X]) ^ l) := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X + C 1) := by simp; ring
  have hpow : (X ^ 2 - 1 : ℝ[X]) ^ l = (X - C 1) ^ l * (X + C 1) ^ l := by
    rw [hfac, mul_pow]
  have hpow_m : (X ^ 2 - 1 : ℝ[X]) ^ m = (X - C 1) ^ m * (X + C 1) ^ m := by
    rw [hfac, mul_pow]
  rw [hpow, hpow_m, iterate_derivative_mul, iterate_derivative_mul]
  have hsplit : (l + m).succ = m + ((l - m).succ + m) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hlow : ∑ j ∈ Finset.range m,
      (l + m).choose j • (derivative^[l + m - j] ((X - C 1 : ℝ[X]) ^ l) *
        derivative^[j] ((X + C 1) ^ l)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iterate_derivative_X_sub_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show l < l + m - j by omega), zero_smul, zero_mul,
      smul_zero]
  have hhigh : ∑ r ∈ Finset.range m,
      (l + m).choose (m + ((l - m).succ + r)) •
        (derivative^[l + m - (m + ((l - m).succ + r))] ((X - C 1 : ℝ[X]) ^ l) *
          derivative^[m + ((l - m).succ + r)] ((X + C 1) ^ l)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [iterate_derivative_X_add_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show l < m + ((l - m).succ + r) by omega),
      zero_smul, mul_zero, smul_zero]
  rw [hlow, zero_add, hhigh, add_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_add_pow,
    iterate_derivative_X_sub_pow, iterate_derivative_X_add_pow,
    show l - (l - m - i) = m + i by omega, show l + m - (m + i) = l - i by omega,
    show l - (l - i) = i by omega, show l - (m + i) = l - m - i by omega]
  simp only [nsmul_eq_mul]
  have hcoeff : (((l + m).factorial * (l - m).choose i * l.descFactorial (l - m - i) *
      l.descFactorial i : ℕ) : ℝ[X]) =
      (((l - m).factorial * (l + m).choose (m + i) * l.descFactorial (l - i) *
        l.descFactorial (m + i) : ℕ) : ℝ[X]) := by
    exact_mod_cast leibniz_coeff_rodrigues hm hi
  have hpoly1 : (X - C 1 : ℝ[X]) ^ m * (X + C 1) ^ m *
      ((X - C 1) ^ i * (X + C 1) ^ (l - m - i)) =
      (X - C 1) ^ (m + i) * (X + C 1) ^ (l - i) := by
    calc
      (X - C 1 : ℝ[X]) ^ m * (X + C 1) ^ m * ((X - C 1) ^ i * (X + C 1) ^ (l - m - i))
        = ((X - C 1) ^ m * (X - C 1) ^ i) * ((X + C 1) ^ m * (X + C 1) ^ (l - m - i)) := by ring
      _ = (X - C 1) ^ (m + i) * (X + C 1) ^ (l - i) := by
          rw [← pow_add, ← pow_add, show m + (l - m - i) = l - i by omega]
  calc
    C ((l + m).factorial : ℝ) *
        (((l - m).choose i : ℝ[X]) *
          ((l.descFactorial (l - m - i) : ℝ[X]) * (X - C 1) ^ (m + i) *
            ((l.descFactorial i : ℝ[X]) * (X + C 1) ^ (l - i))))
      = (((l + m).factorial * (l - m).choose i * l.descFactorial (l - m - i) *
          l.descFactorial i : ℕ) : ℝ[X]) * ((X - C 1) ^ (m + i) * (X + C 1) ^ (l - i)) := by
        rw [map_natCast]; push_cast; ring
    _ = (((l - m).factorial * (l + m).choose (m + i) * l.descFactorial (l - i) *
          l.descFactorial (m + i) : ℕ) : ℝ[X]) *
          ((X - C 1 : ℝ[X]) ^ m * (X + C 1) ^ m *
            ((X - C 1) ^ i * (X + C 1) ^ (l - m - i))) := by
        rw [hcoeff, hpoly1]
    _ = C ((l - m).factorial : ℝ) * ((X - C 1) ^ m * (X + C 1) ^ m) *
          (((l + m).choose (m + i) : ℝ[X]) *
            ((l.descFactorial (l - i) : ℝ[X]) * (X - C 1) ^ i *
              ((l.descFactorial (m + i) : ℝ[X]) * (X + C 1) ^ (l - m - i)))) := by
        rw [map_natCast]; push_cast; ring

/-- Jacobi–Rodrigues polynomial derivative symmetry in $\mathbb{R}[X]$ for $0 \le m \le l$. -/
theorem iterate_derivative_one_sub_X_sq_pow_sub {l m : ℕ} (hm : m ≤ l) :
    derivative^[l - m] ((1 - X ^ 2 : ℝ[X]) ^ l) =
      C ((-1 : ℝ) ^ m * (((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))) *
        (1 - X ^ 2) ^ m * derivative^[l + m] ((1 - X ^ 2 : ℝ[X]) ^ l) := by
  have hneg_l : (1 - X ^ 2 : ℝ[X]) ^ l = C ((-1 : ℝ) ^ l) * (X ^ 2 - 1) ^ l := by
    rw [show (1 - X ^ 2 : ℝ[X]) = C (-1 : ℝ) * (X ^ 2 - 1) by simp, mul_pow, ← C_pow]
  have hneg_m : (1 - X ^ 2 : ℝ[X]) ^ m = C ((-1 : ℝ) ^ m) * (X ^ 2 - 1) ^ m := by
    rw [show (1 - X ^ 2 : ℝ[X]) = C (-1 : ℝ) * (X ^ 2 - 1) by simp, mul_pow, ← C_pow]
  have hfac_ne : ((l + m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hid := congrArg (C (((l + m).factorial : ℝ)⁻¹) * ·)
    (iterate_derivative_X_sq_sub_one_pow_sub hm)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hfac_ne, C_1, one_mul] at hid
  rw [hneg_l, hneg_m, iterate_derivative_C_mul, iterate_derivative_C_mul, hid]
  apply Polynomial.funext
  intro t
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  simp only [eval_mul, eval_C, div_eq_mul_inv]
  calc
    (-1 : ℝ) ^ l * (((l + m).factorial : ℝ)⁻¹ *
        (((l - m).factorial : ℝ) * ((X ^ 2 - 1 : ℝ[X]) ^ m).eval t *
          (derivative^[l + m] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval t))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((-1 : ℝ) ^ l * (((l - m).factorial : ℝ) * ((l + m).factorial : ℝ)⁻¹ *
            ((X ^ 2 - 1 : ℝ[X]) ^ m).eval t *
            (derivative^[l + m] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval t)) := by
        rw [hsign, one_mul]; ring
    _ = (-1 : ℝ) ^ m * (((l - m).factorial : ℝ) * ((l + m).factorial : ℝ)⁻¹) *
          ((-1 : ℝ) ^ m * ((X ^ 2 - 1 : ℝ[X]) ^ m).eval t) *
          ((-1 : ℝ) ^ l * (derivative^[l + m] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval t) := by
        ring

/-- Evaluation of the iterated real derivative of $u \mapsto (1 - u^2)^l$ via polynomial
differentiation in $\mathbb{R}[X]$. -/
theorem iteratedDeriv_one_sub_sq_pow_eq_eval (l n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x =
      (derivative^[n] ((1 - X ^ 2 : ℝ[X]) ^ l)).eval x := by
  have hfun : (fun u : ℝ ↦ (1 - u ^ 2) ^ l) =
      fun u : ℝ ↦ ((1 - X ^ 2 : ℝ[X]) ^ l).eval u := by
    ext u; simp
  rw [hfun, Polynomial.iteratedDeriv]

/-- Pointwise Jacobi–Rodrigues derivative symmetry for $u \mapsto (1 - u^2)^l$ when $m \le l$. -/
theorem iteratedDeriv_one_sub_sq_pow_sub {l m : ℕ} (hm : m ≤ l) (x : ℝ) :
    iteratedDeriv (l - m) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x =
      (-1 : ℝ) ^ m * (((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)) *
        (1 - x ^ 2) ^ m * iteratedDeriv (l + m) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  rw [iteratedDeriv_one_sub_sq_pow_eq_eval, iteratedDeriv_one_sub_sq_pow_eq_eval,
    iterate_derivative_one_sub_X_sq_pow_sub hm]
  simp [mul_assoc]

/-! ## Rodrigues Representation and Nonnegative Branch Agreement -/

private lemma iterate_derivative_one_sub_X_sq_add_legendre (l k : ℕ) :
    derivative^[l + k] ((1 - X ^ 2 : ℝ[X]) ^ l) =
      C ((-1 : ℝ) ^ l * ((2 : ℝ) ^ l * (l.factorial : ℝ))) * derivative^[k] (legendre l) := by
  have hneg : (1 - X ^ 2 : ℝ[X]) ^ l = C ((-1 : ℝ) ^ l) * (X ^ 2 - 1) ^ l := by
    rw [show (1 - X ^ 2 : ℝ[X]) = C (-1 : ℝ) * (X ^ 2 - 1) by simp, mul_pow, ← C_pow]
  rw [show l + k = k + l by omega, Function.iterate_add_apply, hneg, iterate_derivative_C_mul,
    ← rodrigues_legendre_real l, iterate_derivative_C_mul, iterate_derivative_C_mul, ← mul_assoc,
    ← C_mul]

private lemma one_sub_sq_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

/-- Rodrigues representation of `Real.assocLegendre l m x` on $(-1, 1)$ for all $|m| \le l$. -/
theorem assocLegendre_eq_rodrigues {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ))
    {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    Real.assocLegendre l m x =
      rodriguesNormCoeff l m * (1 - x ^ 2) ^ (-(m : ℝ) / 2) *
        iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
  have h2ne : (2 : ℝ) ^ l * (l.factorial : ℝ) ≠ 0 := by positivity
  have hsign_l : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
    rw [← mul_pow]; norm_num
  rw [rodriguesNormCoeff_of_abs_le hm]
  rcases le_or_gt 0 m with hm0 | hmneg
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm0).symm⟩
    have hkl : k ≤ l := by rw [abs_le] at hm; omega
    have hto1 : ((l : ℤ) - (k : ℤ)).toNat = l - k := by omega
    have hto2 : ((l : ℤ) + (k : ℤ)).toNat = l + k := by omega
    rw [hto1, hto2, iteratedDeriv_one_sub_sq_pow_sub hkl x,
      iteratedDeriv_one_sub_sq_pow_eq_eval, iterate_derivative_one_sub_X_sq_add_legendre,
      Real.assocLegendre_natCast]
    simp only [eval_mul, eval_C]
    have hfac1 : ((l - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((l + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrpow : (1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) * (1 - x ^ 2) ^ k =
        (1 - x ^ 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast (1 - x ^ 2) k, ← Real.rpow_add hpos]
      congr 1; push_cast; ring
    calc
      (-1 : ℝ) ^ k * (1 - x ^ 2) ^ ((k : ℝ) / 2) * (derivative^[k] (legendre l)).eval x
        = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * (-1 : ℝ) ^ k *
            ((1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) * (1 - x ^ 2) ^ k) *
            (derivative^[k] (legendre l)).eval x := by
          rw [hsign_l, one_mul, hrpow]
      _ = (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
            (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
            (1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) *
            ((-1 : ℝ) ^ k * (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) *
              (1 - x ^ 2) ^ k *
              ((-1 : ℝ) ^ l * ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
                (derivative^[k] (legendre l)).eval x)) := by
          field_simp [h2ne, hfac1, hfac2]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) :=
      ⟨(-m).toNat, by have := Int.toNat_of_nonneg (a := -m) (by omega); omega⟩
    have hkl : k ≤ l := by rw [abs_le] at hm; omega
    have hto1 : ((l : ℤ) - -(k : ℤ)).toNat = l + k := by omega
    have hto2 : ((l : ℤ) + -(k : ℤ)).toNat = l - k := by omega
    rw [hto1, hto2, iteratedDeriv_one_sub_sq_pow_eq_eval,
      iterate_derivative_one_sub_X_sq_add_legendre, Real.assocLegendre_neg_natCast]
    simp only [eval_mul, eval_C]
    have hrpow : (1 - x ^ 2) ^ (-((-(k : ℤ) : ℤ) : ℝ) / 2) = (1 - x ^ 2) ^ ((k : ℝ) / 2) := by
      congr 1; push_cast; ring
    rw [hrpow]
    calc
      (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) * (1 - x ^ 2) ^ ((k : ℝ) / 2) *
          (derivative^[k] (legendre l)).eval x
        = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) *
            (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) *
            (1 - x ^ 2) ^ ((k : ℝ) / 2) * (derivative^[k] (legendre l)).eval x := by
          rw [hsign_l, one_mul]
      _ = (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
            (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) *
            (1 - x ^ 2) ^ ((k : ℝ) / 2) *
            ((-1 : ℝ) ^ l * ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
              (derivative^[k] (legendre l)).eval x) := by
          field_simp [h2ne]

/-- Normalized Rodrigues quotient representation of
`Real.assocLegendre l m x / rodriguesNormCoeff l m` on $(-1, 1)$ for all $|m| \le l$. -/
theorem assocLegendre_div_rodriguesNormCoeff {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ))
    {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    Real.assocLegendre l m x / rodriguesNormCoeff l m =
      (1 - x ^ 2) ^ (-(m : ℝ) / 2) *
        iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
  rw [assocLegendre_eq_rodrigues hm hx, mul_assoc,
    mul_div_cancel_left₀ _ (rodriguesNormCoeff_ne_zero hm)]

/-- On the nonnegative order range $0 \le m \le l$, `printedAssocLegendre` agrees identically with
`Real.assocLegendre` on $(-1, 1)$. -/
theorem printedAssocLegendre_eq_assocLegendre_of_nonneg {l : ℕ} {m : ℤ}
    (hm0 : 0 ≤ m) (hmle : m ≤ (l : ℤ)) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    printedAssocLegendre l m x = Real.assocLegendre l m x := by
  rw [printedAssocLegendre_def, printedRodriguesNormCoeff_eq_of_nonneg l hm0,
    ← assocLegendre_eq_rodrigues (abs_le.mpr ⟨by omega, hmle⟩) hx]

/-! ## Negative-Order Proportionality, Linear Independence, and Index Geometry -/

/-- Negative-order proportionality relation $P_l^{(-m)}(x) = (-1)^m \frac{(l - m)!}{(l + m)!}
P_l^{(m)}(x)$ for all $|m| \le l$ and $x \in \mathbb{R}$. -/
theorem assocLegendre_neg_symm {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) (x : ℝ) :
    Real.assocLegendre l (-m) x =
      (-1 : ℝ) ^ m * (((l - m).toNat.factorial : ℝ) / ((l + m).toNat.factorial : ℝ)) *
        Real.assocLegendre l m x := by
  rcases le_or_gt 0 m with hm0 | hmneg
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm0).symm⟩
    have hkl : k ≤ l := by rw [abs_le] at hm; omega
    rw [zpow_natCast, show ((l : ℤ) - (k : ℤ)).toNat = l - k by omega,
      show ((l : ℤ) + (k : ℤ)).toNat = l + k by omega]
    exact Real.assocLegendre_neg_order l k x
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) :=
      ⟨(-m).toNat, by have := Int.toNat_of_nonneg (a := -m) (by omega); omega⟩
    have hkl : k ≤ l := by rw [abs_le] at hm; omega
    rw [neg_neg, zpow_neg, zpow_natCast, show ((l : ℤ) - -(k : ℤ)).toNat = l + k by omega,
      show ((l : ℤ) + -(k : ℤ)).toNat = l - k by omega, Real.assocLegendre_neg_order l k x]
    have hfac1 : ((l - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((l + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : ((-1 : ℝ) ^ k)⁻¹ * (-1 : ℝ) ^ k = 1 :=
      inv_mul_cancel₀ (pow_ne_zero k (by norm_num))
    calc
      Real.assocLegendre l (k : ℤ) x
        = (((-1 : ℝ) ^ k)⁻¹ * (-1 : ℝ) ^ k) * Real.assocLegendre l (k : ℤ) x := by
          rw [hsign, one_mul]
      _ = ((-1 : ℝ) ^ k)⁻¹ * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
            ((-1 : ℝ) ^ k * (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) *
              Real.assocLegendre l (k : ℤ) x) := by
          field_simp [hfac1, hfac2]

private lemma iterate_derivative_legendre_ne_zero_and_natDegree {l k : ℕ} (hkl : k ≤ l) :
    derivative^[k] (legendre l) ≠ 0 ∧ (derivative^[k] (legendre l)).natDegree = l - k := by
  have hpos_coeff : 0 < (derivative^[k] (legendre l)).coeff (l - k) := by
    rw [coeff_iterate_derivative, show l - k + k = l by omega,
      show (legendre l).coeff l = (legendre l).leadingCoeff by
        rw [leadingCoeff, natDegree_legendre]]
    rw [nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkl))
      (leadingCoeff_legendre_real_pos l)
  have hne : derivative^[k] (legendre l) ≠ 0 := by
    intro h0
    simp [h0] at hpos_coeff
  refine ⟨hne, le_antisymm ?_ (le_natDegree_of_ne_zero hpos_coeff.ne')⟩
  simpa [natDegree_legendre] using natDegree_iterate_derivative (legendre l) k

private lemma one_sub_X_sq_ne_zero_and_natDegree :
    (1 - X ^ 2 : ℝ[X]) ≠ 0 ∧ (1 - X ^ 2 : ℝ[X]).natDegree = 2 ∧
      (1 - X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
  have hc2 : (1 - X ^ 2 : ℝ[X]).coeff 2 = -1 := by
    rw [coeff_sub, ← C_1, coeff_C]
    simp
  have hne2 : (1 - X ^ 2 : ℝ[X]).coeff 2 ≠ 0 := by rw [hc2]; norm_num
  have hne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by simp [h0] at hne2
  have hdeg_le : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hdeg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero hne2)
  exact ⟨hne, hdeg, by rw [leadingCoeff, hdeg, hc2]⟩

private lemma eq_zero_of_sq_eq_one_sub_X_sq_mul_sq {A B : ℝ[X]}
    (h : A ^ 2 = (1 - X ^ 2) * B ^ 2) : A = 0 ∧ B = 0 := by
  by_contra hnot
  have hB : B ≠ 0 := by
    intro hB0
    simp only [hB0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sq_eq_zero_iff] at h
    exact hnot ⟨h, hB0⟩
  obtain ⟨_, _, hlc1⟩ := one_sub_X_sq_ne_zero_and_natDegree
  have hlc := congrArg leadingCoeff h
  rw [leadingCoeff_pow, leadingCoeff_mul, hlc1, leadingCoeff_pow] at hlc
  have hBpos : 0 < B.leadingCoeff ^ 2 := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hAnonneg : 0 ≤ A.leadingCoeff ^ 2 := sq_nonneg _
  linarith

private lemma sum_smul_poly_eq_zero_of_inj_natDegree {ι : Type*} (s : Finset ι)
    {c : ι → ℝ} {P : ι → ℝ[X]} (hne : ∀ i ∈ s, P i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, (P i).natDegree = (P j).natDegree → i = j)
    (hsum : ∑ i ∈ s, c i • P i = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  let t := s.filter fun i ↦ c i ≠ 0
  have ht_empty : t = ∅ := by
    by_contra ht_ne
    obtain ⟨i₀, hi₀_mem, hmax⟩ := t.exists_max_image (fun i ↦ (P i).natDegree)
      (Finset.nonempty_iff_ne_empty.mpr ht_ne)
    have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀_mem).1
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hsum_t : ∑ i ∈ t, c i • P i = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ s) fun i his hit ↦ ?_
      have hci : c i = 0 := by simpa [t, Finset.mem_filter, his] using hit
      simp [hci]
    have hcoeff := congrArg (lcoeff ℝ (P i₀).natDegree) hsum_t
    rw [map_zero, map_sum, Finset.sum_eq_single i₀] at hcoeff
    · simp only [map_smul, lcoeff_apply, smul_eq_mul] at hcoeff
      rw [show (P i₀).coeff (P i₀).natDegree = (P i₀).leadingCoeff from rfl] at hcoeff
      exact mul_ne_zero hci₀ (leadingCoeff_ne_zero.mpr (hne i₀ hi₀_s)) hcoeff
    · intro j hjt hji₀
      have hj_s : j ∈ s := (Finset.mem_filter.mp hjt).1
      have hlt : (P j).natDegree < (P i₀).natDegree :=
        lt_of_le_of_ne (hmax j hjt) fun heq ↦ hji₀ (hinj j hj_s i₀ hi₀_s heq)
      simp [coeff_eq_zero_of_natDegree_lt hlt]
    · intro hi₀_not; exact absurd hi₀_mem hi₀_not
  intro i hi
  by_contra hci
  have : i ∈ t := Finset.mem_filter.mpr ⟨hi, hci⟩
  simp [ht_empty] at this

private def assocLegendrePolyPart (l : ℕ) (m : ℤ) : ℝ[X] :=
  C (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else (((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ))) *
    (1 - X ^ 2) ^ (m.natAbs / 2) * derivative^[m.natAbs] (legendre l)

private lemma assocLegendrePolyPart_ne_zero_and_natDegree {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) :
    assocLegendrePolyPart l m ≠ 0 ∧
      (assocLegendrePolyPart l m).natDegree = 2 * (m.natAbs / 2) + (l - m.natAbs) := by
  have hma : m.natAbs ≤ l := by
    have : (m.natAbs : ℤ) ≤ (l : ℤ) := by simpa [Int.natCast_natAbs] using hm
    omega
  have hc_ne : (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else (((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ))) ≠ 0 := by
    split_ifs
    · exact pow_ne_zero _ (by norm_num)
    · exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨h1_ne, h1_deg, _⟩ := one_sub_X_sq_ne_zero_and_natDegree
  obtain ⟨hd_ne, hd_deg⟩ := iterate_derivative_legendre_ne_zero_and_natDegree hma
  have hp_ne : (1 - X ^ 2 : ℝ[X]) ^ (m.natAbs / 2) ≠ 0 := pow_ne_zero _ h1_ne
  have hC_ne : C (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else (((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ))) ≠ 0 :=
    C_ne_zero.mpr hc_ne
  dsimp [assocLegendrePolyPart]
  refine ⟨mul_ne_zero (mul_ne_zero hC_ne hp_ne) hd_ne, ?_⟩
  rw [natDegree_mul (mul_ne_zero hC_ne hp_ne) hd_ne, natDegree_mul hC_ne hp_ne, natDegree_C,
    zero_add, natDegree_pow, h1_deg, hd_deg, mul_comm _ 2]

private lemma assocLegendre_eq_polyPart_eval (l : ℕ) (m : ℤ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.assocLegendre l m x =
      if m.natAbs % 2 = 0 then (assocLegendrePolyPart l m).eval x
      else (1 - x ^ 2) ^ (1 / 2 : ℝ) * (assocLegendrePolyPart l m).eval x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
  have hbase : Real.assocLegendre l m x =
      (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
        else (((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ))) *
        (1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
        (derivative^[m.natAbs] (legendre l)).eval x := by
    rcases le_or_gt 0 m with hm0 | hmneg
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm0).symm⟩
      simp [Real.assocLegendre_natCast]
    · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = -(k : ℤ) :=
        ⟨(-m).toNat, by have := Int.toNat_of_nonneg (a := -m) (by omega); omega⟩
      have hkpos : 0 < k := by omega
      subst hmk
      simp [hkpos.ne', Real.assocLegendre_neg_natCast]
  rw [hbase]
  dsimp [assocLegendrePolyPart]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  by_cases heven : m.natAbs % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hhalf : ((m.natAbs : ℝ) / 2) = (((m.natAbs / 2 : ℕ) : ℝ)) := by
      have hdiv : 2 * (m.natAbs / 2) = m.natAbs := by omega
      have hcast : (2 : ℝ) * ((m.natAbs / 2 : ℕ) : ℝ) = (m.natAbs : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hhalf, Real.rpow_natCast]
  · simp only [heven, ↓reduceIte]
    have hhalf : ((m.natAbs : ℝ) / 2) = (((m.natAbs / 2 : ℕ) : ℝ)) + 1 / 2 := by
      have hdiv : 2 * (m.natAbs / 2) + 1 = m.natAbs := by omega
      have hcast : (2 : ℝ) * ((m.natAbs / 2 : ℕ) : ℝ) + 1 = (m.natAbs : ℝ) := by
        exact_mod_cast hdiv
      linarith
    rw [hhalf, Real.rpow_add hpos, Real.rpow_natCast]
    ring

/-- Any family of valid associated Legendre functions $P_{l_i}^{(m_i)}$ ($|m_i| \le l_i$) with
injective degrees $i \mapsto l_i$ is linearly independent over $\mathbb{R}$ on $(-1, 1)$. -/
theorem linearIndependent_assocLegendre_of_injective_degree {ι : Type*}
    {l : ι → ℕ} {m : ι → ℤ} (hl : Function.Injective l) (hm : ∀ i, |m i| ≤ (l i : ℤ)) :
    LinearIndependent ℝ (fun i (x : Ioo (-1 : ℝ) 1) ↦ Real.assocLegendre (l i) (m i) x) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  set sEven := s.filter fun i ↦ (m i).natAbs % 2 = 0
  set sOdd := s.filter fun i ↦ ¬(m i).natAbs % 2 = 0
  set A : ℝ[X] := ∑ i ∈ sEven, c i • assocLegendrePolyPart (l i) (m i)
  set B : ℝ[X] := ∑ i ∈ sOdd, c i • assocLegendrePolyPart (l i) (m i)
  have hsq_eq : A ^ 2 = (1 - X ^ 2) * B ^ 2 := by
    apply eq_of_infinite_eval_eq
    refine (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_
    have hpt := congr_fun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun i ↦ (m i).natAbs % 2 = 0)
      (fun i ↦ c i * Real.assocLegendre (l i) (m i) x)).symm
    rw [hsplit] at hpt
    have hevA : ∑ i ∈ sEven, c i * Real.assocLegendre (l i) (m i) x = A.eval x := by
      rw [show A.eval x = evalRingHom x A from rfl, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have he : (m i).natAbs % 2 = 0 := (Finset.mem_filter.mp hi).2
      rw [assocLegendre_eq_polyPart_eval (l i) (m i) hx]
      simp [he, coe_evalRingHom]
    have hevB : ∑ i ∈ sOdd, c i * Real.assocLegendre (l i) (m i) x =
        (1 - x ^ 2) ^ (1 / 2 : ℝ) * B.eval x := by
      rw [show B.eval x = evalRingHom x B from rfl, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have ho : ¬(m i).natAbs % 2 = 0 := (Finset.mem_filter.mp hi).2
      rw [assocLegendre_eq_polyPart_eval (l i) (m i) hx]
      simp only [ho, ↓reduceIte, coe_evalRingHom, eval_smul, smul_eq_mul]
      ring
    rw [hevA, hevB] at hpt
    have hAneg : A.eval x = -((1 - x ^ 2) ^ (1 / 2 : ℝ) * B.eval x) := by linarith
    have hpos : 0 ≤ 1 - x ^ 2 := (one_sub_sq_pos_of_mem_Ioo hx).le
    have hrpow_sq : ((1 - x ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = 1 - x ^ 2 := by
      rw [← Real.rpow_natCast ((1 - x ^ 2) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
      norm_num
    change (A ^ 2).eval x = ((1 - X ^ 2) * B ^ 2).eval x
    simp only [eval_pow, eval_mul, eval_sub, eval_one, eval_X]
    rw [hAneg, neg_sq, mul_pow, hrpow_sq]
  obtain ⟨hA0, hB0⟩ := eq_zero_of_sq_eq_one_sub_X_sq_mul_sq hsq_eq
  have hcEven : ∀ i ∈ sEven, c i = 0 := by
    refine sum_smul_poly_eq_zero_of_inj_natDegree sEven
      (fun i _ ↦ (assocLegendrePolyPart_ne_zero_and_natDegree (hm i)).1) ?_ hA0
    intro i hi j hj hij
    have hei : (m i).natAbs % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hej : (m j).natAbs % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hma_i : (m i).natAbs ≤ l i := by
      have : ((m i).natAbs : ℤ) ≤ (l i : ℤ) := by simpa [Int.natCast_natAbs] using hm i
      omega
    have hma_j : (m j).natAbs ≤ l j := by
      have : ((m j).natAbs : ℤ) ≤ (l j : ℤ) := by simpa [Int.natCast_natAbs] using hm j
      omega
    rw [(assocLegendrePolyPart_ne_zero_and_natDegree (hm i)).2,
      (assocLegendrePolyPart_ne_zero_and_natDegree (hm j)).2] at hij
    exact hl (by omega)
  have hcOdd : ∀ i ∈ sOdd, c i = 0 := by
    refine sum_smul_poly_eq_zero_of_inj_natDegree sOdd
      (fun i _ ↦ (assocLegendrePolyPart_ne_zero_and_natDegree (hm i)).1) ?_ hB0
    intro i hi j hj hij
    have hoi : ¬(m i).natAbs % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hoj : ¬(m j).natAbs % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hma_i : (m i).natAbs ≤ l i := by
      have : ((m i).natAbs : ℤ) ≤ (l i : ℤ) := by simpa [Int.natCast_natAbs] using hm i
      omega
    have hma_j : (m j).natAbs ≤ l j := by
      have : ((m j).natAbs : ℤ) ≤ (l j : ℤ) := by simpa [Int.natCast_natAbs] using hm j
      omega
    rw [(assocLegendrePolyPart_ne_zero_and_natDegree (hm i)).2,
      (assocLegendrePolyPart_ne_zero_and_natDegree (hm j)).2] at hij
    exact hl (by omega)
  intro i his
  by_cases he : (m i).natAbs % 2 = 0
  · exact hcEven i (Finset.mem_filter.mpr ⟨his, he⟩)
  · exact hcOdd i (Finset.mem_filter.mpr ⟨his, he⟩)

/-- Two associated Legendre functions with distinct index pairs $(l_1, m_1) \ne (l_2, m_2)$,
$|m_1| \le l_1$, $|m_2| \le l_2$, and equal difference $l_1 - m_1 = l_2 - m_2$ are linearly
independent over $\mathbb{R}$ on $(-1, 1)$. -/
theorem linearIndependent_assocLegendre_pair_of_sub_eq {l₁ l₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (l₁ : ℤ)) (hm₂ : |m₂| ≤ (l₂ : ℤ))
    (hsub : (l₁ : ℤ) - m₁ = (l₂ : ℤ) - m₂) (hne : (l₁, m₁) ≠ (l₂, m₂)) :
    LinearIndependent ℝ ![fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₁ m₁ x,
      fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₂ m₂ x] := by
  have hl_ne : l₁ ≠ l₂ := by
    intro hll
    subst hll
    exact hne (Prod.ext rfl (by omega))
  have hinj : Function.Injective ![l₁, l₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hbound : ∀ i : Fin 2, |(![m₁, m₂] i)| ≤ (![l₁, l₂] i : ℤ) := by
    intro i; fin_cases i <;> simpa
  have heq : (![fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₁ m₁ x,
      fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₂ m₂ x]) =
      fun i (x : Ioo (-1 : ℝ) 1) ↦ Real.assocLegendre (![l₁, l₂] i) (![m₁, m₂] i) x := by
    ext i x; fin_cases i <;> rfl
  rw [heq]
  exact linearIndependent_assocLegendre_of_injective_degree hinj hbound

/-- Two associated Legendre functions with distinct index pairs $(l_1, m_1) \ne (l_2, m_2)$,
$|m_1| \le l_1$, $|m_2| \le l_2$, and equal sum $l_1 + m_1 = l_2 + m_2$ are linearly independent
over $\mathbb{R}$ on $(-1, 1)$. -/
theorem linearIndependent_assocLegendre_pair_of_add_eq {l₁ l₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (l₁ : ℤ)) (hm₂ : |m₂| ≤ (l₂ : ℤ))
    (hadd : (l₁ : ℤ) + m₁ = (l₂ : ℤ) + m₂) (hne : (l₁, m₁) ≠ (l₂, m₂)) :
    LinearIndependent ℝ ![fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₁ m₁ x,
      fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₂ m₂ x] := by
  have hl_ne : l₁ ≠ l₂ := by
    intro hll
    subst hll
    exact hne (Prod.ext rfl (by omega))
  have hinj : Function.Injective ![l₁, l₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hbound : ∀ i : Fin 2, |(![m₁, m₂] i)| ≤ (![l₁, l₂] i : ℤ) := by
    intro i; fin_cases i <;> simpa
  have heq : (![fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₁ m₁ x,
      fun x : Ioo (-1 : ℝ) 1 ↦ Real.assocLegendre l₂ m₂ x]) =
      fun i (x : Ioo (-1 : ℝ) 1) ↦ Real.assocLegendre (![l₁, l₂] i) (![m₁, m₂] i) x := by
    ext i x; fin_cases i <;> rfl
  rw [heq]
  exact linearIndependent_assocLegendre_of_injective_degree hinj hbound

/-- Full family linear independence on $(-1, 1)$ of all associated Legendre functions sharing a
fixed difference $l - m = d$. -/
theorem linearIndependent_assocLegendre_fixed_diff (d : ℤ) :
    LinearIndependent ℝ
      (fun (p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) - p.2 = d})
        (x : Ioo (-1 : ℝ) 1) ↦ Real.assocLegendre p.1.1 p.1.2 x) := by
  have hinj : Function.Injective
      (fun p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) - p.2 = d} ↦ p.1.1) := by
    intro p q hpq
    dsimp at hpq
    apply Subtype.ext
    refine Prod.ext hpq ?_
    have _hp := p.2.2
    have _hq := q.2.2
    omega
  exact linearIndependent_assocLegendre_of_injective_degree hinj (fun p ↦ p.2.1)

/-- Full family linear independence on $(-1, 1)$ of all associated Legendre functions sharing a
fixed sum $l + m = s$. -/
theorem linearIndependent_assocLegendre_fixed_sum (s : ℤ) :
    LinearIndependent ℝ
      (fun (p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) + p.2 = s})
        (x : Ioo (-1 : ℝ) 1) ↦ Real.assocLegendre p.1.1 p.1.2 x) := by
  have hinj : Function.Injective
      (fun p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) + p.2 = s} ↦ p.1.1) := by
    intro p q hpq
    dsimp at hpq
    apply Subtype.ext
    refine Prod.ext hpq ?_
    have _hp := p.2.2
    have _hq := q.2.2
    omega
  exact linearIndependent_assocLegendre_of_injective_degree hinj (fun p ↦ p.2.1)

/-- Both indices $(l_n, m_n) = (k + n, n - k)$ of the even-difference sequence $l - m = 2k$ are
strictly increasing in $n \in \mathbb{N}$. -/
theorem strictMono_evenSector_degree_and_order (k : ℕ) :
    StrictMono (fun n : ℕ ↦ (2 * (k : ℤ) + (sectorIndexEquiv k n : ℤ)).toNat) ∧
      StrictMono (fun n : ℕ ↦ (sectorIndexEquiv k n : ℤ)) := by
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;> simp <;> omega

/-- Both indices $(l_n, m_n) = (k + n + 1, n - k)$ of the odd-difference sequence $l - m = 2k + 1$
are strictly increasing in $n \in \mathbb{N}$. -/
theorem strictMono_oddSector_degree_and_order (k : ℕ) :
    StrictMono (fun n : ℕ ↦ (2 * (k : ℤ) + (sectorIndexEquiv k n : ℤ) + 1).toNat) ∧
      StrictMono (fun n : ℕ ↦ (sectorIndexEquiv k n : ℤ)) := by
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;> simp <;> omega

/-- Validity and simultaneous coordinate minimality of $(k, -k)$ among all valid index pairs
$(l, m)$ with $l - m = 2k$. -/
theorem lowest_validPair_even_diff (k : ℕ) {l : ℕ} {m : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hd : (l : ℤ) - m = 2 * (k : ℤ)) :
    (|(-(k : ℤ))| ≤ (k : ℤ) ∧ (k : ℤ) - -(k : ℤ) = 2 * (k : ℤ)) ∧
      (k ≤ l ∧ -(k : ℤ) ≤ m) ∧
      ((l ≤ k ∧ m ≤ -(k : ℤ)) ↔ l = k ∧ m = -(k : ℤ)) := by
  rw [abs_le] at hm
  refine ⟨⟨by simp, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  omega

/-- Validity and simultaneous coordinate minimality of $(k + 1, -k)$ among all valid index pairs
$(l, m)$ with $l - m = 2k + 1$. -/
theorem lowest_validPair_odd_diff (k : ℕ) {l : ℕ} {m : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hd : (l : ℤ) - m = 2 * (k : ℤ) + 1) :
    (|(-(k : ℤ))| ≤ ((k + 1 : ℕ) : ℤ) ∧
        ((k + 1 : ℕ) : ℤ) - -(k : ℤ) = 2 * (k : ℤ) + 1) ∧
      (k + 1 ≤ l ∧ -(k : ℤ) ≤ m) ∧
      ((l ≤ k + 1 ∧ m ≤ -(k : ℤ)) ↔ l = k + 1 ∧ m = -(k : ℤ)) := by
  rw [abs_le] at hm
  refine ⟨⟨by simp, by push_cast; omega⟩, ⟨by omega, by omega⟩, ?_⟩
  omega

/-- Every valid associated Legendre function $P_l^{(m)}(x)$ with fixed sum $l + m = s$ reduces by
negative-order symmetry to a scalar multiple of $P_l^{(-m)}(x)$ in the fixed-difference sector
$l - (-m) = s$. -/
theorem assocLegendre_fixed_sum_eq_mul_fixed_diff {s : ℤ} {l : ℕ} {m : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hs : (l : ℤ) + m = s) (x : ℝ) :
    (|(-m)| ≤ (l : ℤ) ∧ (l : ℤ) - (-m) = s) ∧
      Real.assocLegendre l m x =
        (-1 : ℝ) ^ (-m) *
          ((s.toNat.factorial : ℝ) / ((2 * (l : ℤ) - s).toNat.factorial : ℝ)) *
          Real.assocLegendre l (-m) x := by
  have hm_neg : |(-m)| ≤ (l : ℤ) := by simpa using hm
  refine ⟨⟨hm_neg, by omega⟩, ?_⟩
  have hsym := assocLegendre_neg_symm hm_neg x
  rw [neg_neg, show (l : ℤ) - -m = s by omega,
    show (l : ℤ) + -m = 2 * (l : ℤ) - s by omega] at hsym
  exact hsym

/-- For any lower bound $M \le m$ on the azimuthal index (in particular $0 \le m$, or any sequence
with $m$ bounded below), the set of valid index pairs $(l, m)$ with fixed sum $l + m = s$ is
finite. -/
theorem finite_validPairs_fixed_sum_bddBelow (s M : ℤ) :
    {p : ℕ × ℤ | |p.2| ≤ (p.1 : ℤ) ∧ M ≤ p.2 ∧ (p.1 : ℤ) + p.2 = s}.Finite := by
  set N := (s - M + 1).toNat
  have hsub : {p : ℕ × ℤ | |p.2| ≤ (p.1 : ℤ) ∧ M ≤ p.2 ∧ (p.1 : ℤ) + p.2 = s} ⊆
      (fun l : ℕ ↦ (l, s - (l : ℤ))) '' Iio N := by
    intro ⟨l, m⟩ hp
    dsimp at hp
    refine ⟨l, ?_, (show (l, s - (l : ℤ)) = (l, m) from Prod.ext rfl (by omega))⟩
    simp only [mem_Iio, N]
    omega
  exact ((finite_Iio N).image _).subset hsub

/-- Finiteness of the set of nonnegative-order valid pairs $(l, m)$ ($0 \le m \le l$) sharing a
fixed sum $l + m = s$. -/
theorem finite_nonneg_validPairs_fixed_sum (s : ℤ) :
    {p : ℕ × ℤ | 0 ≤ p.2 ∧ p.2 ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) + p.2 = s}.Finite := by
  refine (finite_validPairs_fixed_sum_bddBelow s 0).subset fun ⟨l, m⟩ hp ↦ ?_
  dsimp at hp ⊢
  exact ⟨abs_le.mpr ⟨by omega, hp.2.1⟩, hp.1, hp.2.2⟩

/-- For $s < 0$, no valid associated Legendre index pair $(l, m)$ ($|m| \le l$) satisfies
$l + m = s$. -/
theorem validPairs_fixed_sum_eq_empty_of_neg {s : ℤ} (hs : s < 0) :
    {p : ℕ × ℤ | |p.2| ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) + p.2 = s} = ∅ := by
  ext ⟨l, m⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hm
  rw [abs_le] at hm
  omega

/-- No infinite sequence $(l_n, m_n)$ with fixed sum $l_n + m_n = s$ can have strictly increasing
degrees $l_n$ and nondecreasing orders $m_n$. -/
theorem not_monotone_order_of_strictMono_degree_fixed_sum {s : ℤ} {l : ℕ → ℕ} {m : ℕ → ℤ}
    (hs : ∀ n, (l n : ℤ) + m n = s) (hl : StrictMono l) :
    ¬Monotone m := by
  intro hm
  have h01 : l 0 < l 1 := hl Nat.zero_lt_one
  have hm01 : m 0 ≤ m 1 := hm (Nat.zero_le 1)
  have hs0 := hs 0
  have hs1 := hs 1
  omega

/-! ## Printed Negative-Order Normalization Discrepancy and Counterexamples -/

/-- Substituting the piecewise normalization `printedRodriguesNormCoeff` into the $(d/dx)^{l - m}$
Rodrigues formula yields $P_{l,\mathrm{printed}}^{(-m)}(x) = P_{l,\mathrm{printed}}^{(m)}(x)$ for
all $0 \le m \le l$ and $x \in (-1, 1)$. -/
theorem printedAssocLegendre_neg_eq_self_of_nonneg {l : ℕ} {m : ℤ}
    (hm0 : 0 ≤ m) (hmle : m ≤ (l : ℤ)) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    printedAssocLegendre l (-m) x = printedAssocLegendre l m x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm0).symm⟩
  have hkl : k ≤ l := by omega
  rw [printedAssocLegendre_def, printedAssocLegendre_def,
    printedRodriguesNormCoeff_of_nonpos (by omega) (by omega),
    printedRodriguesNormCoeff_eq_of_nonneg l (by omega),
    rodriguesNormCoeff_of_abs_le (abs_le.mpr ⟨by omega, hmle⟩)]
  have hto_pos : ((l : ℤ) - (k : ℤ)).toNat = l - k := by omega
  have hto_add : ((l : ℤ) + (k : ℤ)).toNat = l + k := by omega
  have hto_neg : ((l : ℤ) - -(k : ℤ)).toNat = l + k := by omega
  rw [hto_pos, hto_add, hto_neg, iteratedDeriv_one_sub_sq_pow_sub hkl x]
  have hfac1 : ((l - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((l + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2ne : (2 : ℝ) ^ l * (l.factorial : ℝ) ≠ 0 := by positivity
  have hrpow1 : (1 - x ^ 2) ^ (-((-(k : ℤ) : ℤ) : ℝ) / 2) = (1 - x ^ 2) ^ ((k : ℝ) / 2) := by
    congr 1; push_cast; ring
  have hrpow2 : (1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) * (1 - x ^ 2) ^ k =
      (1 - x ^ 2) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 - x ^ 2) k, ← Real.rpow_add hpos]
    congr 1; push_cast; ring
  rw [hrpow1, pow_add]
  calc
    (-1 : ℝ) ^ l * (-1 : ℝ) ^ k / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
        (1 - x ^ 2) ^ ((k : ℝ) / 2) * iteratedDeriv (l + k) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x
      = (-1 : ℝ) ^ l * (-1 : ℝ) ^ k / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
          ((1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) * (1 - x ^ 2) ^ k) *
          iteratedDeriv (l + k) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by
        rw [hrpow2]
    _ = (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
          (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
          (1 - x ^ 2) ^ (-((k : ℤ) : ℝ) / 2) *
          ((-1 : ℝ) ^ k * (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) *
            (1 - x ^ 2) ^ k *
            iteratedDeriv (l + k) (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x) := by
        field_simp [hfac1, hfac2, h2ne]

/-- Concrete evaluation $P_{1,\mathrm{printed}}^{(1)}(0) = -1$. -/
theorem printedAssocLegendre_one_one_zero : printedAssocLegendre 1 1 0 = -1 := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  rw [printedAssocLegendre_eq_assocLegendre_of_nonneg (by omega) (by omega) hx,
    Real.assocLegendre_one_one]
  norm_num

/-- Concrete evaluation $P_{1,\mathrm{printed}}^{(-1)}(0) = -1$. -/
theorem printedAssocLegendre_one_neg_one_zero : printedAssocLegendre 1 (-1) 0 = -1 := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  simpa using (printedAssocLegendre_neg_eq_self_of_nonneg (l := 1) (m := 1)
    (by omega) (by omega) hx).trans printedAssocLegendre_one_one_zero

/-- Genuine-carrier counterexample at $(l, m, x) = (1, 1, 0)$ showing that `printedAssocLegendre`
violates negative-order proportionality under all standing domain hypotheses. -/
theorem printedAssocLegendre_counterexample_eq_three :
    (0 : ℝ) ∈ Ioo (-1) 1 ∧ |(1 : ℤ)| ≤ (1 : ℕ) ∧
      printedAssocLegendre 1 (-1) 0 ≠
        (-1 : ℝ) ^ (1 : ℤ) *
          ((((1 : ℤ) - 1).toNat.factorial : ℝ) / (((1 : ℤ) + 1).toNat.factorial : ℝ)) *
          printedAssocLegendre 1 1 0 := by
  refine ⟨by simp, by norm_num, ?_⟩
  rw [printedAssocLegendre_one_neg_one_zero, printedAssocLegendre_one_one_zero]
  norm_num

/-- Throughout $(-1, 1)$, `printedAssocLegendre 1 (-1) x` equals $-2 \, P_1^{(-1)}(x)$. -/
theorem printedAssocLegendre_one_neg_one_eq_neg_two_mul {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    printedAssocLegendre 1 (-1) x = -2 * Real.assocLegendre 1 (-1) x := by
  have h1 : printedAssocLegendre 1 (-1) x = printedAssocLegendre 1 1 x :=
    printedAssocLegendre_neg_eq_self_of_nonneg (by omega) (by omega) hx
  rw [h1, printedAssocLegendre_eq_assocLegendre_of_nonneg (by omega) (by omega) hx,
    Real.assocLegendre_one_one, Real.assocLegendre_one_neg_one]
  ring

/-- Throughout $(-1, 1)$, `printedAssocLegendre 1 (-1)` differs from `Real.assocLegendre 1 (-1)`. -/
theorem printedAssocLegendre_one_neg_one_ne_assocLegendre {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    printedAssocLegendre 1 (-1) x ≠ Real.assocLegendre 1 (-1) x := by
  rw [printedAssocLegendre_one_neg_one_eq_neg_two_mul hx, Real.assocLegendre_one_neg_one]
  have hrpow : 0 < (1 - x ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (one_sub_sq_pos_of_mem_Ioo hx) _
  linarith

end Papers.arxiv_1404_5110
