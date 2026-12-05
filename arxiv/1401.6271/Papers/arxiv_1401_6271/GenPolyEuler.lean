module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Roberto B. Corcino,
   "More Properties on Multi Poly-Euler Polynomials", arXiv:1401.6271 (v1),
   https://arxiv.org/abs/1401.6271, Boletin de la Sociedad Matematica Mexicana 21(2) (2015),
   149-162, doi:10.1007/s40590-015-0061-y. Original paper copyright (c) 2014 Hassan Jolany and
   Roberto B. Corcino, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1401_6271.PolylogSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Single-Index Poly-Euler Polynomials

This module formalizes Theorems 2.1–2.3, Corollaries 2.4–2.5, and the unlabelled Pochhammer,
higher-order Bernoulli, and higher-order Frobenius–Euler expansions from Section 2 of Hassan Jolany
and Roberto B. Corcino, *More Properties on Multi Poly-Euler Polynomials* (`arXiv:1401.6271v1`):

- Binomial expansion of `genPolyEuler k n x a b c` in terms of `genPolyEulerNum k i a b`.
- Rescaling relation between `genPolyEuler k n x a b c` and `polyEuler k n`.
- Differentiation (`HasDerivAt` and `deriv`) and Appell addition identities for `genPolyEuler`
  and `genPolyEulerTwo`.
- Higher-order Bernoulli polynomials `higherBernoulli` and higher-order Frobenius–Euler
  polynomials `higherFrobeniusEuler`, together with the Pochhammer, Bernoulli, and
  Frobenius–Euler expansion identities for `genPolyEulerTwo` (including a counterexample and
  repair for the spurious `1 / m!` factor in the rising-factorial identity).

## Main declarations

- `Papers.«arxiv-1401.6271».factorial_mul_coeff_mul`,
  `Papers.«arxiv-1401.6271».factorial_mul_coeff_mul_rescale_exp`,
  `Papers.«arxiv-1401.6271».factorial_mul_coeff_exp_sub_one_pow`: shared exponential generating
  series coefficient helpers.
- `Papers.«arxiv-1401.6271».genPolyEuler_eq_sum_genPolyEulerNum`: binomial expansion in terms of
  generalized poly-Euler numbers.
- `Papers.«arxiv-1401.6271».genPolyEulerSeries_eq_rescale_polyEulerSeries`,
  `Papers.«arxiv-1401.6271».genPolyEuler_eq_mul_polyEuler`: rescaling identity connecting
  `genPolyEuler` and `polyEuler`.
- `Papers.«arxiv-1401.6271».hasDerivAt_genPolyEuler`, `Papers.«arxiv-1401.6271».deriv_genPolyEuler`,
  `Papers.«arxiv-1401.6271».hasDerivAt_genPolyEulerTwo`,
  `Papers.«arxiv-1401.6271».deriv_genPolyEulerTwo`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwo_add`: derivative and Appell addition identities.
- `Papers.«arxiv-1401.6271».higherBernoulliSeries`, `Papers.«arxiv-1401.6271».higherBernoulli`,
  `Papers.«arxiv-1401.6271».higherFrobeniusEulerSeries`,
  `Papers.«arxiv-1401.6271».higherFrobeniusEuler`: higher-order Bernoulli and Frobenius–Euler
  polynomials.
- `Papers.«arxiv-1401.6271».genPolyEulerTwo_ascPochhammer_paper_counterexample`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwo_eq_sum_ascPochhammer`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwo_eq_sum_descPochhammer`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwo_eq_sum_higherBernoulli`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwo_eq_sum_higherFrobeniusEuler`: Pochhammer, higher-order
  Bernoulli, and higher-order Frobenius–Euler expansion identities.

## Source correspondence

Corresponds to Section 2 (Theorem 2.1 through line 213) of
`main.tex` (`arXiv:1401.6271v1`):
- Theorem 2.1 (Eq. (7)): `genPolyEuler_eq_sum_genPolyEulerNum`.
- Theorem 2.2 (Eq. (8)): `genPolyEulerSeries_eq_rescale_polyEulerSeries`,
  `genPolyEuler_eq_mul_polyEuler`.
- Theorem 2.3 (Eq. (9)): `hasDerivAt_genPolyEuler`, `deriv_genPolyEuler`.
- Corollary 2.4 (Eq. (10)): `hasDerivAt_genPolyEulerTwo`, `deriv_genPolyEulerTwo`.
- Corollary 2.5 (Eq. (11)): `genPolyEulerTwo_add`.
- Unlabelled identities (lines 207–213): `genPolyEulerTwo_ascPochhammer_paper_counterexample`,
  `genPolyEulerTwo_eq_sum_ascPochhammer`, `genPolyEulerTwo_eq_sum_descPochhammer`,
  `higherBernoulli`, `genPolyEulerTwo_eq_sum_higherBernoulli`, `higherFrobeniusEuler`,
  `genPolyEulerTwo_eq_sum_higherFrobeniusEuler`.

## Formalization notes

1. In the first unlabelled expansion identity (line 207), the paper includes a spurious `1 / m!`
   factor; since `(e^t - 1)^m / m! = ∑_{l ≥ m} {l, m} t^l / l!` already absorbs `1 / m!`, the
   identity fails at `k = 0, n = 3, x = 1, a = 1, b = e` (`5 / 2 ≠ -1 / 2`) and holds once
   `1 / m!` is omitted (`genPolyEulerTwo_eq_sum_ascPochhammer`).
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

/-! ### Shared Helpers for Exponential Generating Series -/

section Helpers

/-- Factorial-cleared coefficient of a product of two univariate exponential generating series. -/
theorem factorial_mul_coeff_mul (f g : ℝ⟦X⟧) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((i.factorial : ℝ) * PowerSeries.coeff i f) *
          (((n - i).factorial : ℝ) * PowerSeries.coeff (n - i) g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  rw [← hch]
  ring

/-- Factorial-cleared coefficient of `f * exp(y X)` in `ℝ⟦X⟧`. -/
theorem factorial_mul_coeff_mul_rescale_exp (f : ℝ⟦X⟧) (y : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (f * PowerSeries.rescale y (PowerSeries.exp ℝ)) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((i.factorial : ℝ) * PowerSeries.coeff i f) * y ^ (n - i) := by
  rw [factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have hfni : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hfni]

/-- Factorial-cleared coefficient of `(exp(X) - 1)^m` in terms of Stirling numbers of the second
kind. -/
theorem factorial_mul_coeff_exp_sub_one_pow (m l : ℕ) :
    (l.factorial : ℝ) * PowerSeries.coeff l ((PowerSeries.exp ℝ - 1) ^ m) =
      (m.factorial : ℝ) * (Nat.stirlingSecond l m : ℝ) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  simp only [Rat.cast_div, Rat.cast_natCast]
  have hfl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hfl]

private lemma constantCoeff_rescale_exp_add_rescale_exp (a b : ℝ) :
    PowerSeries.constantCoeff
      (PowerSeries.rescale a (PowerSeries.exp ℝ) +
        PowerSeries.rescale b (PowerSeries.exp ℝ)) = 2 := by
  rw [map_add, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_exp]
  norm_num

private lemma constantCoeff_one_add_rescale_exp (c : ℝ) :
    PowerSeries.constantCoeff (1 + PowerSeries.rescale c (PowerSeries.exp ℝ)) = 2 := by
  rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  norm_num

private lemma rescale_add_exp_inv_eq (a b : ℝ) :
    (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ =
      PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
        (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ)) ≠ 0 := by
    rw [constantCoeff_rescale_exp_add_rescale_exp]; norm_num
  have hc2 : PowerSeries.constantCoeff
      (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) ≠ 0 := by
    rw [constantCoeff_one_add_rescale_exp]; norm_num
  have hfac :
      PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) =
      PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) *
        (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) := by
    rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add]
    have hadd : -Real.log a + (Real.log a + Real.log b) = Real.log b := by ring
    rw [hadd]
  have hmul :
      (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
          (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ)) = 1 := by
    rw [hfac]
    calc
      (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
          (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) *
          (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) *
            (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)))
        = (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ)) *
            ((1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) *
              (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) := by
            ring
      _ = 1 := by
            have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.exp ℝ) = 1 := by
              rw [PowerSeries.rescale_zero]
              simp [PowerSeries.constantCoeff_exp]
            rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, h0,
              PowerSeries.mul_inv_cancel _ hc2, mul_one]
  exact (PowerSeries.inv_eq_iff_mul_eq_one hc1).mpr hmul

end Helpers

/-! ### Section 2 Identities: Binomial, Rescaling, Derivative, and Appell Addition -/

section SectionTwoIdentities

/-- **Binomial expansion in terms of generalized poly-Euler numbers**:
`E_n^{(k)}(x; a, b, c) = ∑_{i=0}^n C(n, i) (ln c)^{n - i} E_i^{(k)}(a, b) x^{n - i}`. -/
theorem genPolyEuler_eq_sum_genPolyEulerNum (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyEuler k n x a b c =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (Real.log c) ^ (n - i) * genPolyEulerNum k i a b * x ^ (n - i) := by
  have hser :
      genPolyEulerSeries k x a b c =
        genPolyEulerNumSeries k a b * PowerSeries.rescale (x * Real.log c) (PowerSeries.exp ℝ) := by
    rw [genPolyEulerSeries_def, genPolyEulerNumSeries_def]
    ring
  rw [genPolyEuler_def, hser, factorial_mul_coeff_mul_rescale_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genPolyEulerNum_def, mul_pow]
  ring

/-- Generating-series rescaling identity:
`genPolyEulerSeries k x a b c` equals `rescale (ln a + ln b)` applied to
`polyEulerSeries k ((x ln c + ln a) / (ln a + ln b))` whenever `Real.log a + Real.log b ≠ 0`. -/
theorem genPolyEulerSeries_eq_rescale_polyEulerSeries (k : ℤ) (x : ℝ) {a b c : ℝ}
    (hlog : Real.log a + Real.log b ≠ 0) :
    genPolyEulerSeries k x a b c =
      PowerSeries.rescale (Real.log a + Real.log b)
        (polyEulerSeries k ((x * Real.log c + Real.log a) / (Real.log a + Real.log b))) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  have hinv_res :
      PowerSeries.rescale L ((1 + PowerSeries.exp ℝ)⁻¹) =
        (1 + PowerSeries.rescale L (PowerSeries.exp ℝ))⁻¹ := by
    have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
    have hc2 : PowerSeries.constantCoeff (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) ≠ 0 := by
      rw [constantCoeff_one_add_rescale_exp]; norm_num
    have hmul :
        PowerSeries.rescale L ((1 + PowerSeries.exp ℝ)⁻¹) *
          (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) = 1 := by
      have hr : (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) =
          PowerSeries.rescale L (1 + PowerSeries.exp ℝ) := by simp
      rw [hr, ← map_mul, mul_comm, PowerSeries.mul_inv_cancel _ hc1, map_one]
    exact ((PowerSeries.inv_eq_iff_mul_eq_one hc2).mpr hmul).symm
  have hexp_res :
      PowerSeries.rescale L (PowerSeries.rescale α (PowerSeries.exp ℝ)) =
        PowerSeries.rescale (x * Real.log c) (PowerSeries.exp ℝ) *
          PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) := by
    rw [PowerSeries.rescale_rescale, PowerSeries.exp_mul_exp_eq_exp_add]
    have harg : α * L = x * Real.log c + Real.log a := div_mul_cancel₀ _ hlog
    rw [harg]
  rw [polyEulerSeries_def, map_mul, map_mul, map_mul, map_ofNat, formalPolylog_rescale,
    map_sub, map_one, PowerSeries.rescale_rescale, hexp_res, hinv_res, genPolyEulerSeries_def,
    rescale_add_exp_inv_eq]
  have hneg : (-1 : ℝ) * L = -L := by ring
  rw [hneg]
  ring

/-- **Rescaling relation**:
`E_n^{(k)}(x; a, b, c) = (ln a + ln b)^n E_n^{(k)}((x ln c + ln a) / (ln a + ln b))`
whenever `Real.log a + Real.log b ≠ 0`. -/
theorem genPolyEuler_eq_mul_polyEuler (k : ℤ) (n : ℕ) (x : ℝ) {a b c : ℝ}
    (hlog : Real.log a + Real.log b ≠ 0) :
    genPolyEuler k n x a b c =
      (Real.log a + Real.log b) ^ n *
        polyEuler k n ((x * Real.log c + Real.log a) / (Real.log a + Real.log b)) := by
  rw [genPolyEuler_def, genPolyEulerSeries_eq_rescale_polyEulerSeries k x hlog,
    PowerSeries.coeff_rescale, polyEuler_def]
  ring

/-- Derivative of `x ↦ E_{n+1}^{(k)}(x; a, b, c)`:
`HasDerivAt (fun x ↦ genPolyEuler k (n + 1) x a b c) ((n + 1) * ln c * E_n^{(k)}(x; a, b, c)) x`. -/
theorem hasDerivAt_genPolyEuler (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    HasDerivAt (fun t ↦ genPolyEuler k (n + 1) t a b c)
      (((n + 1 : ℝ) * Real.log c) * genPolyEuler k n x a b c) x := by
  have hfn :
      (fun t : ℝ ↦ genPolyEuler k (n + 1) t a b c) =
        fun t ↦ ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * (Real.log c) ^ (n + 1 - i) *
            genPolyEulerNum k i a b * t ^ (n + 1 - i) := by
    ext t; exact genPolyEuler_eq_sum_genPolyEulerNum k (n + 1) t a b c
  rw [hfn, genPolyEuler_eq_sum_genPolyEulerNum k n x a b c]
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * (Real.log c) ^ (n + 1 - i) *
            genPolyEulerNum k i a b * t ^ (n + 1 - i))
        (∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * (Real.log c) ^ (n + 1 - i) *
            genPolyEulerNum k i a b * (((n + 1 - i : ℕ) : ℝ) * x ^ (n + 1 - i - 1))) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_pow (n + 1 - i) x).const_mul _
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : n + 1 - i = (n - i) + 1 := by omega
  have hsub2 : n + 1 - i - 1 = n - i := by omega
  have hch : (n + 1).choose i * (n + 1 - i) = (n + 1) * n.choose i := by
    rw [← Nat.choose_mul_succ_eq n i]; ring
  have hchR : ((n + 1).choose i : ℝ) * ((n + 1 - i : ℕ) : ℝ) =
      (n + 1 : ℝ) * (n.choose i : ℝ) := by
    exact_mod_cast hch
  rw [hsub2, hsub1, pow_succ]
  calc
    ((n + 1).choose i : ℝ) * ((Real.log c) ^ (n - i) * Real.log c) * genPolyEulerNum k i a b *
        (((n - i + 1 : ℕ) : ℝ) * x ^ (n - i))
      = (((n + 1).choose i : ℝ) * ((n + 1 - i : ℕ) : ℝ)) *
          ((Real.log c) ^ (n - i) * Real.log c * genPolyEulerNum k i a b * x ^ (n - i)) := by
          rw [hsub1]; ring
    _ = ((n + 1 : ℝ) * (n.choose i : ℝ)) *
          ((Real.log c) ^ (n - i) * Real.log c * genPolyEulerNum k i a b * x ^ (n - i)) := by
          rw [hchR]
    _ = (n + 1 : ℝ) * Real.log c *
          ((n.choose i : ℝ) * (Real.log c) ^ (n - i) * genPolyEulerNum k i a b * x ^ (n - i)) := by
          ring

/-- Derivative of `x ↦ E_{n+1}^{(k)}(x; a, b, c)`:
`deriv (fun t ↦ genPolyEuler k (n + 1) t a b c) x = (n + 1) * ln c * genPolyEuler k n x a b c`.
-/
theorem deriv_genPolyEuler (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    deriv (fun t ↦ genPolyEuler k (n + 1) t a b c) x =
      ((n + 1 : ℝ) * Real.log c) * genPolyEuler k n x a b c :=
  (hasDerivAt_genPolyEuler k n x a b c).deriv

/-- Appell derivative property for `E_n^{(k)}(x; a, b)`:
`HasDerivAt (fun t ↦ genPolyEulerTwo k (n + 1) t a b) ((n + 1) * genPolyEulerTwo k n x a b) x`. -/
theorem hasDerivAt_genPolyEulerTwo (k : ℤ) (n : ℕ) (x a b : ℝ) :
    HasDerivAt (fun t ↦ genPolyEulerTwo k (n + 1) t a b)
      ((n + 1 : ℝ) * genPolyEulerTwo k n x a b) x := by
  have h := hasDerivAt_genPolyEuler k n x a b (Real.exp 1)
  simpa only [genPolyEulerTwo_def, Real.log_exp, mul_one] using h

/-- Appell derivative formula `d/dx E_{n+1}^{(k)}(x; a, b) = (n + 1) E_n^{(k)}(x; a, b)`. -/
theorem deriv_genPolyEulerTwo (k : ℤ) (n : ℕ) (x a b : ℝ) :
    deriv (fun t ↦ genPolyEulerTwo k (n + 1) t a b) x =
      (n + 1 : ℝ) * genPolyEulerTwo k n x a b :=
  (hasDerivAt_genPolyEulerTwo k n x a b).deriv

/-- Appell addition formula for `E_n^{(k)}(x; a, b)`:
`E_n^{(k)}(x + y; a, b) = ∑_{i=0}^n C(n, i) E_i^{(k)}(x; a, b) y^{n - i}`. -/
theorem genPolyEulerTwo_add (k : ℤ) (n : ℕ) (x y a b : ℝ) :
    genPolyEulerTwo k n (x + y) a b =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * genPolyEulerTwo k i x a b * y ^ (n - i) := by
  have hser :
      genPolyEulerTwoSeries k (x + y) a b =
        genPolyEulerTwoSeries k x a b * PowerSeries.rescale y (PowerSeries.exp ℝ) := by
    rw [genPolyEulerTwoSeries_eq, genPolyEulerTwoSeries_eq,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  rw [genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def, hser,
    factorial_mul_coeff_mul_rescale_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def]

end SectionTwoIdentities

/-! ### Higher-Order Bernoulli, Frobenius–Euler, and Pochhammer Expansions -/

section ExpansionIdentities

/-- Power series `(e^X - 1) / X = ∑_{n ≥ 0} X^n / (n + 1)!` in `ℝ⟦X⟧`. -/
noncomputable def expDivX : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1).factorial : ℝ)⁻¹

/-- Explicit defining formula for `PolyEuler.expDivX`. -/
theorem expDivX_def :
    expDivX = PowerSeries.mk fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ := by
  unfold expDivX; rfl

@[simp, grind =]
theorem coeff_expDivX (n : ℕ) :
    PowerSeries.coeff n expDivX = ((n + 1).factorial : ℝ)⁻¹ := by
  rw [expDivX_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_expDivX : PowerSeries.constantCoeff expDivX = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expDivX]
  simp

private lemma X_mul_expDivX : (PowerSeries.X : ℝ⟦X⟧) * expDivX = PowerSeries.exp ℝ - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_expDivX, map_sub, PowerSeries.coeff_exp,
      PowerSeries.coeff_one]
    simp

private lemma exp_sub_one_pow_eq_X_pow_mul_expDivX_pow (s : ℕ) :
    (PowerSeries.exp ℝ - 1) ^ s = (PowerSeries.X : ℝ⟦X⟧) ^ s * expDivX ^ s := by
  rw [← X_mul_expDivX, mul_pow]

private lemma coeff_expDivX_pow (s l : ℕ) :
    (l.factorial : ℝ) * PowerSeries.coeff l (expDivX ^ s) =
      (Nat.stirlingSecond (l + s) s : ℝ) / (((l + s).choose l : ℝ)) := by
  have h1 : PowerSeries.coeff l (expDivX ^ s) =
      PowerSeries.coeff (l + s) ((PowerSeries.exp ℝ - 1) ^ s) := by
    rw [exp_sub_one_pow_eq_X_pow_mul_expDivX_pow, add_comm l s,
      PowerSeries.coeff_X_pow_mul']
    simp
  rw [h1]
  have h2 := factorial_mul_coeff_exp_sub_one_pow s (l + s)
  have hfls : ((l + s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + s))
  have hfl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfs : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hch : (((l + s).choose l : ℝ)) * (l.factorial : ℝ) * (s.factorial : ℝ) =
      ((l + s).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l s)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hcoeff : PowerSeries.coeff (l + s) ((PowerSeries.exp ℝ - 1) ^ s) =
      (s.factorial : ℝ) * (Nat.stirlingSecond (l + s) s : ℝ) / ((l + s).factorial : ℝ) :=
    (eq_div_iff_mul_eq hfls).mpr (by rw [mul_comm, h2])
  rw [hcoeff, ← hch]
  field_simp [hfl, hfs]

/-- Exponential generating series `((X / (e^X - 1))^s) * e^{x X}` of the higher-order Bernoulli
polynomials `B_n^{(s)}(x)` of order `s : ℕ`. -/
noncomputable def higherBernoulliSeries (s : ℕ) (x : ℝ) : ℝ⟦X⟧ :=
  (expDivX⁻¹) ^ s * PowerSeries.rescale x (PowerSeries.exp ℝ)

/-- Explicit defining formula for `PolyEuler.higherBernoulliSeries`. -/
theorem higherBernoulliSeries_def (s : ℕ) (x : ℝ) :
    higherBernoulliSeries s x =
      (expDivX⁻¹) ^ s * PowerSeries.rescale x (PowerSeries.exp ℝ) := by
  unfold higherBernoulliSeries; rfl

/-- Higher-order Bernoulli polynomial `B_n^{(s)}(x)` of order `s : ℕ` and degree `n : ℕ`. -/
noncomputable def higherBernoulli (s n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (higherBernoulliSeries s x)

/-- Explicit defining formula for `PolyEuler.higherBernoulli`. -/
theorem higherBernoulli_def (s n : ℕ) (x : ℝ) :
    higherBernoulli s n x =
      (n.factorial : ℝ) * PowerSeries.coeff n (higherBernoulliSeries s x) := by
  unfold higherBernoulli; rfl

/-- Exponential generating series `(((1 - λ) / (e^X - λ))^s) * e^{x X}` of the higher-order
Frobenius–Euler polynomials `H_n^{(s)}(x; λ)` of order `s : ℕ`. -/
noncomputable def higherFrobeniusEulerSeries (s : ℕ) (lam x : ℝ) : ℝ⟦X⟧ :=
  (PowerSeries.C (1 - lam) * (PowerSeries.exp ℝ - PowerSeries.C lam)⁻¹) ^ s *
    PowerSeries.rescale x (PowerSeries.exp ℝ)

/-- Explicit defining formula for `PolyEuler.higherFrobeniusEulerSeries`. -/
theorem higherFrobeniusEulerSeries_def (s : ℕ) (lam x : ℝ) :
    higherFrobeniusEulerSeries s lam x =
      (PowerSeries.C (1 - lam) * (PowerSeries.exp ℝ - PowerSeries.C lam)⁻¹) ^ s *
        PowerSeries.rescale x (PowerSeries.exp ℝ) := by
  unfold higherFrobeniusEulerSeries; rfl

/-- Higher-order Frobenius–Euler polynomial `H_n^{(s)}(x; λ)` of order `s : ℕ` and degree
`n : ℕ`. -/
noncomputable def higherFrobeniusEuler (s n : ℕ) (x lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (higherFrobeniusEulerSeries s lam x)

/-- Explicit defining formula for `PolyEuler.higherFrobeniusEuler`. -/
theorem higherFrobeniusEuler_def (s n : ℕ) (x lam : ℝ) :
    higherFrobeniusEuler s n x lam =
      (n.factorial : ℝ) * PowerSeries.coeff n (higherFrobeniusEulerSeries s lam x) := by
  unfold higherFrobeniusEuler; rfl

/-- Benchmark: at order `s = 0`, `higherBernoulli 0 n x = x ^ n`. -/
@[simp]
theorem higherBernoulli_zero_left (n : ℕ) (x : ℝ) : higherBernoulli 0 n x = x ^ n := by
  rw [higherBernoulli_def, higherBernoulliSeries_def, pow_zero, one_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]

/-- Benchmark: at order `s = 0`, `higherFrobeniusEuler 0 n x lam = x ^ n`. -/
@[simp]
theorem higherFrobeniusEuler_zero_left (n : ℕ) (x lam : ℝ) :
    higherFrobeniusEuler 0 n x lam = x ^ n := by
  rw [higherFrobeniusEuler_def, higherFrobeniusEulerSeries_def, pow_zero, one_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]

/-- Counterexample to the spurious `1 / m!` factor in the rising-factorial expansion (line 207 of
`main.tex`): at `k = 0, n = 3, x = 1, a = 1, b = e`,
`E_3^{(0)}(1; 1, e) = 5 / 2`, whereas the formula with `1 / m!` evaluates to `-1 / 2`. -/
theorem genPolyEulerTwo_ascPochhammer_paper_counterexample :
    genPolyEulerTwo 0 3 1 1 (Real.exp 1) ≠
      ∑ m ∈ Finset.range 4, (m.factorial : ℝ)⁻¹ *
        ∑ l ∈ Finset.Icc m 3,
          (Nat.stirlingSecond l m : ℝ) * ((3 : ℕ).choose l : ℝ) *
            genPolyEulerTwo 0 (3 - l) (-(m : ℝ)) 1 (Real.exp 1) *
            (ascPochhammer ℝ m).eval 1 := by
  have hLHS : genPolyEulerTwo 0 3 1 1 (Real.exp 1) = 5 / 2 := by
    rw [genPolyEulerTwo_def, genPolyEuler_one_exp_exp, polyEuler_zero_three_one]
  have hval : ∀ (n : ℕ) (y : ℝ),
      genPolyEulerTwo 0 n y 1 (Real.exp 1) = polyEuler 0 n y := fun n y ↦ by
    rw [genPolyEulerTwo_def, genPolyEuler_one_exp_exp]
  have hRHS :
      (∑ m ∈ Finset.range 4, (m.factorial : ℝ)⁻¹ *
        ∑ l ∈ Finset.Icc m 3,
          (Nat.stirlingSecond l m : ℝ) * ((3 : ℕ).choose l : ℝ) *
            genPolyEulerTwo 0 (3 - l) (-(m : ℝ)) 1 (Real.exp 1) *
            (ascPochhammer ℝ m).eval 1) = -1 / 2 := by
    simp_rw [hval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hIcc0 : Finset.Icc 0 3 = {0, 1, 2, 3} := by decide
    have hIcc1 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hIcc2 : Finset.Icc 2 3 = {2, 3} := by decide
    have hIcc3 : Finset.Icc 3 3 = {3} := by decide
    rw [hIcc0, hIcc1, hIcc2, hIcc3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      ascPochhammer_eval_one, Nat.stirlingSecond, Nat.factorial, Nat.choose]
    norm_num [polyEuler_zero_right, polyEuler_zero_three, polyEuler_zero_two, polyEuler_zero_one]
  rw [hLHS, hRHS]
  norm_num

/-- **Repaired rising-factorial expansion** for `genPolyEulerTwo` (omitting the spurious `1 / m!`
factor on line 207):
`E_n^{(k)}(x; a, b) = ∑_{m=0}^n ∑_{l=m}^n {l, m} C(n, l) E_{n - l}^{(k)}(-m; a, b) (x)^{(m)}`. -/
theorem genPolyEulerTwo_eq_sum_ascPochhammer (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyEulerTwo k n x a b =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            genPolyEulerTwo k (n - l) (-(m : ℝ)) a b * (ascPochhammer ℝ m).eval x := by
  have hpow : ∀ p : ℕ, p ≤ n →
      x ^ p = ∑ m ∈ Finset.range (n + 1),
        (p.factorial : ℝ) *
          PowerSeries.coeff p ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m) *
          ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) := by
    intro p hpn
    have hst := congrArg (Polynomial.eval (-x)) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ p)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hst
    have hxp : x ^ p = (-1 : ℝ) ^ p * (-x) ^ p := by
      rw [← mul_pow]; ring_nf
    rw [hxp, hst, Finset.mul_sum]
    have hcoeff_neg : ∀ m : ℕ,
        PowerSeries.coeff p ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m) =
          (-1 : ℝ) ^ (p - m) * (m.factorial : ℝ) * (Nat.stirlingSecond p m : ℝ) /
            (p.factorial : ℝ) := by
      intro m
      have hfac :
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ) : ℝ⟦X⟧) =
            -(PowerSeries.rescale (-1) (PowerSeries.exp ℝ - 1)) := by
        simp [map_sub]
      rw [hfac, neg_pow]
      have hC :
          ((-1 : ℝ⟦X⟧) ^ m * (PowerSeries.rescale (-1) (PowerSeries.exp ℝ - 1)) ^ m) =
            PowerSeries.C ((-1 : ℝ) ^ m) *
              PowerSeries.rescale (-1) ((PowerSeries.exp ℝ - 1) ^ m) := by
        rw [← map_pow]
        have hC' : ((-1 : ℝ⟦X⟧) ^ m) = PowerSeries.C ((-1 : ℝ) ^ m) := by simp
        rw [hC']
      rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
      have hfp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have he : PowerSeries.coeff p ((PowerSeries.exp ℝ - 1) ^ m) =
          (m.factorial : ℝ) * (Nat.stirlingSecond p m : ℝ) / (p.factorial : ℝ) :=
        (eq_div_iff_mul_eq hfp).mpr (by rw [mul_comm, factorial_mul_coeff_exp_sub_one_pow])
      rw [he]
      by_cases hmp : m ≤ p
      · have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ p = (-1 : ℝ) ^ (p - m) := by
          rw [← pow_add]
          have heq : m + p = (p - m) + 2 * m := by omega
          rw [heq, pow_add, pow_mul]
          norm_num
        calc
          (-1 : ℝ) ^ m * ((-1 : ℝ) ^ p * ((m.factorial : ℝ) * (Nat.stirlingSecond p m : ℝ) /
              (p.factorial : ℝ)))
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ p) * (m.factorial : ℝ) *
                (Nat.stirlingSecond p m : ℝ) / (p.factorial : ℝ) := by ring
          _ = (-1 : ℝ) ^ (p - m) * (m.factorial : ℝ) * (Nat.stirlingSecond p m : ℝ) /
                (p.factorial : ℝ) := by rw [hpow2]
      · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hmp)]
        simp
    have hterm : ∀ m : ℕ,
        (-1 : ℝ) ^ p *
          (Polynomial.eval (-x) ((Nat.stirlingSecond p m : ℝ) • descPochhammer ℝ m)) =
          (p.factorial : ℝ) *
            PowerSeries.coeff p ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m) *
            ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) := by
      intro m
      rw [Polynomial.eval_smul, smul_eq_mul, hcoeff_neg m]
      have hasc := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-x) m
      rw [neg_neg] at hasc
      rw [hasc]
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      by_cases hmp : m ≤ p
      · have hpow3 : (-1 : ℝ) ^ (p - m) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ p := by
          rw [← pow_add, Nat.sub_add_cancel hmp]
        field_simp [hfm, hfp]
        rw [mul_assoc _ ((-1 : ℝ) ^ (p - m)) _, hpow3]
        ring
      · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hmp)]
        simp
    have hsum :
        (∑ i ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ p *
            Polynomial.eval (-x) ((Nat.stirlingSecond p i : ℝ) • descPochhammer ℝ i)) =
          ∑ m ∈ Finset.range (p + 1),
            (p.factorial : ℝ) *
              PowerSeries.coeff p ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m) *
              ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) :=
      Finset.sum_congr rfl fun m _ ↦ hterm m
    rw [hsum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hpn)) fun m _ hm ↦ ?_
    have hpm : p < m := by rw [Finset.mem_range] at hm; omega
    rw [hcoeff_neg m, Nat.stirlingSecond_eq_zero_of_lt hpm]
    simp
  have hbin : genPolyEulerTwo k n x a b =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * genPolyEulerTwo k i 0 a b * x ^ (n - i) := by
    simpa [zero_add] using genPolyEulerTwo_add k n 0 x a b
  rw [hbin]
  have hsub :
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * genPolyEulerTwo k i 0 a b * x ^ (n - i) =
        ∑ m ∈ Finset.range (n + 1), ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) *
          ((n.factorial : ℝ) * PowerSeries.coeff n
            (genPolyEulerTwoSeries k 0 a b *
              (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m)) := by
    have hterm :
        ∀ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * genPolyEulerTwo k i 0 a b * x ^ (n - i) =
            ∑ m ∈ Finset.range (n + 1),
              ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) *
                ((n.choose i : ℝ) * genPolyEulerTwo k i 0 a b *
                  (((n - i).factorial : ℝ) * PowerSeries.coeff (n - i)
                    ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m))) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hpow (n - i) (Nat.sub_le n i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, factorial_mul_coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hprod :
      genPolyEulerTwoSeries k 0 a b * (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m =
        genPolyEulerTwoSeries k (-(m : ℝ)) a b * (PowerSeries.exp ℝ - 1) ^ m := by
    have h1 : (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ) : ℝ⟦X⟧) =
        (PowerSeries.exp ℝ - 1) * PowerSeries.rescale (-1) (PowerSeries.exp ℝ) := by
      have hexp : PowerSeries.exp ℝ * PowerSeries.rescale (-1) (PowerSeries.exp ℝ) = 1 := by
        simpa [PowerSeries.rescale_one] using PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 (-1)
      calc
        (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ) : ℝ⟦X⟧)
          = PowerSeries.exp ℝ * PowerSeries.rescale (-1) (PowerSeries.exp ℝ) -
              PowerSeries.rescale (-1) (PowerSeries.exp ℝ) := by rw [hexp]
        _ = (PowerSeries.exp ℝ - 1) * PowerSeries.rescale (-1) (PowerSeries.exp ℝ) := by ring
    have hpowm :
        (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) ^ m =
          PowerSeries.rescale (-(m : ℝ)) (PowerSeries.exp ℝ) := by
      rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
      simp
    have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.exp ℝ) = 1 := by
      rw [PowerSeries.rescale_zero]
      simp [PowerSeries.constantCoeff_exp]
    rw [h1, mul_pow, hpowm, genPolyEulerTwoSeries_eq, genPolyEulerTwoSeries_eq, h0, mul_one]
    ring
  rw [hprod, factorial_mul_coeff_mul]
  have hswap :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((i.factorial : ℝ) *
          PowerSeries.coeff i (genPolyEulerTwoSeries k (-(m : ℝ)) a b)) *
          (((n - i).factorial : ℝ) * PowerSeries.coeff (n - i) ((PowerSeries.exp ℝ - 1) ^ m))) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) *
          (((n - l).factorial : ℝ) *
            PowerSeries.coeff (n - l) (genPolyEulerTwoSeries k (-(m : ℝ)) a b)) *
          ((l.factorial : ℝ) * PowerSeries.coeff l ((PowerSeries.exp ℝ - 1) ^ m)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hln, Nat.choose_symm hln]
  rw [hswap, Finset.mul_sum]
  have hsub_range : Finset.Icc m n ⊆ Finset.range (n + 1) := fun l hl ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
  symm
  refine Finset.sum_subset_zero_on_sdiff hsub_range ?_ ?_
  · intro l hl
    have hlt : l < m := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hl
      omega
    rw [factorial_mul_coeff_exp_sub_one_pow m l, Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp
  · intro l _
    rw [factorial_mul_coeff_exp_sub_one_pow m l, genPolyEulerTwo_def, genPolyEuler_def,
      ← genPolyEulerTwoSeries_def]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfm]

/-- **Falling-factorial expansion** for `genPolyEulerTwo` (line 208 of
`main.tex`):
`E_n^{(k)}(x; a, b) = ∑_{m=0}^n ∑_{l=m}^n {l, m} C(n, l) E_{n - l}^{(k)}(0; a, b) (x)_m`. -/
theorem genPolyEulerTwo_eq_sum_descPochhammer (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyEulerTwo k n x a b =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            genPolyEulerTwo k (n - l) 0 a b * (descPochhammer ℝ m).eval x := by
  have hadd : genPolyEulerTwo k n x a b =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * genPolyEulerTwo k (n - l) 0 a b * x ^ l := by
    have h0 := genPolyEulerTwo_add k n 0 x a b
    rw [zero_add, ← Finset.sum_range_reflect] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hln, Nat.choose_symm hln]
  rw [hadd]
  have hxp : ∀ l : ℕ, l ≤ n →
      x ^ l = ∑ m ∈ Finset.range (n + 1),
        (Nat.stirlingSecond l m : ℝ) * (descPochhammer ℝ m).eval x := by
    intro l hln
    have hst := congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ l)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hst
    rw [hst]
    have hsum :
        (∑ m ∈ Finset.range (l + 1),
          Polynomial.eval x ((Nat.stirlingSecond l m : ℝ) • descPochhammer ℝ m)) =
          ∑ m ∈ Finset.range (l + 1),
            (Nat.stirlingSecond l m : ℝ) * (descPochhammer ℝ m).eval x :=
      Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.eval_smul, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun m _ hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hcalc :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * genPolyEulerTwo k (n - l) 0 a b * x ^ l =
        ∑ m ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n + 1),
            (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
              genPolyEulerTwo k (n - l) 0 a b * (descPochhammer ℝ m).eval x := by
    have hsub :
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * genPolyEulerTwo k (n - l) 0 a b * x ^ l =
          ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * genPolyEulerTwo k (n - l) 0 a b *
            ∑ m ∈ Finset.range (n + 1),
              (Nat.stirlingSecond l m : ℝ) * (descPochhammer ℝ m).eval x := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hxp l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    rw [hsub]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcalc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2))
    (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : l < m := by
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hl; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]

/-- **Higher-order Bernoulli expansion** for `genPolyEulerTwo` (line 209 of
`main.tex`):
`E_n^{(k)}(x; a, b)` equals
`∑_{m=0}^n C(n, m) ∑_{l=0}^{n-m} (C(n-m, l) / C(l+s, l)) {l+s, s} E_{n-m-l}^{(k)}(0; a, b)`
times `B_m^{(s)}(x)`.
-/
theorem genPolyEulerTwo_eq_sum_higherBernoulli (k : ℤ) (n s : ℕ) (x a b : ℝ) :
    genPolyEulerTwo k n x a b =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          (∑ l ∈ Finset.range (n - m + 1),
            ((n - m).choose l : ℝ) / ((l + s).choose l : ℝ) *
              (Nat.stirlingSecond (l + s) s : ℝ) *
              genPolyEulerTwo k (n - m - l) 0 a b) *
          higherBernoulli s m x := by
  have hunit : expDivX * expDivX⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel expDivX (by rw [constantCoeff_expDivX]; norm_num)
  have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.rescale_zero]
    simp [PowerSeries.constantCoeff_exp]
  have hser :
      genPolyEulerTwoSeries k x a b =
        (genPolyEulerTwoSeries k 0 a b * expDivX ^ s) * higherBernoulliSeries s x := by
    rw [higherBernoulliSeries_def, genPolyEulerTwoSeries_eq, genPolyEulerTwoSeries_eq, h0, mul_one]
    calc
      2 * formalPolylog k
            (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
          PowerSeries.rescale x (PowerSeries.exp ℝ) *
          (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
            PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹
        = (2 * formalPolylog k
              (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
            (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
              PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) *
            ((expDivX * expDivX⁻¹) ^ s) * PowerSeries.rescale x (PowerSeries.exp ℝ) := by
            rw [hunit, one_pow, mul_one]; ring
      _ = _ := by rw [mul_pow]; ring
  rw [genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def, hser,
    factorial_mul_coeff_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hmn, Nat.choose_symm hmn,
    ← higherBernoulli_def, factorial_mul_coeff_mul]
  have hinner :
      (∑ i ∈ Finset.range (n - m + 1),
        ((n - m).choose i : ℝ) *
          ((i.factorial : ℝ) * PowerSeries.coeff i (genPolyEulerTwoSeries k 0 a b)) *
          (((n - m - i).factorial : ℝ) * PowerSeries.coeff (n - m - i) (expDivX ^ s))) =
      ∑ l ∈ Finset.range (n - m + 1),
        ((n - m).choose l : ℝ) / ((l + s).choose l : ℝ) *
          (Nat.stirlingSecond (l + s) s : ℝ) *
          genPolyEulerTwo k (n - m - l) 0 a b := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlmn : l ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hlmn, Nat.choose_symm hlmn,
      coeff_expDivX_pow, genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def]
    ring
  rw [hinner]

/-- **Higher-order Frobenius–Euler expansion** for `genPolyEulerTwo` (line 210 of
`main.tex`), for any `λ ≠ 1`:
`E_n^{(k)}(x; a, b)` equals
`∑_{m=0}^n (C(n, m) / (1 - λ)^s) ∑_{j=0}^s C(s, j) (-λ)^{s - j} E_{n - m}^{(k)}(j; a, b)`
times `H_m^{(s)}(x; λ)`.
-/
theorem genPolyEulerTwo_eq_sum_higherFrobeniusEuler (k : ℤ) (n s : ℕ) (x a b lam : ℝ)
    (hlam : lam ≠ 1) :
    genPolyEulerTwo k n x a b =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℝ) / (1 - lam) ^ s) *
          (∑ j ∈ Finset.range (s + 1),
            (s.choose j : ℝ) * (-lam) ^ (s - j) * genPolyEulerTwo k (n - m) j a b) *
          higherFrobeniusEuler s m x lam := by
  have hc : PowerSeries.constantCoeff (PowerSeries.exp ℝ - PowerSeries.C lam) ≠ 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_C]
    exact sub_ne_zero.mpr (Ne.symm hlam)
  have hinv : (PowerSeries.exp ℝ - PowerSeries.C lam) *
      (PowerSeries.exp ℝ - PowerSeries.C lam)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hc
  have h1lam : (1 - lam) ^ s ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr (Ne.symm hlam))
  have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.rescale_zero]
    simp [PowerSeries.constantCoeff_exp]
  have hser :
      PowerSeries.C ((1 - lam) ^ s) * genPolyEulerTwoSeries k x a b =
        (genPolyEulerTwoSeries k 0 a b * (PowerSeries.exp ℝ - PowerSeries.C lam) ^ s) *
          higherFrobeniusEulerSeries s lam x := by
    rw [higherFrobeniusEulerSeries_def, genPolyEulerTwoSeries_eq, genPolyEulerTwoSeries_eq,
      h0, mul_one]
    have hpow :
        (PowerSeries.exp ℝ - PowerSeries.C lam) ^ s *
          (PowerSeries.C (1 - lam) * (PowerSeries.exp ℝ - PowerSeries.C lam)⁻¹) ^ s =
          PowerSeries.C ((1 - lam) ^ s) := by
      rw [mul_pow, ← mul_assoc, mul_comm _ (PowerSeries.C (1 - lam) ^ s), mul_assoc, ← mul_pow,
        hinv, one_pow, mul_one, ← map_pow]
    calc
      PowerSeries.C ((1 - lam) ^ s) *
          (2 * formalPolylog k
                (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
              PowerSeries.rescale x (PowerSeries.exp ℝ) *
              (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
                PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹)
        = (2 * formalPolylog k
                (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
              (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
                PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) *
            ((PowerSeries.exp ℝ - PowerSeries.C lam) ^ s *
              (PowerSeries.C (1 - lam) * (PowerSeries.exp ℝ - PowerSeries.C lam)⁻¹) ^ s) *
            PowerSeries.rescale x (PowerSeries.exp ℝ) := by rw [hpow]; ring
      _ = _ := by ring
  have hcomb :
      genPolyEulerTwoSeries k 0 a b * (PowerSeries.exp ℝ - PowerSeries.C lam) ^ s =
        ∑ j ∈ Finset.range (s + 1),
          PowerSeries.C ((s.choose j : ℝ) * (-lam) ^ (s - j)) *
            genPolyEulerTwoSeries k (j : ℝ) a b := by
    have hbin : (PowerSeries.exp ℝ - PowerSeries.C lam) ^ s =
        ∑ j ∈ Finset.range (s + 1),
          PowerSeries.C ((s.choose j : ℝ) * (-lam) ^ (s - j)) *
            PowerSeries.rescale (j : ℝ) (PowerSeries.exp ℝ) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.exp_pow_eq_rescale_exp, ← map_neg, ← map_pow]
      have hC : (s.choose j : ℝ⟦X⟧) = PowerSeries.C (s.choose j : ℝ) := by simp
      rw [hC, map_mul]
      ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [genPolyEulerTwoSeries_eq, genPolyEulerTwoSeries_eq, h0, mul_one]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_C_mul] at hcoeff
  have hLHS : genPolyEulerTwo k n x a b =
      ((1 - lam) ^ s)⁻¹ *
        ((n.factorial : ℝ) *
          PowerSeries.coeff n
            ((genPolyEulerTwoSeries k 0 a b * (PowerSeries.exp ℝ - PowerSeries.C lam) ^ s) *
              higherFrobeniusEulerSeries s lam x)) := by
    rw [← hcoeff, genPolyEulerTwo_def, genPolyEuler_def, ← genPolyEulerTwoSeries_def]
    field_simp [h1lam]
  rw [hLHS, factorial_mul_coeff_mul, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hmn, Nat.choose_symm hmn,
    ← higherFrobeniusEuler_def, hcomb, map_sum, Finset.mul_sum]
  have hsum_j :
      (∑ j ∈ Finset.range (s + 1),
        ((n - m).factorial : ℝ) *
          PowerSeries.coeff (n - m)
            (PowerSeries.C ((s.choose j : ℝ) * (-lam) ^ (s - j)) *
              genPolyEulerTwoSeries k (j : ℝ) a b)) =
      ∑ j ∈ Finset.range (s + 1),
        (s.choose j : ℝ) * (-lam) ^ (s - j) * genPolyEulerTwo k (n - m) j a b := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, genPolyEulerTwo_def, genPolyEuler_def,
      ← genPolyEulerTwoSeries_def]
    ring
  rw [hsum_j]
  ring

end ExpansionIdentities

end Papers.arxiv_1401_6271
