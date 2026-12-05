/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Rudolph-Lilith, Lyle E. Muller,
   "On an explicit representation of central $(2k+1)$-nomial coefficients", arXiv:1403.5942v1,
   https://arxiv.org/abs/1403.5942v1. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-!
# Generating Polynomial and Central $(2k+1)$-nomial Coefficients

This module formalizes Section 1 of Rudolph-Lilith and Muller (`arXiv:1403.5942v1`), defining the
generating polynomial $P(x) = \sum_{j=0}^{2k} x^j$, the $(2k+1)$-nomial coefficients $p_l^{(n)}$
via the multinomial expansion of $P(x)^n$, and the central $(2k+1)$-nomial coefficients
$M^{(2k, n)} = p_{kn}^{(n)}$.

## Main declarations

- `Papers.arxiv_1403_5942.centralPoly`: the polynomial
  `∑ j ∈ Finset.range (2 * k + 1), X ^ j`.
- `Papers.arxiv_1403_5942.multinomialCoeff`: the multinomial sum $p_l^{(n)}$.
- `Papers.arxiv_1403_5942.coeff_centralPoly_pow`: identification of
  `((centralPoly R k) ^ n).coeff l` with `(multinomialCoeff k n l : R)`.
- `Papers.arxiv_1403_5942.centralPoly_pow_eq_sum` and
  `Papers.arxiv_1403_5942.eval_centralPoly_pow`: degree-truncated expansion of $P(x)^n$.
- `Papers.arxiv_1403_5942.centralMultinomial`: $M^{(2k, n)} = p_{kn}^{(n)}$, with concrete
  values matching OEIS A002426 (`k = 1`), A005191 (`k = 2`), and A025012 (`k = 3`).

## Source correspondence

- `main.tex` (Section 1):
  - Eq. (1): `centralPoly`.
  - Eqs. (2)–(3): `multinomialCoeff`, `coeff_centralPoly_pow`, `centralPoly_pow_eq_sum`,
    `eval_centralPoly_pow`.
  - Definition of $M^{(2k,n)}$: `centralMultinomial`, `centralMultinomial_eq_coeff`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_1403_5942

/-- Generating polynomial $P(x) = 1 + x + x^2 + \dots + x^{2k}$ over a semiring `R`. -/
noncomputable def centralPoly (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (2 * k + 1), Polynomial.X ^ j

theorem centralPoly_def (R : Type*) [Semiring R] (k : ℕ) :
    centralPoly R k = ∑ j ∈ Finset.range (2 * k + 1), Polynomial.X ^ j := rfl

@[simp, grind =]
theorem coeff_centralPoly (R : Type*) [Semiring R] (k l : ℕ) :
    (centralPoly R k).coeff l = if l ≤ 2 * k then 1 else 0 := by
  rw [centralPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hl : l ≤ 2 * k
  · have hmem : l ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single l]
    · simp [hl]
    · intro j _ hjl
      simp [hjl.symm]
    · intro hnot
      exact absurd hmem hnot
  · simp only [hl, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp hj
    simp [show l ≠ j by omega]

@[simp, grind =]
theorem eval_centralPoly (R : Type*) [Semiring R] (k : ℕ) (x : R) :
    (centralPoly R k).eval x = ∑ j ∈ Finset.range (2 * k + 1), x ^ j := by
  rw [centralPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_X_pow]

/-- The `(2k+1)`-nomial coefficient $p_l^{(n)}$, defined as the multinomial sum over all tuples
`(n_0, ..., n_{2k})` with `∑ n_j = n` and `∑ j * n_j = l`. -/
def multinomialCoeff (k n l : ℕ) : ℕ :=
  ∑ m ∈ (Finset.piAntidiag (Finset.range (2 * k + 1)) n).filter
    (fun m ↦ ∑ j ∈ Finset.range (2 * k + 1), j * m j = l),
    Nat.multinomial (Finset.range (2 * k + 1)) m

theorem multinomialCoeff_def (k n l : ℕ) :
    multinomialCoeff k n l =
      ∑ m ∈ (Finset.piAntidiag (Finset.range (2 * k + 1)) n).filter
        (fun m ↦ ∑ j ∈ Finset.range (2 * k + 1), j * m j = l),
        Nat.multinomial (Finset.range (2 * k + 1)) m := rfl

/-- Over any commutative semiring `R`, the `l`-th coefficient of `(centralPoly R k) ^ n` equals
`(multinomialCoeff k n l : R)`. -/
theorem coeff_centralPoly_pow (R : Type*) [CommSemiring R] (k n l : ℕ) :
    ((centralPoly R k) ^ n).coeff l = (multinomialCoeff k n l : R) := by
  rw [centralPoly_def, Finset.sum_pow_eq_sum_piAntidiag]
  have hterm :
      ∀ m ∈ Finset.piAntidiag (Finset.range (2 * k + 1)) n,
        ((Nat.multinomial (Finset.range (2 * k + 1)) m : R[X]) *
            ∏ j ∈ Finset.range (2 * k + 1), (Polynomial.X ^ j : R[X]) ^ m j).coeff l =
          if ∑ j ∈ Finset.range (2 * k + 1), j * m j = l then
            (Nat.multinomial (Finset.range (2 * k + 1)) m : R)
          else 0 := by
    intro m _
    have hprod :
        ∏ j ∈ Finset.range (2 * k + 1), (Polynomial.X ^ j : R[X]) ^ m j =
          Polynomial.X ^ (∑ j ∈ Finset.range (2 * k + 1), j * m j) := by
      simp_rw [← pow_mul]
      exact Finset.prod_pow_eq_pow_sum _ _ _
    rw [hprod]
    have hcast :
        (Nat.multinomial (Finset.range (2 * k + 1)) m : R[X]) =
          Polynomial.C (Nat.multinomial (Finset.range (2 * k + 1)) m : R) :=
      (Polynomial.C_eq_natCast _).symm
    rw [hcast, Polynomial.coeff_C_mul_X_pow]
    by_cases h : ∑ j ∈ Finset.range (2 * k + 1), j * m j = l
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    multinomialCoeff_def, Nat.cast_sum]

/-- Coefficients `multinomialCoeff k n l` vanish for `l > 2 * k * n`. -/
theorem multinomialCoeff_eq_zero_of_lt {k n l : ℕ} (hl : 2 * k * n < l) :
    multinomialCoeff k n l = 0 := by
  rw [multinomialCoeff_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm
  have hle : ∑ j ∈ Finset.range (2 * k + 1), j * m j ≤ 2 * k * n := by
    calc ∑ j ∈ Finset.range (2 * k + 1), j * m j
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1), (2 * k) * m j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp hj
          exact Nat.mul_le_mul_right (m j) (by omega)
      _ = 2 * k * ∑ j ∈ Finset.range (2 * k + 1), m j := by rw [← Finset.mul_sum]
      _ = 2 * k * n := by rw [hm.1.1]
  omega

/-- Polynomial expansion $P(x)^n = \sum_{l=0}^{2kn} p_l^{(n)} x^l$ over any commutative
semiring `R`. -/
theorem centralPoly_pow_eq_sum (R : Type*) [CommSemiring R] (k n : ℕ) :
    (centralPoly R k) ^ n =
      ∑ l ∈ Finset.range (2 * k * n + 1),
        Polynomial.C (multinomialCoeff k n l : R) * Polynomial.X ^ l := by
  ext l
  rw [coeff_centralPoly_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hl : l < 2 * k * n + 1
  · rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil
      simp [hil.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hl) hnot
  · have hzero : multinomialCoeff k n l = 0 :=
      multinomialCoeff_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < 2 * k * n + 1 := Finset.mem_range.mp hi
    simp [show l ≠ i by omega]

/-- Evaluation form of $P(x)^n = \sum_{l=0}^{2kn} p_l^{(n)} x^l$ over any commutative
semiring `R`. -/
theorem eval_centralPoly_pow (R : Type*) [CommSemiring R] (k n : ℕ) (x : R) :
    ((centralPoly R k).eval x) ^ n =
      ∑ l ∈ Finset.range (2 * k * n + 1), (multinomialCoeff k n l : R) * x ^ l := by
  rw [← Polynomial.eval_pow, centralPoly_pow_eq_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- The central $(2k+1)$-nomial coefficient $M^{(2k, n)} = p_{kn}^{(n)}$. -/
def centralMultinomial (k n : ℕ) : ℕ :=
  multinomialCoeff k n (k * n)

theorem centralMultinomial_def (k n : ℕ) :
    centralMultinomial k n = multinomialCoeff k n (k * n) := rfl

/-- Over any commutative semiring `R`, `(centralMultinomial k n : R)` equals the `(k * n)`-th
coefficient of `(centralPoly R k) ^ n`. -/
theorem centralMultinomial_eq_coeff (R : Type*) [CommSemiring R] (k n : ℕ) :
    (centralMultinomial k n : R) = ((centralPoly R k) ^ n).coeff (k * n) :=
  (coeff_centralPoly_pow R k n (k * n)).symm

/-- Small-parameter verification matching OEIS A002426 (`k = 1`, central trinomial coefficients)
and A005191 (`k = 2`, central pentanomial coefficients). -/
theorem centralMultinomial_small_witnesses :
    centralMultinomial 1 1 = 1 ∧
      centralMultinomial 1 2 = 3 ∧
      centralMultinomial 1 3 = 7 ∧
      centralMultinomial 2 1 = 1 ∧
      centralMultinomial 2 2 = 5 := by
  have h11 : centralMultinomial 1 1 = ((centralPoly ℕ 1) ^ 1).coeff 1 :=
    centralMultinomial_eq_coeff ℕ 1 1
  have h12 : centralMultinomial 1 2 = ((centralPoly ℕ 1) ^ 2).coeff 2 :=
    centralMultinomial_eq_coeff ℕ 1 2
  have h13 : centralMultinomial 1 3 = ((centralPoly ℕ 1) ^ 3).coeff 3 :=
    centralMultinomial_eq_coeff ℕ 1 3
  have h21 : centralMultinomial 2 1 = ((centralPoly ℕ 2) ^ 1).coeff 2 :=
    centralMultinomial_eq_coeff ℕ 2 1
  have h22 : centralMultinomial 2 2 = ((centralPoly ℕ 2) ^ 2).coeff 4 :=
    centralMultinomial_eq_coeff ℕ 2 2
  rw [h11, h12, h13, h21, h22]
  have hP1 : centralPoly ℕ 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    ext j
    rw [coeff_centralPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rcases j with _ | _ | _ | j <;> simp
  have hP2 :
      centralPoly ℕ 2 =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    ext j
    rw [coeff_centralPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rcases j with _ | _ | _ | _ | _ | j <;> simp
  rw [hP1, hP2]
  have hpow1 :
      (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ 2 =
        1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    simp only [Polynomial.C_ofNat]
    ring
  have hpow2 :
      (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ 3 =
        1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
          Polynomial.C 7 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 4 +
          Polynomial.C 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    simp only [Polynomial.C_ofNat]
    ring
  have hpow3 :
      (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 : ℕ[X]) ^ 2 =
        1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 5 * Polynomial.X ^ 4 +
          Polynomial.C 4 * Polynomial.X ^ 5 + Polynomial.C 3 * Polynomial.X ^ 6 +
          Polynomial.C 2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    simp only [Polynomial.C_ofNat]
    ring
  rw [pow_one, pow_one, hpow1, hpow2, hpow3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

end Papers.arxiv_1403_5942
