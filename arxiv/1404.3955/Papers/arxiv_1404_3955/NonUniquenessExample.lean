/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, Kevin Walker, "The centre
   of the extended Haagerup subfactor has 22 simple objects", arXiv:1404.3955 (v1),
   https://arxiv.org/abs/1404.3955. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1404_3955.AlgebraicDecomposition
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The concluding non-uniqueness example `bwd1v4v1duals1v1`

The last paragraph of Section 3 of Morrison and Walker (arXiv:1404.3955v1) observes that the
method of algebraic decompositions often does not produce a unique answer, and gives as a simple
example the pair of principal graphs `(bwd1v4v1duals1v1, bwd1v4v1duals1v1)`. For this example

* the matrix of dimensions of annular Hom spaces is
  `bwdM = [[2, 4, 2, 4], [4, 18, 4, 18], [2, 4, 2, 4], [4, 18, 4, 18]]`,
* the two dimension vectors are `bwdV 0 = (1, 2 + √5, 0, 0)` and `bwdV 1 = (0, 0, 1, 2 + √5)`,
* the global dimension is `bwdD = 10 + 4√5`.

## Main results

* `bwd_nonunique_algDecomps`: the seven matrices `bwdSol4a`, `bwdSol4b`, `bwdSol6`, `bwdSol7`,
  `bwdSol9`, `bwdSol10`, `bwdSol12`, with 4, 4, 6, 7, 9, 10 and 12 columns, are algebraic
  decompositions of `(bwdM, bwdV, bwdD)`.
* `bwdSol4a_not_perm_bwdSol4b`: the two decompositions with 4 columns do not differ by a
  permutation of columns.
* `bwd_algDecomp_complete`: every algebraic decomposition whose columns are in reverse
  lexicographic order is one of these seven.

## Comparison with the paper

The paper states that there are "four different compatible combinatorial induction functors, with
either 4, 6, 7, or 12 simple objects in the centre". With the definition of algebraic
decomposition given in Section 2 the complete list is slightly longer: there are exactly seven
decompositions up to permutation of columns, with 4, 4, 6, 7, 9, 10 and 12 columns. This agrees
with the output of the notebook `Decompositions.nb` distributed with the paper, and the four
sizes named in the paper all occur, so the point of the paragraph (the answer is not unique) is
unaffected. Only `bwdSol4a` contains the column `(1, 0, 1, 0)` that the tensor unit of the centre
would contribute.

## Outline of the proofs

Every column that occurs has the form `(r₀, r₁, r₀, r₁)`, and both dimension vectors pair it to
`x = r₀ + r₁ (2 + √5)`. The first part of the file is arithmetic in `ℤ[√5]`: for integers `u`
and `v ≠ 0` the minimal polynomial of `u + v√5` is `X² - 2u X + (u² - 5v²)`, so `u + v√5` is an
Ostrik d-number exactly when its norm `u² - 5v²` divides the square of its trace `2u`; and `x`
divides `10 + 4√5` as soon as `x * q = 10 + 4√5` for some `q = a + b (1 + √5)/2` with `a` and
`b` integers. A table of seven such quotients (`bwdColTable`) then shows that the seven column
types `(r₀, r₁) = (1, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (1, 4)` are admissible, which
gives `bwd_nonunique_algDecomps`.

For completeness, let `A` be an algebraic decomposition in reverse lexicographic order.

Rows are numbered from 1 in this outline and from 0 in the Lean statements.

1. Rows 3 and 4 of `A` equal rows 1 and 2, because `‖row₁ - row₃‖² = M₁₁ - 2 M₁₃ + M₃₃ = 0`
   and likewise for rows 2 and 4 (`IsDecomposition.row_eq`).
2. Row 1 has squared norm 2 and is weakly decreasing, so it is `(1, 1, 0, …, 0)`
   (`bwd_row_zero`).
3. Writing `a, b` for the first two entries of row 2, the inner product of rows 1 and 2 gives
   `a + b = 4`, and the ordering gives `b ≤ a`.
4. Every later column is `(0, c, 0, c)` with `c (2 + √5)` dividing `10 + 4√5 = (2 + √5) * 2√5`;
   then `c² ∣ 20`, so `c` is 1 or 2 (`eq_one_or_two_of_algIntDvd_bwdD`). By the ordering the
   entries 2 come first; let `k` be their number.
5. The squared norm of row 2 is `a² + b² + 4k + (m - 2 - k) = 18`. Together with step 3 this
   leaves exactly seven possibilities for `(a, b, k, m)` (`bwd_normal_form`).
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix Polynomial Finset

/-! ### The data of the example -/

/-- `√5` as a complex number. -/
noncomputable def sqrt5C : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)

/-- The 4-by-4 matrix of dimensions of annular Hom spaces for the principal graph pair
`(bwd1v4v1duals1v1, bwd1v4v1duals1v1)`. -/
@[expose]
def bwdM : Matrix (Fin 4) (Fin 4) ℕ :=
  !![2, 4, 2, 4;
     4, 18, 4, 18;
     2, 4, 2, 4;
     4, 18, 4, 18]

/-- The global dimension `D = 10 + 4√5 = 1 + (2 + √5)²` of `bwd1v4v1duals1v1`. -/
noncomputable def bwdD : ℂ := 10 + 4 * sqrt5C

/-- The two dimension vectors `v₀ = (1, 2 + √5, 0, 0)` and `v₁ = (0, 0, 1, 2 + √5)`, padded with
zeros. -/
noncomputable def bwdV : Fin 2 → Fin 4 → ℂ :=
  ![![1, 2 + sqrt5C, 0, 0],
    ![0, 0, 1, 2 + sqrt5C]]

/-! ### Arithmetic in `ℤ[√5]` -/

/-- The defining relation `(√5)² = 5`. -/
lemma sqrt5C_sq : sqrt5C ^ 2 = 5 := by
  rw [sqrt5C, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `√5` is irrational. -/
lemma sqrt5C_not_rat (q : ℚ) : (q : ℂ) ≠ sqrt5C := by
  intro h
  have h5 : Irrational (Real.sqrt 5) := by simpa using Nat.prime_five.irrational_sqrt
  exact h5 ⟨q, Complex.ofReal_injective (by simpa [sqrt5C] using h)⟩

/-- `sqrt5_ring c` proves an identity in `ℂ` between polynomials in `sqrt5C` that holds modulo
the relation `sqrt5C ^ 2 = 5`, where `c` is the multiple of `sqrt5C ^ 2 - 5` to be subtracted. -/
local macro "sqrt5_ring " c:term : tactic =>
  `(tactic| (push_cast; linear_combination ($c) * sqrt5C_sq))

/-- `sqrt5_ring c from e` is `sqrt5_ring c` using in addition the linear combination `e` of
hypotheses. -/
local macro "sqrt5_ring " c:term " from " e:term : tactic =>
  `(tactic| (push_cast; linear_combination ($e) + ($c) * sqrt5C_sq))

/-- The ring `ℤ[(1 + √5)/2]` consists of algebraic integers. -/
private lemma isIntegral_add_mul_golden (a b : ℤ) :
    IsIntegral ℤ ((a : ℂ) + b * ((1 + sqrt5C) / 2)) := by
  have hφ : IsIntegral ℤ ((1 + sqrt5C) / 2) := by
    refine ⟨X ^ 2 - X - 1, by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    sqrt5_ring (1 / 4 : ℂ)
  exact (isIntegral_intCast a).add ((isIntegral_intCast b).mul hφ)

/-- The elements `u + v√5` with `u`, `v` integers are algebraic integers. -/
private lemma isIntegral_add_mul_sqrt5 (u v : ℤ) : IsIntegral ℤ ((u : ℂ) + v * sqrt5C) := by
  have h := isIntegral_add_mul_golden (u - v) (2 * v)
  have heq : (((u - v : ℤ) : ℂ) + (2 * v : ℤ) * ((1 + sqrt5C) / 2)) = u + v * sqrt5C := by
    push_cast; ring
  rwa [heq] at h

/-- For integers `u` and `v ≠ 0`, the minimal polynomial of `u + v√5` over `ℤ` is
`X² - 2u X + (u² - 5v²)`: this monic polynomial vanishes at `u + v√5`, and `u + v√5` is not an
integer because `√5` is irrational. -/
private lemma minpoly_add_mul_sqrt5 (u v : ℤ) (hv : v ≠ 0) :
    minpoly ℤ ((u : ℂ) + v * sqrt5C) = X ^ 2 + C (-2 * u) * X + C (u ^ 2 - 5 * v ^ 2) := by
  have hmonic : (X ^ 2 + C (-2 * u) * X + C (u ^ 2 - 5 * v ^ 2) : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + C (-2 * u) * X + C (u ^ 2 - 5 * v ^ 2) : ℤ[X]).natDegree = 2 := by
    compute_degree!
  have hroot : aeval ((u : ℂ) + v * sqrt5C)
      (X ^ 2 + C (-2 * u) * X + C (u ^ 2 - 5 * v ^ 2) : ℤ[X]) = 0 := by
    simp only [aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast]
    sqrt5_ring (v : ℂ) ^ 2
  have hx : IsIntegral ℤ ((u : ℂ) + v * sqrt5C) := isIntegral_add_mul_sqrt5 u v
  have hirr : (u : ℂ) + v * sqrt5C ∉ (algebraMap ℤ ℂ).range := by
    rintro ⟨n, hn⟩
    have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hv
    refine sqrt5C_not_rat ((n - u) / v) ?_
    rw [eq_intCast] at hn
    push_cast
    rw [div_eq_iff hv']
    linear_combination hn
  have h2 : 2 ≤ (minpoly ℤ ((u : ℂ) + v * sqrt5C)).natDegree :=
    (minpoly.two_le_natDegree_iff hx).mpr hirr
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx) hmonic
    (minpoly.isIntegrallyClosed_dvd hx hroot) (hdeg.trans_le h2)).symm

/-- For integers `u` and `v ≠ 0`, the number `u + v√5` is an Ostrik d-number if and only if its
norm `u² - 5v²` divides the square of its trace `2u`. -/
private lemma isOstrikDNumber_add_mul_sqrt5_iff (u v : ℤ) (hv : v ≠ 0) :
    IsOstrikDNumber ((u : ℂ) + v * sqrt5C) ↔ (u ^ 2 - 5 * v ^ 2) ∣ (2 * u) ^ 2 := by
  rw [isOstrikDNumber_iff_of_quadratic (minpoly_add_mul_sqrt5 u v hv)
    (isIntegral_add_mul_sqrt5 u v), show (-2 * u) ^ 2 = (2 * u) ^ 2 by ring]

/-- The norm-divides-trace-squared criterion is sufficient also when `v = 0`, since every integer
is an Ostrik d-number. -/
private lemma isOstrikDNumber_add_mul_sqrt5 {u v : ℤ} (h : (u ^ 2 - 5 * v ^ 2) ∣ (2 * u) ^ 2) :
    IsOstrikDNumber ((u : ℂ) + v * sqrt5C) := by
  obtain rfl | hv := eq_or_ne v 0
  · simpa using isOstrikDNumber_intCast (K := ℂ) u
  · exact (isOstrikDNumber_add_mul_sqrt5_iff u v hv).mpr h

/-- Division in the ring of integers of `ℚ(√5)`: if `(u + v√5) * (a + b (1 + √5)/2) = 10 + 4√5`,
expressed as two identities between integers by comparing the coefficients of `1` and `√5`, then
`u + v√5` divides `10 + 4√5` as an algebraic integer. -/
private lemma algIntDvd_bwdD {u v a b : ℤ} (h₁ : u * (2 * a + b) + 5 * v * b = 20)
    (h₂ : u * b + v * (2 * a + b) = 8) : AlgIntDvd ((u : ℂ) + v * sqrt5C) bwdD := by
  refine (algIntDvd_iff _ _).mpr
    ⟨isIntegral_add_mul_sqrt5 u v, _, isIntegral_add_mul_golden a b, ?_⟩
  have h₁' : (u : ℂ) * (2 * a + b) + 5 * v * b = 20 := by exact_mod_cast h₁
  have h₂' : (u : ℂ) * b + v * (2 * a + b) = 8 := by exact_mod_cast h₂
  rw [bwdD]
  sqrt5_ring (v * b / 2 : ℂ) from h₁' / 2 + sqrt5C * h₂' / 2

/-- An algebraic integer that is a ratio of integers is an integer: if `n * q = m` with `n`, `m`
integers and `q` an algebraic integer, then `n` divides `m`. -/
private lemma int_dvd_of_mul_isIntegral_eq {n m : ℤ} {q : ℂ} (hq : IsIntegral ℤ q)
    (h : (n : ℂ) * q = m) : n ∣ m := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [Int.cast_zero, zero_mul] at h
    exact ⟨0, by simpa using h.symm⟩
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hq' : q = algebraMap ℚ ℂ (m / n) := by
    rw [eq_ratCast]
    push_cast
    rw [eq_div_iff hn']
    linear_combination h
  rw [hq', isIntegral_algebraMap_iff] at hq
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  refine ⟨z, ?_⟩
  have hn'' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [eq_intCast, eq_div_iff hn''] at hz
  exact_mod_cast (mul_comm _ _).trans hz |>.symm

/-- If `c (2 + √5)` divides `10 + 4√5 = (2 + √5) * 2√5` as an algebraic integer, then `c` is 1
or 2. Indeed the quotient `q` satisfies `c * q = 2√5`, so `c² * q² = 20` and `c² ∣ 20`. -/
private lemma eq_one_or_two_of_algIntDvd_bwdD {c : ℕ}
    (h : AlgIntDvd ((c : ℂ) * (2 + sqrt5C)) bwdD) : c = 1 ∨ c = 2 := by
  obtain ⟨-, q, hq, hmul⟩ := (algIntDvd_iff _ _).mp h
  rw [bwdD] at hmul
  have hcq : (c : ℂ) * q = 2 * sqrt5C := by
    sqrt5_ring (4 - c * q : ℂ) from (sqrt5C - 2) * hmul
  have hsq : (((c : ℤ) ^ 2 : ℤ) : ℂ) * q ^ 2 = (20 : ℤ) := by
    sqrt5_ring (4 : ℂ) from (c * q + 2 * sqrt5C) * hcq
  have hdvd : (c : ℤ) ^ 2 ∣ 20 := int_dvd_of_mul_isIntegral_eq (hq.pow 2) hsq
  have hc : c ≤ 4 := by
    have := Int.le_of_dvd (by norm_num) hdvd
    nlinarith
  interval_cases c <;> omega

/-! ### Admissible columns -/

/-- The seven admissible column types `(r₀, r₁)`, standing for the column `(r₀, r₁, r₀, r₁)`,
each followed by the pair `(a, b)` for which the quotient of `10 + 4√5` by
`r₀ + r₁ (2 + √5)` is `a + b (1 + √5)/2`. -/
private def bwdColTable : List (ℕ × ℕ × ℤ × ℤ) :=
  [(1, 0, 6, 8),    -- (10 + 4√5) / 1         = 10 + 4√5
   (0, 1, -2, 4),   -- (10 + 4√5) / (2 + √5)  = 2√5
   (0, 2, -1, 2),   -- (10 + 4√5) / (4 + 2√5) = √5
   (1, 1, 2, 1),    -- (10 + 4√5) / (3 + √5)  = (5 + √5)/2
   (1, 2, 2, 0),    -- (10 + 4√5) / (5 + 2√5) = 2
   (1, 3, 3, -1),   -- (10 + 4√5) / (7 + 3√5) = (5 - √5)/2
   (1, 4, 14, -8)]  -- (10 + 4√5) / (9 + 4√5) = 10 - 4√5

/-- The integer conditions certifying a row `(r₀, r₁, a, b)` of `bwdColTable`: with
`x = r₀ + r₁ (2 + √5) = u + v√5`, the norm of `x` divides the square of its trace, and
`x * (a + b (1 + √5)/2) = 10 + 4√5`. -/
private def IsBwdColCert : ℕ × ℕ × ℤ × ℤ → Prop
  | (r₀, r₁, a, b) =>
    let u : ℤ := r₀ + 2 * r₁
    let v : ℤ := r₁
    (u ^ 2 - 5 * v ^ 2) ∣ (2 * u) ^ 2 ∧ u * (2 * a + b) + 5 * v * b = 20 ∧
      u * b + v * (2 * a + b) = 8

private instance : DecidablePred IsBwdColCert := fun ⟨_, _, _, _⟩ => by
  unfold IsBwdColCert
  infer_instance

/-- The seven admissible column types `(r₀, r₁)`. -/
private def bwdColTypes : List (ℕ × ℕ) := bwdColTable.map fun (r₀, r₁, _, _) => (r₀, r₁)

/-- For each of the seven admissible column types, `r₀ + r₁ (2 + √5)` is an Ostrik d-number
dividing `10 + 4√5`. -/
private lemma bwd_colType_valid {r₀ r₁ : ℕ} (h : (r₀, r₁) ∈ bwdColTypes) :
    IsOstrikDNumber ((r₀ : ℂ) + r₁ * (2 + sqrt5C)) ∧
      AlgIntDvd ((r₀ : ℂ) + r₁ * (2 + sqrt5C)) bwdD := by
  obtain ⟨⟨r₀, r₁, a, b⟩, hmem, heq⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨hd, h₁, h₂⟩ : IsBwdColCert (r₀, r₁, a, b) :=
    (by decide : ∀ t ∈ bwdColTable, IsBwdColCert t) _ hmem
  have hx : (r₀ : ℂ) + r₁ * (2 + sqrt5C) = ((r₀ + 2 * r₁ : ℤ) : ℂ) + (r₁ : ℤ) * sqrt5C := by
    push_cast; ring
  rw [hx]
  exact ⟨isOstrikDNumber_add_mul_sqrt5 hd, algIntDvd_bwdD h₁ h₂⟩

/-- Both dimension vectors pair a column of the form `(r₀, r₁, r₀, r₁)` to `r₀ + r₁ (2 + √5)`,
so the algebraic conditions on such a column are conditions on this one number. -/
private lemma isAlgCol_bwd_iff {w : Fin 4 → ℕ} (h₂ : w 2 = w 0) (h₃ : w 3 = w 1) :
    IsAlgCol bwdV bwdD w ↔
      IsOstrikDNumber ((w 0 : ℂ) + w 1 * (2 + sqrt5C)) ∧
        AlgIntDvd ((w 0 : ℂ) + w 1 * (2 + sqrt5C)) bwdD := by
  have hdot : ∀ a, ∑ i, (w i : ℂ) * bwdV a i = w 0 + w 1 * (2 + sqrt5C) := by
    intro a
    fin_cases a <;> simp [Fin.sum_univ_four, bwdV, h₂, h₃]
  simp only [isAlgCol_iff, hdot, forall_const]

/-- A matrix whose rows 3 and 4 repeat rows 1 and 2, whose columns are all of the seven
admissible types and which satisfies `bwdM = A * Aᵀ` is an algebraic decomposition. All three
hypotheses are decidable for a concrete matrix. -/
private lemma isAlgDecomp_bwd {m : ℕ} {A : Matrix (Fin 4) (Fin m) ℕ} (hM : bwdM = A * Aᵀ)
    (hcols : ∀ j, A 2 j = A 0 j ∧ A 3 j = A 1 j ∧ (A 0 j, A 1 j) ∈ bwdColTypes) :
    IsAlgDecomp bwdM bwdV bwdD A := by
  refine (isAlgDecomp_iff _ _ _ _).mpr ⟨(isDecomposition_iff _ _).mpr hM, fun j => ?_⟩
  obtain ⟨h₂, h₃, hj⟩ := hcols j
  exact (isAlgCol_bwd_iff (w := fun i => A i j) h₂ h₃).mpr (bwd_colType_valid hj)

/-! ### The seven algebraic decompositions -/

/-- The first algebraic decomposition of `bwdM` with 4 columns. It is the only one of the seven
containing the column `(1, 0, 1, 0)`. -/
def bwdSol4a : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 0, 0;
     4, 0, 1, 1;
     1, 1, 0, 0;
     4, 0, 1, 1]

/-- The second algebraic decomposition of `bwdM` with 4 columns. -/
def bwdSol4b : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 0, 0;
     3, 1, 2, 2;
     1, 1, 0, 0;
     3, 1, 2, 2]

/-- The algebraic decomposition of `bwdM` with 6 columns. -/
def bwdSol6 : Matrix (Fin 4) (Fin 6) ℕ :=
  !![1, 1, 0, 0, 0, 0;
     2, 2, 2, 2, 1, 1;
     1, 1, 0, 0, 0, 0;
     2, 2, 2, 2, 1, 1]

/-- The algebraic decomposition of `bwdM` with 7 columns. -/
def bwdSol7 : Matrix (Fin 4) (Fin 7) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0;
     3, 1, 2, 1, 1, 1, 1;
     1, 1, 0, 0, 0, 0, 0;
     3, 1, 2, 1, 1, 1, 1]

/-- The algebraic decomposition of `bwdM` with 9 columns. -/
def bwdSol9 : Matrix (Fin 4) (Fin 9) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0;
     2, 2, 2, 1, 1, 1, 1, 1, 1;
     1, 1, 0, 0, 0, 0, 0, 0, 0;
     2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- The algebraic decomposition of `bwdM` with 10 columns. -/
def bwdSol10 : Matrix (Fin 4) (Fin 10) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The algebraic decomposition of `bwdM` with 12 columns. -/
def bwdSol12 : Matrix (Fin 4) (Fin 12) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- **Non-uniqueness for `bwd1v4v1duals1v1`** (last paragraph of Section 3): the triple
`(bwdM, bwdV, bwdD)` has algebraic decompositions with 4 columns (two of them), and with 6, 7, 9,
10 and 12 columns. -/
theorem bwd_nonunique_algDecomps :
    IsAlgDecomp bwdM bwdV bwdD bwdSol4a ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol4b ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol6 ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol7 ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol9 ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol10 ∧
    IsAlgDecomp bwdM bwdV bwdD bwdSol12 :=
  ⟨isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide),
   isAlgDecomp_bwd (by decide) (by decide)⟩

/-- The two algebraic decompositions with 4 columns, `bwdSol4a` and `bwdSol4b`, do not differ by
a permutation of columns: the second row of `bwdSol4a` contains an entry 4, and the second row of
`bwdSol4b` does not. -/
theorem bwdSol4a_not_perm_bwdSol4b :
    ∀ σ : Equiv.Perm (Fin 4), bwdSol4a.submatrix id σ ≠ bwdSol4b := by
  intro σ h
  have h4 : bwdSol4b 1 (σ.symm 0) = 4 := by
    rw [← h, submatrix_apply, Equiv.apply_symm_apply]
    rfl
  exact (by decide : ∀ j, bwdSol4b 1 j ≠ 4) _ h4

/-! ### Completeness -/

/-- The entries of `A * Aᵀ` are the inner products of the rows of `A`. -/
private lemma IsDecomposition.sum_mul_eq {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {A : Matrix (Fin n) (Fin m) ℕ} (h : IsDecomposition M A) (i j : Fin n) :
    ∑ c, A i c * A j c = M i j := by
  rw [(isDecomposition_iff M A).mp h, Matrix.mul_apply]
  rfl

/-- If `M = A * Aᵀ` and `M i i + M j j = 2 * M i j`, then rows `i` and `j` of `A` are equal,
because the squared norm of their difference is `M i i - 2 * M i j + M j j = 0`. -/
private lemma IsDecomposition.row_eq {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {A : Matrix (Fin n) (Fin m) ℕ} (h : IsDecomposition M A) {i j : Fin n}
    (hij : M i i + M j j = 2 * M i j) : A i = A j := by
  have hnorm : ∑ c, ((A i c : ℤ) - A j c) ^ 2 = 0 :=
    calc ∑ c, ((A i c : ℤ) - A j c) ^ 2
        = (∑ c, A i c * A i c : ℕ) + (∑ c, A j c * A j c : ℕ) - 2 * (∑ c, A i c * A j c : ℕ) := by
          push_cast
          rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun c _ => by ring
      _ = 0 := by
          rw [h.sum_mul_eq, h.sum_mul_eq, h.sum_mul_eq]
          omega
  funext c
  have hc : ((A i c : ℤ) - A j c) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp hnorm c (mem_univ c)
  have hc' : (A i c : ℤ) - A j c = 0 := by simpa using hc
  omega

/-- The first row of a matrix whose columns are in reverse lexicographic order is weakly
decreasing. -/
private lemma RevLexOrdered.row_zero_antitone {m : ℕ} {A : Matrix (Fin 4) (Fin m) ℕ}
    (h : RevLexOrdered A) {j₁ j₂ : Fin m} (hj : j₁ ≤ j₂) : A 0 j₂ ≤ A 0 j₁ :=
  (colLexLE_iff _ _).mp ((revLexOrdered_iff A).mp h j₁ j₂ hj) 0
    fun i hi => absurd hi (Fin.not_lt_zero i)

/-- The second row of a matrix whose columns are in reverse lexicographic order is weakly
decreasing along any two columns with the same first entry. -/
private lemma RevLexOrdered.row_one_antitone {m : ℕ} {A : Matrix (Fin 4) (Fin m) ℕ}
    (h : RevLexOrdered A) {j₁ j₂ : Fin m} (hj : j₁ ≤ j₂) (h₀ : A 0 j₂ = A 0 j₁) :
    A 1 j₂ ≤ A 1 j₁ := by
  refine (colLexLE_iff _ _).mp ((revLexOrdered_iff A).mp h j₁ j₂ hj) 1 fun i hi => ?_
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact h₀

/-- A decidable predicate on `Fin m` that is closed downwards holds exactly on an initial
segment, whose length is the number of indices satisfying the predicate. -/
private lemma downClosed_iff_lt_card {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (j : Fin m) : P j ↔ j.val < #{i | P i} := by
  constructor
  · intro hj
    have hsub : Iic j ⊆ ({i | P i} : Finset (Fin m)) := fun i hi =>
      mem_filter.mpr ⟨mem_univ i, hP i j (mem_Iic.mp hi) hj⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hlt
    by_contra hj
    have hsub : ({i | P i} : Finset (Fin m)) ⊆ Iio j := fun i hi =>
      mem_Iio.mpr (lt_of_not_ge fun hji => hj (hP j i hji (mem_filter.mp hi).right))
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- Step 2 of the completeness proof: the first row of a decomposition of `bwdM` in reverse
lexicographic order is `(1, 1, 0, …, 0)`. Its squared norm is 2, so its entries are at most 1 and
exactly two of them are 1; being weakly decreasing, these are the first two. -/
private lemma bwd_row_zero {m : ℕ} {A : Matrix (Fin 4) (Fin m) ℕ}
    (hDecomp : IsDecomposition bwdM A) (hOrd : RevLexOrdered A) :
    2 ≤ m ∧ ∀ j : Fin m, A 0 j = if j.val < 2 then 1 else 0 := by
  have hsum : ∑ j, A 0 j * A 0 j = 2 := hDecomp.sum_mul_eq 0 0
  have hle : ∀ j, A 0 j ≤ 1 := fun j => by
    have := single_le_sum (f := fun j => A 0 j * A 0 j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    nlinarith
  have hcard : #{j | 1 ≤ A 0 j} = 2 := by
    rw [card_filter, ← hsum]
    refine sum_congr rfl fun j _ => ?_
    have := hle j
    interval_cases A 0 j <;> rfl
  have hiff : ∀ j : Fin m, 1 ≤ A 0 j ↔ j.val < 2 := fun j => by
    have := downClosed_iff_lt_card (P := fun j => 1 ≤ A 0 j)
      (fun _ _ hij hj => hj.trans (hOrd.row_zero_antitone hij)) j
    rwa [hcard] at this
  refine ⟨?_, fun j => ?_⟩
  · calc 2 = #{j | 1 ≤ A 0 j} := hcard.symm
      _ ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  · have := hle j
    have := hiff j
    split_ifs <;> omega

/-- The matrix with rows `(1, 1, 0, …, 0)` and `(a, b, 2, …, 2, 1, …, 1)`, each occurring twice,
with `n + 2` columns and `k` entries equal to 2 in the second row after the first two. -/
private def bwdShape (n a b k : ℕ) : Matrix (Fin 4) (Fin (n + 2)) ℕ :=
  let r₀ : Fin (n + 2) → ℕ := vecCons 1 (vecCons 1 fun _ => 0)
  let r₁ : Fin (n + 2) → ℕ := vecCons a (vecCons b fun j => if j.val < k then 2 else 1)
  of ![r₀, r₁, r₀, r₁]

/-- Steps 1 to 5 of the completeness proof: an algebraic decomposition of `(bwdM, bwdV, bwdD)`
in reverse lexicographic order has rows `(1, 1, 0, …, 0)` and `(a, b, 2, …, 2, 1, …, 1)`, each
occurring twice, where `a + b = 4`, `b ≤ a`, and the squared norm `a² + b² + 4k + (n - k)` of the
second row is 18; here `k` is the number of entries 2 after the first two columns. -/
private lemma bwd_normal_form {n : ℕ} {A : Matrix (Fin 4) (Fin (n + 2)) ℕ}
    (hAlg : IsAlgDecomp bwdM bwdV bwdD A) (hOrd : RevLexOrdered A) :
    ∃ a b k, A = bwdShape n a b k ∧ a + b = 4 ∧ b ≤ a ∧ k ≤ n ∧
      a ^ 2 + b ^ 2 + 3 * k + n = 18 := by
  obtain ⟨hDecomp, hCols⟩ := (isAlgDecomp_iff _ _ _ _).mp hAlg
  -- Step 1: rows 3 and 4 repeat rows 1 and 2.
  have h₂ : A 2 = A 0 := hDecomp.row_eq (by decide)
  have h₃ : A 3 = A 1 := hDecomp.row_eq (by decide)
  -- Step 2: row 1 is `(1, 1, 0, …, 0)`.
  obtain ⟨-, hrow₀⟩ := bwd_row_zero hDecomp hOrd
  have h00 : A 0 0 = 1 := by simpa using hrow₀ 0
  have h01 : A 0 1 = 1 := by simpa using hrow₀ 1
  have h0t : ∀ j : Fin n, A 0 j.succ.succ = 0 := fun j => by simpa using hrow₀ j.succ.succ
  -- Step 3: the first two entries `a ≥ b` of row 2 sum to `⟨row 1, row 2⟩ = 4`.
  have hab : A 1 0 + A 1 1 = 4 := by
    simpa [Fin.sum_univ_succ, h00, h01, h0t, bwdM] using hDecomp.sum_mul_eq 0 1
  have hba : A 1 1 ≤ A 1 0 := hOrd.row_one_antitone (Fin.zero_le 1) (h01.trans h00.symm)
  -- Step 4: the later entries of row 2 are 1 or 2, and weakly decreasing.
  have htail : ∀ j : Fin n, A 1 j.succ.succ = 1 ∨ A 1 j.succ.succ = 2 := fun j => by
    have hj := ((isAlgCol_bwd_iff (w := fun i => A i j.succ.succ) (congrFun h₂ _)
      (congrFun h₃ _)).mp (hCols j.succ.succ)).right
    exact eq_one_or_two_of_algIntDvd_bwdD (by simpa [h0t j] using hj)
  have hanti : ∀ i j : Fin n, i ≤ j → A 1 j.succ.succ ≤ A 1 i.succ.succ := fun i j hij =>
    hOrd.row_one_antitone (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
      ((h0t j).trans (h0t i).symm)
  -- So the entries 2 come first; let `k` be their number.
  obtain ⟨k, hk⟩ : ∃ k, #{j : Fin n | 2 ≤ A 1 j.succ.succ} = k := ⟨_, rfl⟩
  have hkn : k ≤ n := hk ▸ (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hstep : ∀ j : Fin n, A 1 j.succ.succ = if j.val < k then 2 else 1 := fun j => by
    have h12 := htail j
    have hjk : 2 ≤ A 1 j.succ.succ ↔ j.val < k := by
      rw [← hk]
      exact downClosed_iff_lt_card (P := fun j : Fin n => 2 ≤ A 1 j.succ.succ)
        (fun i j hij hj => hj.trans (hanti i j hij)) j
    split_ifs <;> omega
  -- Step 5: the squared norm of row 2 is `a² + b² + 4k + (n - k) = 18`.
  have hsq : A 1 0 ^ 2 + A 1 1 ^ 2 + 3 * k + n = 18 := by
    have htail_sq : ∀ j : Fin n, A 1 j.succ.succ * A 1 j.succ.succ =
        3 * (if 2 ≤ A 1 j.succ.succ then 1 else 0) + 1 := fun j => by
      rcases htail j with h | h <;> simp [h]
    have h : ∑ j, A 1 j * A 1 j = 18 := hDecomp.sum_mul_eq 1 1
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, htail_sq, sum_add_distrib, ← mul_sum,
      ← card_filter, hk, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    linarith
  -- Assemble the rows.
  have hr₀ : A 0 = vecCons 1 (vecCons 1 fun _ => 0) :=
    funext fun j => Fin.cases h00 (fun j => Fin.cases h01 h0t j) j
  have hr₁ : A 1 = vecCons (A 1 0) (vecCons (A 1 1) fun j : Fin n => if j.val < k then 2 else 1) :=
    funext fun j => Fin.cases rfl (fun j => Fin.cases rfl hstep j) j
  refine ⟨A 1 0, A 1 1, k, ?_, hab, hba, hkn, hsq⟩
  ext i j
  fin_cases i
  exacts [congrFun hr₀ j, congrFun hr₁ j, congrFun (h₂.trans hr₀) j, congrFun (h₃.trans hr₁) j]

/-- Decidability of the statement that a matrix with `m` columns is, entry by entry, a given
matrix with `m₀` columns. Instance search does not assemble this from its parts unaided. -/
private local instance decidableExistsCastEq {m m₀ : ℕ} (A : Matrix (Fin 4) (Fin m) ℕ)
    (B : Matrix (Fin 4) (Fin m₀) ℕ) :
    Decidable (∃ hm : m = m₀, ∀ (i : Fin 4) (j : Fin m₀), A i (Fin.cast hm.symm j) = B i j) :=
  @exists_prop_decidable _ _ _ fun _ =>
    @Nat.decidableForallFin _ _ fun _ => @Nat.decidableForallFin _ _ fun _ => inferInstance

/-- **Completeness for `bwd1v4v1duals1v1`**: every algebraic decomposition `A` of
`(bwdM, bwdV, bwdD)` whose columns are in reverse lexicographic order is one of the seven
decompositions `bwdSol4a`, `bwdSol4b`, `bwdSol6`, `bwdSol7`, `bwdSol9`, `bwdSol10`, `bwdSol12`.
Permuting the columns of an algebraic decomposition gives another one, and brings any matrix into
reverse lexicographic order, so these seven are all the algebraic decompositions up to
permutation of columns (this last remark is not formalized). -/
theorem bwd_algDecomp_complete {m : ℕ} (A : Matrix (Fin 4) (Fin m) ℕ)
    (hAlg : IsAlgDecomp bwdM bwdV bwdD A) (hOrd : RevLexOrdered A) :
    (∃ hm : m = 4, ∀ (i : Fin 4) (j : Fin 4), A i (Fin.cast hm.symm j) = bwdSol4a i j) ∨
    (∃ hm : m = 4, ∀ (i : Fin 4) (j : Fin 4), A i (Fin.cast hm.symm j) = bwdSol4b i j) ∨
    (∃ hm : m = 6, ∀ (i : Fin 4) (j : Fin 6), A i (Fin.cast hm.symm j) = bwdSol6 i j) ∨
    (∃ hm : m = 7, ∀ (i : Fin 4) (j : Fin 7), A i (Fin.cast hm.symm j) = bwdSol7 i j) ∨
    (∃ hm : m = 9, ∀ (i : Fin 4) (j : Fin 9), A i (Fin.cast hm.symm j) = bwdSol9 i j) ∨
    (∃ hm : m = 10, ∀ (i : Fin 4) (j : Fin 10), A i (Fin.cast hm.symm j) = bwdSol10 i j) ∨
    (∃ hm : m = 12, ∀ (i : Fin 4) (j : Fin 12), A i (Fin.cast hm.symm j) = bwdSol12 i j) := by
  -- There are at least two columns; write `m = n + 2`.
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 :=
    Nat.exists_eq_add_of_le' (bwd_row_zero ((isAlgDecomp_iff _ _ _ _).mp hAlg).left hOrd).left
  -- The rows of `A` are `(1, 1, 0, …, 0)` and `(a, b, 2, …, 2, 1, …, 1)` with `k` entries 2.
  obtain ⟨a, b, k, rfl, hab, hba, hk, hsq⟩ := bwd_normal_form hAlg hOrd
  -- The constraints `a + b = 4`, `b ≤ a`, `k ≤ n` and `a² + b² + 3k + n = 18` have exactly
  -- seven solutions, one for each of the seven matrices; each is then checked by evaluation.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = 4 ∧ b = 0 ∨ a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 2 := by omega
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ n = 2 := by omega
    decide
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        k = 2 ∧ n = 2 ∨ k = 1 ∧ n = 5 ∨ k = 0 ∧ n = 8 := by omega
    all_goals decide
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        k = 2 ∧ n = 4 ∨ k = 1 ∧ n = 7 ∨ k = 0 ∧ n = 10 := by omega
    all_goals decide

end Papers.arxiv_1404_3955
