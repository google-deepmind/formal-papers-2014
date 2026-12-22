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

import Mathlib.Algebra.Order.Star.Real

/-!
# Flat columns, packed symmetric matrices, and an exact positive semidefiniteness test

Section 2 of the paper enumerates the decompositions `M = A * Aᵀ` one column at a time. Condition
(6) on a new column `w` asks that the residual `M - B * Bᵀ - w * wᵀ` be a non-negative matrix:
entrywise nonnegative and positive semidefinite. The paper tests positive semidefiniteness by
estimating eigenvalues numerically. Here the test is exact integer arithmetic, so that the whole
enumeration can be replayed inside the Lean kernel (no `native_decide`).

This module provides the data types on which that computation runs, and the test itself.

* `Vec6` is a column in `ℕ⁶`, stored as six fields. `Vec6.lexLE` decides the lexicographic order
  of Section 2 (`Vec6.lexLE_iff`), and `Vec6.hasZeroBefore` decides whether a column vanishes
  above a given row (`Vec6.hasZeroBefore_iff`).
* `SymMat6` is a symmetric integer `6 × 6` matrix, stored as the 21 entries of its upper triangle;
  `SymMat6.toIntMat` and `SymMat6.toMat` are the matrices it denotes over `ℤ` and `ℝ`.
* `isPSD6` is the test. It is Gaussian elimination without division. Let `A` be symmetric with
  leading entry `a = A 0 0`.
  - If `a < 0` then `A` is not positive semidefinite.
  - If `a = 0` and `A` is positive semidefinite, then row `0` vanishes
    (`posSemidef_zero_row_of_diag_zero`), and the trailing principal block is positive
    semidefinite.
  - If `a > 0` and `A` is positive semidefinite, then so is the fraction-free Schur complement
    `intSchur A`, with entries `a * A (i+1) (j+1) - A (i+1) 0 * A 0 (j+1)`
    (`posSemidef_intSchur`).

  Each case reduces the size by one, and `isPSD6` unrolls the recursion through the packed types
  `SymMat5`, ..., `SymMat1`.

The main result is `posSemidef_imp_isPSD6`: a positive semidefinite matrix passes the test. Only
this direction is needed. The search in `SearchCert.lean` uses the test to discard branches, and
its completeness proof needs to know that no branch containing a genuine decomposition is
discarded; a test that accepted too much would cost time, not correctness. (The converse
implication also holds, but is not proved here.)
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-! ### One elimination step on a real positive semidefinite matrix -/

/-- A property of all six indices in `Fin 6` is the conjunction of its six instances. -/
lemma forall_fin_six {P : Fin 6 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i => by fin_cases i <;> assumption⟩

/-- If a diagonal entry of a real positive semidefinite matrix vanishes, so does its whole row:
the quadratic form at `x = -(A j j + 1) • eᵢ + 2 * A i j • eⱼ` takes the value `-(2 * A i j) ^ 2`
when `A i i = 0`. -/
lemma posSemidef_zero_row_of_diag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) (hii : A i i = 0) (j : Fin n) : A i j = 0 := by
  have hsym : A j i = A i j := by simpa using hA.isHermitian.apply i j
  have hx := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![-(A j j + 1), 2 * A i j]
  have hval : star ![-(A j j + 1), 2 * A i j] ⬝ᵥ
      (A.submatrix ![i, j] ![i, j] *ᵥ ![-(A j j + 1), 2 * A i j]) = -(2 * A i j) ^ 2 := by
    simp only [dotProduct, mulVec, submatrix_apply, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      cons_val_zero, cons_val_one, hii, hsym, zero_mul, zero_add]
    ring
  rw [hval] at hx
  have h2 : (2 * A i j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  simpa using h2

/-- The fraction-free Schur complement of the leading entry of a square matrix: the matrix with
entries `A 0 0 * A (i+1) (j+1) - A (i+1) 0 * A 0 (j+1)`. It is `A 0 0` times the usual Schur
complement, so it stays inside the ring of coefficients. -/
def intSchur {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

@[simp]
lemma intSchur_apply {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin n) : intSchur A i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ := by
  rw [intSchur, Matrix.of_apply]

/-- The fraction-free Schur complement of a real positive semidefinite matrix with positive
leading entry `a` is positive semidefinite.

For `y : ℝⁿ` put `s = ∑ j, A 0 (j+1) * y j` and `u = (-s, a • y) : ℝⁿ⁺¹`. Then `A *ᵥ u` has
entry `0` equal to zero and remaining entries `intSchur A *ᵥ y`, so
`u ⬝ᵥ A *ᵥ u = a * (y ⬝ᵥ intSchur A *ᵥ y)`. -/
theorem posSemidef_intSchur {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : 0 < A 0 0) : (intSchur A).PosSemidef := by
  have hsym : ∀ a b, A b a = A a b := fun a b => by simpa using hA.isHermitian.apply a b
  refine .of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · ext i j
    simp only [conjTranspose_apply, intSchur_apply, star_trivial, hsym j.succ i.succ,
      hsym j.succ 0, hsym 0 i.succ]
    ring
  · let s : ℝ := ∑ j, A 0 j.succ * y j
    let u : Fin (n + 1) → ℝ := Fin.cons (-s) (A 0 0 • y)
    have hrow0 : (A *ᵥ u) 0 = 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, u, s, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
      rw [neg_add_eq_sub, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hrow : ∀ i : Fin n, (A *ᵥ u) i.succ = (intSchur A *ᵥ y) i := fun i => by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, u, s, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, smul_eq_mul, intSchur_apply, sub_mul, Finset.sum_sub_distrib, mul_neg,
        Finset.mul_sum]
      rw [neg_add_eq_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have hquad : star u ⬝ᵥ (A *ᵥ u) = A 0 0 * (star y ⬝ᵥ (intSchur A *ᵥ y)) := by
      rw [dotProduct, Fin.sum_univ_succ, hrow0, mul_zero, zero_add, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [hrow, u, Pi.star_apply, star_trivial, Fin.cons_succ, Pi.smul_apply,
          smul_eq_mul, mul_assoc]
    have hu : 0 ≤ star u ⬝ᵥ (A *ᵥ u) := hA.dotProduct_mulVec_nonneg u
    rw [hquad] at hu
    exact nonneg_of_mul_nonneg_right hu h0

/-! ### Columns in `ℕ⁶` -/

/-- A column in `ℕ⁶`, stored as six fields so that the kernel can compute with it quickly. -/
structure Vec6 where
  /-- The entries, from top to bottom. -/
  (x0 x1 x2 x3 x4 x5 : ℕ)
  deriving Repr

namespace Vec6

/-- The entries of a `Vec6` as a function on `Fin 6`. -/
@[expose]
def get (w : Vec6) : Fin 6 → ℕ
  | ⟨0, _⟩ => w.x0
  | ⟨1, _⟩ => w.x1
  | ⟨2, _⟩ => w.x2
  | ⟨3, _⟩ => w.x3
  | ⟨4, _⟩ => w.x4
  | ⟨5, _⟩ => w.x5

/-- The `Vec6` with given entries. -/
@[expose]
def ofFin (w : Fin 6 → ℕ) : Vec6 :=
  ⟨w 0, w 1, w 2, w 3, w 4, w 5⟩

/-- `get` in Mathlib's vector notation, the form in which `simp` can evaluate it at numerals. -/
lemma get_eq (w : Vec6) : w.get = ![w.x0, w.x1, w.x2, w.x3, w.x4, w.x5] := by
  funext i; fin_cases i <;> rfl

lemma get_ofFin (w : Fin 6 → ℕ) : (ofFin w).get = w := by
  funext i; fin_cases i <;> rfl

lemma ofFin_get (w : Vec6) : ofFin w.get = w := rfl

/-- Boolean equality of columns, by comparing entries. -/
@[expose]
def beq (u v : Vec6) : Bool :=
  u.x0 == v.x0 && u.x1 == v.x1 && u.x2 == v.x2 && u.x3 == v.x3 && u.x4 == v.x4 && u.x5 == v.x5

lemma beq_iff (u v : Vec6) : u.beq v = true ↔ u = v := by
  cases u; cases v
  simp only [beq, Bool.and_eq_true, beq_iff_eq, mk.injEq, and_assoc]

/-- Equality of columns is decided by comparing entries. The instance is written by hand and
visible to other modules (a derived instance would be opaque there), so that the kernel can
evaluate `decide` on equalities between columns, or between lists of columns, in any module. -/
instance _root_.Papers.arxiv_1404_3955.instDecidableEqVec6 : DecidableEq Vec6 := fun u v =>
  decidable_of_iff (u.beq v = true) (beq_iff u v)

/-- Lexicographic `≤` on columns: compare the first entry at which they differ. -/
@[expose]
def lexLE (u v : Vec6) : Bool :=
  if u.x0 != v.x0 then decide (u.x0 < v.x0)
  else if u.x1 != v.x1 then decide (u.x1 < v.x1)
  else if u.x2 != v.x2 then decide (u.x2 < v.x2)
  else if u.x3 != v.x3 then decide (u.x3 < v.x3)
  else if u.x4 != v.x4 then decide (u.x4 < v.x4)
  else decide (u.x5 ≤ v.x5)

/-- Whether all entries of `w` strictly above row `p` are zero. -/
@[expose]
def hasZeroBefore (w : Vec6) : Fin 6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => w.x0 == 0
  | ⟨2, _⟩ => w.x0 == 0 && w.x1 == 0
  | ⟨3, _⟩ => w.x0 == 0 && w.x1 == 0 && w.x2 == 0
  | ⟨4, _⟩ => w.x0 == 0 && w.x1 == 0 && w.x2 == 0 && w.x3 == 0
  | ⟨5, _⟩ => w.x0 == 0 && w.x1 == 0 && w.x2 == 0 && w.x3 == 0 && w.x4 == 0

/-- Whether `w` is not the zero column. -/
@[expose]
def isNonzero (w : Vec6) : Bool :=
  w.x0 != 0 || w.x1 != 0 || w.x2 != 0 || w.x3 != 0 || w.x4 != 0 || w.x5 != 0

/-- `lexLE` as a statement of linear arithmetic about the entries. Every order-theoretic fact
about `lexLE` below is this lemma followed by `omega`. -/
private lemma lexLE_iff_entries (u v : Vec6) :
    u.lexLE v = true ↔
      u.x0 < v.x0 ∨ u.x0 = v.x0 ∧ (u.x1 < v.x1 ∨ u.x1 = v.x1 ∧ (u.x2 < v.x2 ∨ u.x2 = v.x2 ∧
        (u.x3 < v.x3 ∨ u.x3 = v.x3 ∧ (u.x4 < v.x4 ∨ u.x4 = v.x4 ∧ u.x5 ≤ v.x5)))) := by
  simp only [lexLE, bne_iff_ne, ne_eq, ite_not]
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

/-- `lexLE` decides the lexicographic order `ColLexLE` on columns. -/
lemma lexLE_iff (u v : Vec6) : u.lexLE v = true ↔ ColLexLE u.get v.get := by
  rw [lexLE_iff_entries, colLexLE_iff]
  -- Spell out the right-hand side at each of the six rows; what remains is linear arithmetic.
  simp only [forall_fin_six, get_eq, cons_val, Fin.isValue, lt_self_iff_false,
    IsEmpty.forall_iff, not_lt_zero, forall_const, zero_lt_one, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceEq, Fin.reduceLT, and_imp]
  omega

lemma lexLE_antisymm {u v : Vec6} (h1 : u.lexLE v = true) (h2 : v.lexLE u = true) : u = v := by
  rw [lexLE_iff_entries] at h1 h2
  cases u; cases v
  simp only [mk.injEq] at *
  omega

lemma hasZeroBefore_iff (w : Vec6) (p : Fin 6) :
    w.hasZeroBefore p = true ↔ ∀ i : Fin 6, i < p → w.get i = 0 := by
  fin_cases p <;> simp [hasZeroBefore, forall_fin_six, get_eq, and_assoc]

lemma isNonzero_iff (w : Vec6) : w.isNonzero = true ↔ ∃ i, w.get i ≠ 0 := by
  rw [← not_iff_not]
  simp [isNonzero, forall_fin_six, get_eq, and_assoc]

/-- If `u ≤ v` lexicographically and both columns vanish above row `p`, then `u p ≤ v p`. -/
lemma get_le_of_lexLE {u v : Vec6} {p : Fin 6} (h : u.lexLE v = true)
    (hu : u.hasZeroBefore p = true) (hv : v.hasZeroBefore p = true) : u.get p ≤ v.get p := by
  rw [hasZeroBefore_iff] at hu hv
  exact (colLexLE_iff _ _).mp ((lexLE_iff u v).mp h) p fun i hi => (hu i hi).trans (hv i hi).symm

end Vec6

/-! ### Packed symmetric integer matrices -/

/-- A symmetric integer `1 × 1` matrix. -/
structure SymMat1 where
  /-- The entry. -/
  (a00 : ℤ)

/-- A symmetric integer `2 × 2` matrix, stored as its upper triangle. -/
structure SymMat2 where
  /-- Row 0 of the upper triangle. -/
  (a00 a01 : ℤ)
  /-- Row 1 of the upper triangle. -/
  (a11 : ℤ)

/-- A symmetric integer `3 × 3` matrix, stored as its upper triangle. -/
structure SymMat3 where
  /-- Row 0 of the upper triangle. -/
  (a00 a01 a02 : ℤ)
  /-- Row 1 of the upper triangle. -/
  (a11 a12 : ℤ)
  /-- Row 2 of the upper triangle. -/
  (a22 : ℤ)

/-- A symmetric integer `4 × 4` matrix, stored as its upper triangle. -/
structure SymMat4 where
  /-- Row 0 of the upper triangle. -/
  (a00 a01 a02 a03 : ℤ)
  /-- Row 1 of the upper triangle. -/
  (a11 a12 a13 : ℤ)
  /-- Row 2 of the upper triangle. -/
  (a22 a23 : ℤ)
  /-- Row 3 of the upper triangle. -/
  (a33 : ℤ)

/-- A symmetric integer `5 × 5` matrix, stored as its upper triangle. -/
structure SymMat5 where
  /-- Row 0 of the upper triangle. -/
  (a00 a01 a02 a03 a04 : ℤ)
  /-- Row 1 of the upper triangle. -/
  (a11 a12 a13 a14 : ℤ)
  /-- Row 2 of the upper triangle. -/
  (a22 a23 a24 : ℤ)
  /-- Row 3 of the upper triangle. -/
  (a33 a34 : ℤ)
  /-- Row 4 of the upper triangle. -/
  (a44 : ℤ)

/-- A symmetric integer `6 × 6` matrix, stored as the 21 entries of its upper triangle, row by
row. This is the type of the matrix to be decomposed and of every residual in the search. -/
structure SymMat6 where
  /-- Row 0 of the upper triangle. -/
  (a00 a01 a02 a03 a04 a05 : ℤ)
  /-- Row 1 of the upper triangle. -/
  (a11 a12 a13 a14 a15 : ℤ)
  /-- Row 2 of the upper triangle. -/
  (a22 a23 a24 a25 : ℤ)
  /-- Row 3 of the upper triangle. -/
  (a33 a34 a35 : ℤ)
  /-- Row 4 of the upper triangle. -/
  (a44 a45 : ℤ)
  /-- Row 5 of the upper triangle. -/
  (a55 : ℤ)
  deriving DecidableEq, Repr

/-- The integer matrix denoted by a `SymMat1`. -/
def SymMat1.toIntMat (S : SymMat1) : Matrix (Fin 1) (Fin 1) ℤ :=
  !![S.a00]

/-- The symmetric integer matrix denoted by a `SymMat2`. -/
def SymMat2.toIntMat (S : SymMat2) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![S.a00, S.a01;
     S.a01, S.a11]

/-- The symmetric integer matrix denoted by a `SymMat3`. -/
def SymMat3.toIntMat (S : SymMat3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![S.a00, S.a01, S.a02;
     S.a01, S.a11, S.a12;
     S.a02, S.a12, S.a22]

/-- The symmetric integer matrix denoted by a `SymMat4`. -/
def SymMat4.toIntMat (S : SymMat4) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![S.a00, S.a01, S.a02, S.a03;
     S.a01, S.a11, S.a12, S.a13;
     S.a02, S.a12, S.a22, S.a23;
     S.a03, S.a13, S.a23, S.a33]

/-- The symmetric integer matrix denoted by a `SymMat5`. -/
def SymMat5.toIntMat (S : SymMat5) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![S.a00, S.a01, S.a02, S.a03, S.a04;
     S.a01, S.a11, S.a12, S.a13, S.a14;
     S.a02, S.a12, S.a22, S.a23, S.a24;
     S.a03, S.a13, S.a23, S.a33, S.a34;
     S.a04, S.a14, S.a24, S.a34, S.a44]

/-- The symmetric integer matrix denoted by a `SymMat6`. -/
@[expose]
def SymMat6.toIntMat (S : SymMat6) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => match i.val, j.val with
    | 0, 0 => S.a00 | 0, 1 => S.a01 | 0, 2 => S.a02 | 0, 3 => S.a03 | 0, 4 => S.a04 | 0, 5 => S.a05
    | 1, 0 => S.a01 | 1, 1 => S.a11 | 1, 2 => S.a12 | 1, 3 => S.a13 | 1, 4 => S.a14 | 1, 5 => S.a15
    | 2, 0 => S.a02 | 2, 1 => S.a12 | 2, 2 => S.a22 | 2, 3 => S.a23 | 2, 4 => S.a24 | 2, 5 => S.a25
    | 3, 0 => S.a03 | 3, 1 => S.a13 | 3, 2 => S.a23 | 3, 3 => S.a33 | 3, 4 => S.a34 | 3, 5 => S.a35
    | 4, 0 => S.a04 | 4, 1 => S.a14 | 4, 2 => S.a24 | 4, 3 => S.a34 | 4, 4 => S.a44 | 4, 5 => S.a45
    | 5, 0 => S.a05 | 5, 1 => S.a15 | 5, 2 => S.a25 | 5, 3 => S.a35 | 5, 4 => S.a45 | _, _ => S.a55

/-- `SymMat6.toIntMat` in Mathlib's matrix notation, the form in which `simp` can evaluate its
entries at numerals. -/
lemma SymMat6.toIntMat_eq (S : SymMat6) :
    S.toIntMat =
      !![S.a00, S.a01, S.a02, S.a03, S.a04, S.a05;
         S.a01, S.a11, S.a12, S.a13, S.a14, S.a15;
         S.a02, S.a12, S.a22, S.a23, S.a24, S.a25;
         S.a03, S.a13, S.a23, S.a33, S.a34, S.a35;
         S.a04, S.a14, S.a24, S.a34, S.a44, S.a45;
         S.a05, S.a15, S.a25, S.a35, S.a45, S.a55] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The real symmetric matrix denoted by a `SymMat6`. -/
@[expose]
def SymMat6.toMat (S : SymMat6) : Matrix (Fin 6) (Fin 6) ℝ :=
  S.toIntMat.map (Int.cast : ℤ → ℝ)

/-! ### The exact test

Each `isPSDk` inspects the leading entry `p = a00` and recurses on a matrix one size smaller: the
trailing block if `p = 0` (after checking that row `0` vanishes), and the fraction-free Schur
complement `p * a(i,j) - a(0,i) * a(0,j)` if `p > 0`. -/

/-- Exact positive semidefiniteness test for `1 × 1` integer matrices. -/
@[expose]
def isPSD1 (S : SymMat1) : Bool := decide (0 ≤ S.a00)

/-- Exact positive semidefiniteness test for symmetric `2 × 2` integer matrices. -/
@[expose]
def isPSD2 (S : SymMat2) : Bool :=
  if S.a00 < 0 then false
  else if S.a00 == 0 then
    S.a01 == 0 && isPSD1 ⟨S.a11⟩
  else
    isPSD1 ⟨S.a00 * S.a11 - S.a01 * S.a01⟩

/-- Exact positive semidefiniteness test for symmetric `3 × 3` integer matrices. -/
@[expose]
def isPSD3 (S : SymMat3) : Bool :=
  if S.a00 < 0 then false
  else if S.a00 == 0 then
    S.a01 == 0 && S.a02 == 0 && isPSD2 ⟨S.a11, S.a12, S.a22⟩
  else
    let p := S.a00
    isPSD2 ⟨p * S.a11 - S.a01 * S.a01, p * S.a12 - S.a01 * S.a02, p * S.a22 - S.a02 * S.a02⟩

/-- Exact positive semidefiniteness test for symmetric `4 × 4` integer matrices. -/
@[expose]
def isPSD4 (S : SymMat4) : Bool :=
  if S.a00 < 0 then false
  else if S.a00 == 0 then
    S.a01 == 0 && S.a02 == 0 && S.a03 == 0 &&
      isPSD3 ⟨S.a11, S.a12, S.a13, S.a22, S.a23, S.a33⟩
  else
    let p := S.a00
    isPSD3
      ⟨p * S.a11 - S.a01 * S.a01, p * S.a12 - S.a01 * S.a02, p * S.a13 - S.a01 * S.a03,
       p * S.a22 - S.a02 * S.a02, p * S.a23 - S.a02 * S.a03,
       p * S.a33 - S.a03 * S.a03⟩

/-- Exact positive semidefiniteness test for symmetric `5 × 5` integer matrices. -/
@[expose]
def isPSD5 (S : SymMat5) : Bool :=
  if S.a00 < 0 then false
  else if S.a00 == 0 then
    S.a01 == 0 && S.a02 == 0 && S.a03 == 0 && S.a04 == 0 &&
      isPSD4 ⟨S.a11, S.a12, S.a13, S.a14, S.a22, S.a23, S.a24, S.a33, S.a34, S.a44⟩
  else
    let p := S.a00
    isPSD4
      ⟨p * S.a11 - S.a01 * S.a01, p * S.a12 - S.a01 * S.a02, p * S.a13 - S.a01 * S.a03,
       p * S.a14 - S.a01 * S.a04,
       p * S.a22 - S.a02 * S.a02, p * S.a23 - S.a02 * S.a03, p * S.a24 - S.a02 * S.a04,
       p * S.a33 - S.a03 * S.a03, p * S.a34 - S.a03 * S.a04,
       p * S.a44 - S.a04 * S.a04⟩

/-- Exact positive semidefiniteness test for symmetric `6 × 6` integer matrices: fraction-free
Gaussian elimination, checking at each step that the pivot is nonnegative and that a zero pivot
has a zero row. -/
@[expose]
def isPSD6 (S : SymMat6) : Bool :=
  if S.a00 < 0 then false
  else if S.a00 == 0 then
    S.a01 == 0 && S.a02 == 0 && S.a03 == 0 && S.a04 == 0 && S.a05 == 0 &&
      isPSD5 ⟨S.a11, S.a12, S.a13, S.a14, S.a15, S.a22, S.a23, S.a24, S.a25,
        S.a33, S.a34, S.a35, S.a44, S.a45, S.a55⟩
  else
    let p := S.a00
    isPSD5
      ⟨p * S.a11 - S.a01 * S.a01, p * S.a12 - S.a01 * S.a02, p * S.a13 - S.a01 * S.a03,
       p * S.a14 - S.a01 * S.a04, p * S.a15 - S.a01 * S.a05,
       p * S.a22 - S.a02 * S.a02, p * S.a23 - S.a02 * S.a03, p * S.a24 - S.a02 * S.a04,
       p * S.a25 - S.a02 * S.a05,
       p * S.a33 - S.a03 * S.a03, p * S.a34 - S.a03 * S.a04, p * S.a35 - S.a03 * S.a05,
       p * S.a44 - S.a04 * S.a04, p * S.a45 - S.a04 * S.a05,
       p * S.a55 - S.a05 * S.a05⟩

/-! ### Soundness of the test -/

/-- Positive semidefiniteness over `ℝ` of an integer matrix. -/
local notation "IsPSD " A:max => Matrix.PosSemidef (Matrix.map A (Int.cast : ℤ → ℝ))

/-- **One step of the test is sound.** Let `A` be an integer matrix that is positive semidefinite
over `ℝ`. Then `A 0 0 ≥ 0`, so the step is decided by one of the other two branches: `row && tail`
if `A 0 0 = 0`, where `row` holds if row `0` of `A` vanishes and `tail` holds if the trailing
block of `A` is positive semidefinite; and `schur` if `A 0 0 > 0`, where `schur` holds if the
fraction-free Schur complement of `A` is positive semidefinite. -/
private lemma schurStep_eq_true {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hA : IsPSD A) {row tail schur : Bool}
    (hrow : (∀ j : Fin n, A 0 j.succ = 0) → row = true)
    (htail : IsPSD (A.submatrix Fin.succ Fin.succ) → tail = true)
    (hschur : IsPSD (intSchur A) → schur = true) :
    (if A 0 0 < 0 then false else if A 0 0 == 0 then row && tail else schur) = true := by
  have h0 : 0 ≤ A 0 0 := by simpa using hA.diag_nonneg (i := 0)
  rcases h0.eq_or_lt with hz | hpos
  · have hzero : ∀ j, A 0 j = 0 := fun j => by
      simpa using posSemidef_zero_row_of_diag_zero hA 0 (by simp [← hz]) j
    simp only [← hz, lt_self_iff_false, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨hrow fun j => hzero j.succ, htail (hA.submatrix Fin.succ)⟩
  · have hmap : (intSchur A).map (Int.cast : ℤ → ℝ) = intSchur (A.map Int.cast) := by
      ext i j; simp
    simp only [h0.not_gt, hpos.ne', beq_iff_eq, ↓reduceIte]
    exact hschur (hmap ▸ posSemidef_intSchur hA (by simpa using hpos))

attribute [local simp] SymMat1.toIntMat SymMat2.toIntMat SymMat3.toIntMat SymMat4.toIntMat
  SymMat5.toIntMat SymMat6.toIntMat_eq

/-- Proves `isPSD(k+1) S = true` from `h : IsPSD S.toIntMat` and the same statement `ih` one size
down, by `schurStep_eq_true`: the three side conditions say that the Boolean row check, the
packed trailing block and the packed Schur complement in the definition of `isPSD(k+1)` denote
the corresponding matrix-level objects, and each is checked entry by entry. -/
local macro "schur_step " h:ident " using " ih:ident : tactic =>
  `(tactic| exact schurStep_eq_true $h
      (fun h0 => by simpa [Fin.forall_fin_succ, and_assoc] using h0)
      (fun ht => $ih _ (by convert ht using 2; ext i j; fin_cases i <;> fin_cases j <;> rfl))
      (fun hs => $ih _ (by
        convert hs using 2; ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_comm])))

private lemma isPSD1_of_posSemidef (S : SymMat1) (h : IsPSD S.toIntMat) : isPSD1 S = true := by
  have h0 : 0 ≤ S.toIntMat 0 0 := by simpa using h.diag_nonneg (i := 0)
  exact decide_eq_true h0

private lemma isPSD2_of_posSemidef (S : SymMat2) (h : IsPSD S.toIntMat) : isPSD2 S = true := by
  schur_step h using isPSD1_of_posSemidef

private lemma isPSD3_of_posSemidef (S : SymMat3) (h : IsPSD S.toIntMat) : isPSD3 S = true := by
  schur_step h using isPSD2_of_posSemidef

private lemma isPSD4_of_posSemidef (S : SymMat4) (h : IsPSD S.toIntMat) : isPSD4 S = true := by
  schur_step h using isPSD3_of_posSemidef

private lemma isPSD5_of_posSemidef (S : SymMat5) (h : IsPSD S.toIntMat) : isPSD5 S = true := by
  schur_step h using isPSD4_of_posSemidef

/-- **Soundness of the exact test**: a `SymMat6` that is positive semidefinite over `ℝ` passes
`isPSD6`. -/
theorem posSemidef_imp_isPSD6 (S : SymMat6) (h : S.toMat.PosSemidef) : isPSD6 S = true := by
  schur_step h using isPSD5_of_posSemidef

end Papers.arxiv_1404_3955
