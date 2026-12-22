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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.PiLex
public import Papers.arxiv_1404_3955.OstrikDNumber

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Decompositions and algebraic decompositions

This module sets up the vocabulary of Section 2 of Morrison and Walker, "The centre of the
extended Haagerup subfactor has 22 simple objects" (arXiv:1404.3955v1).

Throughout, `M` is a symmetric `n × n` matrix with non-negative integer entries (the paper's
$\mathcal{M}$), `v : ι → Fin n → K` is a family of vectors with entries in a field `K` (the
paper's $\{v_i\}$, with $K = \mathbb{Q}(d)$), and `D : K` is the paper's $\mathcal{D}$.

## Main definitions

* `IsDecomposition M A`: `A` is a decomposition of `M`, that is `M = A * Aᵀ`.
* `IsAlgCol v D w`: the column `w` satisfies the algebraic conditions: each `v i ⬝ w` is an
  Ostrik $d$-number dividing `D` as an algebraic integer.
* `IsAlgDecomp M v D A`: `A` is an algebraic decomposition of `(M, v, D)`.
* `residual M B`: the integer matrix `M - B * Bᵀ` left over by a partial decomposition `B`, and
  `outer w`, the rank one matrix `w wᵀ`.
* `IsNonnegResidual N`: `N` is a "non-negative matrix" in the sense needed in Section 2, namely
  entrywise non-negative and positive semidefinite.
* `IsPartialAlgDecomp M v D B`: `B` is a partial algebraic decomposition of `(M, v, D)`.
* `ColLexLE` and `RevLexOrdered`: the lexicographic order on columns, and matrices whose columns
  appear in reverse lexicographic order.

## Main results

* `IsAlgDecomp.isPartialAlgDecomp`: an algebraic decomposition is a partial algebraic
  decomposition.
* `lemma_2_3_deleteCol` (Lemma 2.3): deleting a column from a partial algebraic decomposition
  gives another partial algebraic decomposition.
* `exists_perm_revLexOrdered` and `IsAlgDecomp.submatrix_equiv`: the columns of an algebraic
  decomposition can be permuted into reverse lexicographic order.

Theorem 2.2 (rank reduction) is in `RankReduction.lean`, and the "new column" conditions and
Theorem 2.4 are in `NewColumn.lean`.

Most definitions here are not exposed to other modules; each comes with an unfolding lemma
(`isDecomposition_iff`, `residual_apply`, ...).
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-! ### Decompositions and algebraic decompositions -/

section Definitions

variable {n m : ℕ} {ι K : Type*} [Field K]

/-- A **decomposition** of an `n × n` matrix `M` with non-negative integer entries is an `n × m`
matrix `A` with non-negative integer entries such that `M = A * Aᵀ` (Section 2). -/
def IsDecomposition (M : Matrix (Fin n) (Fin n) ℕ) (A : Matrix (Fin n) (Fin m) ℕ) : Prop :=
  M = A * Aᵀ

/-- The **algebraic conditions** on a column `w`, determined by vectors `v i` and a number `D`
(Section 2): for each `i`, the dot product `v i ⬝ w` is an Ostrik $d$-number and divides `D` as an
algebraic integer. -/
def IsAlgCol (v : ι → Fin n → K) (D : K) (w : Fin n → ℕ) : Prop :=
  ∀ i : ι,
    IsOstrikDNumber (∑ j : Fin n, (w j : K) * v i j) ∧
    AlgIntDvd (∑ j : Fin n, (w j : K) * v i j) D

/-- An **algebraic decomposition** of `(M, v, D)` is a decomposition `A` of `M` each of whose
columns satisfies the algebraic conditions determined by `v` and `D` (Section 2). -/
def IsAlgDecomp (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (A : Matrix (Fin n) (Fin m) ℕ) : Prop :=
  IsDecomposition M A ∧ ∀ j : Fin m, IsAlgCol v D (fun i => A i j)

lemma isDecomposition_iff (M : Matrix (Fin n) (Fin n) ℕ) (A : Matrix (Fin n) (Fin m) ℕ) :
    IsDecomposition M A ↔ M = A * Aᵀ := Iff.rfl

lemma isAlgCol_iff (v : ι → Fin n → K) (D : K) (w : Fin n → ℕ) :
    IsAlgCol v D w ↔
      ∀ i : ι, IsOstrikDNumber (∑ j : Fin n, (w j : K) * v i j) ∧
        AlgIntDvd (∑ j : Fin n, (w j : K) * v i j) D := Iff.rfl

lemma isAlgDecomp_iff (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (A : Matrix (Fin n) (Fin m) ℕ) :
    IsAlgDecomp M v D A ↔
      IsDecomposition M A ∧ ∀ j : Fin m, IsAlgCol v D (fun i => A i j) := Iff.rfl

lemma IsAlgDecomp.isDecomposition {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) : IsDecomposition M A :=
  hA.left

lemma IsAlgDecomp.isAlgCol {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) (j : Fin m) :
    IsAlgCol v D (fun i => A i j) :=
  hA.right j

/-- A decomposition of `M` exhibits `M` as a symmetric matrix. -/
lemma IsDecomposition.isSymm {M : Matrix (Fin n) (Fin n) ℕ} {A : Matrix (Fin n) (Fin m) ℕ}
    (hA : IsDecomposition M A) : M.IsSymm := by
  rw [hA, Matrix.IsSymm, transpose_mul, transpose_transpose]

end Definitions

/-! ### The residual of a partial decomposition -/

section Residual

variable {n k : ℕ}

/-- The rank one integer matrix `w wᵀ` attached to a column `w` with natural number entries. -/
def outer (w : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  vecMulVec (fun i => (w i : ℤ)) (fun j => (w j : ℤ))

/-- The **residual** `M - B * Bᵀ` of an `n × k` matrix `B` with respect to `M`, as an integer
matrix. A decomposition of `M` is a matrix with zero residual, and the search of Section 2
extends `B` one column at a time while keeping the residual non-negative. -/
def residual (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin k) ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  M.map (Nat.cast : ℕ → ℤ) - (B * Bᵀ).map (Nat.cast : ℕ → ℤ)

lemma outer_apply (w : Fin n → ℕ) (i j : Fin n) : outer w i j = (w i : ℤ) * (w j : ℤ) := by rfl

lemma outer_eq_of (w : Fin n → ℕ) :
    outer w = Matrix.of fun i j => (w i : ℤ) * (w j : ℤ) := by rfl

lemma residual_def (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin k) ℕ) :
    residual M B = M.map (Nat.cast : ℕ → ℤ) - (B * Bᵀ).map (Nat.cast : ℕ → ℤ) := by rfl

lemma residual_apply (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin k) ℕ)
    (i j : Fin n) :
    residual M B i j = (M i j : ℤ) - ∑ c : Fin k, (B i c : ℤ) * (B j c : ℤ) := by
  simp [residual, Matrix.mul_apply]

/-- The Gram matrix `B * Bᵀ` is the sum of the rank one matrices `b bᵀ` over the columns `b`
of `B`. -/
lemma map_natCast_mul_transpose (B : Matrix (Fin n) (Fin k) ℕ) :
    (B * Bᵀ).map (Nat.cast : ℕ → ℤ) = ∑ c : Fin k, outer fun i => B i c := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, outer_apply]

/-- The residual is `M` minus the sum of `b bᵀ` over the columns `b` of `B`. -/
lemma residual_eq_sub_sum (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin k) ℕ) :
    residual M B = M.map (Nat.cast : ℕ → ℤ) - ∑ c : Fin k, outer fun i => B i c := by
  rw [residual, map_natCast_mul_transpose]

/-- A decomposition has zero residual. -/
lemma IsDecomposition.residual_eq_zero {M : Matrix (Fin n) (Fin n) ℕ}
    {A : Matrix (Fin n) (Fin k) ℕ} (hA : IsDecomposition M A) : residual M A = 0 := by
  rw [residual, ← hA, sub_self]

/-- Deleting the column `j₀` of `B` adds the rank one matrix of that column to the residual. -/
lemma residual_deleteCol (M : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin (k + 1)) ℕ)
    (j₀ : Fin (k + 1)) :
    residual M (B.submatrix id j₀.succAbove) = residual M B + outer fun i => B i j₀ := by
  rw [residual_eq_sub_sum, residual_eq_sub_sum, Fin.sum_univ_succAbove _ j₀]
  simp only [submatrix_apply, id_eq]
  abel

end Residual

/-! ### Non-negative residuals and partial algebraic decompositions -/

section NonnegResidual

variable {n k : ℕ} {ι K : Type*} [Field K]

/-- An integer matrix `N` is a **non-negative matrix**, in the sense required of the residuals
`M - B * Bᵀ` in Section 2, when it is entrywise non-negative and positive semidefinite over `ℝ`.

The paper only says "non-negative matrix". Both readings are needed: entrywise non-negativity
makes condition (4) of a new column a consequence of condition (6), and positive semidefiniteness
is what the paper tests numerically. -/
def IsNonnegResidual (N : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, 0 ≤ N i j) ∧ (N.map (Int.cast : ℤ → ℝ)).PosSemidef

/-- A **partial algebraic decomposition** of `(M, v, D)` is a matrix `B` with non-negative
integer entries such that the residual `M - B * Bᵀ` is a non-negative matrix and every column of
`B` satisfies the algebraic conditions determined by `v` and `D` (Section 2). -/
def IsPartialAlgDecomp (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (B : Matrix (Fin n) (Fin k) ℕ) : Prop :=
  IsNonnegResidual (residual M B) ∧ ∀ j : Fin k, IsAlgCol v D (fun i => B i j)

lemma isNonnegResidual_iff (N : Matrix (Fin n) (Fin n) ℤ) :
    IsNonnegResidual N ↔
      (∀ i j : Fin n, 0 ≤ N i j) ∧ (N.map (Int.cast : ℤ → ℝ)).PosSemidef := Iff.rfl

lemma isPartialAlgDecomp_iff (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (B : Matrix (Fin n) (Fin k) ℕ) :
    IsPartialAlgDecomp M v D B ↔
      IsNonnegResidual (residual M B) ∧ ∀ j : Fin k, IsAlgCol v D (fun i => B i j) := Iff.rfl

lemma IsPartialAlgDecomp.isNonnegResidual {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K}
    {D : K} {B : Matrix (Fin n) (Fin k) ℕ} (hB : IsPartialAlgDecomp M v D B) :
    IsNonnegResidual (residual M B) :=
  hB.left

lemma IsPartialAlgDecomp.isAlgCol {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K}
    {D : K} {B : Matrix (Fin n) (Fin k) ℕ} (hB : IsPartialAlgDecomp M v D B) (j : Fin k) :
    IsAlgCol v D (fun i => B i j) :=
  hB.right j

lemma isNonnegResidual_zero (n : ℕ) : IsNonnegResidual (0 : Matrix (Fin n) (Fin n) ℤ) :=
  ⟨fun _ _ => le_rfl, by simpa using PosSemidef.zero⟩

lemma isNonnegResidual_add {N₁ N₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsNonnegResidual N₁) (h₂ : IsNonnegResidual N₂) : IsNonnegResidual (N₁ + N₂) := by
  refine ⟨fun i j => add_nonneg (h₁.left i j) (h₂.left i j), ?_⟩
  have hmap : (N₁ + N₂).map (Int.cast : ℤ → ℝ) =
      N₁.map (Int.cast : ℤ → ℝ) + N₂.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_add _ Int.cast_add N₁ N₂
  rw [hmap]
  exact h₁.right.add h₂.right

lemma isNonnegResidual_sum {α : Type*} (s : Finset α) {N : α → Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ a ∈ s, IsNonnegResidual (N a)) : IsNonnegResidual (∑ a ∈ s, N a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegResidual_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNonnegResidual_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The rank one matrix `w wᵀ` is a non-negative matrix. -/
lemma outer_isNonnegResidual (w : Fin n → ℕ) : IsNonnegResidual (outer w) := by
  refine ⟨fun i j => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hmap : (outer w).map (Int.cast : ℤ → ℝ) =
      vecMulVec (fun i => (w i : ℝ)) (star fun i => (w i : ℝ)) := by
    ext i j
    simp [outer_apply, vecMulVec_apply]
  rw [hmap]
  exact posSemidef_vecMulVec_self_star _

/-- The rank one matrix `w wᵀ`, written out entrywise, is a non-negative matrix. -/
lemma isNonnegResidual_outer (w : Fin n → ℕ) :
    IsNonnegResidual (Matrix.of fun i j => (w i : ℤ) * (w j : ℤ)) :=
  outer_isNonnegResidual w

/-- A Gram matrix `C * Cᵀ` is a non-negative matrix. -/
lemma isNonnegResidual_mul_transpose (C : Matrix (Fin n) (Fin k) ℕ) :
    IsNonnegResidual ((C * Cᵀ).map (Nat.cast : ℕ → ℤ)) := by
  rw [map_natCast_mul_transpose]
  exact isNonnegResidual_sum _ fun c _ => outer_isNonnegResidual _

end NonnegResidual

/-! ### Partial algebraic decompositions and Lemma 2.3 -/

section PartialAlgDecomp

variable {n m k : ℕ} {ι K : Type*} [Field K]

/-- "In particular an algebraic decomposition is a partial algebraic decomposition"
(Section 2): its residual is zero. -/
lemma IsAlgDecomp.isPartialAlgDecomp {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K}
    {D : K} {A : Matrix (Fin n) (Fin m) ℕ} (hA : IsAlgDecomp M v D A) :
    IsPartialAlgDecomp M v D A := by
  refine ⟨?_, hA.isAlgCol⟩
  rw [hA.isDecomposition.residual_eq_zero]
  exact isNonnegResidual_zero n

/-- **Lemma 2.3**: deleting a column from a partial algebraic decomposition gives another
partial algebraic decomposition.

Deleting the column `b` replaces the residual `N` by `N + b bᵀ`, and `b bᵀ` is a non-negative
matrix. -/
theorem lemma_2_3_deleteCol {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K}
    {B : Matrix (Fin n) (Fin (k + 1)) ℕ} (hB : IsPartialAlgDecomp M v D B)
    (j₀ : Fin (k + 1)) :
    IsPartialAlgDecomp M v D (B.submatrix id j₀.succAbove) := by
  refine ⟨?_, fun j => hB.isAlgCol (j₀.succAbove j)⟩
  rw [residual_deleteCol]
  exact isNonnegResidual_add hB.isNonnegResidual (outer_isNonnegResidual _)

end PartialAlgDecomp

/-! ### The lexicographic order on columns -/

section LexOrder

variable {n k : ℕ}

/-- The lexicographic order `u ≤ v` on columns `Fin n → ℕ`, comparing entries from the top. It is
Mathlib's order on `Lex (Fin n → ℕ)`. -/
def ColLexLE (u v : Fin n → ℕ) : Prop :=
  toLex u ≤ toLex v

/-- The columns of `B` appear in **reverse lexicographic order**: they weakly decrease from left
to right (Section 1). -/
def RevLexOrdered (B : Matrix (Fin n) (Fin k) ℕ) : Prop :=
  ∀ j₁ j₂ : Fin k, j₁ ≤ j₂ → ColLexLE (fun i => B i j₂) (fun i => B i j₁)

lemma colLexLE_iff_toLex_le (u v : Fin n → ℕ) : ColLexLE u v ↔ toLex u ≤ toLex v := Iff.rfl

lemma revLexOrdered_iff (B : Matrix (Fin n) (Fin k) ℕ) :
    RevLexOrdered B ↔
      ∀ j₁ j₂ : Fin k, j₁ ≤ j₂ → ColLexLE (fun i => B i j₂) (fun i => B i j₁) := Iff.rfl

lemma colLexLE_refl (u : Fin n → ℕ) : ColLexLE u u :=
  le_rfl

lemma colLexLE_trans {u v w : Fin n → ℕ} (huv : ColLexLE u v) (hvw : ColLexLE v w) :
    ColLexLE u w :=
  le_trans huv hvw

/-- `u ≤ v` lexicographically exactly when `u k ≤ v k` at every position `k` up to which `u` and
`v` agree. This is the form in which condition (3) of a new column is stated in Section 2. -/
lemma colLexLE_iff (u v : Fin n → ℕ) :
    ColLexLE u v ↔ ∀ k : Fin n, (∀ i : Fin n, i < k → u i = v i) → u k ≤ v k := by
  -- Unfold `ColLexLE` and express `≤` on the linear order `Lex (Fin n → ℕ)` as `¬ >`.
  rw [ColLexLE, ← not_lt]
  constructor
  · intro h k hagree
    by_contra hlt
    exact h ⟨k, fun i hi => (hagree i hi).symm, not_le.mp hlt⟩
  · rintro h ⟨k, hagree, hvk⟩
    exact (h k fun i hi => (hagree i hi).symm).not_gt hvk

end LexOrder

/-! ### Permuting columns

A decomposition is only determined up to the order of its columns. Reverse lexicographic order
is a normal form: every matrix can be brought into it by permuting columns, and permuting
columns preserves algebraic decompositions. -/

section PermuteColumns

variable {n m m' : ℕ}

/-- The columns of any matrix can be permuted into reverse lexicographic order. -/
theorem exists_perm_revLexOrdered (A : Matrix (Fin n) (Fin m) ℕ) :
    ∃ σ : Equiv.Perm (Fin m), RevLexOrdered (A.submatrix id σ) := by
  let f : Fin m → (Lex (Fin n → ℕ))ᵒᵈ := fun j => OrderDual.toDual (toLex fun i => A i j)
  refine ⟨Tuple.sort f, (revLexOrdered_iff _).mpr fun j₁ j₂ hj => ?_⟩
  exact (colLexLE_iff_toLex_le _ _).mpr (Tuple.monotone_sort f hj)

/-- Permuting the columns of an algebraic decomposition gives an algebraic decomposition. -/
theorem IsAlgDecomp.submatrix_equiv {ι K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) ℕ} {v : ι → Fin n → K} {D : K} {A : Matrix (Fin n) (Fin m) ℕ}
    (hA : IsAlgDecomp M v D A) (e : Fin m' ≃ Fin m) : IsAlgDecomp M v D (A.submatrix id e) := by
  rw [isAlgDecomp_iff, isDecomposition_iff] at hA ⊢
  obtain ⟨hM, hCols⟩ := hA
  refine ⟨?_, fun j => hCols (e j)⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hM]

end PermuteColumns

end Papers.arxiv_1404_3955
