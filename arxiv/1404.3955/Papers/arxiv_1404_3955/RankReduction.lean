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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1404_3955.AlgebraicDecomposition

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Theorem 2.2: rank reduction

This module formalizes Theorem 2.2 of Morrison and Walker (arXiv:1404.3955v1).

Let `M` be a symmetric `n × n` matrix of rank `r` whose top left `r × r` block `M'` is
nonsingular. The theorem says that there is a rational `n × r` matrix `R` with
`M = R * M' * Rᵀ`, and that the decompositions `A` of `M` are exactly the matrices `R * A'` with
non-negative integer entries, for `A'` a decomposition of `M'`; here `A'` consists of the first
`r` rows of `A`. The same holds for algebraic decompositions, with the vectors `v i` replaced by
`v i ᵥ* R`.

## How the statements here differ from the paper

* The paper asserts that `R` is unique. This needs a normalization: we require that the rows of
  `R` singled out by `M'` form the identity matrix, which is how `R` is chosen in Section 3. With
  this normalization `R` is unique (`theorem_2_2_existsUnique_R`, `theorem_2_2_reduce`), and
  without it uniqueness fails (`theorem_2_2_unnormalized_not_unique`).
* The paper's last sentence asks for "algebraic decompositions of `(M', {v i ᵥ* R}, D)` with
  non-negative integer entries". The intended condition, stated here, is that `R * A'` has
  non-negative integer entries: `↑ℚ A = R * ↑ℚ A'` for a natural number matrix `A`.
* Section 3 applies the theorem to a nonsingular `r × r` submatrix of `M` on rows and columns
  that are not the first `r`. We therefore prove everything for an arbitrary choice
  `idx : Fin r → Fin n` of rows (`rank_reduction_idx_existsUnique_R`,
  `rank_reduction_idx_decomp_iff`, `rank_reduction_idx_algDecomp_iff`), and obtain Theorem 2.2
  as the case `idx = Fin.castLE hr`.

## Notation

`↑ℚ M` (in the scope `Papers.arxiv_1404_3955.MatrixCast`) is the natural number matrix `M`
regarded as a matrix of rational numbers, that is `M.map Nat.cast`.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-- `↑ℚ M` is the natural number matrix `M` regarded as a matrix of rational numbers. -/
scoped[Papers.arxiv_1404_3955.MatrixCast] notation:max "↑ℚ " M:max =>
  Matrix.map M (Nat.cast : ℕ → ℚ)

open scoped MatrixCast

/-! ### Rational matrices -/

section Rational

variable {n r m : ℕ}

/-- A rational matrix `E` with `E * Eᵀ = 0` is zero. -/
lemma eq_zero_of_mul_transpose_eq_zero (E : Matrix (Fin n) (Fin m) ℚ) (hE : E * Eᵀ = 0) :
    E = 0 := by
  rwa [← conjTranspose_eq_transpose_of_trivial, self_mul_conjTranspose_eq_zero] at hE

/-- Two rational matrices `X` and `Y` with `X * Xᵀ = X * Yᵀ = Y * Yᵀ` are equal, since then
`(X - Y) * (X - Y)ᵀ = 0`. -/
private lemma eq_of_mul_transpose_eq {X Y : Matrix (Fin n) (Fin m) ℚ}
    (hXY : X * Yᵀ = X * Xᵀ) (hYY : Y * Yᵀ = X * Xᵀ) : X = Y := by
  have hYX : Y * Xᵀ = X * Xᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hXY
  refine sub_eq_zero.mp (eq_zero_of_mul_transpose_eq_zero _ ?_)
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hXY, hYX, hYY]
  abel

/-- If the rows `idx` of `R` form the identity matrix, then the columns `idx` of `X * Rᵀ` are the
columns of `X`. -/
private lemma submatrix_mul_transpose_of_submatrix_eq_one {R : Matrix (Fin n) (Fin r) ℚ}
    {idx : Fin r → Fin n} (hR : R.submatrix idx id = 1) (X : Matrix (Fin m) (Fin r) ℚ) :
    (X * Rᵀ).submatrix id idx = X := by
  rw [submatrix_mul X Rᵀ id id idx Function.bijective_id, submatrix_id_id, ← transpose_submatrix,
    hR, transpose_one, Matrix.mul_one]

/-- If `M` has rank `r` and its `r × r` submatrix on the rows and columns `idx` is nonsingular,
then the `r` columns `idx` of `M` span the column space of `M`. -/
private lemma range_mulVecLin_submatrix_eq (M : Matrix (Fin n) (Fin n) ℚ) (idx : Fin r → Fin n)
    (hRank : M.rank = r) (hUnit : IsUnit (M.submatrix idx idx).det) :
    LinearMap.range (M.submatrix id idx).mulVecLin = LinearMap.range M.mulVecLin := by
  have hle : LinearMap.range (M.submatrix id idx).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin, range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨idx j, rfl⟩
  have hrank : (M.submatrix id idx).rank = M.rank := by
    refine le_antisymm (rank_submatrix_le M id idx) ?_
    calc M.rank = (M.submatrix idx idx).rank := by
          rw [hRank, rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hUnit), Fintype.card_fin]
      _ ≤ (M.submatrix id idx).rank := rank_submatrix_le (M.submatrix id idx) idx id
  exact Submodule.eq_of_le_of_finrank_eq hle hrank

/-- Writing `L` for the columns `idx` of a symmetric matrix `M` of rank `r`, and `M'` for the
nonsingular `r × r` submatrix of `M` on the rows and columns `idx`, we have
`M = L * M'⁻¹ * Lᵀ`. -/
private lemma eq_submatrix_mul_inv_mul_transpose (M : Matrix (Fin n) (Fin n) ℚ) (hSymm : M.IsSymm)
    (idx : Fin r → Fin n) (hRank : M.rank = r) (hUnit : IsUnit (M.submatrix idx idx).det) :
    M = M.submatrix id idx * (M.submatrix idx idx)⁻¹ * (M.submatrix id idx)ᵀ := by
  refine ext_of_mulVec_single fun j => ?_
  -- Column `j` of `M` is a combination `L *ᵥ y` of the columns `idx`.
  obtain ⟨y, hy⟩ : ∃ y, M.submatrix id idx *ᵥ y = M.col j := by
    have hj : M.col j ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, mulVec_single_one M j⟩
    rwa [← range_mulVecLin_submatrix_eq M idx hRank hUnit] at hj
  -- Restricting to the rows `idx` and using the symmetry of `M` gives `Lᵀ e_j = M' *ᵥ y`.
  have hrows : (M.submatrix id idx)ᵀ *ᵥ Pi.single j 1 = M.submatrix idx idx *ᵥ y := by
    rw [mulVec_single_one, transpose_submatrix, hSymm.eq]
    ext i
    exact (congrFun hy (idx i)).symm
  rw [← mulVec_mulVec, hrows, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ hUnit, hy,
    mulVec_single_one]

/-- **Theorem 2.2**, existence and uniqueness of `R`, for an arbitrary choice `idx` of `r` rows
and columns: if the symmetric rational matrix `M` has rank `r` and its submatrix `M'` on the rows
and columns `idx` is nonsingular, then there is a unique `n × r` matrix `R` whose rows `idx` form
the identity matrix and with `M = R * M' * Rᵀ`. Explicitly, `R = L * M'⁻¹`, where `L` consists of
the columns `idx` of `M`. -/
theorem rank_reduction_idx_existsUnique_R (M : Matrix (Fin n) (Fin n) ℚ) (hSymm : M.IsSymm)
    (idx : Fin r → Fin n) (hRank : M.rank = r) (hUnit : IsUnit (M.submatrix idx idx).det) :
    ∃! R : Matrix (Fin n) (Fin r) ℚ,
      (∀ i j : Fin r, R (idx i) j = (1 : Matrix (Fin r) (Fin r) ℚ) i j) ∧
      M = R * M.submatrix idx idx * Rᵀ := by
  have hSymm' : (M.submatrix idx idx)ᵀ = M.submatrix idx idx := by
    rw [transpose_submatrix, hSymm.eq]
  refine ⟨M.submatrix id idx * (M.submatrix idx idx)⁻¹, ⟨fun i j => ?_, ?_⟩, ?_⟩
  · -- Row `idx i` of `L` is row `i` of `M'`, so row `idx i` of `L * M'⁻¹` is row `i` of `1`.
    have hrow : (M.submatrix id idx * (M.submatrix idx idx)⁻¹) (idx i) j =
        (M.submatrix idx idx * (M.submatrix idx idx)⁻¹) i j := rfl
    rw [hrow, mul_nonsing_inv _ hUnit]
  · rw [nonsing_inv_mul_cancel_right _ _ hUnit, transpose_mul, transpose_nonsing_inv, hSymm',
      ← Matrix.mul_assoc]
    exact eq_submatrix_mul_inv_mul_transpose M hSymm idx hRank hUnit
  · -- The columns `idx` of `M = R * M' * Rᵀ` are `R * M'`, so `R = L * M'⁻¹`.
    rintro R ⟨hRId, hRM⟩
    have hL : M.submatrix id idx = R * M.submatrix idx idx := by
      conv_lhs => rw [hRM]
      exact submatrix_mul_transpose_of_submatrix_eq_one (Matrix.ext hRId) _
    rw [hL, mul_nonsing_inv_cancel_right _ _ hUnit]

/-- **Theorem 2.2**, existence and uniqueness of `R`: if the symmetric rational matrix `M` has
rank `r` and its top left `r × r` block `M'` is nonsingular, then there is a unique `n × r`
matrix `R` whose top `r × r` block is the identity matrix and with `M = R * M' * Rᵀ`.

The paper omits the normalization of the top block, without which `R` is not unique; see
`theorem_2_2_unnormalized_not_unique`. -/
theorem theorem_2_2_existsUnique_R {n r : ℕ} (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) ℚ) (hSymm : M.IsSymm)
    (hRank : M.rank = r)
    (hUnit : IsUnit (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).det) :
    ∃! R : Matrix (Fin n) (Fin r) ℚ,
      (∀ i j : Fin r, R (Fin.castLE hr i) j = (1 : Matrix (Fin r) (Fin r) ℚ) i j) ∧
      M = R * M.submatrix (Fin.castLE hr) (Fin.castLE hr) * Rᵀ :=
  rank_reduction_idx_existsUnique_R M hSymm (Fin.castLE hr) hRank hUnit

end Rational

/-! ### Decompositions -/

section Decomposition

variable {n r m : ℕ}

/-- `A` is a decomposition of `M` exactly when `M = A * Aᵀ` holds over `ℚ`. -/
private lemma isDecomposition_iff_ratCast (M : Matrix (Fin n) (Fin n) ℕ)
    (A : Matrix (Fin n) (Fin m) ℕ) :
    IsDecomposition M A ↔ ↑ℚ M = ↑ℚ A * (↑ℚ A)ᵀ := by
  have hmul : ↑ℚ (A * Aᵀ) = ↑ℚ A * (↑ℚ A)ᵀ := Matrix.map_mul (f := Nat.castRingHom ℚ)
  rw [isDecomposition_iff, ← hmul]
  exact (Matrix.map_injective Nat.cast_injective).eq_iff.symm

/-- If `M = R * M' * Rᵀ` and `A'` is a decomposition of `M'`, then any natural number matrix `A`
equal to `R * A'` is a decomposition of `M`. -/
private lemma isDecomposition_of_eq_mul {M : Matrix (Fin n) (Fin n) ℕ}
    {M' : Matrix (Fin r) (Fin r) ℕ} {R : Matrix (Fin n) (Fin r) ℚ}
    (hRM : ↑ℚ M = R * ↑ℚ M' * Rᵀ) {A : Matrix (Fin n) (Fin m) ℕ}
    {A' : Matrix (Fin r) (Fin m) ℕ} (hA' : IsDecomposition M' A') (hRA : ↑ℚ A = R * ↑ℚ A') :
    IsDecomposition M A := by
  rw [isDecomposition_iff_ratCast] at hA' ⊢
  rw [hRM, hA', hRA, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Theorem 2.2**, decompositions, for an arbitrary choice `idx` of `r` rows and columns.
Suppose the rows `idx` of the rational matrix `R` form the identity matrix and
`M = R * M' * Rᵀ`, where `M'` is the submatrix of `M` on the rows and columns `idx`. Then `A` is
a decomposition of `M` if and only if its rows `idx` form a decomposition `A'` of `M'` and
`A = R * A'`.

With `idx = Fin.castLE hr` this is the second claim of Theorem 2.2; Section 3 uses another
choice of `idx`. -/
theorem rank_reduction_idx_decomp_iff
    (M : Matrix (Fin n) (Fin n) ℕ)
    (idx : Fin r → Fin n)
    (R : Matrix (Fin n) (Fin r) ℚ)
    (hRId : ∀ i j : Fin r, R (idx i) j = (1 : Matrix (Fin r) (Fin r) ℚ) i j)
    (hRM : ↑ℚ M = R * ↑ℚ (M.submatrix idx idx) * Rᵀ)
    (A : Matrix (Fin n) (Fin m) ℕ) :
    IsDecomposition M A ↔
      IsDecomposition (M.submatrix idx idx) (A.submatrix idx id) ∧
      ↑ℚ A = R * ↑ℚ (A.submatrix idx id) := by
  refine ⟨fun hA => ?_, fun ⟨hA', hRA⟩ => isDecomposition_of_eq_mul hRM hA' hRA⟩
  -- The rows `idx` of a decomposition of `M` form a decomposition of `M'`.
  have hA' : IsDecomposition (M.submatrix idx idx) (A.submatrix idx id) := by
    rw [isDecomposition_iff] at hA ⊢
    rw [hA, submatrix_mul A Aᵀ idx id idx Function.bijective_id, transpose_submatrix]
  refine ⟨hA', ?_⟩
  -- Write `X = A` and `Y = R * A'`. We show `X * Yᵀ = X * Xᵀ = Y * Yᵀ`, all equal to `M`.
  rw [isDecomposition_iff_ratCast] at hA hA'
  refine eq_of_mul_transpose_eq ?_ ?_
  · -- `X * A'ᵀ` consists of the columns `idx` of `X * Xᵀ = R * M' * Rᵀ`, which are `R * M'`.
    have hcols : ↑ℚ A * (↑ℚ (A.submatrix idx id))ᵀ = R * ↑ℚ (M.submatrix idx idx) := by
      rw [← submatrix_mul_transpose_of_submatrix_eq_one (Matrix.ext hRId)
        (R * ↑ℚ (M.submatrix idx idx)), ← hRM, hA,
        submatrix_mul _ _ id id idx Function.bijective_id, submatrix_id_id]
      rfl
    rw [transpose_mul, ← Matrix.mul_assoc, hcols, ← hRM, hA]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Rᵀ, ← hA', ← Matrix.mul_assoc,
      ← hRM, hA]

end Decomposition

/-! ### Algebraic decompositions -/

section Algebraic

variable {n r m : ℕ}

/-- The identity `v ⬝ (R w') = (v R) ⬝ w'` from the proof of Theorem 2.2, for a column `w` of
natural numbers equal to `R w'`. -/
lemma dot_mulVec_R {K : Type*} [Field K] [CharZero K] (v : Fin n → K) (R : Matrix (Fin n) (Fin r) ℚ)
    (w : Fin n → ℕ) (w' : Fin r → ℕ)
    (hw : ∀ i : Fin n, (w i : ℚ) = ∑ c : Fin r, R i c * (w' c : ℚ)) :
    ∑ i : Fin n, (w i : K) * v i =
      ∑ c : Fin r, (w' c : K) * (∑ i : Fin n, v i * (R i c : K)) := by
  have hwK : ∀ i : Fin n, (w i : K) = ∑ c : Fin r, (R i c : K) * (w' c : K) := fun i => by
    simpa using congrArg (Rat.cast : ℚ → K) (hw i)
  calc ∑ i : Fin n, (w i : K) * v i
      = ∑ i : Fin n, ∑ c : Fin r, (w' c : K) * (v i * (R i c : K)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hwK i, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c : Fin r, ∑ i : Fin n, (w' c : K) * (v i * (R i c : K)) := Finset.sum_comm
    _ = ∑ c : Fin r, (w' c : K) * (∑ i : Fin n, v i * (R i c : K)) := by
        simp only [Finset.mul_sum]

/-- The last step of the proof of Theorem 2.2: if `A = R * A'`, then a column of `A` satisfies
the algebraic conditions for `v` exactly when the corresponding column of `A'` satisfies the
algebraic conditions for the vectors `v a ᵥ* R`. -/
lemma isAlgCol_iff_of_eq_mul {ι K : Type*} [Field K] [CharZero K] {v : ι → Fin n → K} {D : K}
    {R : Matrix (Fin n) (Fin r) ℚ}
    {A : Matrix (Fin n) (Fin m) ℕ} {A' : Matrix (Fin r) (Fin m) ℕ}
    (hRA : ↑ℚ A = R * ↑ℚ A') (j : Fin m) :
    IsAlgCol v D (fun i => A i j) ↔
      IsAlgCol (fun a c => ∑ i : Fin n, v a i * (R i c : K)) D (fun c => A' c j) := by
  have hw : ∀ i : Fin n, (A i j : ℚ) = ∑ c : Fin r, R i c * (A' c j : ℚ) := fun i =>
    congrFun (congrFun hRA i) j
  simp only [isAlgCol_iff, dot_mulVec_R _ R _ _ hw]

/-- **Theorem 2.2**, algebraic decompositions, for an arbitrary choice `idx` of `r` rows and
columns. Under the hypotheses of `rank_reduction_idx_decomp_iff`, `A` is an algebraic
decomposition of `(M, v, D)` if and only if its rows `idx` form an algebraic decomposition `A'`
of `(M', {v a ᵥ* R}, D)` and `A = R * A'`.

This is the form in which Section 3 uses the theorem. -/
theorem rank_reduction_idx_algDecomp_iff {ι K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin n) (Fin n) ℕ) (v : ι → Fin n → K) (D : K)
    (idx : Fin r → Fin n)
    (R : Matrix (Fin n) (Fin r) ℚ)
    (hRId : ∀ i j : Fin r, R (idx i) j = (1 : Matrix (Fin r) (Fin r) ℚ) i j)
    (hRM : ↑ℚ M = R * ↑ℚ (M.submatrix idx idx) * Rᵀ)
    (A : Matrix (Fin n) (Fin m) ℕ) :
    IsAlgDecomp M v D A ↔
      IsAlgDecomp (M.submatrix idx idx)
        (fun a c => ∑ i : Fin n, v a i * (R i c : K)) D (A.submatrix idx id) ∧
      ↑ℚ A = R * ↑ℚ (A.submatrix idx id) := by
  have hDecomp := rank_reduction_idx_decomp_iff M idx R hRId hRM A
  rw [isAlgDecomp_iff, isAlgDecomp_iff]
  constructor
  · rintro ⟨hA, hAlg⟩
    obtain ⟨hA', hRA⟩ := hDecomp.mp hA
    exact ⟨⟨hA', fun j => (isAlgCol_iff_of_eq_mul hRA j).mp (hAlg j)⟩, hRA⟩
  · rintro ⟨⟨hA', hAlg'⟩, hRA⟩
    exact ⟨hDecomp.mpr ⟨hA', hRA⟩, fun j => (isAlgCol_iff_of_eq_mul hRA j).mpr (hAlg' j)⟩

end Algebraic

/-! ### Theorem 2.2 -/

/-- **Theorem 2.2** (rank reduction). Let `M` be a symmetric `n × n` matrix with non-negative
integer entries of rank `r`, whose top left `r × r` block `M'` is nonsingular. Then there is a
unique rational `n × r` matrix `R` such that

* the top `r × r` block of `R` is the identity matrix,
* `M = R * M' * Rᵀ`,
* a matrix `A` is a decomposition of `M` if and only if its first `r` rows form a decomposition
  `A'` of `M'` and `A = R * A'`, and
* for any vectors `v` and number `D`, a matrix `A` is an algebraic decomposition of `(M, v, D)`
  if and only if its first `r` rows form an algebraic decomposition `A'` of
  `(M', {v a ᵥ* R}, D)` and `A = R * A'`.

Thus the (algebraic) decompositions of `M` are exactly the matrices `R * A'` with non-negative
integer entries, for `A'` an (algebraic) decomposition of `M'`.

The paper does not normalize the top block of `R`; uniqueness then fails, see
`theorem_2_2_unnormalized_not_unique`. -/
theorem theorem_2_2_reduce {n r : ℕ} (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) ℕ) (hSymm : M.IsSymm)
    (hRank : (↑ℚ M).rank = r)
    (hUnit : IsUnit (↑ℚ (M.submatrix (Fin.castLE hr) (Fin.castLE hr))).det) :
    ∃! R : Matrix (Fin n) (Fin r) ℚ,
      (∀ i j : Fin r, R (Fin.castLE hr i) j = (1 : Matrix (Fin r) (Fin r) ℚ) i j) ∧
      ↑ℚ M = R * ↑ℚ (M.submatrix (Fin.castLE hr) (Fin.castLE hr)) * Rᵀ ∧
      (∀ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℕ),
        IsDecomposition M A ↔
          IsDecomposition (M.submatrix (Fin.castLE hr) (Fin.castLE hr))
            (A.submatrix (Fin.castLE hr) id) ∧
          ↑ℚ A = R * ↑ℚ (A.submatrix (Fin.castLE hr) id)) ∧
      (∀ {ι K : Type} [Field K] [CharZero K] (v : ι → Fin n → K) (D : K)
          (m : ℕ) (A : Matrix (Fin n) (Fin m) ℕ),
        IsAlgDecomp M v D A ↔
          IsAlgDecomp (M.submatrix (Fin.castLE hr) (Fin.castLE hr))
            (fun a c => ∑ i : Fin n, v a i * (R i c : K)) D
            (A.submatrix (Fin.castLE hr) id) ∧
          ↑ℚ A = R * ↑ℚ (A.submatrix (Fin.castLE hr) id)) := by
  have hSymmQ : (↑ℚ M).IsSymm := by rw [Matrix.IsSymm, ← transpose_map, hSymm.eq]
  -- Apply the rational statement to `↑ℚ M`, whose top left block is `↑ℚ M'` by definition.
  obtain ⟨R, ⟨hRId, hRM⟩, hRUniq⟩ :=
    theorem_2_2_existsUnique_R hr (↑ℚ M) hSymmQ hRank hUnit
  refine ⟨R, ⟨hRId, hRM, fun m A => ?_, fun v D m A => ?_⟩, ?_⟩
  · exact rank_reduction_idx_decomp_iff M (Fin.castLE hr) R hRId hRM A
  · exact rank_reduction_idx_algDecomp_iff M v D (Fin.castLE hr) R hRId hRM A
  · rintro R' ⟨hR'Id, hR'M, -, -⟩
    exact hRUniq R' ⟨hR'Id, hR'M⟩

/-! ### The normalization of `R` cannot be dropped -/

section Counterexample

variable {n m : ℕ}

/-- For `M` the identity matrix and `R` any permutation matrix, all the properties of `R`
claimed in Theorem 2.2 hold, apart from the normalization of the top block. -/
private lemma permMatrix_reduces_one (σ : Equiv.Perm (Fin n)) :
    ↑ℚ (1 : Matrix (Fin n) (Fin n) ℕ) = σ.permMatrix ℚ * ↑ℚ 1 * (σ.permMatrix ℚ)ᵀ ∧
    (∀ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℕ),
      IsDecomposition 1 A ↔
        ∃ A' : Matrix (Fin n) (Fin m) ℕ,
          IsDecomposition 1 A' ∧ ↑ℚ A = σ.permMatrix ℚ * ↑ℚ A') ∧
    (∀ {ι K : Type} [Field K] [CharZero K] (v : ι → Fin n → K) (D : K)
        (m : ℕ) (A : Matrix (Fin n) (Fin m) ℕ),
      IsAlgDecomp 1 v D A ↔
        ∃ A' : Matrix (Fin n) (Fin m) ℕ,
          IsAlgDecomp 1 (fun a c => ∑ i : Fin n, v a i * (σ.permMatrix ℚ i c : K)) D A' ∧
          ↑ℚ A = σ.permMatrix ℚ * ↑ℚ A') := by
  have hRM : ↑ℚ (1 : Matrix (Fin n) (Fin n) ℕ) = σ.permMatrix ℚ * ↑ℚ 1 * (σ.permMatrix ℚ)ᵀ := by
    rw [Matrix.map_one _ Nat.cast_zero Nat.cast_one, Matrix.mul_one, transpose_permMatrix,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  -- Every `A` is `R * A'`, where `A'` is `A` with its rows permuted by `σ⁻¹`, and `A'` is a
  -- decomposition of the identity matrix whenever `A` is.
  have hRA : ∀ {m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ),
      ↑ℚ A = σ.permMatrix ℚ * ↑ℚ (A.submatrix σ.symm id) := fun A => by
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp
  have hA' : ∀ {m : ℕ} {A : Matrix (Fin n) (Fin m) ℕ}, IsDecomposition 1 A →
      IsDecomposition 1 (A.submatrix σ.symm id) := fun {m A} hA => by
    rw [isDecomposition_iff] at hA ⊢
    rw [transpose_submatrix, ← submatrix_mul A Aᵀ _ id _ Function.bijective_id, ← hA,
      submatrix_one_equiv]
  simp only [isAlgDecomp_iff]
  refine ⟨hRM, fun m A => ⟨fun hA => ⟨_, hA' hA, hRA A⟩, ?_⟩, fun v D m A => ⟨fun hA => ?_, ?_⟩⟩
  · rintro ⟨A', hA', hRA'⟩
    exact isDecomposition_of_eq_mul hRM hA' hRA'
  · exact ⟨_, ⟨hA' hA.left, fun j => (isAlgCol_iff_of_eq_mul (hRA A) j).mp (hA.right j)⟩, hRA A⟩
  · rintro ⟨A', ⟨hA', hAlg'⟩, hRA'⟩
    exact ⟨isDecomposition_of_eq_mul hRM hA' hRA',
      fun j => (isAlgCol_iff_of_eq_mul hRA' j).mpr (hAlg' j)⟩

/-- **Theorem 2.2**, failure of uniqueness without normalization. For `n = r = 2` and
`M = M' = 1`, both the identity matrix `R₁` and the matrix `R₂` swapping the two rows satisfy
every clause of Theorem 2.2 other than the normalization of the top block: `M = R * M' * Rᵀ`,
the decompositions of `M` are the non-negative integer matrices `R * A'` for `A'` a decomposition
of `M'`, and likewise for algebraic decompositions, for every `v` and `D`. So the matrix `R` of
Theorem 2.2 is not unique as the paper states it. -/
theorem theorem_2_2_unnormalized_not_unique :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℕ) (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℚ),
      M.IsSymm ∧ (↑ℚ M).rank = 2 ∧
      IsUnit (↑ℚ M).det ∧
      (∀ R ∈ ({R₁, R₂} : Set (Matrix (Fin 2) (Fin 2) ℚ)),
        ↑ℚ M = R * ↑ℚ M * Rᵀ ∧
        (∀ (m : ℕ) (A : Matrix (Fin 2) (Fin m) ℕ),
          IsDecomposition M A ↔
            ∃ A' : Matrix (Fin 2) (Fin m) ℕ,
              IsDecomposition M A' ∧
              ↑ℚ A = R * ↑ℚ A') ∧
        (∀ {ι K : Type} [Field K] [CharZero K] (v : ι → Fin 2 → K) (D : K)
            (m : ℕ) (A : Matrix (Fin 2) (Fin m) ℕ),
          IsAlgDecomp M v D A ↔
            ∃ A' : Matrix (Fin 2) (Fin m) ℕ,
              IsAlgDecomp M (fun a c => ∑ i : Fin 2, v a i * (R i c : K)) D A' ∧
              ↑ℚ A = R * ↑ℚ A')) ∧
      R₁ ≠ R₂ := by
  have hOne : ↑ℚ (1 : Matrix (Fin 2) (Fin 2) ℕ) = 1 :=
    Matrix.map_one _ Nat.cast_zero Nat.cast_one
  refine ⟨1, (1 : Equiv.Perm (Fin 2)).permMatrix ℚ, (Equiv.swap 0 1).permMatrix ℚ, isSymm_one,
    ?_, ?_, ?_, fun h => ?_⟩
  · rw [hOne, rank_one, Fintype.card_fin]
  · rw [hOne, det_one]
    exact isUnit_one
  · rintro R (rfl | rfl)
    · exact permMatrix_reduces_one 1
    · exact permMatrix_reduces_one (Equiv.swap 0 1)
  · -- The two matrices differ in their top left entry.
    have h00 := congrFun (congrFun h 0) 0
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at h00

end Counterexample

end Papers.arxiv_1404_3955
