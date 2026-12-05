module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-ting Feng and Gang Wu,
   "A theoretical contribution to the fast implementation of null linear discriminant analysis
   method using random matrix multiplication with scatter matrices", arXiv:1409.2579 (v1),
   https://arxiv.org/abs/1409.2579. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QR
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Partitioned Matrix Algebra, Spectral Splitting, and Column-Subspace Non-Orthogonality

This module develops the matrix-analytic infrastructure underlying Section 2 of Ting-ting Feng and
Gang Wu, *"A theoretical contribution to the fast implementation of null linear discriminant
analysis method using random matrix multiplication with scatter matrices"* (`arXiv:1409.2579v1`):

1. **`Fin`-indexed horizontal/vertical block concatenation, block-diagonal matrices, and projector
   diagonals**: `hCatCols`, `vCatRows`, `diagBlocks`, and `unitProjDiag`, together with block
   multiplication, transposition, submatrix slicing and reconstruction, orthogonality
   characterizations, and block inversion.
2. **Range-kernel spectral splitting and Moore–Penrose pseudoinverse of fixed-rank real positive
   semidefinite matrices**: `covariancePseudoInverse_eq_of_hCatCols_orthogonal` and
   `exists_posSemidef_spectral_split`.
3. **Rank-additive idempotent projectors and orthogonal diagonalization**:
   `idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq` and
   `exists_orth_conj_unitProjDiag_of_isSymm_idempotent`.
4. **Square invertible QR factorization**: `exists_qr_orthogonal_upperTriangular_isUnit`.
5. **Euclidean column subspaces and non-orthogonality criteria for nonsingularity of `Lᵀ * Y`**:
   `colSubspace`, `mem_orthogonal_colSubspace_iff_transpose_mulVec`,
   `isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho`, and
   `isUnit_transpose_mul_iff_forall_mem_colSubspace_left_not_ortho`.

## Main declarations

* `Papers.«arxiv-1409.2579».hCatCols`, `Papers.«arxiv-1409.2579».hCatCols_def`,
  `Papers.«arxiv-1409.2579».mul_hCatCols`, `Papers.«arxiv-1409.2579».submatrix_hCatCols_left`,
  `Papers.«arxiv-1409.2579».submatrix_hCatCols_right`,
  `Papers.«arxiv-1409.2579».hCatCols_submatrix_split`, `Papers.«arxiv-1409.2579».hCatCols_eq_iff`,
  `Papers.«arxiv-1409.2579».hCatCols_zero`,
  `Papers.«arxiv-1409.2579».hCatCols_mem_orthogonalGroup_iff`,
  `Papers.«arxiv-1409.2579».mul_transpose_add_of_hCatCols_mem_orthogonalGroup`.
* `Papers.«arxiv-1409.2579».vCatRows`, `Papers.«arxiv-1409.2579».vCatRows_def`,
  `Papers.«arxiv-1409.2579».transpose_hCatCols`, `Papers.«arxiv-1409.2579».transpose_vCatRows`,
  `Papers.«arxiv-1409.2579».hCatCols_mul_vCatRows`, `Papers.«arxiv-1409.2579».vCatRows_mul`,
  `Papers.«arxiv-1409.2579».submatrix_vCatRows_top`,
  `Papers.«arxiv-1409.2579».submatrix_vCatRows_bot`,
  `Papers.«arxiv-1409.2579».vCatRows_submatrix_split`, `Papers.«arxiv-1409.2579».vCatRows_eq_iff`,
  `Papers.«arxiv-1409.2579».vCatRows_zero`.
* `Papers.«arxiv-1409.2579».diagBlocks`, `Papers.«arxiv-1409.2579».diagBlocks_def`,
  `Papers.«arxiv-1409.2579».transpose_diagBlocks`,
  `Papers.«arxiv-1409.2579».hCatCols_mul_diagBlocks`,
  `Papers.«arxiv-1409.2579».diagBlocks_mul_vCatRows`,
  `Papers.«arxiv-1409.2579».diagBlocks_mul_diagBlocks`,
  `Papers.«arxiv-1409.2579».diagBlocks_one_one`, `Papers.«arxiv-1409.2579».diagBlocks_zero_zero`,
  `Papers.«arxiv-1409.2579».det_diagBlocks`, `Papers.«arxiv-1409.2579».isUnit_diagBlocks_iff`,
  `Papers.«arxiv-1409.2579».diagBlocks_inv`.
* `Papers.«arxiv-1409.2579».unitProjDiag`, `Papers.«arxiv-1409.2579».unitProjDiag_def`,
  `Papers.«arxiv-1409.2579».unitProjDiag_apply`,
  `Papers.«arxiv-1409.2579».unitProjDiag_eq_diagBlocks`,
  `Papers.«arxiv-1409.2579».transpose_unitProjDiag`,
  `Papers.«arxiv-1409.2579».isSymm_unitProjDiag`,
  `Papers.«arxiv-1409.2579».unitProjDiag_mul_self`,
  `Papers.«arxiv-1409.2579».hCatCols_mul_unitProjDiag`,
  `Papers.«arxiv-1409.2579».rank_unitProjDiag_of_le`.
* `Papers.«arxiv-1409.2579».covariancePseudoInverse_eq_of_hCatCols_orthogonal`,
  `Papers.«arxiv-1409.2579».exists_posSemidef_spectral_split`.
* `Papers.«arxiv-1409.2579».idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq`,
  `Papers.«arxiv-1409.2579».exists_orth_conj_unitProjDiag_of_isSymm_idempotent`.
* `Papers.«arxiv-1409.2579».exists_qr_orthogonal_upperTriangular_isUnit`.
* `Papers.«arxiv-1409.2579».colSubspace`, `Papers.«arxiv-1409.2579».colSubspace_def`,
  `Papers.«arxiv-1409.2579».mem_colSubspace_iff`,
  `Papers.«arxiv-1409.2579».mem_colSubspace_iff_exists_mulVec`,
  `Papers.«arxiv-1409.2579».finrank_colSubspace`,
  `Papers.«arxiv-1409.2579».mem_orthogonal_colSubspace_iff_transpose_mulVec`,
  `Papers.«arxiv-1409.2579».isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho`,
  `Papers.«arxiv-1409.2579».isUnit_transpose_mul_iff_forall_mem_colSubspace_left_not_ortho`.

## Source correspondence

* `arXiv:1409.2579v1`, Section 2 (`main.tex`, lines 207–233,
  Equations (2.5)–(2.7)): `hCatCols`, `vCatRows`, `diagBlocks`,
  `covariancePseudoInverse_eq_of_hCatCols_orthogonal`, `exists_posSemidef_spectral_split`.
* `arXiv:1409.2579v1`, Section 2 (`main.tex`, lines 265–288, Equation (2.8)):
  `unitProjDiag`, `idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq`,
  `exists_orth_conj_unitProjDiag_of_isSymm_idempotent`, `hCatCols_mul_unitProjDiag`.
* `arXiv:1409.2579v1`, Section 2 (`main.tex`, lines 298–367, Equations (2.9)–(2.11)):
  `hCatCols_submatrix_split`, `vCatRows_submatrix_split`,
  `exists_qr_orthogonal_upperTriangular_isUnit`, `isUnit_diagBlocks_iff`, `diagBlocks_inv`.
* `arXiv:1409.2579v1`, Section 2 (`main.tex`, lines 387–411, Theorem 3): `colSubspace`,
  `mem_orthogonal_colSubspace_iff_transpose_mulVec`,
  `isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho`,
  `isUnit_transpose_mul_iff_forall_mem_colSubspace_left_not_ortho`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_1409_2579

/-! ### 1. `Fin`-indexed horizontal/vertical block concatenation and block-diagonal matrices -/

section BlockConcatenation

private lemma finSumFinEquiv_trans_finCongr_inl {a b k : ℕ} (hab : a + b = k) (ha : a ≤ k)
    (j : Fin a) :
    (finSumFinEquiv.trans (finCongr hab)) (Sum.inl j) = Fin.castLE ha j := by
  ext
  simp

private lemma finSumFinEquiv_trans_finCongr_symm_castLE {a b k : ℕ} (hab : a + b = k) (ha : a ≤ k)
    (j : Fin a) :
    (finSumFinEquiv.trans (finCongr hab)).symm (Fin.castLE ha j) = Sum.inl j := by
  rw [← finSumFinEquiv_trans_finCongr_inl hab ha j, Equiv.symm_apply_apply]

private lemma finSumFinEquiv_trans_finCongr_symm_inr {a b k : ℕ} (hab : a + b = k) (j : Fin b) :
    (finSumFinEquiv.trans (finCongr hab)).symm (Fin.cast hab (finSumFinEquiv (Sum.inr j))) =
      Sum.inr j :=
  (finSumFinEquiv.trans (finCongr hab)).symm_apply_apply (Sum.inr j)

/-- Horizontal block concatenation `[A, B] : Matrix (Fin m) (Fin k) ℝ` of
`A : Matrix (Fin m) (Fin a) ℝ` and `B : Matrix (Fin m) (Fin b) ℝ` along `hab : a + b = k`. -/
@[expose] def hCatCols {m a b k : ℕ} (hab : a + b = k)
    (A : Matrix (Fin m) (Fin a) ℝ) (B : Matrix (Fin m) (Fin b) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  (Matrix.fromCols A B).submatrix id (finSumFinEquiv.trans (finCongr hab)).symm

/-- Definitional formula for `hCatCols` via `Matrix.fromCols` and `finSumFinEquiv`. -/
theorem hCatCols_def {m a b k : ℕ} (hab : a + b = k)
    (A : Matrix (Fin m) (Fin a) ℝ) (B : Matrix (Fin m) (Fin b) ℝ) :
    hCatCols hab A B =
      (Matrix.fromCols A B).submatrix id (finSumFinEquiv.trans (finCongr hab)).symm :=
  rfl

/-- Left multiplication distributes across `hCatCols`:
`M * [A, B] = [M * A, M * B]`. -/
theorem mul_hCatCols {p m a b k : ℕ} {hab : a + b = k}
    {A : Matrix (Fin m) (Fin a) ℝ} {B : Matrix (Fin m) (Fin b) ℝ}
    (M : Matrix (Fin p) (Fin m) ℝ) :
    M * hCatCols hab A B = hCatCols hab (M * A) (M * B) := by
  ext i j
  simp only [hCatCols, submatrix_apply, id_eq, Matrix.mul_apply]
  rcases (finSumFinEquiv.trans (finCongr hab)).symm j with j₁ | j₂ <;> simp [Matrix.mul_apply]

/-- Selecting the first `a` columns of `hCatCols hab A B` recovers `A`. -/
theorem submatrix_hCatCols_left {m a b k : ℕ} {hab : a + b = k}
    {A : Matrix (Fin m) (Fin a) ℝ} {B : Matrix (Fin m) (Fin b) ℝ} (ha : a ≤ k) :
    (hCatCols hab A B).submatrix id (Fin.castLE ha) = A := by
  ext i j
  simp only [hCatCols, submatrix_apply, id_eq,
    finSumFinEquiv_trans_finCongr_symm_castLE hab ha, fromCols_apply_inl]

/-- Selecting the last `b` columns of `hCatCols hab A B` recovers `B`. -/
theorem submatrix_hCatCols_right {m a b k : ℕ} {hab : a + b = k}
    {A : Matrix (Fin m) (Fin a) ℝ} {B : Matrix (Fin m) (Fin b) ℝ} :
    (hCatCols hab A B).submatrix id (fun j : Fin b ↦ Fin.cast hab (finSumFinEquiv (Sum.inr j))) =
      B := by
  ext i j
  simp only [hCatCols, submatrix_apply, id_eq,
    finSumFinEquiv_trans_finCongr_symm_inr hab, fromCols_apply_inr]

/-- Reconstructing any `m × k` matrix `M` as the horizontal concatenation of its first `a` columns
and its remaining `b` columns when `a + b = k`. -/
theorem hCatCols_submatrix_split {m a b k : ℕ} (hab : a + b = k)
    (M : Matrix (Fin m) (Fin k) ℝ) :
    hCatCols hab (M.submatrix id (Fin.castLE (Nat.le.intro hab)))
        (M.submatrix id (fun j : Fin b ↦ Fin.cast hab (finSumFinEquiv (Sum.inr j)))) = M := by
  ext i j
  let e := finSumFinEquiv.trans (finCongr hab)
  simp only [hCatCols, submatrix_apply, id_eq]
  rcases h : e.symm j with j₁ | j₂
  · have hj : e (Sum.inl j₁) = j := e.eq_symm_apply.mp h.symm
    rw [fromCols_apply_inl, submatrix_apply, id_eq,
      ← finSumFinEquiv_trans_finCongr_inl hab (Nat.le.intro hab) j₁, hj]
  · have hj : e (Sum.inr j₂) = j := e.eq_symm_apply.mp h.symm
    rw [fromCols_apply_inr, submatrix_apply, id_eq]
    exact congrArg (M i) hj

/-- Two horizontally concatenated matrices with the same column split are equal if and only if
their respective left and right blocks are equal. -/
@[grind =]
theorem hCatCols_eq_iff {m a b k : ℕ} (hab : a + b = k)
    {A₁ A₂ : Matrix (Fin m) (Fin a) ℝ} {B₁ B₂ : Matrix (Fin m) (Fin b) ℝ} :
    hCatCols hab A₁ B₁ = hCatCols hab A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
  · rw [← submatrix_hCatCols_left (hab := hab) (A := A₁) (B := B₁) (Nat.le.intro hab), h,
      submatrix_hCatCols_left (Nat.le.intro hab)]
  · rw [← submatrix_hCatCols_right (hab := hab) (A := A₁) (B := B₁), h, submatrix_hCatCols_right]

/-- Horizontal concatenation of two zero blocks is the zero matrix. -/
@[scoped simp, grind =]
theorem hCatCols_zero {m a b k : ℕ} (hab : a + b = k) :
    hCatCols hab (0 : Matrix (Fin m) (Fin a) ℝ) (0 : Matrix (Fin m) (Fin b) ℝ) = 0 := by
  ext i j
  simp [hCatCols]

/-- A square horizontal block concatenation `[A, B]` belongs to `Matrix.orthogonalGroup (Fin m) ℝ`
if and only if `A` and `B` have orthonormal columns (`Aᵀ * A = 1`, `Bᵀ * B = 1`) and mutually
orthogonal column spaces (`Aᵀ * B = 0`). -/
theorem hCatCols_mem_orthogonalGroup_iff {m a b : ℕ} (hab : a + b = m)
    {A : Matrix (Fin m) (Fin a) ℝ} {B : Matrix (Fin m) (Fin b) ℝ} :
    hCatCols hab A B ∈ Matrix.orthogonalGroup (Fin m) ℝ ↔
      Aᵀ * A = 1 ∧ Bᵀ * B = 1 ∧ Aᵀ * B = 0 := by
  let e := finSumFinEquiv.trans (finCongr hab)
  rw [mem_orthogonalGroup_iff']
  have hprod : (hCatCols hab A B)ᵀ * hCatCols hab A B =
      (fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B)).submatrix e.symm e.symm := by
    calc (hCatCols hab A B)ᵀ * hCatCols hab A B
        = (fromCols A B)ᵀ.submatrix e.symm (Equiv.refl _) *
            (fromCols A B).submatrix (Equiv.refl _) e.symm := by
            rw [hCatCols, transpose_submatrix]; rfl
      _ = ((fromCols A B)ᵀ * fromCols A B).submatrix e.symm e.symm :=
            submatrix_mul_equiv (fromCols A B)ᵀ (fromCols A B) e.symm (.refl _) e.symm
      _ = (fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B)).submatrix e.symm e.symm := by
            rw [transpose_fromCols, fromRows_mul_fromCols]
  rw [hprod]
  refine ⟨fun h ↦ ?_, fun ⟨hAA, hBB, hAB⟩ ↦ ?_⟩
  · have hblk : fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B) = fromBlocks 1 0 0 1 := by
      have hsub := congrArg (fun X ↦ X.submatrix e e) h
      simpa only [submatrix_submatrix, e.symm_comp_self, submatrix_id_id, submatrix_one_equiv,
        fromBlocks_one] using hsub
    rw [fromBlocks_inj] at hblk
    exact ⟨hblk.1, hblk.2.2.2, hblk.2.1⟩
  · have hBA : Bᵀ * A = 0 := by
      calc Bᵀ * A = (Aᵀ * B)ᵀ := by rw [transpose_mul, transpose_transpose]
        _ = 0 := by rw [hAB, transpose_zero]
    rw [hAA, hAB, hBA, hBB, fromBlocks_one, submatrix_one_equiv]

/-- If `[A, B]` is an orthogonal matrix, then the sum of outer products `A * Aᵀ + B * Bᵀ` equals the
identity matrix `1`. -/
theorem mul_transpose_add_of_hCatCols_mem_orthogonalGroup {m a b : ℕ} {hab : a + b = m}
    {A : Matrix (Fin m) (Fin a) ℝ} {B : Matrix (Fin m) (Fin b) ℝ}
    (hU : hCatCols hab A B ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    A * Aᵀ + B * Bᵀ = 1 := by
  let e := finSumFinEquiv.trans (finCongr hab)
  have hUU : hCatCols hab A B * (hCatCols hab A B)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  calc A * Aᵀ + B * Bᵀ
      = fromCols A B * fromRows Aᵀ Bᵀ := (fromCols_mul_fromRows A B Aᵀ Bᵀ).symm
    _ = fromCols A B * (fromCols A B)ᵀ := by rw [transpose_fromCols]
    _ = (fromCols A B).submatrix id e.symm * (fromCols A B)ᵀ.submatrix e.symm id :=
          (submatrix_mul_transpose_submatrix e.symm (fromCols A B)).symm
    _ = hCatCols hab A B * (hCatCols hab A B)ᵀ := by rw [hCatCols, transpose_submatrix]
    _ = 1 := hUU

/-- Vertical block concatenation `[A; B] : Matrix (Fin k) (Fin n) ℝ` of
`A : Matrix (Fin a) (Fin n) ℝ` and `B : Matrix (Fin b) (Fin n) ℝ` along `hab : a + b = k`,
defined as `(hCatCols hab Aᵀ Bᵀ)ᵀ`. -/
@[expose] def vCatRows {a b k n : ℕ} (hab : a + b = k)
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  (hCatCols hab Aᵀ Bᵀ)ᵀ

/-- Definitional formula for `vCatRows` as `(hCatCols hab Aᵀ Bᵀ)ᵀ`. -/
theorem vCatRows_def {a b k n : ℕ} (hab : a + b = k)
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    vCatRows hab A B = (hCatCols hab Aᵀ Bᵀ)ᵀ :=
  rfl

private lemma vCatRows_eq_submatrix_fromRows {a b k n : ℕ} (hab : a + b = k)
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    vCatRows hab A B =
      (Matrix.fromRows A B).submatrix (finSumFinEquiv.trans (finCongr hab)).symm id := by
  rw [vCatRows, hCatCols, transpose_submatrix, transpose_fromCols, transpose_transpose,
    transpose_transpose]

/-- Transposing `hCatCols hab A B` yields `vCatRows hab Aᵀ Bᵀ`. -/
@[scoped simp, grind =]
theorem transpose_hCatCols {m a b k : ℕ} {hab : a + b = k}
    (A : Matrix (Fin m) (Fin a) ℝ) (B : Matrix (Fin m) (Fin b) ℝ) :
    (hCatCols hab A B)ᵀ = vCatRows hab Aᵀ Bᵀ := by
  rw [vCatRows, transpose_transpose, transpose_transpose]

/-- Transposing `vCatRows hab A B` yields `hCatCols hab Aᵀ Bᵀ`. -/
@[scoped simp, grind =]
theorem transpose_vCatRows {a b k n : ℕ} {hab : a + b = k}
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    (vCatRows hab A B)ᵀ = hCatCols hab Aᵀ Bᵀ := by
  rw [vCatRows, transpose_transpose]

/-- Multiplying a horizontally partitioned matrix `[A₁, A₂]` by a conformably vertically partitioned
matrix `[B₁; B₂]` yields `A₁ * B₁ + A₂ * B₂`. -/
theorem hCatCols_mul_vCatRows {m a b k n : ℕ} {hab : a + b = k}
    (A₁ : Matrix (Fin m) (Fin a) ℝ) (A₂ : Matrix (Fin m) (Fin b) ℝ)
    (B₁ : Matrix (Fin a) (Fin n) ℝ) (B₂ : Matrix (Fin b) (Fin n) ℝ) :
    hCatCols hab A₁ A₂ * vCatRows hab B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  rw [hCatCols, vCatRows_eq_submatrix_fromRows, submatrix_mul_equiv, submatrix_id_id,
    fromCols_mul_fromRows]

/-- Right multiplication distributes across `vCatRows`:
`[A; B] * Y = [A * Y; B * Y]`. -/
theorem vCatRows_mul {a b k n p : ℕ} {hab : a + b = k}
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    vCatRows hab A B * Y = vCatRows hab (A * Y) (B * Y) := by
  apply transpose_injective
  rw [transpose_mul, transpose_vCatRows, mul_hCatCols, transpose_vCatRows, transpose_mul,
    transpose_mul]

/-- Selecting the first `a` rows of `vCatRows hab A B` recovers `A`. -/
theorem submatrix_vCatRows_top {a b k n : ℕ} {hab : a + b = k}
    {A : Matrix (Fin a) (Fin n) ℝ} {B : Matrix (Fin b) (Fin n) ℝ} (ha : a ≤ k) :
    (vCatRows hab A B).submatrix (Fin.castLE ha) id = A := by
  apply transpose_injective
  rw [transpose_submatrix, transpose_vCatRows, submatrix_hCatCols_left ha]

/-- Selecting the last `b` rows of `vCatRows hab A B` recovers `B`. -/
theorem submatrix_vCatRows_bot {a b k n : ℕ} {hab : a + b = k}
    {A : Matrix (Fin a) (Fin n) ℝ} {B : Matrix (Fin b) (Fin n) ℝ} :
    (vCatRows hab A B).submatrix (fun i : Fin b ↦ Fin.cast hab (finSumFinEquiv (Sum.inr i))) id =
      B := by
  apply transpose_injective
  rw [transpose_submatrix, transpose_vCatRows, submatrix_hCatCols_right]

/-- Reconstructing any `k × n` matrix `M` as the vertical concatenation of its first `a` rows and
its remaining `b` rows when `a + b = k`. -/
theorem vCatRows_submatrix_split {a b k n : ℕ} (hab : a + b = k)
    (M : Matrix (Fin k) (Fin n) ℝ) :
    vCatRows hab (M.submatrix (Fin.castLE (Nat.le.intro hab)) id)
        (M.submatrix (fun i : Fin b ↦ Fin.cast hab (finSumFinEquiv (Sum.inr i))) id) = M := by
  apply transpose_injective
  rw [transpose_vCatRows, transpose_submatrix, transpose_submatrix]
  exact hCatCols_submatrix_split hab Mᵀ

/-- Two vertically concatenated matrices with the same row split are equal if and only if their
respective top and bottom blocks are equal. -/
@[grind =]
theorem vCatRows_eq_iff {a b k n : ℕ} (hab : a + b = k)
    {A₁ A₂ : Matrix (Fin a) (Fin n) ℝ} {B₁ B₂ : Matrix (Fin b) (Fin n) ℝ} :
    vCatRows hab A₁ B₁ = vCatRows hab A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  rw [← transpose_inj, transpose_vCatRows, transpose_vCatRows, hCatCols_eq_iff hab, transpose_inj,
    transpose_inj]

/-- Vertical concatenation of two zero blocks is the zero matrix. -/
@[scoped simp, grind =]
theorem vCatRows_zero {a b k n : ℕ} (hab : a + b = k) :
    vCatRows hab (0 : Matrix (Fin a) (Fin n) ℝ) (0 : Matrix (Fin b) (Fin n) ℝ) = 0 := by
  rw [vCatRows, transpose_zero, transpose_zero, hCatCols_zero, transpose_zero]

/-- Two-block diagonal matrix `diag(D₁, D₂) : Matrix (Fin k) (Fin k) ℝ` formed from
`D₁ : Matrix (Fin a) (Fin a) ℝ` and `D₂ : Matrix (Fin b) (Fin b) ℝ` along `hab : a + b = k`. -/
@[expose] def diagBlocks {a b k : ℕ} (hab : a + b = k)
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Matrix.fromBlocks D₁ 0 0 D₂).submatrix
    (finSumFinEquiv.trans (finCongr hab)).symm (finSumFinEquiv.trans (finCongr hab)).symm

/-- Definitional formula for `diagBlocks` via `Matrix.fromBlocks` and `finSumFinEquiv`. -/
theorem diagBlocks_def {a b k : ℕ} (hab : a + b = k)
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ) :
    diagBlocks hab D₁ D₂ =
      (Matrix.fromBlocks D₁ 0 0 D₂).submatrix
        (finSumFinEquiv.trans (finCongr hab)).symm (finSumFinEquiv.trans (finCongr hab)).symm :=
  rfl

/-- Transposing `diagBlocks hab D₁ D₂` transposes each diagonal block. -/
@[scoped simp, grind =]
theorem transpose_diagBlocks {a b k : ℕ} {hab : a + b = k}
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ) :
    (diagBlocks hab D₁ D₂)ᵀ = diagBlocks hab D₁ᵀ D₂ᵀ := by
  rw [diagBlocks, transpose_submatrix, fromBlocks_transpose, transpose_zero, transpose_zero,
    diagBlocks]

/-- Right-multiplying `hCatCols hab A B` by `diagBlocks hab D₁ D₂` scales the two column blocks
independently: `[A, B] * diag(D₁, D₂) = [A * D₁, B * D₂]`. -/
theorem hCatCols_mul_diagBlocks {m a b k : ℕ} {hab : a + b = k}
    (A : Matrix (Fin m) (Fin a) ℝ) (B : Matrix (Fin m) (Fin b) ℝ)
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ) :
    hCatCols hab A B * diagBlocks hab D₁ D₂ = hCatCols hab (A * D₁) (B * D₂) := by
  rw [hCatCols, diagBlocks, submatrix_mul_equiv, fromCols_mul_fromBlocks, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add, hCatCols]

/-- Left-multiplying `vCatRows hab A B` by `diagBlocks hab D₁ D₂` scales the two row blocks
independently: `diag(D₁, D₂) * [A; B] = [D₁ * A; D₂ * B]`. -/
theorem diagBlocks_mul_vCatRows {a b k n : ℕ} {hab : a + b = k}
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ)
    (A : Matrix (Fin a) (Fin n) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    diagBlocks hab D₁ D₂ * vCatRows hab A B = vCatRows hab (D₁ * A) (D₂ * B) := by
  rw [diagBlocks, vCatRows_eq_submatrix_fromRows, submatrix_mul_equiv, fromBlocks_mul_fromRows,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, vCatRows_eq_submatrix_fromRows]

/-- Block-diagonal matrices with the same partition multiply blockwise. -/
theorem diagBlocks_mul_diagBlocks {a b k : ℕ} {hab : a + b = k}
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ)
    (E₁ : Matrix (Fin a) (Fin a) ℝ) (E₂ : Matrix (Fin b) (Fin b) ℝ) :
    diagBlocks hab D₁ D₂ * diagBlocks hab E₁ E₂ = diagBlocks hab (D₁ * E₁) (D₂ * E₂) := by
  rw [diagBlocks, diagBlocks, submatrix_mul_equiv, fromBlocks_multiply]
  simp [diagBlocks]

/-- The block-diagonal matrix of two identity blocks is the identity matrix. -/
@[scoped simp, grind =]
theorem diagBlocks_one_one {a b k : ℕ} (hab : a + b = k) :
    diagBlocks hab (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  rw [diagBlocks, fromBlocks_one, submatrix_one_equiv]

/-- The block-diagonal matrix of two zero blocks is the zero matrix. -/
@[scoped simp, grind =]
theorem diagBlocks_zero_zero {a b k : ℕ} (hab : a + b = k) :
    diagBlocks hab (0 : Matrix (Fin a) (Fin a) ℝ) (0 : Matrix (Fin b) (Fin b) ℝ) = 0 := by
  rw [diagBlocks, fromBlocks_zero]
  rfl

/-- The determinant of `diagBlocks hab D₁ D₂` equals `D₁.det * D₂.det`. -/
theorem det_diagBlocks {a b k : ℕ} (hab : a + b = k)
    (D₁ : Matrix (Fin a) (Fin a) ℝ) (D₂ : Matrix (Fin b) (Fin b) ℝ) :
    (diagBlocks hab D₁ D₂).det = D₁.det * D₂.det := by
  rw [diagBlocks, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- `diagBlocks hab D₁ D₂` is invertible if and only if both diagonal blocks `D₁` and `D₂` are
invertible. -/
@[grind =]
theorem isUnit_diagBlocks_iff {a b k : ℕ} {hab : a + b = k}
    {D₁ : Matrix (Fin a) (Fin a) ℝ} {D₂ : Matrix (Fin b) (Fin b) ℝ} :
    IsUnit (diagBlocks hab D₁ D₂) ↔ IsUnit D₁ ∧ IsUnit D₂ := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_diagBlocks,
    IsUnit.mul_iff]

/-- Nonsingular inverse of a block-diagonal matrix `diagBlocks hab D₁ D₂` when both blocks are
units: `(diagBlocks hab D₁ D₂)⁻¹ = diagBlocks hab D₁⁻¹ D₂⁻¹`. -/
theorem diagBlocks_inv {a b k : ℕ} {hab : a + b = k}
    {D₁ : Matrix (Fin a) (Fin a) ℝ} {D₂ : Matrix (Fin b) (Fin b) ℝ}
    (h₁ : IsUnit D₁) (h₂ : IsUnit D₂) :
    (diagBlocks hab D₁ D₂)⁻¹ = diagBlocks hab D₁⁻¹ D₂⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagBlocks_mul_diagBlocks, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h₁),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h₂), diagBlocks_one_one]

/-- Diagonal coordinate projector `diag(I_k, 0)` of size `m × m`, placing `1` in diagonal positions
`i < k` and `0` elsewhere. -/
@[expose] def unitProjDiag (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i : Fin m ↦ if (i : ℕ) < k then (1 : ℝ) else 0)

/-- Definitional formula for `unitProjDiag`. -/
theorem unitProjDiag_def (m k : ℕ) :
    unitProjDiag m k = diagonal (fun i : Fin m ↦ if (i : ℕ) < k then (1 : ℝ) else 0) :=
  rfl

/-- Entrywise evaluation of `unitProjDiag`. -/
@[scoped simp, grind =]
theorem unitProjDiag_apply (m k : ℕ) (i j : Fin m) :
    unitProjDiag m k i j = if i = j then (if (i : ℕ) < k then (1 : ℝ) else 0) else 0 := by
  rw [unitProjDiag, diagonal_apply]

/-- When `k + l = m`, `unitProjDiag m k` coincides with the block-diagonal matrix
`diagBlocks hkl 1 0`. -/
theorem unitProjDiag_eq_diagBlocks {m k l : ℕ} (hkl : k + l = m) :
    unitProjDiag m k = diagBlocks hkl 1 0 := by
  ext i j
  let e := finSumFinEquiv.trans (finCongr hkl)
  rw [unitProjDiag_apply, diagBlocks, submatrix_apply]
  rcases hi : e.symm i with i₁ | i₂ <;> rcases hj : e.symm j with j₁ | j₂
  · have hieq : e (Sum.inl i₁) = i := e.eq_symm_apply.mp hi.symm
    have hjeq : e (Sum.inl j₁) = j := e.eq_symm_apply.mp hj.symm
    have hilt : (i : ℕ) < k := by
      have hval : (i : ℕ) = (i₁ : ℕ) := by
        simpa [e] using congrArg Fin.val hieq.symm
      omega
    have hij : (i = j) ↔ (i₁ = j₁) := by
      rw [← hieq, ← hjeq, e.injective.eq_iff, Sum.inl.injEq]
    simp [hilt, hij, Matrix.one_apply]
  · have hij : i ≠ j := fun h ↦ by
      subst h
      simp [hi] at hj
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by
      subst h
      simp [hi] at hj
    simp [hij]
  · have hieq : e (Sum.inr i₂) = i := e.eq_symm_apply.mp hi.symm
    have hinlt : ¬ ((i : ℕ) < k) := by
      have hval : (i : ℕ) = k + (i₂ : ℕ) := by
        simpa [e] using congrArg Fin.val hieq.symm
      omega
    simp [hinlt]

/-- `unitProjDiag m k` equals its own transpose. -/
@[scoped simp, grind =]
theorem transpose_unitProjDiag (m k : ℕ) : (unitProjDiag m k)ᵀ = unitProjDiag m k := by
  rw [unitProjDiag, diagonal_transpose]

/-- `unitProjDiag m k` is a symmetric matrix. -/
theorem isSymm_unitProjDiag (m k : ℕ) : (unitProjDiag m k).IsSymm :=
  transpose_unitProjDiag m k

/-- `unitProjDiag m k` is idempotent: `unitProjDiag m k * unitProjDiag m k = unitProjDiag m k`. -/
@[scoped simp, grind =]
theorem unitProjDiag_mul_self (m k : ℕ) :
    unitProjDiag m k * unitProjDiag m k = unitProjDiag m k := by
  rw [unitProjDiag, diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> ring

/-- Right-multiplying `hCatCols hkl A B` by `unitProjDiag m k` retains `A` and zeroes out `B`. -/
theorem hCatCols_mul_unitProjDiag {p k l m : ℕ} (hkl : k + l = m)
    (A : Matrix (Fin p) (Fin k) ℝ) (B : Matrix (Fin p) (Fin l) ℝ) :
    hCatCols hkl A B * unitProjDiag m k = hCatCols hkl A 0 := by
  rw [unitProjDiag_eq_diagBlocks hkl, hCatCols_mul_diagBlocks, Matrix.mul_one, Matrix.mul_zero]

/-- When `k ≤ m`, `unitProjDiag m k` has rank `k`. -/
theorem rank_unitProjDiag_of_le {m k : ℕ} (hk : k ≤ m) :
    (unitProjDiag m k).rank = k := by
  classical
  rw [unitProjDiag, rank_diagonal]
  have hcard : Fintype.card {i : Fin m // (if (i : ℕ) < k then (1 : ℝ) else 0) ≠ 0} =
      Fintype.card (Fin k) := by
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨(x.1 : ℕ), by by_contra h; exact x.2 (by simp [h])⟩
        invFun := fun j ↦ ⟨Fin.castLE hk j, by simp [j.isLt]⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun j ↦ by ext; rfl }
  rw [hcard, Fintype.card_fin]

end BlockConcatenation

/-! ### 2. Spectral decomposition and Moore–Penrose pseudoinverse of fixed-rank real PSD matrices -/

section SpectralSplit

/-- **Moore–Penrose pseudoinverse from thin orthogonal-diagonal factorization.** If
`[U₁, U₂] ∈ Matrix.orthogonalGroup (Fin d) ℝ`, every `σ i > 0`, and
`S = U₁ * (diagonal σ) ^ 2 * U₁ᵀ`, then
`S.covariancePseudoInverse = U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ`. -/
theorem covariancePseudoInverse_eq_of_hCatCols_orthogonal {d r s : ℕ} (hrs : r + s = d)
    {S : Matrix (Fin d) (Fin d) ℝ} {U₁ : Matrix (Fin d) (Fin r) ℝ}
    {U₂ : Matrix (Fin d) (Fin s) ℝ} {σ : Fin r → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hS : S = U₁ * (diagonal σ) ^ 2 * U₁ᵀ) :
    S.covariancePseudoInverse = U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ := by
  have hPSD : S.PosSemidef := by
    have hfac : S = (U₁ * diagonal σ) * (U₁ * diagonal σ)ᴴ := by
      rw [hS, conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose, sq]
      simp only [Matrix.mul_assoc]
    exact hfac ▸ posSemidef_self_mul_conjTranspose (U₁ * diagonal σ)
  have hU₁ : U₁ᵀ * U₁ = 1 := ((hCatCols_mem_orthogonalGroup_iff hrs).mp hU).1
  let D : Matrix (Fin r) (Fin r) ℝ := (diagonal σ) ^ 2
  have hD_det : IsUnit D.det := by
    rw [show D = diagonal (fun i ↦ σ i ^ 2) from diagonal_pow σ 2, det_diagonal,
      isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hσ i).ne'
  have hDD' : D * D⁻¹ = 1 := D.mul_nonsing_inv hD_det
  have hD'D : D⁻¹ * D = 1 := D.nonsing_inv_mul hD_det
  let G : Matrix (Fin d) (Fin d) ℝ := U₁ * D⁻¹ * U₁ᵀ
  have hSG : S * G = U₁ * U₁ᵀ := by
    calc S * G = (U₁ * D * U₁ᵀ) * (U₁ * D⁻¹ * U₁ᵀ) := by rw [hS]
      _ = U₁ * D * (U₁ᵀ * U₁) * D⁻¹ * U₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₁ * (D * D⁻¹) * U₁ᵀ := by rw [hU₁, Matrix.mul_one, Matrix.mul_assoc U₁ D D⁻¹]
      _ = U₁ * U₁ᵀ := by rw [hDD', Matrix.mul_one]
  have hGS : G * S = U₁ * U₁ᵀ := by
    calc G * S = (U₁ * D⁻¹ * U₁ᵀ) * (U₁ * D * U₁ᵀ) := by rw [hS]
      _ = U₁ * D⁻¹ * (U₁ᵀ * U₁) * D * U₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₁ * (D⁻¹ * D) * U₁ᵀ := by rw [hU₁, Matrix.mul_one, Matrix.mul_assoc U₁ D⁻¹ D]
      _ = U₁ * U₁ᵀ := by rw [hD'D, Matrix.mul_one]
  have hHerm : (U₁ * U₁ᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self U₁
  refine (eq_covariancePseudoInverse_of_penrose hPSD ?_ ?_ ?_ ?_).symm
  · calc S * G * S = (U₁ * U₁ᵀ) * (U₁ * D * U₁ᵀ) := by rw [hSG, hS]
      _ = U₁ * (U₁ᵀ * U₁) * D * U₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hU₁, Matrix.mul_one, ← hS]
  · calc G * S * G = (U₁ * U₁ᵀ) * (U₁ * D⁻¹ * U₁ᵀ) := by rw [hGS]
      _ = U₁ * (U₁ᵀ * U₁) * D⁻¹ * U₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hU₁, Matrix.mul_one]
  · exact hSG ▸ hHerm
  · exact hGS ▸ hHerm

/-- **Range-kernel spectral decomposition of a fixed-rank real symmetric PSD matrix.** Let
`S : Matrix (Fin d) (Fin d) ℝ` be positive semidefinite of rank `r` with `r + s = d`. Then there
exist `U₁ : Matrix (Fin d) (Fin r) ℝ`, `U₂ : Matrix (Fin d) (Fin s) ℝ`, and strictly positive
values `σ : Fin r → ℝ` such that `[U₁, U₂]` is orthogonal, `S` diagonalizes as
`[U₁, U₂] * diag((diagonal σ)², 0) * [U₁, U₂]ᵀ = U₁ * (diagonal σ)² * U₁ᵀ`, `S * U₂ = 0`, the
columns of `U₁` span `range(S)`, the columns of `U₂` span `ker(S)`, and
`S.covariancePseudoInverse = U₁ * ((diagonal σ)²)⁻¹ * U₁ᵀ`. -/
theorem exists_posSemidef_spectral_split {d r s : ℕ} (hrs : r + s = d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hPSD : S.PosSemidef) (hrank : S.rank = r) :
    ∃ (U₁ : Matrix (Fin d) (Fin r) ℝ) (U₂ : Matrix (Fin d) (Fin s) ℝ) (σ : Fin r → ℝ),
      (∀ i, 0 < σ i) ∧
      hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      S = hCatCols hrs U₁ U₂ * diagBlocks hrs ((diagonal σ) ^ 2) 0 * (hCatCols hrs U₁ U₂)ᵀ ∧
      S = U₁ * (diagonal σ) ^ 2 * U₁ᵀ ∧
      S * U₂ = 0 ∧
      LinearMap.range U₁.mulVecLin = LinearMap.range S.mulVecLin ∧
      LinearMap.range U₂.mulVecLin = LinearMap.ker S.mulVecLin ∧
      S.covariancePseudoInverse = U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ := by
  classical
  let hH := hPSD.isHermitian
  let ev : Fin d → ℝ := hH.eigenvalues
  let U₀ : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU₀_orth : U₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := hH.eigenvectorUnitary.2
  have hS_spec : S = U₀ * diagonal ev * U₀ᵀ := by
    have hst := hH.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hst
  have hcard_nz : Fintype.card {i : Fin d // ev i ≠ 0} = r :=
    hH.rank_eq_card_non_zero_eigs.symm.trans hrank
  have hcard_z : Fintype.card {i : Fin d // ¬ ev i ≠ 0} = s := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun i : Fin d ↦ ev i ≠ 0))
    rw [Fintype.card_sum, Fintype.card_fin, hcard_nz] at hsum
    omega
  let e₁ : Fin r ≃ {i : Fin d // ev i ≠ 0} :=
    (Fintype.equivOfCardEq (hcard_nz.trans (Fintype.card_fin r).symm)).symm
  let e₂ : Fin s ≃ {i : Fin d // ¬ ev i ≠ 0} :=
    (Fintype.equivOfCardEq (hcard_z.trans (Fintype.card_fin s).symm)).symm
  let φ : Fin r ⊕ Fin s ≃ Fin d :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun i : Fin d ↦ ev i ≠ 0))
  let e := finSumFinEquiv.trans (finCongr hrs)
  let ψ : Fin d ≃ Fin d := e.symm.trans φ
  let U₁ : Matrix (Fin d) (Fin r) ℝ := U₀.submatrix id (φ ∘ Sum.inl)
  let U₂ : Matrix (Fin d) (Fin s) ℝ := U₀.submatrix id (φ ∘ Sum.inr)
  let σ : Fin r → ℝ := fun i ↦ Real.sqrt (ev (φ (Sum.inl i)))
  have hev_pos : ∀ i : Fin r, 0 < ev (φ (Sum.inl i)) := fun i ↦
    lt_of_le_of_ne (hPSD.eigenvalues_nonneg _) (e₁ i).2.symm
  have hev_zero : ∀ j : Fin s, ev (φ (Sum.inr j)) = 0 := fun j ↦
    not_not.mp (e₂ j).2
  have hσ_pos : ∀ i : Fin r, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hev_pos i)
  have hU_eq : hCatCols hrs U₁ U₂ = U₀.submatrix id ψ := by
    ext i k
    simp only [hCatCols, submatrix_apply, id_eq, ψ, Equiv.trans_apply]
    rcases e.symm k with k₁ | k₂ <;> rfl
  have hU_orth : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [hU_eq, mem_orthogonalGroup_iff', transpose_submatrix]
    have hmul : U₀ᵀ.submatrix ψ id * U₀.submatrix id ψ = (U₀ᵀ * U₀).submatrix ψ ψ :=
      submatrix_mul_equiv U₀ᵀ U₀ ψ (.refl _) ψ
    rw [hmul, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU₀_orth, submatrix_one_equiv]
  have hD_sq : (diagonal σ) ^ 2 = diagonal (fun i : Fin r ↦ ev (φ (Sum.inl i))) := by
    rw [diagonal_pow]
    congr 1
    ext i
    exact Real.sq_sqrt (hev_pos i).le
  have hdiag_eq : diagBlocks hrs ((diagonal σ) ^ 2) 0 = (diagonal ev).submatrix ψ ψ := by
    ext k l
    rw [hD_sq, diagBlocks, submatrix_apply, submatrix_apply]
    simp only [ψ, Equiv.trans_apply]
    rcases e.symm k with k₁ | k₂ <;> rcases e.symm l with l₁ | l₂
    · by_cases h : k₁ = l₁
      · subst h
        simp
      · have h' : φ (Sum.inl k₁) ≠ φ (Sum.inl l₁) := φ.injective.ne (by simp [h])
        simp [h, h']
    · simp [φ.injective.eq_iff]
    · simp [φ.injective.eq_iff]
    · by_cases h : k₂ = l₂
      · subst h
        simp [hev_zero k₂]
      · have h' : φ (Sum.inr k₂) ≠ φ (Sum.inr l₂) := φ.injective.ne (by simp [h])
        simp [h']
  have hS_block : S =
      hCatCols hrs U₁ U₂ * diagBlocks hrs ((diagonal σ) ^ 2) 0 * (hCatCols hrs U₁ U₂)ᵀ := by
    rw [hU_eq, hdiag_eq, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_id_id, hS_spec]
  have hS_short : S = U₁ * (diagonal σ) ^ 2 * U₁ᵀ := by
    calc S = hCatCols hrs U₁ U₂ * diagBlocks hrs ((diagonal σ) ^ 2) 0 *
            (hCatCols hrs U₁ U₂)ᵀ := hS_block
      _ = hCatCols hrs (U₁ * (diagonal σ) ^ 2) 0 * vCatRows hrs U₁ᵀ U₂ᵀ := by
            rw [hCatCols_mul_diagBlocks, Matrix.mul_zero, transpose_hCatCols]
      _ = U₁ * (diagonal σ) ^ 2 * U₁ᵀ := by
            rw [hCatCols_mul_vCatRows, Matrix.zero_mul, add_zero]
  obtain ⟨-, hU₂U₂, hU₁U₂⟩ := (hCatCols_mem_orthogonalGroup_iff hrs).mp hU_orth
  have hSU₂ : S * U₂ = 0 := by
    calc S * U₂ = U₁ * (diagonal σ) ^ 2 * (U₁ᵀ * U₂) := by
          rw [hS_short, Matrix.mul_assoc]
      _ = 0 := by rw [hU₁U₂, Matrix.mul_zero]
  have hrange_U₁ : LinearMap.range U₁.mulVecLin = LinearMap.range S.mulVecLin :=
    range_left_factor_eq (hrank.trans (Fintype.card_fin r).symm)
      (by rw [hS_short, Matrix.mul_assoc])
  have hrange_U₂ : LinearMap.range U₂.mulVecLin = LinearMap.ker S.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hSU₂, zero_mulVec]
    · have hU₂_inj : Function.Injective U₂.mulVec := fun x y hxy ↦ by
        have h := congrArg U₂ᵀ.mulVec hxy
        simpa only [mulVec_mulVec, hU₂U₂, one_mulVec] using h
      have hU₂_rank : Module.finrank ℝ (LinearMap.range U₂.mulVecLin) = s := by
        change U₂.rank = s
        rw [U₂.rank_eq_card_iff_mulVec_injective.mpr hU₂_inj, Fintype.card_fin]
      have hker_dim := S.mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, hrank, Module.finrank_fin_fun] at hker_dim
      omega
  exact ⟨U₁, U₂, σ, hσ_pos, hU_orth, hS_block, hS_short, hSU₂, hrange_U₁, hrange_U₂,
    covariancePseudoInverse_eq_of_hCatCols_orthogonal hrs hU_orth hσ_pos hS_short⟩

end SpectralSplit

/-! ### 3. Cochran–Sharma–Paliwal rank-idempotent projector theorem -/

section CochranProjectors

/-- **Two-term Cochran theorem.** If two `m × m` real matrices satisfy `P + Q = 1` and
`P.rank + Q.rank = m`, then `P` and `Q` are mutually annihilating idempotents:
`P * P = P`, `Q * Q = Q`, `P * Q = 0`, and `Q * P = 0`. -/
theorem idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq {m : ℕ}
    {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hsum : P + Q = 1) (hrank : P.rank + Q.rank = m) :
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 := by
  let Vp := LinearMap.range P.mulVecLin
  let Vq := LinearMap.range Q.mulVecLin
  have hsup : Vp ⊔ Vq = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : P *ᵥ x + Q *ᵥ x = x := by
      rw [← add_mulVec, hsum, one_mulVec]
    exact hx ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hinf : Vp ⊓ Vq = ⊥ := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vp Vq
    have htop : Module.finrank ℝ ↥(Vp ⊔ Vq) = m := by
      rw [hsup, _root_.finrank_top ℝ (Fin m → ℝ), Module.finrank_fin_fun]
    have hVp : Module.finrank ℝ Vp = P.rank := rfl
    have hVq : Module.finrank ℝ Vq = Q.rank := rfl
    rw [htop, hVp, hVq] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hQP_add : P * P + Q * P = P := by
    simpa only [Matrix.add_mul, Matrix.one_mul] using congrArg (· * P) hsum
  have hQP : Q * P = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [toLin'_apply, zero_mulVec]
    have hmem_p : (Q * P) *ᵥ x ∈ Vp := by
      refine ⟨x - P *ᵥ x, ?_⟩
      rw [mulVecLin_apply, mulVec_sub, mulVec_mulVec]
      have hvec : (P * P) *ᵥ x + (Q * P) *ᵥ x = P *ᵥ x := by
        rw [← add_mulVec, hQP_add]
      exact (eq_sub_of_add_eq' hvec).symm
    have hmem_q : (Q * P) *ᵥ x ∈ Vq := ⟨P *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec]⟩
    have hbot : (Q * P) *ᵥ x ∈ Vp ⊓ Vq := ⟨hmem_p, hmem_q⟩
    rwa [hinf, Submodule.mem_bot] at hbot
  have hPP : P * P = P := by
    simpa only [hQP, add_zero] using hQP_add
  have hPQ : P * Q = 0 := by
    have h := congrArg (P * ·) hsum
    rw [Matrix.mul_add, Matrix.mul_one, hPP] at h
    exact add_left_cancel (a := P) (h.trans (add_zero P).symm)
  have hQQ : Q * Q = Q := by
    have h := congrArg (· * Q) hsum
    rw [Matrix.add_mul, Matrix.one_mul, hPQ, zero_add] at h
    exact h
  exact ⟨hPP, hQQ, hPQ, hQP⟩

/-- **Orthogonal diagonalization of a real symmetric idempotent matrix.** Every real symmetric
idempotent matrix `P : Matrix (Fin m) (Fin m) ℝ` of rank `k` is orthogonally conjugate to
`unitProjDiag m k`: `P = R * unitProjDiag m k * Rᵀ` for some `R ∈ Matrix.orthogonalGroup (Fin m) ℝ`.
-/
theorem exists_orth_conj_unitProjDiag_of_isSymm_idempotent {m k : ℕ}
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hsym : P.IsSymm) (hidem : P * P = P) (hrank : P.rank = k) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin m) ℝ, P = R * unitProjDiag m k * Rᵀ := by
  have hk_le : k ≤ m := by
    rw [← hrank]
    simpa only [Fintype.card_fin] using P.rank_le_card_height
  have hkl : k + (m - k) = m := Nat.add_sub_of_le hk_le
  have hPSD : P.PosSemidef := by
    have hPH : Pᴴ * P = P := by
      rw [conjTranspose_eq_transpose_of_trivial, hsym.eq, hidem]
    exact hPH ▸ posSemidef_conjTranspose_mul_self P
  obtain ⟨U₁, U₂, σ, hσ_pos, hU_orth, hP_block, hP_short, -⟩ :=
    exists_posSemidef_spectral_split hkl hPSD hrank
  have hU₁ : U₁ᵀ * U₁ = 1 := ((hCatCols_mem_orthogonalGroup_iff hkl).mp hU_orth).1
  let D : Matrix (Fin k) (Fin k) ℝ := (diagonal σ) ^ 2
  have hU₁PU₁ : U₁ᵀ * P * U₁ = D := by
    calc U₁ᵀ * P * U₁ = U₁ᵀ * (U₁ * D * U₁ᵀ) * U₁ := by rw [hP_short]
      _ = (U₁ᵀ * U₁) * D * (U₁ᵀ * U₁) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
  have hDD : D * D = D := by
    calc D * D = (U₁ᵀ * U₁) * D * (U₁ᵀ * U₁) * D * (U₁ᵀ * U₁) := by
          rw [hU₁, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = U₁ᵀ * ((U₁ * D * U₁ᵀ) * (U₁ * D * U₁ᵀ)) * U₁ := by simp only [Matrix.mul_assoc]
      _ = U₁ᵀ * P * U₁ := by rw [← hP_short, hidem]
      _ = D := hU₁PU₁
  have hD_one : D = 1 := by
    have hD_diag : D = diagonal (fun i ↦ σ i ^ 2) := diagonal_pow σ 2
    rw [hD_diag, diagonal_mul_diagonal] at hDD
    rw [hD_diag, ← diagonal_one]
    congr 1
    ext i
    have hi := congrFun (congrFun hDD i) i
    simp only [diagonal_apply_eq] at hi
    exact mul_left_cancel₀ (pow_ne_zero 2 (hσ_pos i).ne') (hi.trans (mul_one _).symm)
  refine ⟨hCatCols hkl U₁ U₂, hU_orth, ?_⟩
  rw [hP_block, show (diagonal σ) ^ 2 = 1 from hD_one, ← unitProjDiag_eq_diagBlocks hkl]

end CochranProjectors

/-! ### 4. Square invertible QR factorization -/

section SquareQR

/-- **Square invertible QR factorization.** Every invertible real matrix
`A : Matrix (Fin m) (Fin m) ℝ` factors as `A = Q * R` where `Q ∈ Matrix.orthogonalGroup (Fin m) ℝ`
and `R` is an invertible upper-triangular matrix (`R.BlockTriangular id ∧ IsUnit R`). -/
theorem exists_qr_orthogonal_upperTriangular_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, ∃ R : Matrix (Fin m) (Fin m) ℝ,
      R.BlockTriangular id ∧ IsUnit R ∧ A = Q * R := by
  obtain ⟨U, b, hb, hUb⟩ :=
    Matrix.GeneralLinearGroup.exists_mem_upperTriangularGroup_toUnits_mul_eq hA.unit
  refine ⟨(U : Matrix (Fin m) (Fin m) ℝ), U.2, (b : Matrix (Fin m) (Fin m) ℝ),
    TauCeti.UpperTriangularGroup.mem_iff.mp hb, b.isUnit, ?_⟩
  have hval := congrArg (fun g : Matrix.GeneralLinearGroup (Fin m) ℝ ↦
    (g : Matrix (Fin m) (Fin m) ℝ)) hUb
  simpa only [Units.val_mul, Unitary.val_toUnits_apply, IsUnit.unit_spec] using hval.symm

end SquareQR

/-! ### 5. Euclidean column-subspace non-orthogonality characterization -/

section ColSubspace

/-- The Euclidean column subspace `span(A) ≤ EuclideanSpace ℝ (Fin d)` of a real matrix
`A : Matrix (Fin d) (Fin k) ℝ`, defined as `LinearMap.range A.toEuclideanLin`. -/
@[expose] noncomputable def colSubspace {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.range A.toEuclideanLin

/-- Definitional formula for `colSubspace`. -/
theorem colSubspace_def {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    colSubspace A = LinearMap.range A.toEuclideanLin :=
  rfl

/-- Membership characterization of `colSubspace` via `Matrix.toEuclideanLin`. -/
@[grind =]
theorem mem_colSubspace_iff {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ colSubspace A ↔ ∃ z : EuclideanSpace ℝ (Fin k), A.toEuclideanLin z = x :=
  Iff.rfl

/-- Coordinate membership characterization of `colSubspace` via `Matrix.mulVec`. -/
theorem mem_colSubspace_iff_exists_mulVec {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ colSubspace A ↔ ∃ z : Fin k → ℝ, A *ᵥ z = x.ofLp := by
  rw [mem_colSubspace_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.ofLp, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨WithLp.toLp 2 z, ?_⟩⟩
  · simpa only [toLpLin_apply, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hz
  · apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_toLp] using hz

/-- The dimension of `colSubspace A` equals `A.rank`. -/
theorem finrank_colSubspace {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    Module.finrank ℝ (colSubspace A) = A.rank :=
  (rank_eq_finrank_range_toEuclideanLin A).symm

/-- A Euclidean vector `x : EuclideanSpace ℝ (Fin d)` is orthogonal to `colSubspace L` if and only
if `Lᵀ *ᵥ x.ofLp = 0`. -/
theorem mem_orthogonal_colSubspace_iff_transpose_mulVec {d k : ℕ}
    {L : Matrix (Fin d) (Fin k) ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (colSubspace L)ᗮ ↔ Lᵀ *ᵥ x.ofLp = 0 := by
  rw [Submodule.mem_orthogonal]
  have hadj : ∀ z : EuclideanSpace ℝ (Fin k),
      ⟪L.toEuclideanLin z, x⟫_ℝ = ⟪z, Lᵀ.toEuclideanLin x⟫_ℝ := fun z ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · have hself : ⟪Lᵀ.toEuclideanLin x, Lᵀ.toEuclideanLin x⟫_ℝ = 0 := by
      rw [← hadj]
      exact h _ ⟨Lᵀ.toEuclideanLin x, rfl⟩
    have hzero : Lᵀ.toEuclideanLin x = 0 := inner_self_eq_zero.mp hself
    simpa only [toLpLin_apply, WithLp.toLp_eq_zero] using hzero
  · obtain ⟨z, rfl⟩ := hu
    rw [hadj, toLpLin_apply, h, WithLp.toLp_zero, inner_zero_right]

/-- **Geometric nonsingularity criterion (right column-space form).** If
`Y : Matrix (Fin d) (Fin k) ℝ` has full column rank `k`, then `Lᵀ * Y` is invertible if and only if
no nonzero vector in `colSubspace Y` is orthogonal to `colSubspace L`. -/
theorem isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho {d k : ℕ}
    {L Y : Matrix (Fin d) (Fin k) ℝ} (hY : Y.rank = k) :
    IsUnit (Lᵀ * Y) ↔ ∀ x ∈ colSubspace Y, x ≠ 0 → x ∉ (colSubspace L)ᗮ := by
  have hY_inj : Function.Injective Y.mulVec :=
    Y.rank_eq_card_iff_mulVec_injective.mp (hY.trans (Fintype.card_fin k).symm)
  rw [← mulVec_injective_iff_isUnit]
  refine ⟨fun h_inj x hx hx0 hx_orth ↦ ?_, fun h_not_orth ↦ ?_⟩
  · obtain ⟨z, hz⟩ := mem_colSubspace_iff_exists_mulVec.mp hx
    have hLz : (Lᵀ * Y) *ᵥ z = 0 := by
      rw [← mulVec_mulVec, hz]
      exact mem_orthogonal_colSubspace_iff_transpose_mulVec.mp hx_orth
    have hz0 : z = 0 := h_inj (hLz.trans (mulVec_zero (Lᵀ * Y)).symm)
    apply hx0
    apply WithLp.ofLp_injective 2
    rw [← hz, hz0, mulVec_zero, WithLp.ofLp_zero]
  · rw [← coe_mulVecLin, _root_.injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    have hYz_ne : Y *ᵥ z ≠ 0 := fun hYz ↦ hz0 (hY_inj (hYz.trans (mulVec_zero Y).symm))
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Y *ᵥ z)
    have hx_mem : x ∈ colSubspace Y := mem_colSubspace_iff_exists_mulVec.mpr ⟨z, rfl⟩
    have hx_ne : x ≠ 0 := by
      simpa only [x, ne_eq, WithLp.toLp_eq_zero] using hYz_ne
    have hx_orth : x ∈ (colSubspace L)ᗮ := by
      rw [mem_orthogonal_colSubspace_iff_transpose_mulVec]
      simpa only [x, WithLp.ofLp_toLp, mulVec_mulVec, mulVecLin_apply] using hz
    exact h_not_orth x hx_mem hx_ne hx_orth

/-- **Geometric nonsingularity criterion (left column-space form).** If
`L : Matrix (Fin d) (Fin k) ℝ` has full column rank `k`, then `Lᵀ * Y` is invertible if and only if
no nonzero vector in `colSubspace L` is orthogonal to `colSubspace Y`. -/
theorem isUnit_transpose_mul_iff_forall_mem_colSubspace_left_not_ortho {d k : ℕ}
    {L Y : Matrix (Fin d) (Fin k) ℝ} (hL : L.rank = k) :
    IsUnit (Lᵀ * Y) ↔ ∀ y ∈ colSubspace L, y ≠ 0 → y ∉ (colSubspace Y)ᗮ := by
  have htr : IsUnit (Lᵀ * Y) ↔ IsUnit (Yᵀ * L) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, ← det_transpose (Lᵀ * Y), transpose_mul,
      transpose_transpose]
  rw [htr]
  exact isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho hL

end ColSubspace

end Papers.arxiv_1409_2579
