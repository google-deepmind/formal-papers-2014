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

public import Papers.arxiv_1409_2579.MatrixBlocks
public import Papers.arxiv_1409_2579.Scatter

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral–QR Generator Decomposition for Fast Null LDA

This module formalizes the matrix-analytic block-spectral and QR factorization derivations of
Section 2 of Ting-ting Feng and Gang Wu, *"A theoretical contribution to the fast implementation
of null linear discriminant analysis method using random matrix multiplication with scatter
matrices"* (`arXiv:1409.2579v1`):

1. **Block-spectral diagonalization of `G = S_T⁺ S_B`**: given a spectral decomposition
   `S_T = [U₁, U₂] diag(Σ₁², 0) [U₁, U₂]ᵀ`, we establish the block form
   `G = U diag(Σ₁⁻² U₁ᵀ S_B U₁, 0) Uᵀ`, the Cochran–Sharma–Paliwal projector relation
   `Q Qᵀ = R diag(I_{c-1}, 0) Rᵀ`, and the eigenblock identities `G U₂ = 0`, `G Û₁ = Û₁`,
   `G Û₂ = 0`, and `S_W Û₁ = 0` for `U₁ Σ₁⁻¹ R = [Û₁, Û₂]`.
2. **Coordinate reduction and QR evaluation**: expanding `Y` in the basis `𝒰 = [Û₁, Û₂, U₂]` gives
   `W = S_T⁺ S_B Y = Û₁ Ẑ₁` (`rank(W) = c - 1 ↔ IsUnit Ẑ₁`), and a QR factorization
   `Σ₁⁻¹ R = Q̂ R̂` evaluates `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y`, where `U₁ Q̂ R̂₁` has rank `c - 1` and
   `(colSubspace (U₁ Q̂ R̂₁))ᗮ = ker(G)`.
3. **Existence of the spectral, Cochran, and QR factors**: `exists_nullLDADecomposition`
   constructs `(U₁, U₂, σ, R, Q̂, R̂)` from linearly independent training samples and surjective
   class labels (`1 ≤ c`).

## Main declarations

- `Papers.«arxiv-1409.2579».nullLDAGenerator_eq_block_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_hCatCols_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_u₁_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_u₂_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_hatU₁_of_factors`,
  `Papers.«arxiv-1409.2579».nullLDAGenerator_mul_hatU₂_of_factors`,
  `Papers.«arxiv-1409.2579».withinScatter_mul_hatU₁_of_factors`: factor-parametric generator and
  scatter identities.
- `Papers.«arxiv-1409.2579».isUnit_basisU_of_factors`,
  `Papers.«arxiv-1409.2579».rank_hCatCols_hatU₂_u₂_of_factors`: invertibility of `𝒰` and rank
  `d - c + 1` of `[Û₂, U₂]`.
- `Papers.«arxiv-1409.2579».fastNullLDAOrientation_eq_hatU₁_mul_of_factors`: coordinate expansion,
  rank equivalence, and null-LDA sufficiency.
- `Papers.«arxiv-1409.2579».qr_testMatrix_identities_of_factors`: QR factorization of `𝒰`,
  `𝒰⁻¹ Y`, `Ẑ₁`, full column rank of `U₁ Q̂ R̂₁`, and `(colSubspace (U₁ Q̂ R̂₁))ᗮ = ker(G)`.
- `Papers.«arxiv-1409.2579».exists_nullLDADecomposition`: existence of all Section 2 spectral,
  Cochran, and QR factors from `(hX : LinearIndependent ℝ X.col)` and
  `(hcls : Function.Surjective cls)`.

## Source correspondence

- `arXiv:1409.2579v1`, Section 2 (lines 207–288, Equations (2.5)–(2.8)):
  `nullLDAGenerator_eq_block_of_factors`, `nullLDAGenerator_mul_hCatCols_of_factors`,
  `nullLDAGenerator_mul_u₁_of_factors`, `nullLDAGenerator_mul_u₂_of_factors`,
  `nullLDAGenerator_mul_hatU₁_of_factors`, `nullLDAGenerator_mul_hatU₂_of_factors`.
- `arXiv:1409.2579v1`, Section 2, Remark 2 (lines 290–293): `isUnit_basisU_of_factors`,
  `rank_hCatCols_hatU₂_u₂_of_factors`.
- `arXiv:1409.2579v1`, Section 2 (lines 298–384, Equations (2.9)–(2.12)):
  `fastNullLDAOrientation_eq_hatU₁_mul_of_factors`, `qr_testMatrix_identities_of_factors`,
  `exists_nullLDADecomposition`.

## Formalization Notes

- Index swap in Equation (2.11) (`arXiv:1409.2579v1`, Section 2, lines 334, 339, 347):
  after writing `I_{d - n + 1}` on line 331, lines 334, 339, and 347 print `I_{n - d + 1}`;
  `qr_testMatrix_identities_of_factors` uses the conformable `(d - n + 1) × (d - n + 1)`
  identity block. See `Papers/arxiv-1409.2579/README.md`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_1409_2579

section Helpers

private lemma vCatRows_mul_hCatCols {a b k m p q r : ℕ} (hab : a + b = k) (hpq : p + q = r)
    (A₁ : Matrix (Fin a) (Fin m) ℝ) (A₂ : Matrix (Fin b) (Fin m) ℝ)
    (B₁ : Matrix (Fin m) (Fin p) ℝ) (B₂ : Matrix (Fin m) (Fin q) ℝ) :
    vCatRows hab A₁ A₂ * hCatCols hpq B₁ B₂ =
      (fromBlocks (A₁ * B₁) (A₁ * B₂) (A₂ * B₁) (A₂ * B₂)).submatrix
        (finSumFinEquiv.trans (finCongr hab)).symm
        (finSumFinEquiv.trans (finCongr hpq)).symm := by
  let e₁ := finSumFinEquiv.trans (finCongr hab)
  let e₂ := finSumFinEquiv.trans (finCongr hpq)
  calc vCatRows hab A₁ A₂ * hCatCols hpq B₁ B₂
      = (fromRows A₁ A₂).submatrix e₁.symm id * (fromCols B₁ B₂).submatrix id e₂.symm := by
          rw [vCatRows_def, hCatCols_def, transpose_submatrix, transpose_fromCols,
            transpose_transpose, transpose_transpose]; rfl
    _ = (fromRows A₁ A₂ * fromCols B₁ B₂).submatrix e₁.symm e₂.symm :=
          submatrix_mul_equiv (fromRows A₁ A₂) (fromCols B₁ B₂) e₁.symm (.refl _) e₂.symm
    _ = (fromBlocks (A₁ * B₁) (A₁ * B₂) (A₂ * B₁) (A₂ * B₂)).submatrix e₁.symm e₂.symm := by
          rw [fromRows_mul_fromCols]

private lemma vCatRows_mul_hCatCols_eq_diagBlocks {a b k m : ℕ} (hab : a + b = k)
    {A₁ : Matrix (Fin a) (Fin m) ℝ} {A₂ : Matrix (Fin b) (Fin m) ℝ}
    {B₁ : Matrix (Fin m) (Fin a) ℝ} {B₂ : Matrix (Fin m) (Fin b) ℝ}
    (h₁₂ : A₁ * B₂ = 0) (h₂₁ : A₂ * B₁ = 0) (h₂₂ : A₂ * B₂ = 0) :
    vCatRows hab A₁ A₂ * hCatCols hab B₁ B₂ = diagBlocks hab (A₁ * B₁) 0 := by
  rw [vCatRows_mul_hCatCols hab hab, h₁₂, h₂₁, h₂₂, diagBlocks_def]

private lemma diagBlocks_mem_orthogonalGroup {a b k : ℕ} (hab : a + b = k)
    {Q₁ : Matrix (Fin a) (Fin a) ℝ} {Q₂ : Matrix (Fin b) (Fin b) ℝ}
    (h₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin a) ℝ)
    (h₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    diagBlocks hab Q₁ Q₂ ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [mem_orthogonalGroup_iff'] at h₁ h₂ ⊢
  rw [transpose_diagBlocks, diagBlocks_mul_diagBlocks, h₁, h₂, diagBlocks_one_one]

private lemma diagBlocks_blockTriangular {a b k : ℕ} (hab : a + b = k)
    {R₁ : Matrix (Fin a) (Fin a) ℝ} {R₂ : Matrix (Fin b) (Fin b) ℝ}
    (h₁ : R₁.BlockTriangular id) (h₂ : R₂.BlockTriangular id) :
    (diagBlocks hab R₁ R₂).BlockTriangular id := by
  let e := finSumFinEquiv.trans (finCongr hab)
  intro i j hij
  change (j : ℕ) < (i : ℕ) at hij
  rw [diagBlocks_def, submatrix_apply]
  rcases hi : e.symm i with i₁ | i₂ <;> rcases hj : e.symm j with j₁ | j₂
  · have hi' : e (Sum.inl i₁) = i := e.eq_symm_apply.mp hi.symm
    have hj' : e (Sum.inl j₁) = j := e.eq_symm_apply.mp hj.symm
    have hvi : (i : ℕ) = (i₁ : ℕ) := by simpa [e] using congrArg Fin.val hi'.symm
    have hvj : (j : ℕ) = (j₁ : ℕ) := by simpa [e] using congrArg Fin.val hj'.symm
    have hlt : (j₁ : ℕ) < (i₁ : ℕ) := by omega
    simpa only [fromBlocks_apply₁₁] using h₁ hlt
  · have hi' : e (Sum.inl i₁) = i := e.eq_symm_apply.mp hi.symm
    have hj' : e (Sum.inr j₂) = j := e.eq_symm_apply.mp hj.symm
    have hvi : (i : ℕ) = (i₁ : ℕ) := by simpa [e] using congrArg Fin.val hi'.symm
    have hvj : (j : ℕ) = a + (j₂ : ℕ) := by simpa [e] using congrArg Fin.val hj'.symm
    omega
  · simp only [fromBlocks_apply₂₁]; rfl
  · have hi' : e (Sum.inr i₂) = i := e.eq_symm_apply.mp hi.symm
    have hj' : e (Sum.inr j₂) = j := e.eq_symm_apply.mp hj.symm
    have hvi : (i : ℕ) = a + (i₂ : ℕ) := by simpa [e] using congrArg Fin.val hi'.symm
    have hvj : (j : ℕ) = a + (j₂ : ℕ) := by simpa [e] using congrArg Fin.val hj'.symm
    have hlt : (j₂ : ℕ) < (i₂ : ℕ) := by omega
    simpa only [fromBlocks_apply₂₂] using h₂ hlt

private lemma rank_diagBlocks_zero_right {a b k : ℕ} (hab : a + b = k)
    (A : Matrix (Fin a) (Fin a) ℝ) :
    (diagBlocks hab A (0 : Matrix (Fin b) (Fin b) ℝ)).rank = A.rank := by
  let L : Matrix (Fin k) (Fin a) ℝ := vCatRows hab 1 0
  let P : Matrix (Fin a) (Fin k) ℝ := hCatCols hab 1 0
  have hPL : P * L = 1 := by
    dsimp [P, L]
    rw [hCatCols_mul_vCatRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hL_eq : L * A * P = diagBlocks hab A 0 := by
    dsimp [L, P]
    rw [vCatRows_mul, Matrix.one_mul, Matrix.zero_mul,
      vCatRows_mul_hCatCols_eq_diagBlocks hab (Matrix.mul_zero A) (Matrix.zero_mul 1)
        (Matrix.zero_mul 0), Matrix.mul_one]
  have hP_eq : P * diagBlocks hab A 0 * L = A := by
    calc P * diagBlocks hab A 0 * L = P * (L * A * P) * L := by rw [hL_eq]
      _ = (P * L) * A * (P * L) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hPL, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · calc (diagBlocks hab A 0).rank = (L * A * P).rank := by rw [hL_eq]
      _ ≤ (L * A).rank := rank_mul_le_left (L * A) P
      _ ≤ A.rank := rank_mul_le_right L A
  · calc A.rank = (P * diagBlocks hab A 0 * L).rank := by rw [hP_eq]
      _ ≤ (P * diagBlocks hab A 0).rank := rank_mul_le_left (P * diagBlocks hab A 0) L
      _ ≤ (diagBlocks hab A 0).rank := rank_mul_le_right P (diagBlocks hab A 0)

private lemma isUnit_of_orthogonalGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : IsUnit U := by
  rw [isUnit_iff_exists_inv']
  exact ⟨Uᵀ, (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU⟩

private lemma isUnit_inv_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  rw [isUnit_iff_isUnit_det] at hA ⊢
  exact isUnit_nonsing_inv_det A hA

private lemma isUnit_diagonal_of_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsUnit (diagonal σ) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ i).ne'

private lemma mul_left_inv_eq_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  A.nonsing_inv_mul ((isUnit_iff_isUnit_det A).mp hA)

private lemma mul_right_inv_eq_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hA)

private lemma rank_eq_mul_isUnit_left {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsUnit P) : (P * A).rank = A.rank :=
  rank_mul_eq_right_of_rank_eq_card P A
    ((rank_eq_card_iff_mulVec_injective P).mpr (mulVec_injective_iff_isUnit.mpr hP))

private lemma rank_eq_mul_isUnit_right {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) : (A * Q).rank = A.rank := by
  refine le_antisymm (rank_mul_le_left A Q) ?_
  calc A.rank = (A * Q * Q⁻¹).rank := by
        rw [Matrix.mul_assoc, mul_right_inv_eq_of_isUnit hQ, Matrix.mul_one]
    _ ≤ (A * Q).rank := rank_mul_le_left (A * Q) Q⁻¹

private lemma card_le_of_linearIndependent_col {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : LinearIndependent ℝ X.col) : n ≤ d := by
  have hle := hX.fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hle

private lemma pos_of_surjective_of_pos {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : 1 ≤ n := by
  obtain ⟨i, _⟩ := hcls ⟨0, hc⟩
  exact i.pos

private lemma card_le_of_surjective {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) : c ≤ n := by
  have hle := Fintype.card_le_of_surjective cls hcls
  simpa only [Fintype.card_fin] using hle

private lemma inv_diagonal_sq_mul_diagonal {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i) :
    ((diagonal σ) ^ 2)⁻¹ = (diagonal σ)⁻¹ * (diagonal σ)⁻¹ := by
  have _ : IsUnit (diagonal σ).det := (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_pos hσ)
  rw [sq, Matrix.mul_inv_rev]

private lemma diagonal_mul_inv_self_of_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagonal σ * (diagonal σ)⁻¹ = 1 :=
  mul_right_inv_eq_of_isUnit (isUnit_diagonal_of_pos hσ)

private lemma inv_mul_diagonal_self_of_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    (diagonal σ)⁻¹ * diagonal σ = 1 :=
  mul_left_inv_eq_of_isUnit (isUnit_diagonal_of_pos hσ)

private lemma diagonal_sq_mul_inv_self_of_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    (diagonal σ) ^ 2 * ((diagonal σ) ^ 2)⁻¹ = 1 :=
  mul_right_inv_eq_of_isUnit ((isUnit_diagonal_of_pos hσ).pow 2)

private lemma transpose_inv_diagonal_of_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    ((diagonal σ)⁻¹)ᵀ = (diagonal σ)⁻¹ := by
  symm
  refine inv_eq_right_inv ?_
  calc diagonal σ * ((diagonal σ)⁻¹)ᵀ
      = (diagonal σ)ᵀ * ((diagonal σ)⁻¹)ᵀ := by rw [diagonal_transpose]
    _ = ((diagonal σ)⁻¹ * diagonal σ)ᵀ := (transpose_mul _ _).symm
    _ = 1 := by rw [inv_mul_diagonal_self_of_pos hσ, transpose_one]

private lemma submatrix_top_castLE_trans {a b k p q : ℕ} (hab : a + b = k) (hp : p ≤ a)
    (M : Matrix (Fin k) (Fin q) ℝ) :
    (M.submatrix (Fin.castLE (Nat.le.intro hab)) id).submatrix (Fin.castLE hp) id =
      M.submatrix (Fin.castLE (le_trans hp (Nat.le.intro hab))) id := by
  ext i j
  rfl

private lemma leftBlockCols_mulVec_injective {m a b k : ℕ} {hab : a + b = k}
    {M : Matrix (Fin m) (Fin k) ℝ} (hM : Function.Injective M.mulVec) :
    Function.Injective (M.submatrix id (Fin.castLE (Nat.le.intro hab))).mulVec := by
  intro u v huv
  let u' : Fin k → ℝ := fun j ↦ if hj : (j : ℕ) < a then u ⟨j, hj⟩ else 0
  let v' : Fin k → ℝ := fun j ↦ if hj : (j : ℕ) < a then v ⟨j, hj⟩ else 0
  have h_eq : ∀ (w : Fin a → ℝ) (w' : Fin k → ℝ),
      (∀ j : Fin k, w' j = if hj : (j : ℕ) < a then w ⟨j, hj⟩ else 0) →
      (M.submatrix id (Fin.castLE (Nat.le.intro hab))) *ᵥ w = M *ᵥ w' := by
    intro w w' hw'
    ext r
    simp only [mulVec, dotProduct, submatrix_apply, id_eq]
    have hsub :
        Finset.univ.image (Fin.castLE (Nat.le.intro hab)) ⊆ (Finset.univ : Finset (Fin k)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective _ hxy)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw']
      simp only [Fin.val_castLE, j.isLt, ↓reduceDIte]
    · intro j _ hj_not
      have hge : ¬ ((j : ℕ) < a) := by
        intro hlt
        exact hj_not (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [hw']
      simp only [hge, ↓reduceDIte, mul_zero]
  have hMu : M *ᵥ u' = M *ᵥ v' := by
    rw [← h_eq u u' (fun _ ↦ rfl), ← h_eq v v' (fun _ ↦ rfl), huv]
  have huv' := hM hMu
  ext i
  have hi := congrFun huv' (Fin.castLE (Nat.le.intro hab) i)
  simp only [u', v', Fin.val_castLE, i.isLt, ↓reduceDIte] at hi
  exact hi

end Helpers

/-! ### 1. Factor-parametric derivations of Section 2 -/

section ParametricSection2

variable {d n c : ℕ}

private lemma nullLDAGenerator_pinv_and_split_aux
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ) :
    totalScatter X * U₂ = 0 ∧
      betweenScatter X cls * U₂ = 0 ∧
      U₂ᵀ * betweenScatter X cls = 0 ∧
      withinScatter X cls * U₂ = 0 ∧
      U₂ᵀ * withinScatter X cls = 0 ∧
      (totalScatter X).covariancePseudoInverse = U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ := by
  obtain ⟨-, -, hU₁U₂⟩ := (hCatCols_mem_orthogonalGroup_iff hrs).mp hU
  have hSTU₂ : totalScatter X * U₂ = 0 := by
    calc totalScatter X * U₂ = U₁ * (diagonal σ) ^ 2 * (U₁ᵀ * U₂) := by
          rw [hST, Matrix.mul_assoc]
      _ = 0 := by rw [hU₁U₂, Matrix.mul_zero]
  have hSBU₂ : betweenScatter X cls * U₂ = 0 :=
    betweenScatter_mul_eq_zero_of_totalScatter_mul_eq_zero hcls hSTU₂
  have hSWU₂ : withinScatter X cls * U₂ = 0 :=
    withinScatter_mul_eq_zero_of_totalScatter_mul_eq_zero hcls hSTU₂
  have hU₂SB : U₂ᵀ * betweenScatter X cls = 0 := by
    calc U₂ᵀ * betweenScatter X cls = U₂ᵀ * (betweenScatter X cls)ᵀ := by
          rw [(isSymm_betweenScatter X cls).eq]
      _ = (betweenScatter X cls * U₂)ᵀ := (transpose_mul _ _).symm
      _ = 0 := by rw [hSBU₂, transpose_zero]
  have hU₂SW : U₂ᵀ * withinScatter X cls = 0 := by
    calc U₂ᵀ * withinScatter X cls = U₂ᵀ * (withinScatter X cls)ᵀ := by
          rw [(isSymm_withinScatter X cls).eq]
      _ = (withinScatter X cls * U₂)ᵀ := (transpose_mul _ _).symm
      _ = 0 := by rw [hSWU₂, transpose_zero]
  exact ⟨hSTU₂, hSBU₂, hU₂SB, hSWU₂, hU₂SW,
    covariancePseudoInverse_eq_of_hCatCols_orthogonal hrs hU hσ hST⟩

/-- Block representation of `G = S_T⁺ S_B`:
`G = U * diag(Σ₁⁻² U₁ᵀ S_B U₁, 0) * Uᵀ` for `U = [U₁, U₂]` and `Σ₁ = diagonal σ`. -/
theorem nullLDAGenerator_eq_block_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ) :
    nullLDAGenerator X cls =
      hCatCols hrs U₁ U₂ *
        diagBlocks hrs (((diagonal σ) ^ 2)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁) 0 *
        (hCatCols hrs U₁ U₂)ᵀ := by
  obtain ⟨-, hSBU₂, hU₂SB, -, -, hpinv⟩ := nullLDAGenerator_pinv_and_split_aux hcls hrs hU hσ hST
  have hUU : hCatCols hrs U₁ U₂ * (hCatCols hrs U₁ U₂)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hpinv_blk : (totalScatter X).covariancePseudoInverse =
      hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 * (hCatCols hrs U₁ U₂)ᵀ := by
    rw [hpinv, hCatCols_mul_diagBlocks, Matrix.mul_zero, transpose_hCatCols, hCatCols_mul_vCatRows,
      Matrix.zero_mul, add_zero]
  have hUtSU : (hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls * hCatCols hrs U₁ U₂ =
      diagBlocks hrs (U₁ᵀ * betweenScatter X cls * U₁) 0 := by
    rw [transpose_hCatCols, vCatRows_mul,
      vCatRows_mul_hCatCols_eq_diagBlocks hrs
        (by rw [Matrix.mul_assoc, hSBU₂, Matrix.mul_zero])
        (by rw [hU₂SB, Matrix.zero_mul])
        (by rw [hU₂SB, Matrix.zero_mul])]
  rw [nullLDAGenerator_def, hpinv_blk]
  calc hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 * (hCatCols hrs U₁ U₂)ᵀ *
        betweenScatter X cls
      = hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 *
          ((hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls * hCatCols hrs U₁ U₂) *
          (hCatCols hrs U₁ U₂)ᵀ := by
          calc hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 *
                (hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls
              = hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 *
                  (hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls *
                  (hCatCols hrs U₁ U₂ * (hCatCols hrs U₁ U₂)ᵀ) := by
                  rw [hUU, Matrix.mul_one]
            _ = hCatCols hrs U₁ U₂ * diagBlocks hrs (((diagonal σ) ^ 2)⁻¹) 0 *
                  ((hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls * hCatCols hrs U₁ U₂) *
                  (hCatCols hrs U₁ U₂)ᵀ := by simp only [Matrix.mul_assoc]
    _ = hCatCols hrs U₁ U₂ *
          diagBlocks hrs (((diagonal σ) ^ 2)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁) 0 *
          (hCatCols hrs U₁ U₂)ᵀ := by
          rw [hUtSU, Matrix.mul_assoc _ (diagBlocks hrs _ _) (diagBlocks hrs _ _),
            diagBlocks_mul_diagBlocks, Matrix.mul_zero, ← Matrix.mul_assoc (((diagonal σ) ^ 2)⁻¹),
            ← Matrix.mul_assoc, Matrix.mul_assoc (hCatCols hrs U₁ U₂)]

/-- Block-spectral action of `G = S_T⁺ S_B` on `[U₁, U₂]`: given `Q = Σ₁⁻¹ U₁ᵀ B` and
`Q Qᵀ = R diag(I_{c-1}, 0) Rᵀ`, `G [U₁, U₂] = [U₁, U₂] diag(Σ₁⁻¹ R diag(I_{c-1}, 0) Rᵀ Σ₁, 0)`.
-/
theorem nullLDAGenerator_mul_hCatCols_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    nullLDAGenerator X cls * hCatCols hrs U₁ U₂ =
      hCatCols hrs U₁ U₂ *
        diagBlocks hrs
          ((diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ) 0 := by
  have hU_inv : (hCatCols hrs U₁ U₂)ᵀ * hCatCols hrs U₁ U₂ = 1 :=
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hQ_eq : ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁ =
      (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ := by
    have hQQ' : (diagonal σ)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁ * (diagonal σ)⁻¹ =
        R * unitProjDiag (n - 1) (c - 1) * Rᵀ := by
      have hsym : ((diagonal σ)⁻¹)ᵀ = (diagonal σ)⁻¹ := transpose_inv_diagonal_of_pos hσ
      calc (diagonal σ)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁ * (diagonal σ)⁻¹
          = (diagonal σ)⁻¹ * U₁ᵀ * (betweenFactor X cls * (betweenFactor X cls)ᵀ) *
              U₁ * ((diagonal σ)⁻¹)ᵀ := by
              rw [betweenScatter_eq_betweenFactor_mul_transpose, hsym]
        _ = ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls) *
              ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls)ᵀ := by
              simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ := hQQ
    calc ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁
        = (diagonal σ)⁻¹ *
            ((diagonal σ)⁻¹ * U₁ᵀ * betweenScatter X cls * U₁ * (diagonal σ)⁻¹) *
            diagonal σ := by
            rw [inv_diagonal_sq_mul_diagonal σ hσ]
            simp only [Matrix.mul_assoc, inv_mul_diagonal_self_of_pos hσ, Matrix.mul_one]
      _ = (diagonal σ)⁻¹ * (R * unitProjDiag (n - 1) (c - 1) * Rᵀ) * diagonal σ := by rw [hQQ']
      _ = (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ := by
            simp only [Matrix.mul_assoc]
  rw [nullLDAGenerator_eq_block_of_factors hcls hrs hU hσ hST, hQ_eq]
  calc hCatCols hrs U₁ U₂ *
          diagBlocks hrs ((diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ) 0 *
          (hCatCols hrs U₁ U₂)ᵀ * hCatCols hrs U₁ U₂
      = hCatCols hrs U₁ U₂ *
          diagBlocks hrs ((diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ) 0 *
          ((hCatCols hrs U₁ U₂)ᵀ * hCatCols hrs U₁ U₂) := by simp only [Matrix.mul_assoc]
    _ = hCatCols hrs U₁ U₂ *
          diagBlocks hrs
            ((diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ) 0 := by
          rw [hU_inv, Matrix.mul_one]

/-- Range-block action `G U₁ = U₁ Σ₁⁻¹ R diag(I_{c-1}, 0) Rᵀ Σ₁`. -/
theorem nullLDAGenerator_mul_u₁_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    nullLDAGenerator X cls * U₁ =
      U₁ * (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ := by
  have hblk := nullLDAGenerator_mul_hCatCols_of_factors hcls hrs hU hσ hST hQQ
  rw [mul_hCatCols, hCatCols_mul_diagBlocks, hCatCols_eq_iff] at hblk
  simpa only [Matrix.mul_assoc] using hblk.1

/-- Null-block annihilation `G U₂ = 0`. -/
theorem nullLDAGenerator_mul_u₂_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ) :
    nullLDAGenerator X cls * U₂ = 0 := by
  obtain ⟨-, hSBU₂, -, -, -, -⟩ := nullLDAGenerator_pinv_and_split_aux hcls hrs hU hσ hST
  rw [nullLDAGenerator_def, Matrix.mul_assoc, hSBU₂, Matrix.mul_zero]

/-- Eigenblock identities for `U₁ Σ₁⁻¹ R = [Û₁, Û₂]`: `G Û₁ = Û₁` and `G Û₂ = 0`. -/
theorem nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    let Uhat₁ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))
    let Uhat₂ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id
      (fun j : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr j)))
    nullLDAGenerator X cls * Uhat₁ = Uhat₁ ∧ nullLDAGenerator X cls * Uhat₂ = 0 := by
  intro Uhat₁ Uhat₂
  have hRR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin (n - 1)) ℝ).mp hR
  have hG_prod : nullLDAGenerator X cls * (U₁ * (diagonal σ)⁻¹ * R) =
      (U₁ * (diagonal σ)⁻¹ * R) * unitProjDiag (n - 1) (c - 1) := by
    calc nullLDAGenerator X cls * (U₁ * (diagonal σ)⁻¹ * R)
        = (nullLDAGenerator X cls * U₁) * ((diagonal σ)⁻¹ * R) := by
            simp only [Matrix.mul_assoc]
      _ = (U₁ * (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ * diagonal σ) *
            ((diagonal σ)⁻¹ * R) := by
            rw [nullLDAGenerator_mul_u₁_of_factors hcls hrs hU hσ hST hQQ]
      _ = U₁ * (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * Rᵀ *
            (diagonal σ * (diagonal σ)⁻¹) * R := by
            simp only [Matrix.mul_assoc]
      _ = U₁ * (diagonal σ)⁻¹ * R * unitProjDiag (n - 1) (c - 1) * (Rᵀ * R) := by
            rw [diagonal_mul_inv_self_of_pos hσ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (U₁ * (diagonal σ)⁻¹ * R) * unitProjDiag (n - 1) (c - 1) := by
            rw [hRR, Matrix.mul_one]
  have hsplit : U₁ * (diagonal σ)⁻¹ * R = hCatCols hcn Uhat₁ Uhat₂ :=
    (hCatCols_submatrix_split hcn (U₁ * (diagonal σ)⁻¹ * R)).symm
  rw [hsplit, mul_hCatCols, hCatCols_mul_unitProjDiag, hCatCols_eq_iff] at hG_prod
  exact hG_prod

/-- Fixed-point eigenblock identity `G Û₁ = Û₁` for the first `c - 1` columns of `U₁ Σ₁⁻¹ R`. -/
theorem nullLDAGenerator_mul_hatU₁_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    nullLDAGenerator X cls *
        ((U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))) =
      (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn)) :=
  (nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors hcls hrs hcn hU hσ hST hR hQQ).1

/-- Annihilated eigenblock identity `G Û₂ = 0` for the last `n - c` columns of `U₁ Σ₁⁻¹ R`. -/
theorem nullLDAGenerator_mul_hatU₂_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    nullLDAGenerator X cls *
        ((U₁ * (diagonal σ)⁻¹ * R).submatrix id
          (fun j : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr j)))) = 0 :=
  (nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors hcls hrs hcn hU hσ hST hR hQQ).2

/-- The within-class scatter matrix annihilates `Û₁`: `S_W Û₁ = 0`. -/
theorem withinScatter_mul_hatU₁_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ) :
    withinScatter X cls *
        ((U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))) = 0 := by
  let Uhat₁ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))
  have hG : nullLDAGenerator X cls * Uhat₁ = Uhat₁ :=
    nullLDAGenerator_mul_hatU₁_of_factors hcls hrs hcn hU hσ hST hR hQQ
  have hU₁ : U₁ᵀ * U₁ = 1 := ((hCatCols_mem_orthogonalGroup_iff hrs).mp hU).1
  obtain ⟨-, -, hU₂SB, -, -, hpinv⟩ := nullLDAGenerator_pinv_and_split_aux hcls hrs hU hσ hST
  have hS_ST_pinv : totalScatter X * (totalScatter X).covariancePseudoInverse = U₁ * U₁ᵀ := by
    calc totalScatter X * (totalScatter X).covariancePseudoInverse
        = totalScatter X * (U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ) := by rw [hpinv]
      _ = (U₁ * (diagonal σ) ^ 2 * U₁ᵀ) * (U₁ * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ) := by rw [hST]
      _ = U₁ * (diagonal σ) ^ 2 * (U₁ᵀ * U₁) * ((diagonal σ) ^ 2)⁻¹ * U₁ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U₁ * ((diagonal σ) ^ 2 * ((diagonal σ) ^ 2)⁻¹) * U₁ᵀ := by
            rw [hU₁, Matrix.mul_one, Matrix.mul_assoc U₁]
      _ = U₁ * U₁ᵀ := by rw [diagonal_sq_mul_inv_self_of_pos hσ, Matrix.mul_one]
  have hUU : U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1 := mul_transpose_add_of_hCatCols_mem_orthogonalGroup hU
  have hST_Uhat₁ : totalScatter X * Uhat₁ = betweenScatter X cls * Uhat₁ := by
    calc totalScatter X * Uhat₁
        = totalScatter X * (nullLDAGenerator X cls * Uhat₁) := by rw [hG]
      _ = (totalScatter X * (totalScatter X).covariancePseudoInverse) *
            (betweenScatter X cls * Uhat₁) := by
            rw [nullLDAGenerator_def]; simp only [Matrix.mul_assoc]
      _ = (U₁ * U₁ᵀ + U₂ * U₂ᵀ) * (betweenScatter X cls * Uhat₁) := by
            rw [hS_ST_pinv, Matrix.add_mul, Matrix.mul_assoc U₂, ← Matrix.mul_assoc U₂ᵀ,
              hU₂SB, Matrix.zero_mul, Matrix.mul_zero, add_zero]
      _ = betweenScatter X cls * Uhat₁ := by rw [hUU, Matrix.one_mul]
  rw [totalScatter_eq_withinScatter_add_betweenScatter X hcls, Matrix.add_mul] at hST_Uhat₁
  exact add_right_cancel (hST_Uhat₁.trans (zero_add _).symm)

/-- Invertibility of `𝒰 = [U₁ Σ₁⁻¹ R, U₂]`, showing its columns form a basis of `ℝ^d`. -/
theorem isUnit_basisU_of_factors
    (hrs : (n - 1) + (d - (n - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    IsUnit (hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂) := by
  have hfac : hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂ =
      hCatCols hrs U₁ U₂ * diagBlocks hrs ((diagonal σ)⁻¹ * R) 1 := by
    rw [hCatCols_mul_diagBlocks, Matrix.mul_one, Matrix.mul_assoc]
  rw [hfac]
  exact (isUnit_of_orthogonalGroup hU).mul
    (isUnit_diagBlocks_iff.mpr
      ⟨(isUnit_inv_of_isUnit (isUnit_diagonal_of_pos hσ)).mul (isUnit_of_orthogonalGroup hR),
        isUnit_one⟩)

/-- Exact column rank `rank([Û₂, U₂]) = d - c + 1`. -/
theorem rank_hCatCols_hatU₂_u₂_of_factors
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    (hnull : (n - c) + (d - (n - 1)) = d - c + 1)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    let Uhat₂ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id
      (fun j : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr j)))
    (hCatCols hnull Uhat₂ U₂).rank = d - c + 1 := by
  intro Uhat₂
  let Uhat₁ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))
  have hU_unit : IsUnit (hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂) :=
    isUnit_basisU_of_factors hrs hU hσ hR
  have hU_split : U₁ * (diagonal σ)⁻¹ * R = hCatCols hcn Uhat₁ Uhat₂ :=
    (hCatCols_submatrix_split hcn _).symm
  have hK_inj : Function.Injective (hCatCols hnull Uhat₂ U₂).mulVec := by
    rw [← coe_mulVecLin, _root_.injective_iff_map_eq_zero]
    intro v hv
    let V : Matrix (Fin (d - c + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
    let V_top : Matrix (Fin (n - c)) (Fin 1) ℝ :=
      V.submatrix (Fin.castLE (Nat.le.intro hnull)) id
    let V_bot : Matrix (Fin (d - (n - 1))) (Fin 1) ℝ :=
      V.submatrix (fun i : Fin (d - (n - 1)) ↦ Fin.cast hnull (finSumFinEquiv (Sum.inr i))) id
    have hV_split : V = vCatRows hnull V_top V_bot := (vCatRows_submatrix_split hnull V).symm
    have hKV : hCatCols hnull Uhat₂ U₂ * V = 0 := by
      ext r _
      have hr := congrFun (show hCatCols hnull Uhat₂ U₂ *ᵥ v = 0 from hv) r
      simpa only [mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply, Matrix.zero_apply, V,
        of_apply] using hr
    have hmul : hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂ *
        vCatRows hrs (vCatRows hcn 0 V_top) V_bot = 0 := by
      rw [hCatCols_mul_vCatRows, hU_split, hCatCols_mul_vCatRows, Matrix.mul_zero, zero_add]
      calc Uhat₂ * V_top + U₂ * V_bot = hCatCols hnull Uhat₂ U₂ * vCatRows hnull V_top V_bot :=
            (hCatCols_mul_vCatRows _ _ _ _).symm
        _ = hCatCols hnull Uhat₂ U₂ * V := by rw [← hV_split]
        _ = 0 := hKV
    have hzero : vCatRows hrs (vCatRows hcn 0 V_top) V_bot = 0 := by
      have h := congrArg ((hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂)⁻¹ * ·) hmul
      rwa [← Matrix.mul_assoc, mul_left_inv_eq_of_isUnit hU_unit, Matrix.one_mul,
        Matrix.mul_zero] at h
    rw [← vCatRows_zero hrs, vCatRows_eq_iff, ← vCatRows_zero hcn, vCatRows_eq_iff] at hzero
    have hV0 : V = 0 := by
      rw [hV_split, hzero.1.2, hzero.2, vCatRows_zero]
    ext i
    exact congrFun (congrFun hV0 i) 0
  rw [(rank_eq_card_iff_mulVec_injective (hCatCols hnull Uhat₂ U₂)).mpr hK_inj, Fintype.card_fin]

/-- Basis expansion `Y = Û₁ Ẑ₁ + Û₂ Ẑ₂ + U₂ Z₂` in `𝒰 = [Û₁, Û₂, U₂]`, orientation
reduction `W = S_T⁺ S_B Y = Û₁ Ẑ₁`, rank equivalence `rank(W) = c - 1 ↔ IsUnit Ẑ₁`, `G W = W`,
and null LDA criteria for `2 ≤ c` and `IsUnit Ẑ₁`. -/
theorem fastNullLDAOrientation_eq_hatU₁_mul_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    (hcd : (c - 1) + (d - (c - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    let 𝒰 := hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂
    let Uhat₁ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))
    let Uhat₂ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id
      (fun j : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr j)))
    let Mtop := (𝒰⁻¹ * Y).submatrix (Fin.castLE (Nat.le.intro hrs)) id
    let Z₁ := (𝒰⁻¹ * Y).submatrix (Fin.castLE (Nat.le.intro hcd)) id
    let Z₂hat := Mtop.submatrix
      (fun i : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr i))) id
    let Z₂ := (𝒰⁻¹ * Y).submatrix
      (fun i : Fin (d - (n - 1)) ↦ Fin.cast hrs (finSumFinEquiv (Sum.inr i))) id
    Y = Uhat₁ * Z₁ + Uhat₂ * Z₂hat + U₂ * Z₂ ∧
      fastNullLDAOrientation X cls Y = Uhat₁ * Z₁ ∧
      (fastNullLDAOrientation X cls Y).rank = Z₁.rank ∧
      ((fastNullLDAOrientation X cls Y).rank = c - 1 ↔ IsUnit Z₁) ∧
      nullLDAGenerator X cls * fastNullLDAOrientation X cls Y =
        fastNullLDAOrientation X cls Y ∧
      (2 ≤ c → IsUnit Z₁ → IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y)) := by
  intro 𝒰 Uhat₁ Uhat₂ Mtop Z₁ Z₂hat Z₂
  have h𝒰_unit : IsUnit 𝒰 := isUnit_basisU_of_factors hrs hU hσ hR
  have h𝒰_inv : 𝒰 * 𝒰⁻¹ = 1 := mul_right_inv_eq_of_isUnit h𝒰_unit
  have hU_split : U₁ * (diagonal σ)⁻¹ * R = hCatCols hcn Uhat₁ Uhat₂ :=
    (hCatCols_submatrix_split hcn _).symm
  have hZ₁_top : Mtop.submatrix (Fin.castLE (Nat.le.intro hcn)) id = Z₁ :=
    submatrix_top_castLE_trans hrs (Nat.le.intro hcn) (𝒰⁻¹ * Y)
  have hMtop_split : Mtop = vCatRows hcn Z₁ Z₂hat := by
    rw [← hZ₁_top]
    exact (vCatRows_submatrix_split hcn Mtop).symm
  have hY_exp : Y = Uhat₁ * Z₁ + Uhat₂ * Z₂hat + U₂ * Z₂ := by
    calc Y = (𝒰 * 𝒰⁻¹) * Y := by rw [h𝒰_inv, Matrix.one_mul]
      _ = 𝒰 * (𝒰⁻¹ * Y) := Matrix.mul_assoc _ _ _
      _ = 𝒰 * vCatRows hrs Mtop Z₂ := by rw [vCatRows_submatrix_split hrs (𝒰⁻¹ * Y)]
      _ = (U₁ * (diagonal σ)⁻¹ * R) * Mtop + U₂ * Z₂ := hCatCols_mul_vCatRows _ _ _ _
      _ = (hCatCols hcn Uhat₁ Uhat₂) * (vCatRows hcn Z₁ Z₂hat) + U₂ * Z₂ := by
            rw [hU_split, hMtop_split]
      _ = Uhat₁ * Z₁ + Uhat₂ * Z₂hat + U₂ * Z₂ := by rw [hCatCols_mul_vCatRows]
  obtain ⟨hG₁, hG₂⟩ := nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors hcls hrs hcn hU hσ hST hR hQQ
  have hGU₂ : nullLDAGenerator X cls * U₂ = 0 :=
    nullLDAGenerator_mul_u₂_of_factors hcls hrs hU hσ hST
  have hW_eq : fastNullLDAOrientation X cls Y = Uhat₁ * Z₁ := by
    calc fastNullLDAOrientation X cls Y
        = nullLDAGenerator X cls * (Uhat₁ * Z₁ + Uhat₂ * Z₂hat + U₂ * Z₂) := by
            rw [fastNullLDAOrientation_eq_nullLDAGenerator_mul, ← hY_exp]
      _ = (nullLDAGenerator X cls * Uhat₁) * Z₁ +
            (nullLDAGenerator X cls * Uhat₂) * Z₂hat +
            (nullLDAGenerator X cls * U₂) * Z₂ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Uhat₁ * Z₁ := by rw [hG₁, hG₂, hGU₂, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
  have hU₁₂_inj : Function.Injective (U₁ * (diagonal σ)⁻¹ * R).mulVec := by
    have h𝒰_inj : Function.Injective 𝒰.mulVec := mulVec_injective_iff_isUnit.mpr h𝒰_unit
    have hsub := leftBlockCols_mulVec_injective (hab := hrs) h𝒰_inj
    rwa [show 𝒰.submatrix id (Fin.castLE (Nat.le.intro hrs)) = U₁ * (diagonal σ)⁻¹ * R from
      submatrix_hCatCols_left _] at hsub
  have hUhat₁_inj : Function.Injective Uhat₁.mulVec :=
    leftBlockCols_mulVec_injective (hab := hcn) hU₁₂_inj
  have hUhat₁_rank : Uhat₁.rank = Fintype.card (Fin (c - 1)) :=
    (rank_eq_card_iff_mulVec_injective Uhat₁).mpr hUhat₁_inj
  have hW_rank : (fastNullLDAOrientation X cls Y).rank = Z₁.rank := by
    rw [hW_eq]
    exact rank_mul_eq_right_of_rank_eq_card Uhat₁ Z₁ hUhat₁_rank
  have hrank_iff : (fastNullLDAOrientation X cls Y).rank = c - 1 ↔ IsUnit Z₁ := by
    rw [hW_rank]
    conv_lhs => rhs; rw [← Fintype.card_fin (c - 1)]
    rw [rank_eq_card_iff_mulVec_injective, mulVec_injective_iff_isUnit]
  have hGW : nullLDAGenerator X cls * fastNullLDAOrientation X cls Y =
      fastNullLDAOrientation X cls Y := by
    rw [hW_eq, ← Matrix.mul_assoc, hG₁]
  have hSW₁ : withinScatter X cls * Uhat₁ = 0 :=
    withinScatter_mul_hatU₁_of_factors hcls hrs hcn hU hσ hST hR hQQ
  refine ⟨hY_exp, hW_eq, hW_rank, hrank_iff, hGW, fun hc2 hZ₁ ↦ ?_⟩
  rw [isNullLDAOrientation_iff]
  refine ⟨?_, ?_⟩
  · rw [hW_eq, ← Matrix.mul_assoc, hSW₁, Matrix.zero_mul]
  · intro hSBW
    have hW0 : fastNullLDAOrientation X cls Y = 0 := by
      calc fastNullLDAOrientation X cls Y
          = nullLDAGenerator X cls * fastNullLDAOrientation X cls Y := hGW.symm
        _ = (totalScatter X).covariancePseudoInverse *
              (betweenScatter X cls * fastNullLDAOrientation X cls Y) := by
              rw [nullLDAGenerator_def, Matrix.mul_assoc]
        _ = 0 := by rw [hSBW, Matrix.mul_zero]
    have hr0 : (fastNullLDAOrientation X cls Y).rank = 0 := by rw [hW0, rank_zero]
    have hrc : (fastNullLDAOrientation X cls Y).rank = c - 1 := hrank_iff.mpr hZ₁
    omega

/-- Block-QR evaluation of `𝒰⁻¹ Y` and `Ẑ₁`: for any orthogonal-upper-triangular factorization
`Σ₁⁻¹ R = Q̂ R̂` with `R̂⁻¹ = [R̂₁ᵀ; R̂₂ᵀ]`, `[U₁ Q̂, U₂]` is orthogonal,
`diag(R̂, I_{d - (n - 1)})` is invertible upper triangular,
`𝒰⁻¹ Y = [R̂⁻¹ Q̂ᵀ U₁ᵀ Y; U₂ᵀ Y]`, `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y`, `rank(U₁ Q̂ R̂₁) = c - 1`, and
`x ∈ (colSubspace (U₁ Q̂ R̂₁))ᗮ ↔ G x = 0`. -/
theorem qr_testMatrix_identities_of_factors
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls)
    (hrs : (n - 1) + (d - (n - 1)) = d)
    (hcn : (c - 1) + (n - c) = n - 1)
    (hcd : (c - 1) + (d - (c - 1)) = d)
    {U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ} {U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ}
    {σ : Fin (n - 1) → ℝ}
    (hU : hCatCols hrs U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hST : totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ)
    {R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hQQ : let Q := (diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls
      Q * Qᵀ = R * unitProjDiag (n - 1) (c - 1) * Rᵀ)
    {Qhat Rhat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hQhat : Qhat ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (hRhat_tri : Rhat.BlockTriangular id)
    (hQR : (diagonal σ)⁻¹ * R = Qhat * Rhat)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    let 𝒰 := hCatCols hrs (U₁ * (diagonal σ)⁻¹ * R) U₂
    let Rhat₁ := (Rhat⁻¹.submatrix (Fin.castLE (Nat.le.intro hcn)) id)ᵀ
    let L := U₁ * Qhat * Rhat₁
    hCatCols hrs (U₁ * Qhat) U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      (diagBlocks hrs Rhat 1).BlockTriangular id ∧
      IsUnit (diagBlocks hrs Rhat 1) ∧
      𝒰 = hCatCols hrs (U₁ * Qhat) U₂ * diagBlocks hrs Rhat 1 ∧
      𝒰⁻¹ * Y = vCatRows hrs (Rhat⁻¹ * Qhatᵀ * U₁ᵀ * Y) (U₂ᵀ * Y) ∧
      (𝒰⁻¹ * Y).submatrix (Fin.castLE (Nat.le.intro hcd)) id = Lᵀ * Y ∧
      L.rank = c - 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        x ∈ (colSubspace L)ᗮ ↔ nullLDAGenerator X cls *ᵥ x.ofLp = 0) := by
  intro 𝒰 Rhat₁ L
  have hQ_orth : hCatCols hrs (U₁ * Qhat) U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    have hsplit : hCatCols hrs (U₁ * Qhat) U₂ = hCatCols hrs U₁ U₂ * diagBlocks hrs Qhat 1 := by
      rw [hCatCols_mul_diagBlocks, Matrix.mul_one]
    rw [hsplit]
    exact Submonoid.mul_mem _ hU
      (diagBlocks_mem_orthogonalGroup hrs hQhat (Submonoid.one_mem _))
  have hRhat_unit : IsUnit Rhat := by
    have hprod_unit : IsUnit (Qhat * Rhat) := by
      rw [← hQR]
      exact (isUnit_inv_of_isUnit (isUnit_diagonal_of_pos hσ)).mul (isUnit_of_orthogonalGroup hR)
    rw [isUnit_iff_isUnit_det, det_mul] at hprod_unit
    exact (isUnit_iff_isUnit_det Rhat).mpr (isUnit_of_mul_isUnit_right hprod_unit)
  have hblk_tri :
      (diagBlocks hrs Rhat (1 : Matrix (Fin (d - (n - 1))) (Fin (d - (n - 1))) ℝ)).BlockTriangular
        id :=
    diagBlocks_blockTriangular hrs hRhat_tri blockTriangular_one
  have hblk_unit :
      IsUnit (diagBlocks hrs Rhat (1 : Matrix (Fin (d - (n - 1))) (Fin (d - (n - 1))) ℝ)) :=
    isUnit_diagBlocks_iff.mpr ⟨hRhat_unit, isUnit_one⟩
  have h𝒰_qr : 𝒰 = hCatCols hrs (U₁ * Qhat) U₂ * diagBlocks hrs Rhat 1 := by
    dsimp [𝒰]
    rw [hCatCols_mul_diagBlocks, Matrix.mul_one, Matrix.mul_assoc, hQR, Matrix.mul_assoc]
  have h𝒰_inv : 𝒰⁻¹ = vCatRows hrs (Rhat⁻¹ * Qhatᵀ * U₁ᵀ) U₂ᵀ := by
    have hQ_inv : hCatCols hrs (U₁ * Qhat) U₂ * (hCatCols hrs (U₁ * Qhat) U₂)ᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ_orth
    refine inv_eq_right_inv ?_
    calc 𝒰 * vCatRows hrs (Rhat⁻¹ * Qhatᵀ * U₁ᵀ) U₂ᵀ
        = hCatCols hrs (U₁ * Qhat) U₂ *
            (diagBlocks hrs Rhat 1 * vCatRows hrs (Rhat⁻¹ * (Qhatᵀ * U₁ᵀ)) U₂ᵀ) := by
            rw [h𝒰_qr]; simp only [Matrix.mul_assoc]
      _ = hCatCols hrs (U₁ * Qhat) U₂ * vCatRows hrs (Qhatᵀ * U₁ᵀ) U₂ᵀ := by
            rw [diagBlocks_mul_vCatRows, ← Matrix.mul_assoc Rhat,
              mul_right_inv_eq_of_isUnit hRhat_unit, Matrix.one_mul, Matrix.one_mul]
      _ = hCatCols hrs (U₁ * Qhat) U₂ * (hCatCols hrs (U₁ * Qhat) U₂)ᵀ := by
            rw [transpose_hCatCols, transpose_mul]
      _ = 1 := hQ_inv
  have h𝒰_inv_Y : 𝒰⁻¹ * Y = vCatRows hrs (Rhat⁻¹ * Qhatᵀ * U₁ᵀ * Y) (U₂ᵀ * Y) := by
    rw [h𝒰_inv, vCatRows_mul]
  let Rhat₂ := (Rhat⁻¹.submatrix
    (fun i : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr i))) id)ᵀ
  have hRhat_inv_split : Rhat⁻¹ = vCatRows hcn Rhat₁ᵀ Rhat₂ᵀ := by
    dsimp [Rhat₁, Rhat₂]
    rw [transpose_transpose, transpose_transpose]
    exact (vCatRows_submatrix_split hcn Rhat⁻¹).symm
  have hZ₁_of_mat : ∀ {p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ),
      (𝒰⁻¹ * M).submatrix (Fin.castLE (Nat.le.intro hcd)) id = Lᵀ * M := fun M ↦ by
    have hM_inv : 𝒰⁻¹ * M = vCatRows hrs (Rhat⁻¹ * Qhatᵀ * U₁ᵀ * M) (U₂ᵀ * M) := by
      rw [h𝒰_inv, vCatRows_mul]
    rw [← submatrix_top_castLE_trans hrs (Nat.le.intro hcn) (𝒰⁻¹ * M), hM_inv,
      submatrix_vCatRows_top (Nat.le.intro hrs), hRhat_inv_split]
    calc ((vCatRows hcn Rhat₁ᵀ Rhat₂ᵀ) * Qhatᵀ * U₁ᵀ * M).submatrix
          (Fin.castLE (Nat.le.intro hcn)) id
        = (vCatRows hcn (Rhat₁ᵀ * (Qhatᵀ * U₁ᵀ * M)) (Rhat₂ᵀ * (Qhatᵀ * U₁ᵀ * M))).submatrix
            (Fin.castLE (Nat.le.intro hcn)) id := by
            simp only [Matrix.mul_assoc, vCatRows_mul]
      _ = Rhat₁ᵀ * (Qhatᵀ * U₁ᵀ * M) := submatrix_vCatRows_top (Nat.le.intro hcn)
      _ = Lᵀ * M := by dsimp [L]; simp only [transpose_mul, Matrix.mul_assoc]
  have hZ₁_eq : (𝒰⁻¹ * Y).submatrix (Fin.castLE (Nat.le.intro hcd)) id = Lᵀ * Y :=
    hZ₁_of_mat Y
  have hL_inj : Function.Injective L.mulVec := by
    have hU₁Q_orth : (U₁ * Qhat)ᵀ * (U₁ * Qhat) = 1 :=
      ((hCatCols_mem_orthogonalGroup_iff hrs).mp hQ_orth).1
    have hU₁Q_inj : Function.Injective (U₁ * Qhat).mulVec := fun u v huv ↦ by
      have h := congrArg (U₁ * Qhat)ᵀ.mulVec huv
      simpa only [mulVec_mulVec, hU₁Q_orth, one_mulVec] using h
    have hRhat₁_inj : Function.Injective Rhat₁.mulVec := by
      have hRhat_inv_tr_inj : Function.Injective (Rhat⁻¹)ᵀ.mulVec := by
        rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, det_transpose]
        exact (isUnit_iff_isUnit_det _).mp (isUnit_inv_of_isUnit hRhat_unit)
      dsimp [Rhat₁]
      rw [transpose_submatrix]
      exact leftBlockCols_mulVec_injective (hab := hcn) hRhat_inv_tr_inj
    dsimp [L]
    rw [← coe_mulVecLin, mulVecLin_mul, LinearMap.coe_comp]
    exact hU₁Q_inj.comp hRhat₁_inj
  have hL_rank : L.rank = c - 1 := by
    rw [(rank_eq_card_iff_mulVec_injective L).mpr hL_inj, Fintype.card_fin]
  refine ⟨hQ_orth, hblk_tri, hblk_unit, h𝒰_qr, h𝒰_inv_Y, hZ₁_eq, hL_rank, ?_⟩
  intro x
  rw [mem_orthogonal_colSubspace_iff_transpose_mulVec]
  let Yx : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ x.ofLp r
  have hL_mul : (Lᵀ *ᵥ x.ofLp = 0) ↔ Lᵀ * Yx = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i _
      have hi := congrFun h i
      simpa only [mulVec, dotProduct, Matrix.mul_apply, Yx, of_apply, Pi.zero_apply,
        Matrix.zero_apply] using hi
    · ext i
      have hi := congrFun (congrFun h i) 0
      simpa only [mulVec, dotProduct, Matrix.mul_apply, Yx, of_apply, Pi.zero_apply,
        Matrix.zero_apply] using hi
  rw [hL_mul, ← hZ₁_of_mat Yx]
  let Uhat₁ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id (Fin.castLE (Nat.le.intro hcn))
  let Uhat₂ := (U₁ * (diagonal σ)⁻¹ * R).submatrix id
    (fun j : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr j)))
  have h𝒰_unit : IsUnit 𝒰 := isUnit_basisU_of_factors hrs hU hσ hR
  have hU_split : U₁ * (diagonal σ)⁻¹ * R = hCatCols hcn Uhat₁ Uhat₂ :=
    (hCatCols_submatrix_split hcn _).symm
  obtain ⟨hG₁, hG₂⟩ := nullLDAGenerator_mul_hatU₁_and_hatU₂_of_factors hcls hrs hcn hU hσ hST hR hQQ
  have hGU₂ : nullLDAGenerator X cls * U₂ = 0 :=
    nullLDAGenerator_mul_u₂_of_factors hcls hrs hU hσ hST
  have hUhat₁_inj : Function.Injective Uhat₁.mulVec := by
    have h𝒰_inj : Function.Injective 𝒰.mulVec := mulVec_injective_iff_isUnit.mpr h𝒰_unit
    have hsub := leftBlockCols_mulVec_injective (hab := hrs) h𝒰_inj
    rw [show 𝒰.submatrix id (Fin.castLE (Nat.le.intro hrs)) = U₁ * (diagonal σ)⁻¹ * R from
      submatrix_hCatCols_left _] at hsub
    exact leftBlockCols_mulVec_injective (hab := hcn) hsub
  let Mx := (𝒰⁻¹ * Yx).submatrix (Fin.castLE (Nat.le.intro hrs)) id
  let z₁ := (𝒰⁻¹ * Yx).submatrix (Fin.castLE (Nat.le.intro hcd)) id
  let z₂hat := Mx.submatrix
    (fun i : Fin (n - c) ↦ Fin.cast hcn (finSumFinEquiv (Sum.inr i))) id
  let z₂ := (𝒰⁻¹ * Yx).submatrix
    (fun i : Fin (d - (n - 1)) ↦ Fin.cast hrs (finSumFinEquiv (Sum.inr i))) id
  have hz₁_top : Mx.submatrix (Fin.castLE (Nat.le.intro hcn)) id = z₁ :=
    submatrix_top_castLE_trans hrs (Nat.le.intro hcn) (𝒰⁻¹ * Yx)
  have hMx_split : Mx = vCatRows hcn z₁ z₂hat := by
    rw [← hz₁_top]
    exact (vCatRows_submatrix_split hcn Mx).symm
  have hYx_exp : Yx = Uhat₁ * z₁ + Uhat₂ * z₂hat + U₂ * z₂ := by
    calc Yx = (𝒰 * 𝒰⁻¹) * Yx := by rw [mul_right_inv_eq_of_isUnit h𝒰_unit, Matrix.one_mul]
      _ = 𝒰 * (𝒰⁻¹ * Yx) := Matrix.mul_assoc _ _ _
      _ = 𝒰 * vCatRows hrs Mx z₂ := by rw [vCatRows_submatrix_split hrs (𝒰⁻¹ * Yx)]
      _ = (U₁ * (diagonal σ)⁻¹ * R) * Mx + U₂ * z₂ := hCatCols_mul_vCatRows _ _ _ _
      _ = (hCatCols hcn Uhat₁ Uhat₂) * (vCatRows hcn z₁ z₂hat) + U₂ * z₂ := by
            rw [hU_split, hMx_split]
      _ = Uhat₁ * z₁ + Uhat₂ * z₂hat + U₂ * z₂ := by rw [hCatCols_mul_vCatRows]
  have hGYx : nullLDAGenerator X cls * Yx = Uhat₁ * z₁ := by
    calc nullLDAGenerator X cls * Yx
        = nullLDAGenerator X cls * (Uhat₁ * z₁ + Uhat₂ * z₂hat + U₂ * z₂) := by rw [hYx_exp]
      _ = (nullLDAGenerator X cls * Uhat₁) * z₁ +
            (nullLDAGenerator X cls * Uhat₂) * z₂hat +
            (nullLDAGenerator X cls * U₂) * z₂ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Uhat₁ * z₁ := by rw [hG₁, hG₂, hGU₂, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
  have hGx_eq : nullLDAGenerator X cls *ᵥ x.ofLp = Uhat₁ *ᵥ (z₁.col 0) := by
    ext r
    have hr := congrFun (congrFun hGYx r) 0
    simpa only [mulVec, dotProduct, Matrix.mul_apply, col_apply, Yx, of_apply] using hr
  rw [hGx_eq]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · change z₁ = 0 at hz
    rw [hz]
    exact mulVec_zero Uhat₁
  · have hcol0 : z₁.col 0 = 0 := hUhat₁_inj (hz.trans (mulVec_zero Uhat₁).symm)
    ext i j
    fin_cases j
    exact congrFun hcol0 i

/-- Existence of the spectral, orthogonal-projector, and QR decomposition for fast null LDA:
given linearly independent training samples `X`, a surjective class map `cls`, and `1 ≤ c`, there
exist a spectral split `(U₁, U₂, σ)` of `S_T`, an orthogonal diagonalizer `R` of
`Q Qᵀ = R diag(I_{c-1}, 0) Rᵀ`, and a square invertible QR factorization `Σ₁⁻¹ R = Q̂ R̂`. -/
theorem exists_nullLDADecomposition {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    ∃ (U₁ : Matrix (Fin d) (Fin (n - 1)) ℝ)
      (U₂ : Matrix (Fin d) (Fin (d - (n - 1))) ℝ)
      (σ : Fin (n - 1) → ℝ)
      (R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
      (Qhat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
      (Rhat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ),
      (∀ i, 0 < σ i) ∧
      hCatCols (Nat.add_sub_of_le (show n - 1 ≤ d by
        have := card_le_of_linearIndependent_col hX; omega)) U₁ U₂ ∈
          Matrix.orthogonalGroup (Fin d) ℝ ∧
      totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ ∧
      R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ ∧
      ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls) *
        ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls)ᵀ =
        R * unitProjDiag (n - 1) (c - 1) * Rᵀ ∧
      Qhat ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ ∧
      Rhat.BlockTriangular id ∧
      IsUnit Rhat ∧
      (diagonal σ)⁻¹ * R = Qhat * Rhat := by
  have hn : 1 ≤ n := pos_of_surjective_of_pos hcls hc
  have hcn_le : c ≤ n := card_le_of_surjective hcls
  have hnd : n ≤ d := card_le_of_linearIndependent_col hX
  have hrs : (n - 1) + (d - (n - 1)) = d := Nat.add_sub_of_le (by omega)
  have hcn : (c - 1) + (n - c) = n - 1 := by omega
  obtain ⟨U₁, U₂, σ, hσ, hU, -, hST, -, -, -, -⟩ :=
    exists_posSemidef_spectral_split hrs (posSemidef_totalScatter X) (rank_totalScatter hX)
  obtain ⟨-, hSBU₂, hU₂SB, hSWU₂, hU₂SW, -⟩ :=
    nullLDAGenerator_pinv_and_split_aux hcls hrs hU hσ hST
  let S₁ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := diagonal σ
  let S₁inv : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := S₁⁻¹
  let Qmat : Matrix (Fin (n - 1)) (Fin c) ℝ := S₁inv * U₁ᵀ * betweenFactor X cls
  let PB : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := S₁inv * U₁ᵀ * betweenScatter X cls * U₁ * S₁inv
  let PW : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := S₁inv * U₁ᵀ * withinScatter X cls * U₁ * S₁inv
  have hS₁_unit : IsUnit S₁ := isUnit_diagonal_of_pos hσ
  have hS₁inv_unit : IsUnit S₁inv := isUnit_inv_of_isUnit hS₁_unit
  have hS₁inv_tr : S₁invᵀ = S₁inv := transpose_inv_diagonal_of_pos hσ
  have hPB_eq_QQ : PB = Qmat * Qmatᵀ := by
    dsimp [PB, Qmat]
    calc S₁inv * U₁ᵀ * betweenScatter X cls * U₁ * S₁inv
        = S₁inv * U₁ᵀ * (betweenFactor X cls * (betweenFactor X cls)ᵀ) * U₁ * S₁invᵀ := by
            rw [betweenScatter_eq_betweenFactor_mul_transpose, hS₁inv_tr]
      _ = (S₁inv * U₁ᵀ * betweenFactor X cls) * (S₁inv * U₁ᵀ * betweenFactor X cls)ᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hU₁ : U₁ᵀ * U₁ = 1 := ((hCatCols_mem_orthogonalGroup_iff hrs).mp hU).1
  have hST_mid : U₁ᵀ * totalScatter X * U₁ = S₁ ^ 2 := by
    dsimp [S₁]
    calc U₁ᵀ * totalScatter X * U₁ = (U₁ᵀ * U₁) * (diagonal σ) ^ 2 * (U₁ᵀ * U₁) := by
          rw [hST]; simp only [Matrix.mul_assoc]
      _ = (diagonal σ) ^ 2 := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
  have hPB_add_PW : PB + PW = 1 := by
    calc PB + PW = S₁inv * (U₁ᵀ * (betweenScatter X cls + withinScatter X cls) * U₁) * S₁inv := by
          dsimp [PB, PW]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S₁inv * (U₁ᵀ * totalScatter X * U₁) * S₁inv := by
            rw [add_comm, ← totalScatter_eq_withinScatter_add_betweenScatter X hcls]
      _ = S₁inv * (S₁ * S₁) * S₁inv := by rw [hST_mid, sq]
      _ = (S₁inv * S₁) * (S₁ * S₁inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [inv_mul_diagonal_self_of_pos hσ, diagonal_mul_inv_self_of_pos hσ, Matrix.one_mul]
  have hU_unit : IsUnit (hCatCols hrs U₁ U₂) := isUnit_of_orthogonalGroup hU
  have hUt_unit : IsUnit (hCatCols hrs U₁ U₂)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hU_unit
  have hPB_rank : PB.rank = c - 1 := by
    have hUtSBU : (hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls * hCatCols hrs U₁ U₂ =
        diagBlocks hrs (U₁ᵀ * betweenScatter X cls * U₁) 0 := by
      rw [transpose_hCatCols, vCatRows_mul,
        vCatRows_mul_hCatCols_eq_diagBlocks hrs
          (by rw [Matrix.mul_assoc, hSBU₂, Matrix.mul_zero])
          (by rw [hU₂SB, Matrix.zero_mul])
          (by rw [hU₂SB, Matrix.zero_mul])]
    calc PB.rank = (U₁ᵀ * betweenScatter X cls * U₁).rank := by
          dsimp [PB]
          rw [rank_eq_mul_isUnit_right hS₁inv_unit, Matrix.mul_assoc, Matrix.mul_assoc,
            rank_eq_mul_isUnit_left hS₁inv_unit, ← Matrix.mul_assoc]
      _ = (diagBlocks hrs (U₁ᵀ * betweenScatter X cls * U₁) 0).rank :=
            (rank_diagBlocks_zero_right hrs _).symm
      _ = ((hCatCols hrs U₁ U₂)ᵀ * betweenScatter X cls * hCatCols hrs U₁ U₂).rank := by
            rw [hUtSBU]
      _ = (betweenScatter X cls).rank := by
            rw [rank_eq_mul_isUnit_right hU_unit, rank_eq_mul_isUnit_left hUt_unit]
      _ = c - 1 := rank_betweenScatter hcls hX
  have hPW_rank : PW.rank = n - c := by
    have hUtSWU : (hCatCols hrs U₁ U₂)ᵀ * withinScatter X cls * hCatCols hrs U₁ U₂ =
        diagBlocks hrs (U₁ᵀ * withinScatter X cls * U₁) 0 := by
      rw [transpose_hCatCols, vCatRows_mul,
        vCatRows_mul_hCatCols_eq_diagBlocks hrs
          (by rw [Matrix.mul_assoc, hSWU₂, Matrix.mul_zero])
          (by rw [hU₂SW, Matrix.zero_mul])
          (by rw [hU₂SW, Matrix.zero_mul])]
    calc PW.rank = (U₁ᵀ * withinScatter X cls * U₁).rank := by
          dsimp [PW]
          rw [rank_eq_mul_isUnit_right hS₁inv_unit, Matrix.mul_assoc, Matrix.mul_assoc,
            rank_eq_mul_isUnit_left hS₁inv_unit, ← Matrix.mul_assoc]
      _ = (diagBlocks hrs (U₁ᵀ * withinScatter X cls * U₁) 0).rank :=
            (rank_diagBlocks_zero_right hrs _).symm
      _ = ((hCatCols hrs U₁ U₂)ᵀ * withinScatter X cls * hCatCols hrs U₁ U₂).rank := by
            rw [hUtSWU]
      _ = (withinScatter X cls).rank := by
            rw [rank_eq_mul_isUnit_right hU_unit, rank_eq_mul_isUnit_left hUt_unit]
      _ = n - c := rank_withinScatter hcls hX
  have hPB_idem : PB * PB = PB :=
    (idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq hPB_add_PW (by omega)).1
  have hPB_symm : PB.IsSymm := by
    rw [IsSymm, hPB_eq_QQ, transpose_mul, transpose_transpose]
  obtain ⟨R, hR, hPB_diag⟩ :=
    exists_orth_conj_unitProjDiag_of_isSymm_idempotent hPB_symm hPB_idem hPB_rank
  have hQR_unit : IsUnit (S₁inv * R) := hS₁inv_unit.mul (isUnit_of_orthogonalGroup hR)
  obtain ⟨Qhat, hQhat, Rhat, hRhat_tri, hRhat_unit, hQR⟩ :=
    exists_qr_orthogonal_upperTriangular_isUnit hQR_unit
  exact ⟨U₁, U₂, σ, R, Qhat, Rhat, hσ, hU, hST, hR, hPB_eq_QQ.symm.trans hPB_diag,
    hQhat, hRhat_tri, hRhat_unit, hQR⟩

end ParametricSection2

end Papers.arxiv_1409_2579
