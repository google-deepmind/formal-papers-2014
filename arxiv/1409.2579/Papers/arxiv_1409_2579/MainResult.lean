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

public import Papers.arxiv_1409_2579.GeneratorDecomposition

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Necessary and Sufficient Conditions for Fast Null LDA Orientation

This module formalizes the canonical constructions and main theorems of Section 2 of Ting-ting
Feng and Gang Wu, *"A theoretical contribution to the fast implementation of null linear
discriminant analysis method using random matrix multiplication with scatter matrices"*
(`arXiv:1409.2579v1`):

1. **Canonical Section 2 factors**: `nullLDASpectralU₁`, `nullLDASpectralU₂`,
   `nullLDASingularValues`, `nullLDABetweenOrth`, `nullLDAFactorQ`, `nullLDAFactorR`,
   `nullLDAHatU₁`, `nullLDAHatU₂`, `nullLDABasisU`, `nullLDAHatR₁`, `nullLDATestMatrix`, and
   `nullLDACoordZ₁`, built coherently from `exists_nullLDADecomposition`.
2. **Main algebraic and geometric theorems (Theorem 2, Theorem 3, Remark 2, Remark 3)**:
   full column rank `rank(W) = c - 1` holds if and only if `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` is nonsingular,
   which implies the two null LDA criteria `S_W W = 0` and `S_B W ≠ 0` (`2 ≤ c`), and (for
   full-column-rank `Y`) holds if and only if no nonzero vector in `span{Y}` is orthogonal to
   `span{U₁ Q̂ R̂₁}` (equivalently, no nonzero vector in `span{U₁ Q̂ R̂₁}` is orthogonal to
   `span{Y}`). Moreover, choosing `Y` inside the `(d - c + 1)`-dimensional subspace
   `span{Û₂, U₂}` yields `W = 0`.
3. **Equation (2.11) index check and intended-domain non-vacuity witness**: dimension mismatch
   check for `I_{n - d + 1}` vs `I_{d - n + 1}` and a concrete `5 × 4` three-class witness with
   both valid (`IsNullLDAOrientation`) and degenerate (`W = 0`) rank-`2` probes `Y`.

## Main declarations

- `Papers.«arxiv-1409.2579».nullLDASpectralU₁`, `Papers.«arxiv-1409.2579».nullLDASpectralU₂`,
  `Papers.«arxiv-1409.2579».nullLDASingularValues`,
  `Papers.«arxiv-1409.2579».nullLDABetweenOrth`, `Papers.«arxiv-1409.2579».nullLDAFactorQ`,
  `Papers.«arxiv-1409.2579».nullLDAFactorR`, `Papers.«arxiv-1409.2579».nullLDADecomp_spec`,
  `Papers.«arxiv-1409.2579».nullLDAHatU₁`, `Papers.«arxiv-1409.2579».nullLDAHatU₂`,
  `Papers.«arxiv-1409.2579».nullLDABasisU`, `Papers.«arxiv-1409.2579».nullLDAHatR₁`,
  `Papers.«arxiv-1409.2579».nullLDATestMatrix`, `Papers.«arxiv-1409.2579».nullLDACoordZ₁`:
  canonical Section 2 factors, their specification theorem, and the `(c - 1) × (c - 1)`
  nonsingularity test matrix `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y`.
- `Papers.«arxiv-1409.2579».isUnit_nullLDABasisU`,
  `Papers.«arxiv-1409.2579».rank_hCatCols_nullLDAHatU₂_nullLDASpectralU₂`: invertibility of `𝒰`
  and exact rank `d - c + 1` of `[Û₂, U₂]`.
- `Papers.«arxiv-1409.2579».rank_nullLDATestMatrix`: `rank(U₁ Q̂ R̂₁) = c - 1`.
- `Papers.«arxiv-1409.2579».mem_orthogonal_colSubspace_nullLDATestMatrix_iff`: choice-invariant
  identification `(span{U₁ Q̂ R̂₁})ᗮ = ker(S_T⁺ S_B)`.
- `Papers.«arxiv-1409.2579».nullLDACoordZ₁_eq_submatrix_inv_mul`: identification of `Ẑ₁` with
  the first `c - 1` rows of `𝒰⁻¹ Y`.
- `Papers.«arxiv-1409.2579».fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁`,
  `Papers.«arxiv-1409.2579».isNullLDAOrientation_fastNullLDAOrientation_of_isUnit_coordZ₁`,
  `Papers.«arxiv-1409.2579».fastNullLDAOrientation_fullRank_and_criteria`: algebraic full-rank
  and null-LDA criteria theorem (Theorem 2).
- `Papers.«arxiv-1409.2579».isUnit_nullLDACoordZ₁_iff_forall_not_ortho`,
  `Papers.«arxiv-1409.2579».fastNullLDAOrientation_rank_iff_forall_not_ortho`: geometric subspace
  non-orthogonality characterizations (Theorem 3 and Remark 3).
- `Papers.«arxiv-1409.2579».fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan`,
  `Papers.«arxiv-1409.2579».exists_rank_eq_fastNullLDAOrientation_eq_zero`: annihilation on the
  `(d - c + 1)`-dimensional subspace `span{Û₂, U₂}` (Remark 2).
- `Papers.«arxiv-1409.2579».eq2_11_index_dimension_mismatch`: dimension check for Equation (2.11).
- `Papers.«arxiv-1409.2579».intendedDomain_nonvacuity_example`: non-degenerate `5 × 4`
  three-class witness.

## Source correspondence

- `arXiv:1409.2579v1`, Section 2, Remark 2 (lines 289–295):
  `isUnit_nullLDABasisU`, `rank_hCatCols_nullLDAHatU₂_nullLDASpectralU₂`,
  `fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan`,
  `exists_rank_eq_fastNullLDAOrientation_eq_zero`.
- `arXiv:1409.2579v1`, Section 2, Theorem 2 (lines 376–382, Eq. (13)):
  `nullLDADecomp_spec`, `nullLDACoordZ₁`, `nullLDACoordZ₁_eq_submatrix_inv_mul`,
  `fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁`,
  `isNullLDAOrientation_fastNullLDAOrientation_of_isUnit_coordZ₁`,
  `fastNullLDAOrientation_fullRank_and_criteria`.
- `arXiv:1409.2579v1`, Section 2, Theorem 3 and Remark 3 (lines 384–422):
  `rank_nullLDATestMatrix`, `mem_orthogonal_colSubspace_nullLDATestMatrix_iff`,
  `isUnit_nullLDACoordZ₁_iff_forall_not_ortho`,
  `fastNullLDAOrientation_rank_iff_forall_not_ortho`.

## Formalization Notes

- Index swap in Equation (2.11) (`arXiv:1409.2579v1`, Section 2, lines 334, 339, 347):
  `eq2_11_index_dimension_mismatch` records `(4 - 1) + (5 - 4 + 1) = 5` whereas
  `(4 - 1) + (4 - 5 + 1) ≠ 5` (and `(n : ℤ) - d + 1 ≤ 0 < (d : ℤ) - n + 1` for `n < d`).
  See `Papers/arxiv-1409.2579/README.md`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_1409_2579

section CanonicalSection2

/-- Linear independence of the `n` columns of `X` implies `n ≤ d` and
`(n - 1) + (d - (n - 1)) = d`. -/
theorem hrs_of_linearIndependent {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : LinearIndependent ℝ X.col) : (n - 1) + (d - (n - 1)) = d := by
  have hle := hX.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

/-- Surjectivity of `cls : Fin n → Fin c` with `1 ≤ c` implies `(c - 1) + (n - c) = n - 1`. -/
theorem hcn_of_surjective {n c : ℕ} {cls : Fin n → Fin c}
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : (c - 1) + (n - c) = n - 1 := by
  have hle := Fintype.card_le_of_surjective cls hcls
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- Linear independence of `X.col` and surjectivity of `cls` imply `(c - 1) + (d - (c - 1)) = d`. -/
theorem hcd_of_linearIndependent_surjective {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) :
    (c - 1) + (d - (c - 1)) = d := by
  have hle₁ := hX.fintype_card_le_finrank
  have hle₂ := Fintype.card_le_of_surjective cls hcls
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle₁
  rw [Fintype.card_fin, Fintype.card_fin] at hle₂
  omega

/-- Dimension split `(n - c) + (d - (n - 1)) = d - c + 1` for the null subspace `span{Û₂, U₂}`. -/
theorem hnull_of_linearIndependent_surjective {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls)
    (hc : 1 ≤ c) : (n - c) + (d - (n - 1)) = d - c + 1 := by
  have hle₁ := hX.fintype_card_le_finrank
  have hle₂ := Fintype.card_le_of_surjective cls hcls
  obtain ⟨i, _⟩ := hcls ⟨0, hc⟩
  have hn : 1 ≤ n := i.pos
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle₁
  rw [Fintype.card_fin, Fintype.card_fin] at hle₂
  omega

/-- Canonical range eigenvector matrix `U₁ ∈ ℝ^{d × (n - 1)}` of `S_T`. -/
@[expose] noncomputable def nullLDASpectralU₁ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Matrix (Fin d) (Fin (n - 1)) ℝ :=
  (exists_nullLDADecomposition hX hcls hc).choose

/-- Canonical null-space eigenvector matrix `U₂ ∈ ℝ^{d × (d - n + 1)}` of `S_T`. -/
@[expose] noncomputable def nullLDASpectralU₂ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    Matrix (Fin d) (Fin (d - (n - 1))) ℝ :=
  (exists_nullLDADecomposition hX hcls hc).choose_spec.choose

/-- Canonical strictly positive singular values `σ : Fin (n - 1) → ℝ` of `S_T^{1/2}`. -/
@[expose] noncomputable def nullLDASingularValues {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Fin (n - 1) → ℝ :=
  (exists_nullLDADecomposition hX hcls hc).choose_spec.choose_spec.choose

/-- Canonical orthogonal matrix `R ∈ O(n - 1)` diagonalizing `Q Qᵀ`. -/
@[expose] noncomputable def nullLDABetweenOrth {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (exists_nullLDADecomposition hX hcls hc).choose_spec.choose_spec.choose_spec.choose

/-- Canonical orthogonal QR factor `Q̂ ∈ O(n - 1)` of `Σ₁⁻¹ R`. -/
@[expose] noncomputable def nullLDAFactorQ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (exists_nullLDADecomposition hX hcls hc).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Canonical invertible upper-triangular QR factor `R̂ ∈ ℝ^{(n - 1) × (n - 1)}` of `Σ₁⁻¹ R`. -/
@[expose] noncomputable def nullLDAFactorR {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (exists_nullLDADecomposition hX hcls
    hc).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Joint spectral, orthogonal-projector, and QR specification satisfied by the canonical factor
projections `nullLDASpectralU₁`, `nullLDASpectralU₂`, `nullLDASingularValues`,
`nullLDABetweenOrth`, `nullLDAFactorQ`, and `nullLDAFactorR`. -/
theorem nullLDADecomp_spec {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    let U₁ := nullLDASpectralU₁ hX hcls hc
    let U₂ := nullLDASpectralU₂ hX hcls hc
    let σ := nullLDASingularValues hX hcls hc
    let R := nullLDABetweenOrth hX hcls hc
    let Qhat := nullLDAFactorQ hX hcls hc
    let Rhat := nullLDAFactorR hX hcls hc
    (∀ i, 0 < σ i) ∧
      hCatCols (hrs_of_linearIndependent hX) U₁ U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      totalScatter X = U₁ * (diagonal σ) ^ 2 * U₁ᵀ ∧
      R ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ ∧
      ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls) *
        ((diagonal σ)⁻¹ * U₁ᵀ * betweenFactor X cls)ᵀ =
        R * unitProjDiag (n - 1) (c - 1) * Rᵀ ∧
      Qhat ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ ∧
      Rhat.BlockTriangular id ∧
      IsUnit Rhat ∧
      (diagonal σ)⁻¹ * R = Qhat * Rhat := by
  let h := exists_nullLDADecomposition hX hcls hc
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- Canonical fixed-point block `Û₁ ∈ ℝ^{d × (c - 1)}` comprising the first `c - 1` columns of
`U₁ Σ₁⁻¹ R`. -/
@[expose] noncomputable def nullLDAHatU₁ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Matrix (Fin d) (Fin (c - 1)) ℝ :=
  (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
    nullLDABetweenOrth hX hcls hc).submatrix id
      (Fin.castLE (Nat.le.intro (hcn_of_surjective hcls hc)))

/-- Definitional unfolding of `nullLDAHatU₁`. -/
theorem nullLDAHatU₁_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    nullLDAHatU₁ hX hcls hc =
      (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
        nullLDABetweenOrth hX hcls hc).submatrix id
          (Fin.castLE (Nat.le.intro (hcn_of_surjective hcls hc))) := rfl

/-- Canonical annihilated block `Û₂ ∈ ℝ^{d × (n - c)}` comprising the last `n - c` columns of
`U₁ Σ₁⁻¹ R`. -/
@[expose] noncomputable def nullLDAHatU₂ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Matrix (Fin d) (Fin (n - c)) ℝ :=
  (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
    nullLDABetweenOrth hX hcls hc).submatrix id
      (fun j : Fin (n - c) ↦ Fin.cast (hcn_of_surjective hcls hc) (finSumFinEquiv (Sum.inr j)))

/-- Definitional unfolding of `nullLDAHatU₂`. -/
theorem nullLDAHatU₂_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    nullLDAHatU₂ hX hcls hc =
      (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
        nullLDABetweenOrth hX hcls hc).submatrix id
          (fun j : Fin (n - c) ↦
            Fin.cast (hcn_of_surjective hcls hc) (finSumFinEquiv (Sum.inr j))) := rfl

/-- Canonical basis matrix `𝒰 = [U₁ Σ₁⁻¹ R, U₂] ∈ ℝ^{d × d}`. -/
@[expose] noncomputable def nullLDABasisU {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Matrix (Fin d) (Fin d) ℝ :=
  hCatCols (hrs_of_linearIndependent hX)
    (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
      nullLDABetweenOrth hX hcls hc)
    (nullLDASpectralU₂ hX hcls hc)

/-- Definitional unfolding of `nullLDABasisU`. -/
theorem nullLDABasisU_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    nullLDABasisU hX hcls hc =
      hCatCols (hrs_of_linearIndependent hX)
        (nullLDASpectralU₁ hX hcls hc * (diagonal (nullLDASingularValues hX hcls hc))⁻¹ *
          nullLDABetweenOrth hX hcls hc)
        (nullLDASpectralU₂ hX hcls hc) := rfl

/-- Invertibility of the canonical basis matrix `𝒰 = [U₁ Σ₁⁻¹ R, U₂]`. -/
theorem isUnit_nullLDABasisU {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    IsUnit (nullLDABasisU hX hcls hc) := by
  have hsp := nullLDADecomp_spec hX hcls hc
  exact isUnit_basisU_of_factors (hrs_of_linearIndependent hX) hsp.2.1 hsp.1 hsp.2.2.2.1

/-- Exact column rank `d - c + 1` of the canonical null-annihilated block `[Û₂, U₂]`. -/
theorem rank_hCatCols_nullLDAHatU₂_nullLDASpectralU₂ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    (hCatCols (hnull_of_linearIndependent_surjective hX hcls hc)
      (nullLDAHatU₂ hX hcls hc) (nullLDASpectralU₂ hX hcls hc)).rank = d - c + 1 := by
  have hsp := nullLDADecomp_spec hX hcls hc
  exact rank_hCatCols_hatU₂_u₂_of_factors (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) (hnull_of_linearIndependent_surjective hX hcls hc)
    hsp.2.1 hsp.1 hsp.2.2.2.1

/-- Canonical matrix `R̂₁ ∈ ℝ^{(n - 1) × (c - 1)}` whose transpose gives the first `c - 1` rows of
`R̂⁻¹`. -/
@[expose] noncomputable def nullLDAHatR₁ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    Matrix (Fin (n - 1)) (Fin (c - 1)) ℝ :=
  ((nullLDAFactorR hX hcls hc)⁻¹.submatrix
    (Fin.castLE (Nat.le.intro (hcn_of_surjective hcls hc))) id)ᵀ

/-- Definitional unfolding of `nullLDAHatR₁`. -/
theorem nullLDAHatR₁_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    nullLDAHatR₁ hX hcls hc =
      ((nullLDAFactorR hX hcls hc)⁻¹.submatrix
        (Fin.castLE (Nat.le.intro (hcn_of_surjective hcls hc))) id)ᵀ := rfl

/-- Canonical full-rank test matrix `U₁ Q̂ R̂₁ ∈ ℝ^{d × (c - 1)}`. -/
@[expose] noncomputable def nullLDATestMatrix {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) : Matrix (Fin d) (Fin (c - 1)) ℝ :=
  nullLDASpectralU₁ hX hcls hc * nullLDAFactorQ hX hcls hc * nullLDAHatR₁ hX hcls hc

/-- Canonical `(c - 1) × (c - 1)` nonsingularity test matrix `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y`. -/
@[expose] noncomputable def nullLDACoordZ₁ {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  (nullLDATestMatrix hX hcls hc)ᵀ * Y

/-- Definitional unfolding of `nullLDATestMatrix`. -/
theorem nullLDATestMatrix_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    nullLDATestMatrix hX hcls hc =
      nullLDASpectralU₁ hX hcls hc * nullLDAFactorQ hX hcls hc * nullLDAHatR₁ hX hcls hc := rfl

/-- Definitional unfolding of `nullLDACoordZ₁`. -/
theorem nullLDACoordZ₁_def {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    nullLDACoordZ₁ hX hcls hc Y = (nullLDATestMatrix hX hcls hc)ᵀ * Y := rfl

/-- The test matrix `U₁ Q̂ R̂₁` has full column rank `c - 1`. -/
theorem rank_nullLDATestMatrix {d n c : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {cls : Fin n → Fin c} (hX : LinearIndependent ℝ X.col)
    (hcls : Function.Surjective cls) (hc : 1 ≤ c) :
    (nullLDATestMatrix hX hcls hc).rank = c - 1 := by
  have hsp := nullLDADecomp_spec hX hcls hc
  exact (qr_testMatrix_identities_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) (hcd_of_linearIndependent_surjective hX hcls)
    hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
    hsp.2.2.2.2.2.2.2.2 0).2.2.2.2.2.2.1

/-- Choice-invariant identification `(span{U₁ Q̂ R̂₁})ᗮ = ker(S_T⁺ S_B)`. -/
theorem mem_orthogonal_colSubspace_nullLDATestMatrix_iff {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (colSubspace (nullLDATestMatrix hX hcls hc))ᗮ ↔
      nullLDAGenerator X cls *ᵥ x.ofLp = 0 := by
  have hsp := nullLDADecomp_spec hX hcls hc
  exact (qr_testMatrix_identities_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) (hcd_of_linearIndependent_surjective hX hcls)
    hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
    hsp.2.2.2.2.2.2.2.2 0).2.2.2.2.2.2.2 x

/-- Identification `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` with the first `c - 1` rows of `𝒰⁻¹ Y`. -/
theorem nullLDACoordZ₁_eq_submatrix_inv_mul {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    nullLDACoordZ₁ hX hcls hc Y =
      ((nullLDABasisU hX hcls hc)⁻¹ * Y).submatrix
        (Fin.castLE (Nat.le.intro (hcd_of_linearIndependent_surjective hX hcls))) id := by
  have hsp := nullLDADecomp_spec hX hcls hc
  exact (qr_testMatrix_identities_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) (hcd_of_linearIndependent_surjective hX hcls)
    hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
    hsp.2.2.2.2.2.2.2.2 Y).2.2.2.2.2.1.symm

/-- Full column rank equivalence: `rank(S_T⁺ S_B Y) = c - 1` if and only if
`Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` is nonsingular (`IsUnit Ẑ₁`). -/
theorem fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁ {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    (fastNullLDAOrientation X cls Y).rank = c - 1 ↔
      IsUnit (nullLDACoordZ₁ hX hcls hc Y) := by
  have hsp := nullLDADecomp_spec hX hcls hc
  have hmain := fastNullLDAOrientation_eq_hatU₁_mul_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) (hcd_of_linearIndependent_surjective hX hcls)
    hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 Y
  rw [nullLDACoordZ₁_eq_submatrix_inv_mul hX hcls hc Y]
  exact hmain.2.2.2.1

/-- Null LDA sufficiency: when `2 ≤ c` and `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` is nonsingular,
`W = S_T⁺ S_B Y` satisfies the two null LDA criteria `S_W W = 0` and `S_B W ≠ 0`. -/
theorem isNullLDAOrientation_fastNullLDAOrientation_of_isUnit_coordZ₁ {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 2 ≤ c)
    {Y : Matrix (Fin d) (Fin (c - 1)) ℝ}
    (hZ : IsUnit (nullLDACoordZ₁ hX hcls (Nat.le_of_succ_le hc) Y)) :
    IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y) := by
  have hc1 : 1 ≤ c := Nat.le_of_succ_le hc
  have hsp := nullLDADecomp_spec hX hcls hc1
  have hmain := fastNullLDAOrientation_eq_hatU₁_mul_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc1) (hcd_of_linearIndependent_surjective hX hcls)
    hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 Y
  rw [nullLDACoordZ₁_eq_submatrix_inv_mul hX hcls hc1 Y] at hZ
  exact hmain.2.2.2.2.2 hc hZ

/-- Combined algebraic characterization for `W = S_T⁺ S_B Y`: `W` has full column rank `c - 1`
if and only if `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` is nonsingular, and when `Ẑ₁` is nonsingular (`2 ≤ c`),
`W` satisfies both null LDA criteria (`S_W W = 0` and `S_B W ≠ 0`). -/
theorem fastNullLDAOrientation_fullRank_and_criteria {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 2 ≤ c)
    (Y : Matrix (Fin d) (Fin (c - 1)) ℝ) :
    ((fastNullLDAOrientation X cls Y).rank = c - 1 ↔
        IsUnit (nullLDACoordZ₁ hX hcls (Nat.le_of_succ_le hc) Y)) ∧
      (IsUnit (nullLDACoordZ₁ hX hcls (Nat.le_of_succ_le hc) Y) →
        IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y)) :=
  ⟨fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁ hX hcls (Nat.le_of_succ_le hc) Y,
    isNullLDAOrientation_fastNullLDAOrientation_of_isUnit_coordZ₁ hX hcls hc⟩

/-- Geometric nonsingularity characterization: if `Y ∈ ℝ^{d × (c - 1)}` has full column rank
`c - 1`, letting `𝒦 = colSubspace Y` and `ℒ = colSubspace (U₁ Q̂ R̂₁)`, the matrix
`Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y` is nonsingular if and only if no nonzero vector in `𝒦` is orthogonal to `ℒ`,
and equivalently if and only if no nonzero vector in `ℒ` is orthogonal to `𝒦`. -/
theorem isUnit_nullLDACoordZ₁_iff_forall_not_ortho {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    {Y : Matrix (Fin d) (Fin (c - 1)) ℝ} (hY : Y.rank = c - 1) :
    (IsUnit (nullLDACoordZ₁ hX hcls hc Y) ↔
        ∀ x ∈ colSubspace Y, x ≠ 0 → x ∉ (colSubspace (nullLDATestMatrix hX hcls hc))ᗮ) ∧
      (IsUnit (nullLDACoordZ₁ hX hcls hc Y) ↔
        ∀ y ∈ colSubspace (nullLDATestMatrix hX hcls hc), y ≠ 0 → y ∉ (colSubspace Y)ᗮ) := by
  rw [nullLDACoordZ₁_def]
  exact ⟨isUnit_transpose_mul_iff_forall_mem_colSubspace_right_not_ortho hY,
    isUnit_transpose_mul_iff_forall_mem_colSubspace_left_not_ortho
      (rank_nullLDATestMatrix hX hcls hc)⟩

/-- Combined geometric rank characterization: for a full-column-rank matrix `Y ∈ ℝ^{d × (c - 1)}`,
`rank(S_T⁺ S_B Y) = c - 1` iff no nonzero vector in `𝒦 = span{Y}` is orthogonal to
`ℒ = span{U₁ Q̂ R̂₁}` iff no nonzero vector in `ℒ` is orthogonal to `𝒦`. -/
theorem fastNullLDAOrientation_rank_iff_forall_not_ortho {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    {Y : Matrix (Fin d) (Fin (c - 1)) ℝ} (hY : Y.rank = c - 1) :
    ((fastNullLDAOrientation X cls Y).rank = c - 1 ↔
        ∀ x ∈ colSubspace Y, x ≠ 0 → x ∉ (colSubspace (nullLDATestMatrix hX hcls hc))ᗮ) ∧
      ((fastNullLDAOrientation X cls Y).rank = c - 1 ↔
        ∀ y ∈ colSubspace (nullLDATestMatrix hX hcls hc), y ≠ 0 → y ∉ (colSubspace Y)ᗮ) := by
  have hT2 := fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁ hX hcls hc Y
  have hT3 := isUnit_nullLDACoordZ₁_iff_forall_not_ortho hX hcls hc hY
  exact ⟨hT2.trans hT3.1, hT2.trans hT3.2⟩

/-- Annihilation on `span{Û₂, U₂}`: if every column of `Y` lies in the `(d - c + 1)`-dimensional
subspace `colSubspace [Û₂, U₂]`, then `W = S_T⁺ S_B Y = 0`, `S_B W = 0`, and `W` fails the null LDA
criteria. -/
theorem fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 1 ≤ c)
    {Y : Matrix (Fin d) (Fin (c - 1)) ℝ}
    (hsub : colSubspace Y ≤
      colSubspace (hCatCols (hnull_of_linearIndependent_surjective hX hcls hc)
        (nullLDAHatU₂ hX hcls hc) (nullLDASpectralU₂ hX hcls hc))) :
    fastNullLDAOrientation X cls Y = 0 ∧
      betweenScatter X cls * fastNullLDAOrientation X cls Y = 0 ∧
      ¬ IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y) := by
  have hsp := nullLDADecomp_spec hX hcls hc
  have hG₂ := nullLDAGenerator_mul_hatU₂_of_factors hcls (hrs_of_linearIndependent hX)
    (hcn_of_surjective hcls hc) hsp.2.1 hsp.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
  have hGU₂ := nullLDAGenerator_mul_u₂_of_factors hcls (hrs_of_linearIndependent hX)
    hsp.2.1 hsp.1 hsp.2.2.1
  let K := hCatCols (hnull_of_linearIndependent_surjective hX hcls hc)
    (nullLDAHatU₂ hX hcls hc) (nullLDASpectralU₂ hX hcls hc)
  have hGK : nullLDAGenerator X cls * K = 0 := by
    dsimp [K]
    rw [mul_hCatCols, nullLDAHatU₂_def, hG₂, hGU₂, hCatCols_zero]
  have hW0 : fastNullLDAOrientation X cls Y = 0 := by
    rw [fastNullLDAOrientation_eq_nullLDAGenerator_mul]
    ext r j
    have hy_mem : WithLp.toLp 2 (Y.col j) ∈ colSubspace Y :=
      mem_colSubspace_iff_exists_mulVec.mpr ⟨Pi.single j 1, by
        ext i; simp [mulVec, dotProduct, Pi.single_apply, col_apply]⟩
    obtain ⟨v, hv⟩ := mem_colSubspace_iff_exists_mulVec.mp (hsub hy_mem)
    have hcol : (nullLDAGenerator X cls * Y) r j = (nullLDAGenerator X cls *ᵥ Y.col j) r := by
      simp [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [hcol, show Y.col j = K *ᵥ v from by simpa using hv.symm, mulVec_mulVec, hGK, zero_mulVec]
    rfl
  refine ⟨hW0, by rw [hW0, Matrix.mul_zero], fun h ↦ h.2 (by rw [hW0, Matrix.mul_zero])⟩

/-- Existence of rank-`(c - 1)` counterexamples in `span{Û₂, U₂}`: whenever `2 ≤ c` and
`2 * c ≤ d + 2` (so `c - 1 ≤ d - c + 1`), there exists `Y ∈ ℝ^{d × (c - 1)}` of full column rank
`c - 1` lying in `span{Û₂, U₂}` such that `W = S_T⁺ S_B Y = 0` and `W` fails the null LDA
criteria. -/
theorem exists_rank_eq_fastNullLDAOrientation_eq_zero {d n c : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {cls : Fin n → Fin c}
    (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls) (hc : 2 ≤ c)
    (hd : 2 * c ≤ d + 2) :
    ∃ Y : Matrix (Fin d) (Fin (c - 1)) ℝ,
      Y.rank = c - 1 ∧
        fastNullLDAOrientation X cls Y = 0 ∧
        betweenScatter X cls * fastNullLDAOrientation X cls Y = 0 ∧
        ¬ IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y) := by
  have hc1 : 1 ≤ c := Nat.le_of_succ_le hc
  have hsp := nullLDADecomp_spec hX hcls hc1
  have hnull := hnull_of_linearIndependent_surjective hX hcls hc1
  let K := hCatCols hnull (nullLDAHatU₂ hX hcls hc1) (nullLDASpectralU₂ hX hcls hc1)
  have hK_rank : K.rank = d - c + 1 :=
    rank_hCatCols_hatU₂_u₂_of_factors (hrs_of_linearIndependent hX) (hcn_of_surjective hcls hc1)
      hnull hsp.2.1 hsp.1 hsp.2.2.2.1
  have hK_inj : Function.Injective K.mulVec :=
    (rank_eq_card_iff_mulVec_injective K).mp (hK_rank.trans (Fintype.card_fin _).symm)
  have hle : (c - 1) + ((d - c + 1) - (c - 1)) = d - c + 1 := by omega
  let M : Matrix (Fin (d - c + 1)) (Fin (c - 1)) ℝ := vCatRows hle 1 0
  have hM_inj : Function.Injective M.mulVec := by
    intro u v huv
    have hP : hCatCols hle (1 : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ) 0 * M = 1 := by
      dsimp [M]
      rw [hCatCols_mul_vCatRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have h := congrArg (hCatCols hle (1 : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ) 0).mulVec huv
    simpa only [mulVec_mulVec, hP, one_mulVec] using h
  let Y : Matrix (Fin d) (Fin (c - 1)) ℝ := K * M
  have hY_inj : Function.Injective Y.mulVec := by
    dsimp [Y]
    rw [← coe_mulVecLin, mulVecLin_mul, LinearMap.coe_comp]
    exact hK_inj.comp hM_inj
  have hY_rank : Y.rank = c - 1 := by
    rw [(rank_eq_card_iff_mulVec_injective Y).mpr hY_inj, Fintype.card_fin]
  have hsub : colSubspace Y ≤ colSubspace K := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_colSubspace_iff_exists_mulVec.mp hx
    refine mem_colSubspace_iff_exists_mulVec.mpr ⟨M *ᵥ z, ?_⟩
    rw [mulVec_mulVec]
    exact hz
  obtain ⟨hW0, hSBW, hnot⟩ :=
    fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan hX hcls hc1 hsub
  exact ⟨Y, hY_rank, hW0, hSBW, hnot⟩

end CanonicalSection2

/-! ### 3. Index check for block QR identity and intended-domain non-vacuity witness -/

section DimensionCheckAndNonvacuity

/-- Index dimension check for the trailing identity block in Equation (2.11) (the QR factorization
of `𝒰`): for `d = 5` and `n = 4`, `(n - 1) + (d - n + 1) = d` whereas `(n - 1) + (n - d + 1) ≠ d`,
and in `ℤ` we have `(n : ℤ) - d + 1 ≤ 0 < (d : ℤ) - n + 1` whenever `n < d`. -/
theorem eq2_11_index_dimension_mismatch :
    (4 - 1) + (5 - 4 + 1) = 5 ∧ (4 - 1) + (4 - 5 + 1) ≠ 5 ∧
      ∀ d n : ℕ, n < d → (n : ℤ) - d + 1 ≤ 0 ∧ (1 : ℤ) < (d : ℤ) - n + 1 := by
  refine ⟨by norm_num, by norm_num, fun d n hnd ↦ ⟨by omega, by omega⟩⟩

/-- **Intended-domain non-vacuity witness (`d = 5, n = 4, c = 3`)**: for `X ∈ ℝ^{5 × 4}` with
standard-basis columns `e₀, e₁, e₂, e₃` and three-class partition `cls = ![0, 0, 1, 2]`:
- `X` has linearly independent columns, `cls` is surjective, `2 ≤ 3`, and
  `(rank S_T, rank S_B, rank S_W) = (3, 2, 1)` (all scatter matrices nonzero and singular);
- the rank-`2` matrix `Y_good = [e₀ + e₁ - 2 e₂, e₂ - e₃]` satisfies
  `fastNullLDAOrientation X cls Y_good = Y_good`, `rank(W) = 2 = c - 1`,
  `IsNullLDAOrientation X cls W`, and `IsUnit (nullLDACoordZ₁ hX hcls hc Y_good)`;
- the rank-`2` matrix `Y_bad = [e₄, e₀ - e₁]` satisfies `fastNullLDAOrientation X cls Y_bad = 0`,
  `¬ IsUnit (nullLDACoordZ₁ hX hcls hc Y_bad)`, and `¬ IsNullLDAOrientation X cls W`. -/
theorem intendedDomain_nonvacuity_example :
    ∃ (X : Matrix (Fin 5) (Fin 4) ℝ) (cls : Fin 4 → Fin 3)
      (hX : LinearIndependent ℝ X.col) (hcls : Function.Surjective cls)
      (Y_good Y_bad : Matrix (Fin 5) (Fin 2) ℝ),
      (totalScatter X).rank = 3 ∧
      (betweenScatter X cls).rank = 2 ∧
      (withinScatter X cls).rank = 1 ∧
      Y_good.rank = 2 ∧
      fastNullLDAOrientation X cls Y_good = Y_good ∧
      (fastNullLDAOrientation X cls Y_good).rank = 2 ∧
      IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y_good) ∧
      IsUnit (nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_good) ∧
      Y_bad.rank = 2 ∧
      fastNullLDAOrientation X cls Y_bad = 0 ∧
      ¬ IsUnit (nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_bad) ∧
      ¬ IsNullLDAOrientation X cls (fastNullLDAOrientation X cls Y_bad) := by
  let X : Matrix (Fin 5) (Fin 4) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let cls : Fin 4 → Fin 3 := fun i ↦ if i.val < 2 then 0 else if i.val = 2 then 1 else 2
  have hX : LinearIndependent ℝ X.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg ⟨i.val, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, col_apply, X,
      of_apply, Pi.zero_apply] at hi
    fin_cases i <;> simpa using hi
  have hcls : Function.Surjective cls := by
    intro j
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let Y_good : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -2 else 0)
    else (if i = 2 then 1 else if i = 3 then -1 else 0)
  let Y_bad : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 4 then 1 else 0) else (if i = 0 then 1 else if i = 1 then -1 else 0)
  have hcnt0 : ldaClassCount cls 0 = 2 := by decide
  have hcnt1 : ldaClassCount cls 1 = 1 := by decide
  have hcnt2 : ldaClassCount cls 2 = 1 := by decide
  have hmem0 : ldaClassMembers cls 0 = {0, 1} := by decide
  have hmem1 : ldaClassMembers cls 1 = {2} := by decide
  have hmem2 : ldaClassMembers cls 2 = {3} := by decide
  have hST_mul_good : totalScatter X * Y_good = Y_good := by
    ext r j
    rw [totalScatter_def, Matrix.sum_mul, Matrix.sum_apply]
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.sub_apply, col_apply, ldaGlobalCentroid_apply,
      Fin.sum_univ_four, Fin.sum_univ_five, X, Y_good, of_apply]
    fin_cases r <;> fin_cases j <;> norm_num
  have hSW_mul_good : withinScatter X cls * Y_good = 0 := by
    ext r j
    rw [withinScatter_def, Matrix.sum_mul, Matrix.sum_apply]
    simp only [Fin.sum_univ_three, Matrix.sum_apply, hmem0, hmem1, hmem2,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton,
      Matrix.mul_apply, vecMulVec_apply, Pi.sub_apply, col_apply, ldaClassCentroid_apply,
      hcnt0, hcnt1, hcnt2, Fin.sum_univ_five, X, Y_good, of_apply, Matrix.zero_apply]
    fin_cases r <;> fin_cases j <;> norm_num
  have hSB_mul_good : betweenScatter X cls * Y_good = Y_good := by
    have hsum := congrArg (· * Y_good)
      (totalScatter_eq_withinScatter_add_betweenScatter X hcls)
    rw [Matrix.add_mul, hST_mul_good, hSW_mul_good, zero_add] at hsum
    exact hsum.symm
  have hpinv_ST_sq :
      (totalScatter X).covariancePseudoInverse * totalScatter X * totalScatter X =
        totalScatter X := by
    have hH : ((totalScatter X).covariancePseudoInverse * totalScatter X).IsHermitian :=
      isHermitian_covariancePseudoInverse_mul _
    calc (totalScatter X).covariancePseudoInverse * totalScatter X * totalScatter X
        = ((totalScatter X).covariancePseudoInverse * totalScatter X)ᴴ * (totalScatter X)ᴴ := by
            rw [hH.eq, conjTranspose_eq_transpose_of_trivial, (isSymm_totalScatter X).eq]
      _ = (totalScatter X * ((totalScatter X).covariancePseudoInverse * totalScatter X))ᴴ :=
            (conjTranspose_mul _ _).symm
      _ = (totalScatter X * (totalScatter X).covariancePseudoInverse * totalScatter X)ᴴ := by
            rw [Matrix.mul_assoc]
      _ = totalScatter X := by
            rw [mul_covariancePseudoInverse_mul (posSemidef_totalScatter X),
              conjTranspose_eq_transpose_of_trivial, (isSymm_totalScatter X).eq]
  have hW_good : fastNullLDAOrientation X cls Y_good = Y_good := by
    calc fastNullLDAOrientation X cls Y_good
        = (totalScatter X).covariancePseudoInverse * (betweenScatter X cls * Y_good) := by
            rw [fastNullLDAOrientation_def, Matrix.mul_assoc]
      _ = (totalScatter X).covariancePseudoInverse * Y_good := by rw [hSB_mul_good]
      _ = (totalScatter X).covariancePseudoInverse *
            (totalScatter X * (totalScatter X * Y_good)) := by
            rw [hST_mul_good, hST_mul_good]
      _ = ((totalScatter X).covariancePseudoInverse * totalScatter X * totalScatter X) *
            Y_good := by
            simp only [Matrix.mul_assoc]
      _ = totalScatter X * Y_good := by rw [hpinv_ST_sq]
      _ = Y_good := hST_mul_good
  have hY_good_rank : Y_good.rank = 2 := by
    have hinj : Function.Injective Y_good.mulVec := by
      intro u v huv
      have h0 := congrFun huv 0
      have h3 := congrFun huv 3
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Y_good, of_apply] at h0 h3
      norm_num at h0 h3
      ext k
      fin_cases k <;> simp [h0, h3]
    simpa only [Fintype.card_fin] using (rank_eq_card_iff_mulVec_injective Y_good).mpr hinj
  have hSB_mul_bad : betweenScatter X cls * Y_bad = 0 := by
    ext r j
    rw [betweenScatter_def, Matrix.sum_mul, Matrix.sum_apply]
    simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, vecMulVec_apply, Pi.sub_apply, ldaClassCentroid_apply,
      ldaGlobalCentroid_apply, hcnt0, hcnt1, hcnt2, hmem0, hmem1, hmem2,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton, Fin.sum_univ_four,
      Fin.sum_univ_five, X, Y_bad, of_apply, Matrix.zero_apply]
    fin_cases r <;> fin_cases j <;> norm_num
  have hW_bad : fastNullLDAOrientation X cls Y_bad = 0 := by
    rw [fastNullLDAOrientation_def, Matrix.mul_assoc, hSB_mul_bad, Matrix.mul_zero]
  have hY_bad_rank : Y_bad.rank = 2 := by
    have hinj : Function.Injective Y_bad.mulVec := by
      intro u v huv
      have h4 := congrFun huv 4
      have h0 := congrFun huv 0
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Y_bad, of_apply] at h4 h0
      norm_num at h4 h0
      ext k
      fin_cases k <;> simp [h4, h0]
    simpa only [Fintype.card_fin] using (rank_eq_card_iff_mulVec_injective Y_bad).mpr hinj
  have hgood_unit : IsUnit (nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_good) :=
    (fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_good).mp
      (by rw [hW_good, hY_good_rank])
  have hbad_not_unit : ¬ IsUnit (nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_bad) := by
    intro h
    have hr :=
      (fastNullLDAOrientation_rank_iff_isUnit_nullLDACoordZ₁ hX hcls (by decide : 1 ≤ 3) Y_bad).mpr
        h
    rw [hW_bad, rank_zero] at hr
    norm_num at hr
  refine ⟨X, cls, hX, hcls, Y_good, Y_bad, ?_, ?_, ?_, hY_good_rank, hW_good, ?_, ?_, hgood_unit,
    hY_bad_rank, hW_bad, hbad_not_unit, ?_⟩
  · simpa using rank_totalScatter hX
  · simpa using rank_betweenScatter hcls hX
  · simpa using rank_withinScatter hcls hX
  · rw [hW_good, hY_good_rank]
  · rw [hW_good, isNullLDAOrientation_iff, hSW_mul_good, hSB_mul_good]
    refine ⟨rfl, fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    simp [Y_good] at h00
  · intro h
    exact h.2 (by rw [hW_bad, Matrix.mul_zero])

end DimensionCheckAndNonvacuity

end Papers.arxiv_1409_2579
