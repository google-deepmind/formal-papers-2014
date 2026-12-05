module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, Jiang-li Sun,
   "Preconditioning the Restarted and Shifted Block FOM Algorithm for Matrix Exponential
   Computation", arXiv:1405.0707 (v1), https://arxiv.org/abs/1405.0707. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockKrylov
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Sherman–Morrison–Woodbury FOM–GMRES Relations and Ritz Residual Bounds

Formalization under standard Lean axioms of the theoretical comparison between preconditioned
shifted block FOM and preconditioned shifted block GMRES via the Sherman–Morrison–Woodbury
formula and block Schur complements, together with the Ritz-pair residual representation, from
`PreFOM-14-5-6.tex` (`arXiv:1405.0707v1`). Companion Frobenius norm
bounds and the joint `Fin 3` non-vacuity witness are provided in
`Papers/arxiv-1405.0707/FomGmresWoodburyFrobenius.lean`:

1. **Seed system (`i = 1`) normal equations, automatic capacitance invertibility, and Woodbury
   correction**: reformulation of the preconditioned shifted block GMRES least-squares normal
   equations as a rank-`p` update of `1 - τ₁ • H`, automatic positive definiteness of the
   extended Hessenberg Gram matrix and invertibility of the capacitance matrix `1 + Γ₂ᵀ M₁⁻¹ Γ₁`
   assuming only `0 < m` and `IsUnit (1 - τ₁ • H)`, and the Woodbury relation
   `Z_gmres = (1 - Ω₁) * Z_fom`.
2. **Additional systems (`i = 2, ..., ν`) via Schur complement and Woodbury**: block-augmented
   collinearity system, Schur-complement reduction onto the top-left `mp × mp` block `Φ_i`,
   capacitance invertibility, and the Woodbury relation `Z_gmres = (1 - Ω_i) * Z_fom_i`.
3. **Ritz-pair residual representation**: exact expression of the preconditioned shifted block
   FOM residual in terms of the Ritz-pair residuals of `A⁻¹` and the eigendecomposition of `H`.

## Main declarations

- Seed system (`i = 1`): `seedGamma1`, `seedGamma1_def`, `seedGamma1_apply`, `seedGamma1_zero`,
  `seedGamma2Transpose`, `seedGamma2Transpose_def`, `seedGamma2Transpose_apply`,
  `seedGamma2Transpose_of_conjTranspose_eq`, `seedOmega1`, `seedOmega1_def`, `seedOmega1_apply`,
  `seedOmega1_zero`, `conjTranspose_seedMatrix_mul_self`, `seed_gmres_normal_eq_iff`,
  `seed_gmres_normal_eq_iff_of_conjTranspose_eq`,
  `mulVec_blockEyePad_sub_smul_blockExtendHessenberg_injective`, `seed_normal_operator_isUnit`,
  `seed_capacitance_isUnit`, `theorem_4_1_seed`, `theorem_4_1_seed_sub`.
- Additional systems (`i = 2, ..., ν`): `addPsi1`, `addPsi1_def`, `addPsi1_apply`, `addPsi2`,
  `addPsi2_def`, `addPsi2_apply`, `addPsi3Transpose`, `addPsi3Transpose_def`,
  `addPsi3Transpose_apply`, `addOmega`, `addOmega_def`, `addOmega_apply`, `addOmega_zero`,
  `blockRowSplitEquiv`, `blockRowSplitEquiv_def`, `blockRowSplitEquiv_castSucc`,
  `blockRowSplitEquiv_last`, `blockRowSplitEquiv_symm_inl`, `blockRowSplitEquiv_symm_inr`,
  `addAugmentedBlockMatrix`, `addAugmentedBlockMatrix_def`,
  `addAugmentedBlockMatrix_apply_inl_inl`, `addAugmentedBlockMatrix_apply_inl_inr`,
  `addAugmentedBlockMatrix_apply_inr_inl`, `addAugmentedBlockMatrix_apply_inr_inr`,
  `addPhi`, `addPhi_def`, `addPhi_apply`, `fromCols_eq_submatrix_addAugmentedBlockMatrix`,
  `isUnit_addAugmentedBlockMatrix_iff`, `addPhi_eq_schur_inv`, `add_capacitance_isUnit`,
  `addPhi_eq_one_sub_addOmega_mul`, `theorem_4_1_additional`, `theorem_4_1_additional_sub`.
- Ritz-pair residual representation: `ritz_residual_eq`, `ritz_residual_col_eq`,
  `isUnit_one_sub_smul_diagonal`, `isUnit_mul_one_sub_smul_diagonal`, `inv_one_sub_smul_eq`,
  `theorem_4_2_ritz_residual`.

## Source correspondence

Corresponds to `PreFOM-14-5-6.tex` (`arXiv:1405.0707v1`), Section 4.2:
- Eq. (4.11): `seed_gmres_normal_eq_iff`, `seed_gmres_normal_eq_iff_of_conjTranspose_eq`.
- Theorem 4.1 (seed system) and Eqs. (4.12)–(4.13): `seed_capacitance_isUnit`, `theorem_4_1_seed`,
  `theorem_4_1_seed_sub`.
- Theorem 4.1 (additional systems) and Eqs. (4.14)–(4.16):
  `fromCols_eq_submatrix_addAugmentedBlockMatrix`, `isUnit_addAugmentedBlockMatrix_iff`,
  `addPhi_eq_schur_inv`, `add_capacitance_isUnit`, `addPhi_eq_one_sub_addOmega_mul`,
  `theorem_4_1_additional`, `theorem_4_1_additional_sub`.
- Theorem 4.2 and Eqs. (4.17)–(4.20): `ritz_residual_eq`, `ritz_residual_col_eq`,
  `inv_one_sub_smul_eq`, `theorem_4_2_ritz_residual`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix (blockEyePad blockExtendHessenberg firstBlockProj lastBlockProj
  blockTopPart blockBottomPart)

namespace Papers.arxiv_1405_0707

/-! ### 1. Seed System (`i = 1`) Preconditioned Shifted Block FOM vs GMRES -/

section SeedSystem

/-- Left Woodbury update factor
$\Gamma_1 = |\tau_1|^2 (I_{mp} - \tau_1 \mathcal{H}_m)^{-\mathrm{H}} E_m$
in $M_{mp \times p}(\mathbb{k})$ for the seed shifted block GMRES normal equations. -/
noncomputable def seedGamma1 {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (τ₁ : 𝕜) :
    Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
  ((‖τ₁‖ ^ 2 : ℝ) : 𝕜) • (((1 - τ₁ • H)ᴴ)⁻¹ * lastBlockProj m p 𝕜)

/-- Definitional formula for `seedGamma1`. -/
theorem seedGamma1_def {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (τ₁ : 𝕜) :
    seedGamma1 H τ₁ = ((‖τ₁‖ ^ 2 : ℝ) : 𝕜) • (((1 - τ₁ • H)ᴴ)⁻¹ * lastBlockProj m p 𝕜) := rfl

/-- Entrywise evaluation of `seedGamma1`. -/
@[simp, grind =] theorem seedGamma1_apply {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (τ₁ : 𝕜) (i : Fin m × Fin p) (j : Fin p) :
    seedGamma1 H τ₁ i j = ((‖τ₁‖ ^ 2 : ℝ) : 𝕜) *
      ((((1 : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) - τ₁ • H)ᴴ)⁻¹ *
        lastBlockProj m p 𝕜) i j := rfl

/-- At zero shift `τ₁ = 0`, `seedGamma1 H 0 = 0`. -/
@[simp] theorem seedGamma1_zero {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) : seedGamma1 H (0 : 𝕜) = 0 := by
  rw [seedGamma1_def]; simp

/-- Right Woodbury update factor
$\Gamma_2^{\mathrm{T}} = H_{m+1,m}^{\mathrm{H}} H_{m+1,m} E_m^{\mathrm{T}}$
in $M_{p \times mp}(\mathbb{k})$ for the seed shifted block GMRES normal equations. -/
def seedGamma2Transpose {m p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) : Matrix (Fin p) (Fin m × Fin p) 𝕜 :=
  H_subᴴ * H_sub * (lastBlockProj m p 𝕜)ᵀ

/-- Definitional formula for `seedGamma2Transpose`. -/
theorem seedGamma2Transpose_def {m p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) :
    (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) =
      H_subᴴ * H_sub * (lastBlockProj m p 𝕜)ᵀ := rfl

/-- Entrywise evaluation of `seedGamma2Transpose`. -/
@[simp, grind =] theorem seedGamma2Transpose_apply {m p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) (r : Fin p) (j : Fin m × Fin p) :
    (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) r j =
      (H_subᴴ * H_sub * (lastBlockProj m p 𝕜)ᵀ) r j := rfl

/-- Specialization of `seedGamma2Transpose` when `H_subᴴ = H_subᵀ` (e.g., over `ℝ`). -/
theorem seedGamma2Transpose_of_conjTranspose_eq {m p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hHsub : H_subᴴ = H_subᵀ) :
    (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) =
      H_subᵀ * H_sub * (lastBlockProj m p 𝕜)ᵀ := by
  rw [seedGamma2Transpose_def, hHsub]

/-- Woodbury correction operator
$\Omega_1 = M_1^{-1} \Gamma_1 (I_p + \Gamma_2^{\mathrm{T}} M_1^{-1} \Gamma_1)^{-1}
\Gamma_2^{\mathrm{T}}$ where $M_1 = I_{mp} - \tau_1 \mathcal{H}_m$. -/
noncomputable def seedOmega1 {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜) :
    Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜 :=
  (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁ *
    (1 + (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) *
      (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁)⁻¹ *
    seedGamma2Transpose H_sub

/-- Definitional formula for `seedOmega1`. -/
theorem seedOmega1_def {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜) :
    seedOmega1 H H_sub τ₁ = (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁ *
      (1 + (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) *
        (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁)⁻¹ * seedGamma2Transpose H_sub := rfl

/-- Entrywise evaluation of `seedOmega1`. -/
@[simp, grind =] theorem seedOmega1_apply {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (i j : Fin m × Fin p) :
    seedOmega1 H H_sub τ₁ i j =
      (((1 : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) - τ₁ • H)⁻¹ * seedGamma1 H τ₁ *
        ((1 : Matrix (Fin p) (Fin p) 𝕜) +
          (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) *
          (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁)⁻¹ * seedGamma2Transpose H_sub) i j := rfl

/-- At zero shift `τ₁ = 0`, `seedOmega1 H H_sub 0 = 0`. -/
@[simp] theorem seedOmega1_zero {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) :
    seedOmega1 H H_sub (0 : 𝕜) = 0 := by
  rw [seedOmega1_def, seedGamma1_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

private lemma isUnit_conjTranspose_of_isUnit {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  rw [Matrix.det_conjTranspose]
  exact hA.map (starRingEnd 𝕜)

private lemma inv_mul_cancel_left' {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n m 𝕜) : A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mul]

/-- Factorization of the Gram matrix of $\widetilde{I}_m - \tau_1 \widetilde{\mathcal{H}}_m$ as
$(I_{mp} - \tau_1 \mathcal{H}_m)^{\mathrm{H}}
  (I_{mp} - \tau_1 \mathcal{H}_m + \Gamma_1 \Gamma_2^{\mathrm{T}})$. -/
theorem conjTranspose_seedMatrix_mul_self {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) :
    (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub)ᴴ *
        (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub) =
      (1 - τ₁ • H)ᴴ * ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub) := by
  have hM₁H : IsUnit (1 - τ₁ • H)ᴴ := isUnit_conjTranspose_of_isUnit hM₁
  have hdetM₁H : IsUnit (1 - τ₁ • H)ᴴ.det := (Matrix.isUnit_iff_isUnit_det _).mp hM₁H
  have hstar : -τ₁ * star (-τ₁) = ((‖τ₁‖ ^ 2 : ℝ) : 𝕜) := by
    rw [star_neg, neg_mul_neg, RCLike.star_def, RCLike.mul_conj]; norm_cast
  rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg,
    Matrix.conjTranspose_blockExtendHessenberg_mul_self]
  have hsub_term :
      lastBlockProj m p 𝕜 * (-τ₁ • H_sub)ᴴ * (-τ₁ • H_sub) * (lastBlockProj m p 𝕜)ᵀ =
        (1 - τ₁ • H)ᴴ * (seedGamma1 H τ₁ * seedGamma2Transpose H_sub) := by
    simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hstar,
      seedGamma1_def, seedGamma2Transpose_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - τ₁ • H)ᴴ, Matrix.mul_nonsing_inv _ hdetM₁H, Matrix.one_mul]
  rw [hsub_term, Matrix.mul_add]

/-- **Normal-equation reformulation for the seed shifted block GMRES problem**: assuming
`0 < m` and `IsUnit (1 - τ₁ • H)`, minimizing
$\|E_1 \widehat{R}_1 - (\widetilde{I}_m - \tau_1 \widetilde{\mathcal{H}}_m) Z\|_F$
is equivalent to solving
$((I_{mp} - \tau_1 \mathcal{H}_m) + \Gamma_1 \Gamma_2^{\mathrm{T}}) Z = E_1 \widehat{R}_1$. -/
theorem seed_gmres_normal_eq_iff {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) (R_hat₁ : Matrix (Fin p) (Fin p) 𝕜)
    (Z : Matrix (Fin m × Fin p) (Fin p) 𝕜) :
    (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj (m + 1) p 𝕜 * R_hat₁) Z ↔
      ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub) * Z =
        firstBlockProj m p 𝕜 * R_hat₁ := by
  have hM₁H : IsUnit (1 - τ₁ • H)ᴴ := isUnit_conjTranspose_of_isUnit hM₁
  have hrhs : (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub)ᴴ *
      (firstBlockProj (m + 1) p 𝕜 * R_hat₁) =
      (1 - τ₁ • H)ᴴ * (firstBlockProj m p 𝕜 * R_hat₁) := by
    rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def,
      ← Matrix.blockPadTop_firstBlockProj hm p 𝕜, Matrix.blockPadTop_mul, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.conjTranspose_blockPadTop_mul_blockPadTop,
      Matrix.conjTranspose_blockPadBottom_mul_blockPadTop, add_zero]
  rw [Matrix.isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq,
    conjTranspose_seedMatrix_mul_self H H_sub τ₁ hM₁, Matrix.mul_assoc, hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg ((1 - τ₁ • H)ᴴ * ·) h⟩
  have h' := congrArg (((1 - τ₁ • H)ᴴ)⁻¹ * ·) h
  rwa [inv_mul_cancel_left' hM₁H, inv_mul_cancel_left' hM₁H] at h'

/-- Specialization of `seed_gmres_normal_eq_iff` when `H_subᴴ = H_subᵀ` (real Hessenberg
subdiagonal block). -/
theorem seed_gmres_normal_eq_iff_of_conjTranspose_eq {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hm : 0 < m) (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜)
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hHsub : H_subᴴ = H_subᵀ) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) (R_hat₁ : Matrix (Fin p) (Fin p) 𝕜)
    (Z : Matrix (Fin m × Fin p) (Fin p) 𝕜) :
    (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj (m + 1) p 𝕜 * R_hat₁) Z ↔
      ((1 - τ₁ • H) + seedGamma1 H τ₁ * (H_subᵀ * H_sub * (lastBlockProj m p 𝕜)ᵀ)) * Z =
        firstBlockProj m p 𝕜 * R_hat₁ := by
  rw [seed_gmres_normal_eq_iff hm H H_sub τ₁ hM₁ R_hat₁ Z,
    seedGamma2Transpose_of_conjTranspose_eq hHsub]

/-- Full column rank of $\widetilde{I}_m - \tau_1 \widetilde{\mathcal{H}}_m$ whenever
`IsUnit (1 - τ₁ • H)`. -/
theorem mulVec_blockEyePad_sub_smul_blockExtendHessenberg_injective {m p : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜)
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜) (hM₁ : IsUnit (1 - τ₁ • H)) :
    Function.Injective (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).mulVec := by
  intro x y hxy
  rw [← sub_eq_zero]
  have hsub : (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have htop : (1 - τ₁ • H) *ᵥ (x - y) = 0 := by
    ext ⟨b, r⟩
    have hrow := congrFun hsub (b.castSucc, r)
    rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def] at hrow
    simpa [Matrix.mulVec, dotProduct] using hrow
  have hdet : IsUnit (1 - τ₁ • H).det := (Matrix.isUnit_iff_isUnit_det _).mp hM₁
  calc x - y = (1 - τ₁ • H)⁻¹ *ᵥ ((1 - τ₁ • H) *ᵥ (x - y)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = 0 := by rw [htop, Matrix.mulVec_zero]

/-- Automatic invertibility of the rank-`p` updated seed operator
$(I_{mp} - \tau_1 \mathcal{H}_m) + \Gamma_1 \Gamma_2^{\mathrm{T}}$ from `IsUnit (1 - τ₁ • H)`. -/
theorem seed_normal_operator_isUnit {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) :
    IsUnit ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub) := by
  have hB_inj := mulVec_blockEyePad_sub_smul_blockExtendHessenberg_injective H H_sub τ₁ hM₁
  have hGram : IsUnit ((blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub)ᴴ *
      (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub)) :=
    (Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hB_inj).isUnit
  rw [conjTranspose_seedMatrix_mul_self H H_sub τ₁ hM₁] at hGram
  have hM₁H : IsUnit (1 - τ₁ • H)ᴴ := isUnit_conjTranspose_of_isUnit hM₁
  rw [← inv_mul_cancel_left' hM₁H ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub)]
  exact (Matrix.isUnit_nonsing_inv_iff.mpr hM₁H).mul hGram

/-- **Automatic invertibility of the seed Woodbury capacitance matrix**: assuming only
`IsUnit (1 - τ₁ • H)`, the capacitance matrix
$I_p + \Gamma_2^{\mathrm{T}} (I_{mp} - \tau_1 \mathcal{H}_m)^{-1} \Gamma_1$ is invertible. -/
theorem seed_capacitance_isUnit {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) :
    IsUnit (1 + (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) *
      (1 - τ₁ • H)⁻¹ * seedGamma1 H τ₁) :=
  (Matrix.isUnit_add_mul_iff (seedGamma1 H τ₁)
    (seedGamma2Transpose H_sub : Matrix (Fin p) (Fin m × Fin p) 𝕜) hM₁).mp
    (seed_normal_operator_isUnit H H_sub τ₁ hM₁)

/-- **Seed-system FOM–GMRES relation via Sherman–Morrison–Woodbury**: assuming `0 < m` and
`IsUnit (1 - τ₁ • H)`, for
$Z_{\mathrm{fom}} = (I_{mp} - \tau_1 \mathcal{H}_m)^{-1} E_1 \widehat{R}_1$,
a matrix $Z_{\mathrm{gmres}}$ minimizes
$\|E_1 \widehat{R}_1 - (\widetilde{I}_m - \tau_1 \widetilde{\mathcal{H}}_m) Z\|_F$
if and only if $Z_{\mathrm{gmres}} = (I_{mp} - \Omega_1) Z_{\mathrm{fom}}$. -/
theorem theorem_4_1_seed {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) (R_hat₁ : Matrix (Fin p) (Fin p) 𝕜)
    (Z_gmres : Matrix (Fin m × Fin p) (Fin p) 𝕜) :
    let Z_fom : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ₁ • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat₁)
    (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj (m + 1) p 𝕜 * R_hat₁) Z_gmres ↔
      Z_gmres = (1 - seedOmega1 H H_sub τ₁) * Z_fom := by
  dsimp only
  have hOp := seed_normal_operator_isUnit H H_sub τ₁ hM₁
  have hdetOp : IsUnit ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hOp
  rw [seed_gmres_normal_eq_iff hm H H_sub τ₁ hM₁ R_hat₁ Z_gmres]
  have hinv_eq : ((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub)⁻¹ *
      (firstBlockProj m p 𝕜 * R_hat₁) =
      (1 - seedOmega1 H H_sub τ₁) * ((1 - τ₁ • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat₁)) := by
    rw [Matrix.woodbury_inv_add_mul_of_isUnit hM₁ hOp]
    simp only [Matrix.sub_mul, Matrix.one_mul, seedOmega1_def, Matrix.mul_assoc]
  rw [← hinv_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (((1 - τ₁ • H) + seedGamma1 H τ₁ * seedGamma2Transpose H_sub)⁻¹ * ·) h
    rwa [inv_mul_cancel_left' hOp] at h'
  · rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetOp, Matrix.one_mul]

/-- Difference form $Z_{\mathrm{gmres}} = Z_{\mathrm{fom}} - \Omega_1 Z_{\mathrm{fom}}$ of
`theorem_4_1_seed`. -/
theorem theorem_4_1_seed_sub {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) (R_hat₁ : Matrix (Fin p) (Fin p) 𝕜)
    (Z_gmres : Matrix (Fin m × Fin p) (Fin p) 𝕜) :
    let Z_fom : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ₁ • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat₁)
    (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj (m + 1) p 𝕜 * R_hat₁) Z_gmres ↔
      Z_gmres = Z_fom - seedOmega1 H H_sub τ₁ * Z_fom := by
  dsimp only
  have h := theorem_4_1_seed hm H H_sub τ₁ hM₁ R_hat₁ Z_gmres
  dsimp only at h
  rw [h, Matrix.sub_mul, Matrix.one_mul]

end SeedSystem

/-! ### 2. Additional Systems (`i = 2, ..., ν`) via Schur Complement & Woodbury -/

section AdditionalSystems

/-- Leading `mp × p` block $\Psi_1 = G_1(1:mp, :)$ of the seed residual matrix
$G_1 \in M_{(m+1)p \times p}(\mathbb{k})$. -/
def addPsi1 {m p : ℕ} {𝕜 : Type*} (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    Matrix (Fin m × Fin p) (Fin p) 𝕜 := blockTopPart G₁

/-- Definitional formula for `addPsi1`. -/
theorem addPsi1_def {m p : ℕ} {𝕜 : Type*} (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    addPsi1 G₁ = blockTopPart G₁ := rfl

/-- Entrywise evaluation of `addPsi1`. -/
@[simp, grind =] theorem addPsi1_apply {m p : ℕ} {𝕜 : Type*}
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (i : Fin m × Fin p) (j : Fin p) :
    addPsi1 G₁ i j = G₁ (i.1.castSucc, i.2) j := rfl

/-- Trailing `p × p` block $\Psi_2 = G_1(mp+1:(m+1)p, :)$ of the seed residual matrix
$G_1 \in M_{(m+1)p \times p}(\mathbb{k})$. -/
def addPsi2 {m p : ℕ} {𝕜 : Type*} (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    Matrix (Fin p) (Fin p) 𝕜 := blockBottomPart G₁

/-- Definitional formula for `addPsi2`. -/
theorem addPsi2_def {m p : ℕ} {𝕜 : Type*} (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    addPsi2 G₁ = blockBottomPart G₁ := rfl

/-- Entrywise evaluation of `addPsi2`. -/
@[simp, grind =] theorem addPsi2_apply {m p : ℕ} {𝕜 : Type*}
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (r c : Fin p) :
    addPsi2 G₁ r c = G₁ (Fin.last m, r) c := rfl

/-- Auxiliary factor
$\Psi_3^{\mathrm{T}} = \Psi_2^{-1} H_{m+1,m} E_m^{\mathrm{T}} \in M_{p \times mp}(\mathbb{k})$
for the `i`-th additional shifted system. -/
noncomputable def addPsi3Transpose {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    Matrix (Fin p) (Fin m × Fin p) 𝕜 :=
  (addPsi2 G₁)⁻¹ * H_sub * (lastBlockProj m p 𝕜)ᵀ

/-- Definitional formula for `addPsi3Transpose`. -/
theorem addPsi3Transpose_def {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) :
    (addPsi3Transpose H_sub G₁ : Matrix (Fin p) (Fin m × Fin p) 𝕜) =
      (addPsi2 G₁)⁻¹ * H_sub * (lastBlockProj m p 𝕜)ᵀ := rfl

/-- Entrywise evaluation of `addPsi3Transpose`. -/
@[simp, grind =] theorem addPsi3Transpose_apply {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H_sub : Matrix (Fin p) (Fin p) 𝕜) (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜)
    (r : Fin p) (j : Fin m × Fin p) :
    (addPsi3Transpose H_sub G₁ : Matrix (Fin p) (Fin m × Fin p) 𝕜) r j =
      ((addPsi2 G₁)⁻¹ * H_sub * (lastBlockProj m p 𝕜)ᵀ) r j := rfl

/-- Woodbury correction operator
$\Omega_i = \tau_i M_i^{-1} \Psi_1
(I_p + \tau_i \Psi_3^{\mathrm{T}} M_i^{-1} \Psi_1)^{-1} \Psi_3^{\mathrm{T}}$
where $M_i = I_{mp} - \tau_i \mathcal{H}_m$. -/
noncomputable def addOmega {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜 :=
  τ_i • ((1 - τ_i • H)⁻¹ * addPsi1 G₁ *
    (1 + τ_i • (addPsi3Transpose H_sub G₁ * (1 - τ_i • H)⁻¹ * addPsi1 G₁))⁻¹ *
    addPsi3Transpose H_sub G₁)

/-- Definitional formula for `addOmega`. -/
theorem addOmega_def {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    addOmega H H_sub G₁ τ_i = τ_i • ((1 - τ_i • H)⁻¹ * addPsi1 G₁ *
      (1 + τ_i • (addPsi3Transpose H_sub G₁ * (1 - τ_i • H)⁻¹ * addPsi1 G₁))⁻¹ *
      addPsi3Transpose H_sub G₁) := rfl

/-- Entrywise evaluation of `addOmega`. -/
@[simp, grind =] theorem addOmega_apply {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (i j : Fin m × Fin p) :
    addOmega H H_sub G₁ τ_i i j =
      τ_i * (((1 : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) - τ_i • H)⁻¹ * addPsi1 G₁ *
        ((1 : Matrix (Fin p) (Fin p) 𝕜) +
          τ_i • (addPsi3Transpose H_sub G₁ * (1 - τ_i • H)⁻¹ * addPsi1 G₁))⁻¹ *
        addPsi3Transpose H_sub G₁) i j := rfl

/-- At zero shift `τ_i = 0`, `addOmega H H_sub G₁ 0 = 0`. -/
@[simp] theorem addOmega_zero {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) : addOmega H H_sub G₁ (0 : 𝕜) = 0 := by
  rw [addOmega_def, zero_smul]

/-- Canonical row-splitting equivalence `Fin (m + 1) × Fin p ≃ (Fin m × Fin p) ⊕ Fin p` separating
the leading `m` blocks from the trailing `p` rows. -/
def blockRowSplitEquiv (m p : ℕ) : Fin (m + 1) × Fin p ≃ (Fin m × Fin p) ⊕ Fin p where
  toFun := fun (b, r) ↦ Fin.lastCases (Sum.inr r) (fun b' ↦ Sum.inl (b', r)) b
  invFun := Sum.elim (fun (b', r) ↦ (b'.castSucc, r)) (fun r ↦ (Fin.last m, r))
  left_inv := fun (b, r) ↦ by induction b using Fin.lastCases <;> simp
  right_inv := fun x ↦ by rcases x with ⟨b', r⟩ | r <;> simp

/-- Definitional formula for `blockRowSplitEquiv`. -/
theorem blockRowSplitEquiv_def (m p : ℕ) :
    blockRowSplitEquiv m p =
      { toFun := fun (b, r) ↦ Fin.lastCases (Sum.inr r) (fun b' ↦ Sum.inl (b', r)) b
        invFun := Sum.elim (fun (b', r) ↦ (b'.castSucc, r)) (fun r ↦ (Fin.last m, r))
        left_inv := fun (b, r) ↦ by induction b using Fin.lastCases <;> simp
        right_inv := fun x ↦ by rcases x with ⟨b', r⟩ | r <;> simp } := rfl

/-- Action of `blockRowSplitEquiv` on leading block indices `(b.castSucc, r)`. -/
@[simp, grind =] theorem blockRowSplitEquiv_castSucc (m p : ℕ) (b : Fin m) (r : Fin p) :
    blockRowSplitEquiv m p (b.castSucc, r) = Sum.inl (b, r) := by simp [blockRowSplitEquiv_def]

/-- Action of `blockRowSplitEquiv` on trailing block indices `(Fin.last m, r)`. -/
@[simp, grind =] theorem blockRowSplitEquiv_last (m p : ℕ) (r : Fin p) :
    blockRowSplitEquiv m p (Fin.last m, r) = Sum.inr r := by simp [blockRowSplitEquiv_def]

/-- Inverse action of `blockRowSplitEquiv` on `Sum.inl (b, r)`. -/
@[simp, grind =] theorem blockRowSplitEquiv_symm_inl (m p : ℕ) (b : Fin m) (r : Fin p) :
    (blockRowSplitEquiv m p).symm (Sum.inl (b, r)) = (b.castSucc, r) := rfl

/-- Inverse action of `blockRowSplitEquiv` on `Sum.inr r`. -/
@[simp, grind =] theorem blockRowSplitEquiv_symm_inr (m p : ℕ) (r : Fin p) :
    (blockRowSplitEquiv m p).symm (Sum.inr r) = (Fin.last m, r) := rfl

/-- `2 × 2` block-partitioned form of the `(m + 1)p × (m + 1)p` augmented collinearity matrix
with diagonal blocks $I_{mp} - \tau_i \mathcal{H}_m$ and $\Psi_2$ and off-diagonal blocks
$\Psi_1$ and $-\tau_i H_{m+1,m} E_m^{\mathrm{T}}$. -/
def addAugmentedBlockMatrix {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    Matrix ((Fin m × Fin p) ⊕ Fin p) ((Fin m × Fin p) ⊕ Fin p) 𝕜 :=
  Matrix.fromBlocks (1 - τ_i • H) (addPsi1 G₁)
    (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) (addPsi2 G₁)

/-- Definitional formula for `addAugmentedBlockMatrix`. -/
theorem addAugmentedBlockMatrix_def {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    addAugmentedBlockMatrix H H_sub G₁ τ_i = Matrix.fromBlocks (1 - τ_i • H) (addPsi1 G₁)
      (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) (addPsi2 G₁) := rfl

/-- Top-left block entry of `addAugmentedBlockMatrix`. -/
@[simp] theorem addAugmentedBlockMatrix_apply_inl_inl {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (i j : Fin m × Fin p) :
    addAugmentedBlockMatrix H H_sub G₁ τ_i (Sum.inl i) (Sum.inl j) = (1 - τ_i • H) i j := rfl

/-- Top-right block entry of `addAugmentedBlockMatrix`. -/
@[simp] theorem addAugmentedBlockMatrix_apply_inl_inr {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (i : Fin m × Fin p) (r : Fin p) :
    addAugmentedBlockMatrix H H_sub G₁ τ_i (Sum.inl i) (Sum.inr r) = addPsi1 G₁ i r := rfl

/-- Bottom-left block entry of `addAugmentedBlockMatrix`. -/
@[simp] theorem addAugmentedBlockMatrix_apply_inr_inl {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (r : Fin p) (j : Fin m × Fin p) :
    addAugmentedBlockMatrix H H_sub G₁ τ_i (Sum.inr r) (Sum.inl j) =
      (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) r j := rfl

/-- Bottom-right block entry of `addAugmentedBlockMatrix`. -/
@[simp] theorem addAugmentedBlockMatrix_apply_inr_inr {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (r c : Fin p) :
    addAugmentedBlockMatrix H H_sub G₁ τ_i (Sum.inr r) (Sum.inr c) = addPsi2 G₁ r c := rfl

/-- Leading `mp × mp` block
$\Phi_i = [\widetilde{I}_m - \tau_i \widetilde{\mathcal{H}}_m, G_1]^{-1}(1:mp, 1:mp)$
of the inverse of the augmented collinearity matrix. -/
noncomputable def addPhi {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜 :=
  Matrix.of fun i j ↦ (addAugmentedBlockMatrix H H_sub G₁ τ_i)⁻¹ (Sum.inl i) (Sum.inl j)

/-- Definitional formula for `addPhi`. -/
theorem addPhi_def {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    addPhi H H_sub G₁ τ_i =
      Matrix.of fun i j ↦ (addAugmentedBlockMatrix H H_sub G₁ τ_i)⁻¹ (Sum.inl i) (Sum.inl j) := rfl

/-- Entrywise evaluation of `addPhi`. -/
@[simp, grind =] theorem addPhi_apply {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (i j : Fin m × Fin p) :
    addPhi H H_sub G₁ τ_i i j =
      (addAugmentedBlockMatrix H H_sub G₁ τ_i)⁻¹ (Sum.inl i) (Sum.inl j) := rfl

/-- Identification of $[\widetilde{I}_m - \tau_i \widetilde{\mathcal{H}}_m, G_1]$ with
`addAugmentedBlockMatrix` up to the row-splitting equivalence `blockRowSplitEquiv`. -/
theorem fromCols_eq_submatrix_addAugmentedBlockMatrix {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    Matrix.fromCols (blockEyePad m p 𝕜 - τ_i • blockExtendHessenberg H H_sub) G₁ =
      (addAugmentedBlockMatrix H H_sub G₁ τ_i).submatrix (blockRowSplitEquiv m p) id := by
  ext ⟨b, r⟩ c
  rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def]
  induction b using Fin.lastCases <;> rcases c with j | s <;>
    simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

private lemma addAugmentedBlockMatrix_schur_eq {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) :
    (1 - τ_i • H) - addPsi1 G₁ * (addPsi2 G₁)⁻¹ * (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) =
      (1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁) := by
  rw [addPsi3Transpose_def, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_smul]
  congr 2; simp only [Matrix.mul_assoc]

/-- Schur-complement invertibility equivalence for `addAugmentedBlockMatrix` when
`IsUnit (addPsi2 G₁)`. -/
theorem isUnit_addAugmentedBlockMatrix_iff {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (hPsi2 : IsUnit (addPsi2 G₁)) :
    IsUnit (addAugmentedBlockMatrix H H_sub G₁ τ_i) ↔
      IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)) := by
  cases hPsi2.nonempty_invertible
  rw [addAugmentedBlockMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂,
    Matrix.invOf_eq_nonsing_inv, addAugmentedBlockMatrix_schur_eq]

/-- **Schur-complement formula for `addPhi`**: whenever `IsUnit (addPsi2 G₁)`,
$\Phi_i = ((I_{mp} - \tau_i \mathcal{H}_m) + \tau_i \Psi_1 \Psi_3^{\mathrm{T}})^{-1}$. -/
theorem addPhi_eq_schur_inv {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (hPsi2 : IsUnit (addPsi2 G₁)) :
    addPhi H H_sub G₁ τ_i =
      ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁))⁻¹ := by
  by_cases hS : IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁))
  · have hM : IsUnit (Matrix.fromBlocks (1 - τ_i • H) (addPsi1 G₁)
        (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) (addPsi2 G₁)) := by
      simpa only [← addAugmentedBlockMatrix_def] using
        (isUnit_addAugmentedBlockMatrix_iff H H_sub G₁ τ_i hPsi2).mpr hS
    cases hPsi2.nonempty_invertible
    have hS' : IsUnit ((1 - τ_i • H) -
        addPsi1 G₁ * ⅟(addPsi2 G₁) * (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ)))) := by
      rwa [Matrix.invOf_eq_nonsing_inv, addAugmentedBlockMatrix_schur_eq]
    cases hS'.nonempty_invertible
    cases hM.nonempty_invertible
    have hInv : (addAugmentedBlockMatrix H H_sub G₁ τ_i)⁻¹ =
        ⅟(Matrix.fromBlocks (1 - τ_i • H) (addPsi1 G₁)
          (-(τ_i • (H_sub * (lastBlockProj m p 𝕜)ᵀ))) (addPsi2 G₁)) := by
      rw [addAugmentedBlockMatrix_def, Matrix.invOf_eq_nonsing_inv]
    ext i j
    rw [addPhi_apply, hInv, Matrix.invOf_fromBlocks₂₂_eq, Matrix.fromBlocks_apply₁₁]
    simp only [Matrix.invOf_eq_nonsing_inv, addAugmentedBlockMatrix_schur_eq]
  · have hM : ¬ IsUnit (addAugmentedBlockMatrix H H_sub G₁ τ_i) := by
      rwa [isUnit_addAugmentedBlockMatrix_iff H H_sub G₁ τ_i hPsi2]
    ext i j
    rw [addPhi_apply,
      Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hM),
      Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hS)]
    simp

/-- Automatic invertibility of the `i`-th additional capacitance matrix
$I_p + \tau_i \Psi_3^{\mathrm{T}} M_i^{-1} \Psi_1$ from invertibility of
$M_i = I_{mp} - \tau_i \mathcal{H}_m$ and the Schur complement
$M_i + \tau_i \Psi_1 \Psi_3^{\mathrm{T}}$. -/
theorem add_capacitance_isUnit {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜) (hMi : IsUnit (1 - τ_i • H))
    (hSchur : IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁))) :
    IsUnit (1 + τ_i • (addPsi3Transpose H_sub G₁ * (1 - τ_i • H)⁻¹ * addPsi1 G₁)) := by
  have hSchur' : IsUnit ((1 - τ_i • H) + (τ_i • addPsi1 G₁) * addPsi3Transpose H_sub G₁) := by
    simpa only [Matrix.smul_mul] using hSchur
  simpa only [Matrix.mul_smul] using
    (Matrix.isUnit_add_mul_iff (τ_i • addPsi1 G₁) (addPsi3Transpose H_sub G₁) hMi).mp hSchur'

/-- **Woodbury decomposition of `addPhi`**: under `IsUnit (addPsi2 G₁)`, `IsUnit (1 - τ_i • H)`,
and `IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁))`,
$\Phi_i = (I_{mp} - \Omega_i) (I_{mp} - \tau_i \mathcal{H}_m)^{-1}$. -/
theorem addPhi_eq_one_sub_addOmega_mul {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜)
    (hPsi2 : IsUnit (addPsi2 G₁)) (hMi : IsUnit (1 - τ_i • H))
    (hSchur : IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁))) :
    addPhi H H_sub G₁ τ_i = (1 - addOmega H H_sub G₁ τ_i) * (1 - τ_i • H)⁻¹ := by
  have hSchur' : IsUnit ((1 - τ_i • H) + (τ_i • addPsi1 G₁) * addPsi3Transpose H_sub G₁) := by
    simpa only [Matrix.smul_mul] using hSchur
  rw [addPhi_eq_schur_inv H H_sub G₁ τ_i hPsi2, ← Matrix.smul_mul τ_i (addPsi1 G₁),
    Matrix.woodbury_inv_add_mul_of_isUnit hMi hSchur', Matrix.sub_mul, Matrix.one_mul,
    addOmega_def]
  congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **Additional-system FOM–GMRES relation via Schur complement and Woodbury**: assuming `0 < m`
and invertibility of $\Psi_2$, $I_{mp} - \tau_i \mathcal{H}_m$, and the Schur complement, any
collinearity solution $(Z_{\mathrm{gmres}}, W_i)$ satisfying
$E_1 \widehat{R}_i - (\widetilde{I}_m - \tau_i \widetilde{\mathcal{H}}_m) Z_{\mathrm{gmres}}
  = G_1 W_i$
satisfies
$Z_{\mathrm{gmres}} = \Phi_i E_1 \widehat{R}_i = (I_{mp} - \Omega_i) Z_{\mathrm{fom},i}$. -/
theorem theorem_4_1_additional {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜)
    (hPsi2 : IsUnit (addPsi2 G₁)) (hMi : IsUnit (1 - τ_i • H))
    (hSchur : IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)))
    (R_hat_i : Matrix (Fin p) (Fin p) 𝕜)
    (Z_gmres : Matrix (Fin m × Fin p) (Fin p) 𝕜) (W_i : Matrix (Fin p) (Fin p) 𝕜)
    (hEq : firstBlockProj (m + 1) p 𝕜 * R_hat_i -
      (blockEyePad m p 𝕜 - τ_i • blockExtendHessenberg H H_sub) * Z_gmres = G₁ * W_i) :
    let Z_fom_i : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ_i • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat_i)
    Z_gmres = addPhi H H_sub G₁ τ_i * (firstBlockProj m p 𝕜 * R_hat_i) ∧
      Z_gmres = (1 - addOmega H H_sub G₁ τ_i) * Z_fom_i := by
  dsimp only
  have hSum : (blockEyePad m p 𝕜 - τ_i • blockExtendHessenberg H H_sub) * Z_gmres + G₁ * W_i =
      Matrix.blockPadTop (firstBlockProj m p 𝕜 * R_hat_i) := by
    rw [← Matrix.blockPadTop_mul, Matrix.blockPadTop_firstBlockProj hm p 𝕜, ← hEq, add_sub_cancel]
  have hBlock : addAugmentedBlockMatrix H H_sub G₁ τ_i * Matrix.fromRows Z_gmres W_i =
      Matrix.fromRows (firstBlockProj m p 𝕜 * R_hat_i) (0 : Matrix (Fin p) (Fin p) 𝕜) := by
    ext x c; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with ⟨b, r⟩ | r
    · have hrow := congrFun (congrFun hSum (b.castSucc, r)) c
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def] at hrow
      simpa [Matrix.mul_apply] using hrow
    · have hrow := congrFun (congrFun hSum (Fin.last m, r)) c
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def] at hrow
      simpa [Matrix.mul_apply] using hrow
  have hMaug : IsUnit (addAugmentedBlockMatrix H H_sub G₁ τ_i) :=
    (isUnit_addAugmentedBlockMatrix_iff H H_sub G₁ τ_i hPsi2).mpr hSchur
  have hSol : Matrix.fromRows Z_gmres W_i = (addAugmentedBlockMatrix H H_sub G₁ τ_i)⁻¹ *
      Matrix.fromRows (firstBlockProj m p 𝕜 * R_hat_i) (0 : Matrix (Fin p) (Fin p) 𝕜) := by
    rw [← hBlock, inv_mul_cancel_left' hMaug]
  have hZ1 : Z_gmres = addPhi H H_sub G₁ τ_i * (firstBlockProj m p 𝕜 * R_hat_i) := by
    ext i c; have hrow := congrFun (congrFun hSol (Sum.inl i)) c
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hrow; simpa [Matrix.mul_apply] using hrow
  exact ⟨hZ1, by rw [hZ1, addPhi_eq_one_sub_addOmega_mul H H_sub G₁ τ_i hPsi2 hMi hSchur,
    Matrix.mul_assoc]⟩

/-- Difference form $Z_{\mathrm{gmres}} = Z_{\mathrm{fom},i} - \Omega_i Z_{\mathrm{fom},i}$ of
`theorem_4_1_additional`. -/
theorem theorem_4_1_additional_sub {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜)
    (G₁ : Matrix (Fin (m + 1) × Fin p) (Fin p) 𝕜) (τ_i : 𝕜)
    (hPsi2 : IsUnit (addPsi2 G₁)) (hMi : IsUnit (1 - τ_i • H))
    (hSchur : IsUnit ((1 - τ_i • H) + τ_i • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)))
    (R_hat_i : Matrix (Fin p) (Fin p) 𝕜)
    (Z_gmres : Matrix (Fin m × Fin p) (Fin p) 𝕜) (W_i : Matrix (Fin p) (Fin p) 𝕜)
    (hEq : firstBlockProj (m + 1) p 𝕜 * R_hat_i -
      (blockEyePad m p 𝕜 - τ_i • blockExtendHessenberg H H_sub) * Z_gmres = G₁ * W_i) :
    let Z_fom_i : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ_i • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat_i)
    Z_gmres = Z_fom_i - addOmega H H_sub G₁ τ_i * Z_fom_i := by
  dsimp only
  rw [(theorem_4_1_additional hm H H_sub G₁ τ_i hPsi2 hMi hSchur R_hat_i Z_gmres W_i hEq).2,
    Matrix.sub_mul, Matrix.one_mul]

end AdditionalSystems

/-! ### 3. Ritz-Pair Residual Representation and Frobenius Norm Bound -/

section RitzResidual

/-- **Ritz-pair residual matrix identity**: given a block Arnoldi decomposition of $A^{-1}$ and
spectral decomposition $\mathcal{H}_m = P \Lambda P^{-1}$ with $\Lambda = \mathrm{diag}(\mu)$,
the Ritz residual matrix $R_{\mathrm{ritz}} = A^{-1} (\mathcal{V}_m P) - (\mathcal{V}_m P) \Lambda$
equals $V_{m+1} H_{m+1,m} E_m^{\mathrm{T}} P$. -/
theorem ritz_residual_eq {I : Type*} {m p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜}
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P) :
    A⁻¹ * (V * P) - (V * P) * Matrix.diagonal μ =
      V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ * P := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hHP : H * P = P * Matrix.diagonal μ := by
    rw [hSpec, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdetP, Matrix.mul_one]
  have hAV : A⁻¹ * V = V * H + V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ :=
    (Matrix.isBlockArnoldiDecomp_iff.mp hArn).2.2.2.2
  rw [← Matrix.mul_assoc A⁻¹ V P, hAV, Matrix.add_mul, Matrix.mul_assoc V H P, hHP,
    Matrix.mul_assoc V P (Matrix.diagonal μ), add_sub_cancel_left]

/-- Columnwise Ritz-pair residual identity: for every $j$,
$A^{-1} (\mathcal{V}_m P)_{\bullet,j} - \mu_j (\mathcal{V}_m P)_{\bullet,j}$
equals $(V_{m+1} H_{m+1,m} E_m^{\mathrm{T}} P)_{\bullet,j}$. -/
theorem ritz_residual_col_eq {I : Type*} {m p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜}
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P) (j : Fin m × Fin p) :
    A⁻¹ *ᵥ (V * P).col j - μ j • (V * P).col j =
      (V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ * P).col j := by
  ext i
  have h := congrFun (congrFun (ritz_residual_eq hArn hSpec hP) i) j
  rw [Matrix.sub_apply, Matrix.mul_diagonal] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h

/-- Automatic invertibility of $I_{mp} - \tau_i \Lambda$ from $\mathcal{H}_m = P \Lambda P^{-1}$,
`IsUnit P`, and `IsUnit (1 - τ_i • H)`. -/
theorem isUnit_one_sub_smul_diagonal {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {H P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜} (τ_i : 𝕜)
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P) (hMi : IsUnit (1 - τ_i • H)) :
    IsUnit (1 - τ_i • Matrix.diagonal μ) := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hconj : 1 - τ_i • Matrix.diagonal μ = P⁻¹ * (1 - τ_i • H) * P := by
    rw [hSpec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul P hdetP,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdetP, Matrix.mul_one]
    rw [← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul P hdetP, Matrix.one_mul]
  rw [hconj]
  exact ((Matrix.isUnit_nonsing_inv_iff.mpr hP).mul hMi).mul hP

/-- Automatic invertibility of $P (I_{mp} - \tau_i \Lambda)$ from
$\mathcal{H}_m = P \Lambda P^{-1}$, `IsUnit P`, and `IsUnit (1 - τ_i • H)`. -/
theorem isUnit_mul_one_sub_smul_diagonal {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {H P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜} (τ_i : 𝕜)
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P) (hMi : IsUnit (1 - τ_i • H)) :
    IsUnit (P * (1 - τ_i • Matrix.diagonal μ)) :=
  hP.mul (isUnit_one_sub_smul_diagonal τ_i hSpec hP hMi)

/-- Resolvent diagonalization identity:
$(I_{mp} - \tau_i \mathcal{H}_m)^{-1} = P (I_{mp} - \tau_i \Lambda)^{-1} P^{-1}$
and $(I_{mp} - \tau_i \mathcal{H}_m)^{-1} = P (P (I_{mp} - \tau_i \Lambda))^{-1}$. -/
theorem inv_one_sub_smul_eq {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {H P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜} (τ_i : 𝕜)
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P) (hMi : IsUnit (1 - τ_i • H)) :
    (1 - τ_i • H)⁻¹ = P * (1 - τ_i • Matrix.diagonal μ)⁻¹ * P⁻¹ ∧
      (1 - τ_i • H)⁻¹ = P * (P * (1 - τ_i • Matrix.diagonal μ))⁻¹ := by
  set D : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜 := 1 - τ_i • Matrix.diagonal μ
  have hD := isUnit_one_sub_smul_diagonal τ_i hSpec hP hMi
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hEq : 1 - τ_i • H = P * D * P⁻¹ := by
    simp only [D, hSpec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv P hdetP]
  have h1 : (1 - τ_i • H)⁻¹ = P * D⁻¹ * P⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hEq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hdetP, Matrix.one_mul,
      ← Matrix.mul_assoc D D⁻¹, Matrix.mul_nonsing_inv D hdetD, Matrix.one_mul,
      Matrix.mul_nonsing_inv P hdetP]
  have hPD : (P * D)⁻¹ = D⁻¹ * P⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc P D, ← Matrix.mul_assoc D D⁻¹, Matrix.mul_nonsing_inv D hdetD,
      Matrix.one_mul, Matrix.mul_nonsing_inv P hdetP]
  exact ⟨h1, by rw [h1, hPD, Matrix.mul_assoc]⟩

/-- **Ritz-pair residual representation for preconditioned shifted block FOM**:
$R_i^{\mathrm{FOM}}$ equals both
$\tau_i R_{\mathrm{ritz}} (P (I_{mp} - \tau_i \Lambda))^{-1} (E_1 \widehat{R}_i)$
and
$\tau_i R_{\mathrm{ritz}} (I_{mp} - \tau_i \Lambda)^{-1} P^{-1} (E_1 \widehat{R}_i)$. -/
theorem theorem_4_2_ritz_residual {I : Type*} {m p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix I I 𝕜} {B Y₀ : Matrix I (Fin p) 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {μ : Fin m × Fin p → 𝕜}
    (hSpec : H = P * Matrix.diagonal μ * P⁻¹) (hP : IsUnit P)
    (τ_i : 𝕜) (hMi : IsUnit (1 - τ_i • H)) (R_hat_i : Matrix (Fin p) (Fin p) 𝕜)
    (hR0 : B - (1 - τ_i • A⁻¹) * Y₀ = V * (firstBlockProj m p 𝕜 * R_hat_i)) :
    let Z_fom : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ_i • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat_i)
    let R_fom : Matrix I (Fin p) 𝕜 := B - (1 - τ_i • A⁻¹) * (Y₀ + V * Z_fom)
    let R_ritz : Matrix I (Fin m × Fin p) 𝕜 := A⁻¹ * (V * P) - (V * P) * Matrix.diagonal μ
    R_fom = τ_i • (R_ritz * (P * (1 - τ_i • Matrix.diagonal μ))⁻¹ *
        (firstBlockProj m p 𝕜 * R_hat_i)) ∧
      R_fom = τ_i • (R_ritz * (1 - τ_i • Matrix.diagonal μ)⁻¹ * P⁻¹ *
        (firstBlockProj m p 𝕜 * R_hat_i)) := by
  dsimp only
  set Z_fom := (1 - τ_i • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat_i)
  have hdetMi : IsUnit (1 - τ_i • H).det := (Matrix.isUnit_iff_isUnit_det _).mp hMi
  have hZ : (1 - τ_i • H) * Z_fom = firstBlockProj m p 𝕜 * R_hat_i := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetMi, Matrix.one_mul]
  have hAV : A⁻¹ * V = V * H + V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ :=
    (Matrix.isBlockArnoldiDecomp_iff.mp hArn).2.2.2.2
  have hMV : (1 - τ_i • A⁻¹) * V =
      V * (1 - τ_i • H) + V_next * (-(τ_i • H_sub)) * (lastBlockProj m p 𝕜)ᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hAV, smul_add, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, sub_eq_add_neg]
    abel
  have hRfom : B - (1 - τ_i • A⁻¹) * (Y₀ + V * Z_fom) =
      τ_i • (V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ * Z_fom) := by
    rw [Matrix.blockFOM_residual_eq hMV hR0 hZ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hRitz := ritz_residual_eq hArn hSpec hP
  obtain ⟨hInv1, hInv2⟩ := inv_one_sub_smul_eq τ_i hSpec hP hMi
  refine ⟨?_, ?_⟩
  · rw [hRfom, hRitz]; dsimp only [Z_fom]; rw [hInv2]; simp only [Matrix.mul_assoc]
  · rw [hRfom, hRitz]; dsimp only [Z_fom]; rw [hInv1]; simp only [Matrix.mul_assoc]

end RitzResidual

end Papers.arxiv_1405_0707
