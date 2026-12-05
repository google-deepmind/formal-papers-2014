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
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Preconditioning the Restarted and Shifted Block FOM Algorithm (Sections 1–4.1)

Formalization under standard Lean axioms of Sections 1, 2, 3, and 4.1 of Gang Wu, Hong-kui
Pang, and Jiang-li Sun, *"Preconditioning the Restarted and Shifted Block FOM Algorithm for
Matrix Exponential Computation"* (`arXiv:1405.0707v1`):

1. **Matrix exponential action, shifted systems, and Carathéodory–Fejér approximation
   (Sections 1–2)**: `matrixExpAction`, `IsShiftedLinearSol`, `cfMatrixExpApprox`, exact
   recovery (`cfMatrixExpApprox_eq_sum_sol`), conjugate-pair reduction (`shiftedSol_conj_ofReal`,
   `cfMatrixExpApprox_conjugate_pairs`), and relative-shift bounds (`relativeShift_le`,
   `relativeShift_lt_one`).
2. **Shifted block FOM with deflated restarting (`SBFOM-DR`, Section 3)**: block Krylov shift
   invariance, shifted block Arnoldi recurrences, cycle Galerkin orthogonality, negative-sign
   residual and Frobenius norm identities, multi-shift collinearity, deflated restarting projection
   `blockRestartTopProj`, restarted recurrence invariance (`sbfom_deflatedRestart`), complex
   eigenpair splitting (`realMatrix_complex_eigenvector_split`), and real arithmetic preservation
   under complex shifts (`sbfom_real_arithmetic_under_complex_shifts`).
3. **Preconditioner $A^{-1}$ and `PSBFOM-DR` (Section 4.1)**: relative operator difference bound
   (`relativeOperatorDiff_le`), preconditioner defect norm (`opNorm_precondDefect_eq_condNumber`),
   right-preconditioned equivalence (`precondShiftedSystem_iff`), spectral clustering
   (`precond_eigenvalue_clustering`), preconditioned block Krylov equivalence, preconditioned
   block Arnoldi and Galerkin identities, positive-sign residual, unpreconditioned residual
   equality, Frobenius norm identity, multi-shift collinearity, deflated restarting
   (`psbfom_deflatedRestart`), real arithmetic preservation, and a `Fin 4` non-vacuity witness.

## Main declarations

- `matrixExpAction`, `IsShiftedLinearSol`, `isShiftedLinearSol_inv_mul`, `cfMatrixExpApprox`,
  `cfMatrixExpApprox_eq_sum_sol`, `shiftedSol_conj_ofReal`, `cfMatrixExpApprox_conjugate_pairs`,
  `relativeShift_le`, `relativeShift_lt_one`.
- `shiftedBlockKrylovSubspace_eq`, `shiftedBlockArnoldi_recurrence`,
  `shiftedBlockArnoldi_append_recurrence`, `shiftedBlockFOM_iff_projected`,
  `shiftedBlockFOM_residual_eq`, `shiftedBlockFOM_residual_frobenius_norm`,
  `shiftedBlockFOM_multiShift_collinear`, `blockRestartTopProj`,
  `conjTranspose_blockRestartExt_mul_blockEyePad_mul`, `sbfom_deflatedRestart`,
  `realMatrix_complex_eigenvector_split`, `sbfom_real_arithmetic_under_complex_shifts`.
- `opNorm_shifted_sub_self_le`, `opNorm_shifted_sub_self_eq`, `opNorm_shifted_pos_of_norm_lt`,
  `isUnit_shifted_of_opNorm_inv_mul_lt`, `isUnit_shifted_of_norm_gt`, `relativeOperatorDiff_le`,
  `precondDefect_eq`, `opNorm_precondDefect_eq`, `opNorm_precondDefect_eq_condNumber`,
  `precondShiftedSystem_iff`, `precond_eigenvalue_clustering`, `precondBlockKrylovSubspace_le`,
  `precondBlockKrylovSubspace_eq`, `precondBlockArnoldi_recurrence`,
  `precondBlockArnoldi_append_recurrence`, `precondBlockFOM_iff_projected`,
  `precondBlockFOM_residual_eq`, `precondBlockFOM_unprecond_residual_eq`,
  `precondBlockFOM_residual_frobenius_norm`, `precondBlockFOM_multiShift_collinear`,
  `psbfom_deflatedRestart`, `psbfom_real_arithmetic_under_complex_shifts`,
  `psbfom_nonvacuity_witness`.

## Source correspondence

- `PreFOM-14-5-6.tex` (`arXiv:1405.0707v1`): Sections 1–2
  (Eqs. (1.1)–(1.2), (2.1)–(2.5), Remark 2.1), Section 3 (Eqs. (3.1)–(3.7), Algorithm 1, closing
  remark), and Section 4.1 (Eqs. (4.1)–(4.9), Remark 4.1, Algorithm 2). See
  `Papers/arxiv-1405.0707/README.md` for formalization notes.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1405_0707

/-! ### 1. Matrix exponential action, shifted systems, and Carathéodory–Fejér approximation -/

section MatrixExpAndShiftedSystems
variable {I 𝕜 : Type*} {p : ℕ} [Fintype I] [DecidableEq I]

section TopologicalRing
variable [Ring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

/-- Action of the matrix exponential $Z(t) = e^{tA} B$ on a block vector
$B \in M_{n \times p}(𝕜)$. -/
noncomputable def matrixExpAction (t : 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    Matrix I (Fin p) 𝕜 :=
  NormedSpace.exp (t • A) * B

/-- Definitional expansion of `matrixExpAction`. -/
theorem matrixExpAction_def (t : 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction t A B = NormedSpace.exp (t • A) * B := rfl

/-- At `t = 0`, `matrixExpAction 0 A B = B`. -/
@[simp] theorem matrixExpAction_zero (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction (0 : 𝕜) A B = B := by
  rw [matrixExpAction_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

/-- At `t = 1`, `matrixExpAction 1 A B = NormedSpace.exp A * B`. -/
@[simp] theorem matrixExpAction_one (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction (1 : 𝕜) A B = NormedSpace.exp A * B := by rw [matrixExpAction_def, one_smul]

/-- For `B = 0`, `matrixExpAction t A 0 = 0`. -/
@[simp] theorem matrixExpAction_zero_right (t : 𝕜) (A : Matrix I I 𝕜) :
    matrixExpAction t A (0 : Matrix I (Fin p) 𝕜) = 0 := by rw [matrixExpAction_def, Matrix.mul_zero]

/-- For `A = 0`, `matrixExpAction t 0 B = B`. -/
@[simp] theorem matrixExpAction_zero_mat (t : 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction t (0 : Matrix I I 𝕜) B = B := by
  rw [matrixExpAction_def, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]

/-- Linearity of `matrixExpAction` with respect to addition in `B`. -/
@[simp] theorem matrixExpAction_add_right (t : 𝕜) (A : Matrix I I 𝕜)
    (B₁ B₂ : Matrix I (Fin p) 𝕜) :
    matrixExpAction t A (B₁ + B₂) = matrixExpAction t A B₁ + matrixExpAction t A B₂ := by
  rw [matrixExpAction_def, Matrix.mul_add, ← matrixExpAction_def, ← matrixExpAction_def]

/-- Columnwise evaluation of `matrixExpAction`. -/
theorem matrixExpAction_col (t : 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) (j : Fin p) :
    (matrixExpAction t A B).col j = NormedSpace.exp (t • A) *ᵥ B.col j := by
  rw [matrixExpAction_def, Matrix.col_mul_eq_mulVec_col]

end TopologicalRing

/-- Linearity of `matrixExpAction` with respect to scalar multiplication in `B`. -/
@[simp] theorem matrixExpAction_smul_right [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    (t c : 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction t A (c • B) = c • matrixExpAction t A B := by
  rw [matrixExpAction_def, Matrix.mul_smul, ← matrixExpAction_def]

/-- Semigroup flow property $e^{(s + t)A} B = e^{sA}(e^{tA} B)$. -/
theorem matrixExpAction_add [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    (s t : 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    matrixExpAction (s + t) A B = matrixExpAction s A (matrixExpAction t A B) := by
  have hcomm : Commute (s • A) (t • A) := (Commute.refl A).smul_right t |>.smul_left s
  rw [matrixExpAction_def, add_smul, Matrix.exp_add_of_commute (s • A) (t • A) hcomm,
    Matrix.mul_assoc, ← matrixExpAction_def, ← matrixExpAction_def]

/-- A block matrix $X \in M_{n \times p}(𝕜)$ solves $(A - \tau I) X = B$. -/
def IsShiftedLinearSol [Ring 𝕜] (A : Matrix I I 𝕜) (τ : 𝕜) (B X : Matrix I (Fin p) 𝕜) : Prop :=
  (A - τ • 1) * X = B

/-- Definitional expansion of `IsShiftedLinearSol`. -/
theorem isShiftedLinearSol_def [Ring 𝕜] (A : Matrix I I 𝕜) (τ : 𝕜) (B X : Matrix I (Fin p) 𝕜) :
    IsShiftedLinearSol A τ B X ↔ (A - τ • 1) * X = B := Iff.rfl

/-- Simplification characterization of `IsShiftedLinearSol`. -/
@[simp, grind =] theorem isShiftedLinearSol_iff [Ring 𝕜] {A : Matrix I I 𝕜} {τ : 𝕜}
    {B X : Matrix I (Fin p) 𝕜} : IsShiftedLinearSol A τ B X ↔ (A - τ • 1) * X = B := Iff.rfl

/-- When `A - τ • 1` is invertible, `(A - τ • 1)⁻¹ * B` solves `(A - τ • 1) * X = B`. -/
theorem isShiftedLinearSol_inv_mul [CommRing 𝕜] {A : Matrix I I 𝕜} {τ : 𝕜}
    (hτ : IsUnit (A - τ • 1)) (B : Matrix I (Fin p) 𝕜) :
    IsShiftedLinearSol A τ B ((A - τ • 1)⁻¹ * B) := by
  rw [isShiftedLinearSol_iff, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hτ), Matrix.one_mul]

/-- When `A - τ • 1` is invertible, `X` solves `(A - τ • 1) * X = B` iff
`X = (A - τ • 1)⁻¹ * B`. -/
theorem isShiftedLinearSol_iff_eq_inv_mul [CommRing 𝕜] {A : Matrix I I 𝕜} {τ : 𝕜}
    (hτ : IsUnit (A - τ • 1)) (B X : Matrix I (Fin p) 𝕜) :
    IsShiftedLinearSol A τ B X ↔ X = (A - τ • 1)⁻¹ * B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isShiftedLinearSol_inv_mul hτ B⟩
  rw [isShiftedLinearSol_iff] at h
  rw [← h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hτ), Matrix.one_mul]

end MatrixExpAndShiftedSystems

section CaratheodoryFejer
variable {I 𝕜 : Type*} {ν p : ℕ} [Fintype I] [DecidableEq I] [CommRing 𝕜]

/-- Carathéodory–Fejér rational approximation to $e^A B$:
$\widetilde{f}^{\star}(A) B = \omega_0 B + \sum_{i=1}^{\nu} \omega_i (A - \tau_i I)^{-1} B$. -/
noncomputable def cfMatrixExpApprox (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) : Matrix I (Fin p) 𝕜 :=
  ω₀ • B + ∑ i : Fin ν, ω i • ((A - τ i • 1)⁻¹ * B)

/-- Definitional expansion of `cfMatrixExpApprox`. -/
theorem cfMatrixExpApprox_def (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) :
    cfMatrixExpApprox ω₀ ω τ A B = ω₀ • B + ∑ i : Fin ν, ω i • ((A - τ i • 1)⁻¹ * B) := rfl

/-- With `0` poles, `cfMatrixExpApprox` reduces to `ω₀ • B`. -/
@[simp] theorem cfMatrixExpApprox_zero_terms (ω₀ : 𝕜) (ω τ : Fin 0 → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) : cfMatrixExpApprox ω₀ ω τ A B = ω₀ • B := by
  simp [cfMatrixExpApprox_def]

/-- For `B = 0`, `cfMatrixExpApprox` vanishes. -/
@[simp] theorem cfMatrixExpApprox_zero_right (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) :
    cfMatrixExpApprox ω₀ ω τ A (0 : Matrix I (Fin p) 𝕜) = 0 := by simp [cfMatrixExpApprox_def]

/-- When all pole residues vanish (`ω = 0`), `cfMatrixExpApprox` reduces to `ω₀ • B`. -/
@[simp] theorem cfMatrixExpApprox_zero_weights (ω₀ : 𝕜) (τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) : cfMatrixExpApprox ω₀ (0 : Fin ν → 𝕜) τ A B = ω₀ • B := by
  simp [cfMatrixExpApprox_def]

/-- Additivity of `cfMatrixExpApprox` in the block right-hand side `B`. -/
@[simp] theorem cfMatrixExpApprox_add_right (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B₁ B₂ : Matrix I (Fin p) 𝕜) :
    cfMatrixExpApprox ω₀ ω τ A (B₁ + B₂) =
      cfMatrixExpApprox ω₀ ω τ A B₁ + cfMatrixExpApprox ω₀ ω τ A B₂ := by
  simp only [cfMatrixExpApprox_def, Matrix.mul_add, smul_add, Finset.sum_add_distrib]; abel

/-- Scalar homogeneity of `cfMatrixExpApprox` in the block right-hand side `B`. -/
@[simp] theorem cfMatrixExpApprox_smul_right (ω₀ c : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) :
    cfMatrixExpApprox ω₀ ω τ A (c • B) = c • cfMatrixExpApprox ω₀ ω τ A B := by
  simp only [cfMatrixExpApprox_def, Matrix.mul_smul, smul_comm _ c, Finset.smul_sum, smul_add]

/-- Exact recovery of the Carathéodory–Fejér approximation from exact shifted solutions
`(A - τ i • 1) * X i = B` when each `A - τ i • 1` is invertible. -/
theorem cfMatrixExpApprox_eq_sum_sol (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜)
    (B : Matrix I (Fin p) 𝕜) (X : Fin ν → Matrix I (Fin p) 𝕜)
    (hunit : ∀ i : Fin ν, IsUnit (A - τ i • 1))
    (hsol : ∀ i : Fin ν, (A - τ i • 1) * X i = B) :
    cfMatrixExpApprox ω₀ ω τ A B = ω₀ • B + ∑ i : Fin ν, ω i • X i := by
  rw [cfMatrixExpApprox_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isShiftedLinearSol_iff_eq_inv_mul (hunit i) B (X i)).mp (hsol i)]

private lemma matrix_map_star_nonsing_inv (M : Matrix I I 𝕜) [StarRing 𝕜] :
    (M.map star)⁻¹ = (M⁻¹).map star := by
  have hstar : M.map star = (Mᴴ)ᵀ := rfl
  rw [hstar, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]
  rfl

/-- **Conjugate-shift symmetry for real matrices**: for real `A` and `B` embedded into `ℂ` via
`Complex.ofReal`, `(A - star τ • 1)⁻¹ * B` equals the entrywise conjugate of
`(A - τ • 1)⁻¹ * B`. -/
theorem shiftedSol_conj_ofReal {p : ℕ} (A : Matrix I I ℝ) (B : Matrix I (Fin p) ℝ) (τ : ℂ) :
    (A.map Complex.ofReal - star τ • 1)⁻¹ * B.map Complex.ofReal =
      ((A.map Complex.ofReal - τ • 1)⁻¹ * B.map Complex.ofReal).map star := by
  have hmat : A.map Complex.ofReal - star τ • (1 : Matrix I I ℂ) =
      (A.map Complex.ofReal - τ • (1 : Matrix I I ℂ)).map star := by
    ext i j; by_cases hij : i = j <;> simp [hij, RCLike.star_def]
  have hrhs : B.map Complex.ofReal = (B.map Complex.ofReal).map star := by
    ext i j; simp [RCLike.star_def]
  rw [hmat, matrix_map_star_nonsing_inv]
  conv_lhs => rw [hrhs]
  ext i j; simp [Matrix.mul_apply, RCLike.star_def]

/-- **Conjugate-pair reduction to `m` complex shifted solves and real arithmetic**: for real
`A, B, ω₀` and `m` complex conjugate pairs `(τ j, star (τ j))` with residues `(ω j, star (ω j))`,
the `2m`-term Carathéodory–Fejér approximation reduces to solving only the `m` shifted systems
for `τ j` and taking real parts. -/
theorem cfMatrixExpApprox_conjugate_pairs {m p : ℕ} (ω₀ : ℝ) (ω τ : Fin m → ℂ)
    (A : Matrix I I ℝ) (B : Matrix I (Fin p) ℝ) :
    cfMatrixExpApprox (ω₀ : ℂ) (Fin.append ω (star ω)) (Fin.append τ (star τ))
        (A.map Complex.ofReal) (B.map Complex.ofReal) =
      (ω₀ • B + (2 : ℝ) • ∑ j : Fin m,
        (ω j • ((A.map Complex.ofReal - τ j • 1)⁻¹ * B.map Complex.ofReal)).map Complex.re).map
        Complex.ofReal := by
  rw [cfMatrixExpApprox_def, Fin.sum_univ_add]
  have hpair :
      (∑ j : Fin m, Fin.append ω (star ω) (Fin.castAdd m j) •
          ((A.map Complex.ofReal - Fin.append τ (star τ) (Fin.castAdd m j) • 1)⁻¹ *
            B.map Complex.ofReal)) +
        (∑ j : Fin m, Fin.append ω (star ω) (Fin.natAdd m j) •
          ((A.map Complex.ofReal - Fin.append τ (star τ) (Fin.natAdd m j) • 1)⁻¹ *
            B.map Complex.ofReal)) =
      ∑ j : Fin m,
        (ω j • ((A.map Complex.ofReal - τ j • 1)⁻¹ * B.map Complex.ofReal) +
          (ω j • ((A.map Complex.ofReal - τ j • 1)⁻¹ * B.map Complex.ofReal)).map star) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.append_left, Fin.append_right, Pi.star_apply]
    rw [shiftedSol_conj_ofReal A B (τ j)]
    congr 1; ext i c
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, RCLike.star_def, ← map_mul]
  rw [hpair]
  ext i c
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  set z : ℂ := ω j * ((A.map Complex.ofReal - τ j • 1)⁻¹ * B.map Complex.ofReal) i c
  change z + star z = 2 * (z.re : ℂ)
  rw [RCLike.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

end CaratheodoryFejer

section Remark2_1
open scoped Matrix.Norms.L2Operator

/-- **Remark 2.1 (Relative-shift scale bound)**: if `‖τ i‖ ≤ M` for all `i` and `0 < ‖A‖`, then
`‖τ i‖ / ‖A‖ ≤ M / ‖A‖` for every `i`. -/
theorem relativeShift_le {I 𝕜 : Type*} {ν : ℕ} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (A : Matrix I I 𝕜) (τ : Fin ν → 𝕜) {M : ℝ} (hM : ∀ i : Fin ν, ‖τ i‖ ≤ M)
    (hA : 0 < ‖A‖) (i : Fin ν) : ‖τ i‖ / ‖A‖ ≤ M / ‖A‖ :=
  div_le_div_of_nonneg_right (hM i) hA.le

/-- **Remark 2.1 (Strict relative-shift bound)**: if `‖τ i‖ ≤ M` for all `i` and `M < ‖A‖`, then
`‖τ i‖ / ‖A‖ < 1` for every `i`. -/
theorem relativeShift_lt_one {I 𝕜 : Type*} {ν : ℕ} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (A : Matrix I I 𝕜) (τ : Fin ν → 𝕜) {M : ℝ} (hM : ∀ i : Fin ν, ‖τ i‖ ≤ M)
    (hMA : M < ‖A‖) (i : Fin ν) : ‖τ i‖ / ‖A‖ < 1 :=
  (div_lt_one ((norm_nonneg (τ i)).trans_lt ((hM i).trans_lt hMA))).mpr ((hM i).trans_lt hMA)

end Remark2_1

/-! ### 2. Shifted block FOM with deflated restarting (`SBFOM-DR`, Section 3) -/

section ShiftedBlockFOM

/-- Shift invariance of the order-`m` block Krylov subspace:
$\mathcal{K}_m(A - \tau I, V_1) = \mathcal{K}_m(A, V_1)$. -/
theorem shiftedBlockKrylovSubspace_eq {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : Matrix I I R) (V₁ : Matrix I J R) (τ : R) (m : ℕ) :
    (A - τ • (1 : Matrix I I R)).blockKrylovSubspace V₁ m = A.blockKrylovSubspace V₁ m :=
  Matrix.blockKrylovSubspace_sub_smul_one τ A V₁ m

/-- Shift invariance of the order-`(m + 1)` block Krylov subspace:
$\mathcal{K}_{m+1}(A - \tau I, V_1) = \mathcal{K}_{m+1}(A, V_1)$. -/
theorem shiftedBlockKrylovSubspace_succ_eq {I J R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (A : Matrix I I R) (V₁ : Matrix I J R) (τ : R) (m : ℕ) :
    (A - τ • (1 : Matrix I I R)).blockKrylovSubspace V₁ (m + 1) =
      A.blockKrylovSubspace V₁ (m + 1) :=
  Matrix.blockKrylovSubspace_sub_smul_one τ A V₁ (m + 1)

section ShiftedArnoldiAndFOM
variable {I : Type*} [DecidableEq I] {m p q : ℕ} {𝕜 : Type*} [Fintype I]

section CommRing
variable [CommRing 𝕜] [StarRing 𝕜]

/-- Shifted block Arnoldi recurrence:
$(A - \tau I) \mathcal{V}_m =
\mathcal{V}_m (\mathcal{H}_m - \tau I) + V_{m+1} H_{m+1,m} E_m^{\mathrm{T}}$. -/
theorem shiftedBlockArnoldi_recurrence {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (A - τ • (1 : Matrix I I 𝕜)) * V =
      V * (H - τ • 1) + V_next * H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ :=
  (Matrix.isBlockArnoldiDecomp_iff.mp (hArn.shift τ)).2.2.2.2

/-- Extended shifted block Arnoldi recurrence:
$(A - \tau I) \mathcal{V}_m =
\mathcal{V}_{m+1} (\widetilde{\mathcal{H}}_m - \tau \widetilde{I}_m)$. -/
theorem shiftedBlockArnoldi_append_recurrence {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (A - τ • (1 : Matrix I I 𝕜)) * V =
      Matrix.blockAppendCol V V_next *
        (Matrix.blockExtendHessenberg H H_sub - τ • Matrix.blockEyePad m p 𝕜) :=
  hArn.shift_mul_eq_append τ

/-- **Cycle Galerkin orthogonality and projected system (`SBFOM-DR`)**: when
$B - (A - \tau I) X_0 = \mathcal{V}_m E_1 \widehat{R}$, $Z$ satisfies the block FOM Galerkin
condition for $(A - \tau I, B, X_0)$ iff $(\mathcal{H}_m - \tau I) Z = E_1 \widehat{R}$. -/
theorem shiftedBlockFOM_iff_projected {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B X₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (A - τ • (1 : Matrix I I 𝕜)) * X₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    (Z : Matrix (Fin m × Fin p) (Fin q) 𝕜) :
    Matrix.IsBlockFOMSol (A - τ • (1 : Matrix I I 𝕜)) B X₀ V Z ↔
      (H - τ • 1) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat := by
  have hShift := Matrix.isBlockArnoldiDecomp_iff.mp (hArn.shift τ)
  exact Matrix.isBlockFOMSol_iff_projected hShift.1 hShift.2.2.1 hShift.2.2.2.2 hR0 Z

/-- **Shifted block FOM residual identity**: when $(\mathcal{H}_m - \tau I) Z = E_1 \widehat{R}$,
$B - (A - \tau I)(X_0 + \mathcal{V}_m Z) = -V_{m+1}(H_{m+1,m} E_m^{\mathrm{T}} Z)$. -/
theorem shiftedBlockFOM_residual_eq {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B X₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (A - τ • (1 : Matrix I I 𝕜)) * X₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜}
    (hZ : (H - τ • 1) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat) :
    B - (A - τ • (1 : Matrix I I 𝕜)) * (X₀ + V * Z) =
      -(V_next * (H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * Z)) :=
  Matrix.blockFOM_residual_eq (shiftedBlockArnoldi_recurrence hArn τ) hR0 hZ

end CommRing

section RCLikeFOM
variable [RCLike 𝕜]

open scoped Matrix.Norms.Frobenius in
/-- **Shifted block FOM Frobenius residual norm identity**: when
$(\mathcal{H}_m - \tau I) Z = E_1 \widehat{R}$,
$\|B - (A - \tau I)(X_0 + \mathcal{V}_m Z)\|_F = \|H_{m+1,m} E_m^{\mathrm{T}} Z\|_F$. -/
theorem shiftedBlockFOM_residual_frobenius_norm {A : Matrix I I 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B X₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (A - τ • (1 : Matrix I I 𝕜)) * X₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜}
    (hZ : (H - τ • 1) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat) :
    ‖B - (A - τ • (1 : Matrix I I 𝕜)) * (X₀ + V * Z)‖ =
      ‖H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * Z‖ :=
  Matrix.blockFOM_residual_frobenius_norm (Matrix.isBlockArnoldiDecomp_iff.mp hArn).2.1
    (shiftedBlockArnoldi_recurrence hArn τ) hR0 hZ

/-- **Multi-shift residual collinearity (`SBFOM-DR`)**: across any family of shifts `τ : Fin ν → 𝕜`,
every column of every shifted block FOM residual lies in the shared subspace
`LinearMap.range V_next.toEuclideanLin`. -/
theorem shiftedBlockFOM_multiShift_collinear {ν : ℕ} {A : Matrix I I 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : Fin ν → 𝕜) (B : Matrix I (Fin q) 𝕜)
    (X₀ : Fin ν → Matrix I (Fin q) 𝕜) (R_hat : Fin ν → Matrix (Fin p) (Fin q) 𝕜)
    (Z : Fin ν → Matrix (Fin m × Fin p) (Fin q) 𝕜)
    (hR0 : ∀ s : Fin ν,
      B - (A - τ s • (1 : Matrix I I 𝕜)) * X₀ s = V * (Matrix.firstBlockProj m p 𝕜 * R_hat s))
    (hZ : ∀ s : Fin ν, (H - τ s • 1) * Z s = Matrix.firstBlockProj m p 𝕜 * R_hat s)
    (s : Fin ν) (j : Fin q) :
    WithLp.toLp 2
        (fun i : I ↦ (B - (A - τ s • (1 : Matrix I I 𝕜)) * (X₀ s + V * Z s)) i j) ∈
      LinearMap.range V_next.toEuclideanLin :=
  Matrix.blockFOM_residual_collinear_cols (shiftedBlockArnoldi_recurrence hArn (τ s))
    (hR0 s) (hZ s) j

end RCLikeFOM
end ShiftedArnoldiAndFOM

/-- Top-identity selector $\begin{bmatrix} I_k \\ 0 \end{bmatrix} \in M_{(k+p) \times k}(R)$ for
deflated restarting. -/
def blockRestartTopProj (k p : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin k ⊕ Fin p) (Fin k) R :=
  Matrix.of fun row j ↦ Sum.elim (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0) row

/-- Definitional expansion of `blockRestartTopProj`. -/
theorem blockRestartTopProj_def (k p : ℕ) (R : Type*) [Zero R] [One R] :
    blockRestartTopProj k p R =
      Matrix.of fun row j ↦ Sum.elim (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0) row := rfl

/-- Top-block evaluation of `blockRestartTopProj`. -/
@[simp, grind =] theorem blockRestartTopProj_apply_inl (k p : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin k) : blockRestartTopProj k p R (Sum.inl i) j = if i = j then 1 else 0 := rfl

/-- Bottom-block evaluation of `blockRestartTopProj`. -/
@[simp, grind =] theorem blockRestartTopProj_apply_inr (k p : ℕ) (R : Type*) [Zero R] [One R]
    (r : Fin p) (j : Fin k) : blockRestartTopProj k p R (Sum.inr r) j = 0 := rfl

private lemma blockRestartExt_mul_blockRestartTopProj {m p k : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin m × Fin p) (Fin k) R) :
    Matrix.blockRestartExt P * blockRestartTopProj k p R = Matrix.blockPadTop P := by
  ext row j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin k, Matrix.blockRestartExt P row (Sum.inl i) *
      blockRestartTopProj k p R (Sum.inl i) j = Matrix.blockPadTop P row j := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp
  have h2 : ∑ r : Fin p, Matrix.blockRestartExt P row (Sum.inr r) *
      blockRestartTopProj k p R (Sum.inr r) j = 0 := Finset.sum_eq_zero fun r _ ↦ by simp
  rw [h1, h2, add_zero]

/-- Projection of the padded identity $\widetilde{I}_m$ under $P_{k+p}^* (\cdot) P_k$ yields
`blockRestartTopProj k p 𝕜` whenever $P_k$ has unitary columns. -/
theorem conjTranspose_blockRestartExt_mul_blockEyePad_mul {m p k : ℕ} {𝕜 : Type*}
    [Semiring 𝕜] [StarRing 𝕜] {P : Matrix (Fin m × Fin p) (Fin k) 𝕜} (hP : P.IsUnitaryCols) :
    (Matrix.blockRestartExt P)ᴴ * Matrix.blockEyePad m p 𝕜 * P = blockRestartTopProj k p 𝕜 := by
  rw [Matrix.blockEyePad_def, Matrix.mul_assoc, Matrix.blockPadTop_mul, Matrix.one_mul]
  ext row j; rcases row with i | r
  · have htop := congrFun (congrFun (Matrix.conjTranspose_blockPadTop_mul_blockPadTop P P) i) j
    rw [Matrix.isUnitaryCols_iff.mp hP, Matrix.one_apply] at htop
    simpa [Matrix.mul_apply] using htop
  · have hbot := congrFun (congrFun
      (Matrix.conjTranspose_blockPadBottom_mul_blockPadTop (m := m)
        (1 : Matrix (Fin p) (Fin p) 𝕜) P) r) j
    simpa [Matrix.mul_apply] using hbot

/-- **Deflated restarting for `SBFOM-DR`**: given a block Arnoldi decomposition
$(\mathcal{V}_m, \mathcal{H}_m, V_{m+1}, H_{m+1,m})$ of $A$ and an orthonormal basis $P_k$ of a
$k$-dimensional $\mathcal{H}_m$-invariant subspace ($\mathcal{H}_m P_k = P_k S_k$), the restarted
bases $\mathcal{V}_{k+p}^{\mathrm{new}}$ and $\mathcal{V}_k^{\mathrm{new}}$ have unitary columns
and satisfy $(A - \tau I) \mathcal{V}_k^{\mathrm{new}} = \mathcal{V}_{k+p}^{\mathrm{new}}
(\widetilde{\mathcal{H}}_k^{\mathrm{new}} - \tau \begin{bmatrix} I_k \\ 0 \end{bmatrix})$ for all
$\tau \in 𝕜$. -/
theorem sbfom_deflatedRestart {I : Type*} [DecidableEq I] {m p k : ℕ} {𝕜 : Type*}
    [Fintype I] [CommRing 𝕜] [StarRing 𝕜] {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin k) 𝕜} (hP : P.IsUnitaryCols)
    {S : Matrix (Fin k) (Fin k) 𝕜} (hinv : H * P = P * S) :
    let V_new := Matrix.blockAppendCol V V_next * Matrix.blockRestartExt P
    let V_k_new := V * P
    let H_k_new := (Matrix.blockRestartExt P)ᴴ * Matrix.blockExtendHessenberg H H_sub * P
    V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
      (∀ j₁ j₂ : Fin k, H_k_new (Sum.inl j₁) j₂ = (Pᴴ * H * P) j₁ j₂) ∧
      (∀ r : Fin p, ∀ j : Fin k,
        H_k_new (Sum.inr r) j = (H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * P) r j) ∧
      A * V_k_new = V_new * H_k_new ∧
      ∀ τ : 𝕜, (A - τ • (1 : Matrix I I 𝕜)) * V_k_new =
        V_new * (H_k_new - τ • blockRestartTopProj k p 𝕜) := by
  intro V_new V_k_new H_k_new
  obtain ⟨hVnew, hVk, htop, hbot, hrel⟩ := hArn.deflatedRestart hP hinv
  refine ⟨hVnew, hVk, htop, hbot, hrel, fun τ ↦ ?_⟩
  have htop_proj : V_new * blockRestartTopProj k p 𝕜 = V_k_new := by
    dsimp only [V_new, V_k_new]
    rw [Matrix.mul_assoc, blockRestartExt_mul_blockRestartTopProj,
      Matrix.blockAppendCol_mul_blockPadTop]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, hrel,
    htop_proj]

/-- **Complex eigenpair splitting into real and imaginary parts**: if $H_{\mathrm{real}}$ is real
and $(H_{\mathrm{real}})_{\mathbb{C}} (x + i y) = (\alpha + i \beta)(x + i y)$, then
$H_{\mathrm{real}} x = \alpha x - \beta y$ and $H_{\mathrm{real}} y = \beta x + \alpha y$. -/
theorem realMatrix_complex_eigenvector_split {N : Type*} [Fintype N]
    (H_real : Matrix N N ℝ) (x y : N → ℝ) (α β : ℝ)
    (h : (H_real.map Complex.ofReal) *ᵥ (fun i ↦ (x i : ℂ) + (y i : ℂ) * Complex.I) =
      ((α : ℂ) + (β : ℂ) * Complex.I) • (fun i ↦ (x i : ℂ) + (y i : ℂ) * Complex.I)) :
    H_real *ᵥ x = α • x - β • y ∧ H_real *ᵥ y = β • x + α • y := by
  have hre : ∀ i : N, (H_real *ᵥ x) i = (α • x - β • y) i := fun i ↦ by
    have hi := congr_arg Complex.re (congr_fun h i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at hi ⊢
    rw [Complex.re_sum] at hi; simpa [Complex.add_re, Complex.mul_re] using hi
  have him : ∀ i : N, (H_real *ᵥ y) i = (β • x + α • y) i := fun i ↦ by
    have hi := congr_arg Complex.im (congr_fun h i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply] at hi ⊢
    rw [Complex.im_sum] at hi
    have him' : ∑ j : N, H_real i j * y j = α * y i + β * x i := by
      simpa [Complex.add_im, Complex.mul_im] using hi
    linarith
  exact ⟨funext hre, funext him⟩

private lemma map_ofReal_mul {l m n : Type*} [Fintype m]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
  ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma isUnitaryCols_map_ofReal {I J : Type*} [Fintype I] [DecidableEq J]
    {M : Matrix I J ℝ} (hM : M.IsUnitaryCols) : (M.map Complex.ofReal).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff] at hM ⊢
  have hconj : (M.map Complex.ofReal)ᴴ = (Mᴴ).map Complex.ofReal := by
    ext i j; simp [RCLike.star_def]
  rw [hconj, map_ofReal_mul, hM]
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma blockRestartTopProj_map_ofReal (k p : ℕ) :
    (blockRestartTopProj k p ℝ).map Complex.ofReal = blockRestartTopProj k p ℂ := by
  ext row j; rcases row with i | r
  · by_cases hij : i = j <;> simp [hij]
  · simp

/-- **Real arithmetic preservation in `SBFOM-DR` under complex shifts**: when $A, \mathcal{V}_m,
\mathcal{H}_m, V_{m+1}, H_{m+1,m}, P_k, S_k$ are real, the deflated restart matrices
$\mathcal{V}_{k+p}^{\mathrm{new}}, \mathcal{V}_k^{\mathrm{new}},
\widetilde{\mathcal{H}}_k^{\mathrm{new}}$ are real and their `Complex.ofReal` embeddings
simultaneously satisfy the complex shifted block Arnoldi recurrence for every complex shift
$\tau \in \mathbb{C}$. -/
theorem sbfom_real_arithmetic_under_complex_shifts {I : Type*} {m p k : ℕ}
    [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {V : Matrix I (Fin m × Fin p) ℝ}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ} {V_next : Matrix I (Fin p) ℝ}
    {H_sub : Matrix (Fin p) (Fin p) ℝ} (hArn : A.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin k) ℝ} (hP : P.IsUnitaryCols)
    {S : Matrix (Fin k) (Fin k) ℝ} (hinv : H * P = P * S) :
    let V_new := Matrix.blockAppendCol V V_next * Matrix.blockRestartExt P
    let V_k_new := V * P
    let H_k_new := (Matrix.blockRestartExt P)ᴴ * Matrix.blockExtendHessenberg H H_sub * P
    V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
      (V_new.map Complex.ofReal).IsUnitaryCols ∧
      (V_k_new.map Complex.ofReal).IsUnitaryCols ∧
      ∀ τ : ℂ,
        (A.map Complex.ofReal - τ • (1 : Matrix I I ℂ)) * (V_k_new.map Complex.ofReal) =
          (V_new.map Complex.ofReal) *
            (H_k_new.map Complex.ofReal - τ • blockRestartTopProj k p ℂ) := by
  intro V_new V_k_new H_k_new
  obtain ⟨hVnew, hVk, -, -, hrel, -⟩ := sbfom_deflatedRestart hArn hP hinv
  have hrelC : A.map Complex.ofReal * V_k_new.map Complex.ofReal =
      V_new.map Complex.ofReal * H_k_new.map Complex.ofReal := by
    rw [map_ofReal_mul, map_ofReal_mul, hrel]
  have htopC :
      V_new.map Complex.ofReal * blockRestartTopProj k p ℂ = V_k_new.map Complex.ofReal := by
    rw [← blockRestartTopProj_map_ofReal, map_ofReal_mul]; congr 1; dsimp only [V_new, V_k_new]
    rw [Matrix.mul_assoc, blockRestartExt_mul_blockRestartTopProj,
      Matrix.blockAppendCol_mul_blockPadTop]
  refine ⟨hVnew, hVk, isUnitaryCols_map_ofReal hVnew, isUnitaryCols_map_ofReal hVk, fun τ ↦ ?_⟩
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, hrelC,
    htopC]

end ShiftedBlockFOM

/-! ### 3. Preconditioner $A^{-1}$ and `PSBFOM-DR` (Section 4.1) -/

section PreconditionerPerturbation
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_one_le {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I 𝕜)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- In `Matrix.Norms.L2Operator`, `‖(A - τ • 1) - A‖ ≤ ‖τ‖`. -/
theorem opNorm_shifted_sub_self_le {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (A : Matrix I I 𝕜) (τ : 𝕜) : ‖(A - τ • (1 : Matrix I I 𝕜)) - A‖ ≤ ‖τ‖ := by
  rw [sub_sub_cancel_left, norm_neg, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg τ) l2_opNorm_one_le

/-- On `[Nonempty I]`, `‖(A - τ • 1) - A‖ = ‖τ‖` in `Matrix.Norms.L2Operator`. -/
theorem opNorm_shifted_sub_self_eq {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Nonempty I] (A : Matrix I I 𝕜) (τ : 𝕜) :
    ‖(A - τ • (1 : Matrix I I 𝕜)) - A‖ = ‖τ‖ := by
  have hone : ‖(1 : Matrix I I 𝕜)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  rw [sub_sub_cancel_left, norm_neg, norm_smul, hone, mul_one]

/-- When `‖τ‖ < ‖A‖`, `0 < ‖A - τ • 1‖` in `Matrix.Norms.L2Operator`. -/
theorem opNorm_shifted_pos_of_norm_lt {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} {τ : 𝕜} (hτ : ‖τ‖ < ‖A‖) :
    0 < ‖A - τ • (1 : Matrix I I 𝕜)‖ := by
  have h1 : ‖τ • (1 : Matrix I I 𝕜)‖ ≤ ‖τ‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg τ) l2_opNorm_one_le
  have h2 : ‖A‖ - ‖τ • (1 : Matrix I I 𝕜)‖ ≤ ‖A - τ • (1 : Matrix I I 𝕜)‖ :=
    norm_sub_norm_le A (τ • 1)
  linarith

/-- Banach perturbation invertibility for shifted matrices: when `IsUnit A` and `‖A⁻¹‖ * ‖τ‖ < 1`,
`A - τ • 1` is invertible (`IsUnit`). -/
theorem isUnit_shifted_of_opNorm_inv_mul_lt {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : IsUnit A) {τ : 𝕜} (hτ : ‖A⁻¹‖ * ‖τ‖ < 1) :
    IsUnit (A - τ • (1 : Matrix I I 𝕜)) := by
  have hnorm : ‖-(τ • (1 : Matrix I I 𝕜))‖ ≤ ‖τ‖ := by
    rw [norm_neg, norm_smul]; exact mul_le_of_le_one_right (norm_nonneg τ) l2_opNorm_one_le
  have hprod : ‖A⁻¹‖ * ‖-(τ • (1 : Matrix I I 𝕜))‖ < 1 :=
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg A⁻¹)).trans_lt hτ
  rw [sub_eq_add_neg]; exact (Matrix.isUnit_add_and_l2_opNorm_inv_le hA hprod).1

/-- Large-shift invertibility: when `‖A‖ < ‖τ‖` in `Matrix.Norms.L2Operator`, `A - τ • 1` is
invertible (`IsUnit`). -/
theorem isUnit_shifted_of_norm_gt {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} {τ : 𝕜} (hτ : ‖A‖ < ‖τ‖) :
    IsUnit (A - τ • (1 : Matrix I I 𝕜)) := by
  by_contra hnot
  have hdet : (A - τ • (1 : Matrix I I 𝕜)).det = 0 := by
    by_contra hne
    exact hnot ((A - τ • (1 : Matrix I I 𝕜)).isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAx : A *ᵥ x = τ • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx0; exact hx0
  let v : EuclideanSpace 𝕜 I := WithLp.toLp 2 x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx_ne (congrArg WithLp.ofLp hv0)
  have hbound : ‖τ‖ * ‖v‖ ≤ ‖A‖ * ‖v‖ := by
    have hop := A.l2_opNorm_mulVec v
    have heq : (EuclideanSpace.equiv I 𝕜).symm (A *ᵥ v.ofLp) = τ • v :=
      WithLp.ofLp_injective 2 (by simpa [v] using hAx)
    rwa [heq, norm_smul] at hop
  exact hτ.not_ge (le_of_mul_le_mul_right hbound hv_pos)

/-- **Relative operator difference bound**: when `‖τ‖ < ‖A‖`,
$\|(A - \tau I) - A\| / \|A - \tau I\| \le \|\tau\| / (\|A\| - \|\tau\|)$. -/
theorem relativeOperatorDiff_le {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} {τ : 𝕜} (hτ : ‖τ‖ < ‖A‖) :
    ‖(A - τ • (1 : Matrix I I 𝕜)) - A‖ / ‖A - τ • (1 : Matrix I I 𝕜)‖ ≤
      ‖τ‖ / (‖A‖ - ‖τ‖) := by
  have hnum : ‖(A - τ • (1 : Matrix I I 𝕜)) - A‖ ≤ ‖τ‖ := opNorm_shifted_sub_self_le A τ
  have hsmul : ‖τ • (1 : Matrix I I 𝕜)‖ ≤ ‖τ‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg τ) l2_opNorm_one_le
  have hden : ‖A‖ - ‖τ‖ ≤ ‖A - τ • (1 : Matrix I I 𝕜)‖ :=
    (sub_le_sub_left hsmul ‖A‖).trans (norm_sub_norm_le A (τ • 1))
  exact div_le_div₀ (norm_nonneg _) hnum (sub_pos.mpr hτ) hden

/-- **Preconditioner defect identity**: when `IsUnit A`,
$I - (A - \tau I) A^{-1} = \tau A^{-1}$. -/
theorem precondDefect_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜]
    {A : Matrix I I 𝕜} (hA : IsUnit A) (τ : 𝕜) :
    (1 : Matrix I I 𝕜) - (A - τ • 1) * A⁻¹ = τ • A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv A hdet, Matrix.smul_mul, Matrix.one_mul,
    sub_sub_cancel]

/-- **Preconditioner defect operator norm**: when `IsUnit A`,
$\|I - (A - \tau I) A^{-1}\| = \|\tau\| \cdot \|A^{-1}\|$. -/
theorem opNorm_precondDefect_eq {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : IsUnit A) (τ : 𝕜) :
    ‖(1 : Matrix I I 𝕜) - (A - τ • 1) * A⁻¹‖ = ‖τ‖ * ‖A⁻¹‖ := by
  rw [precondDefect_eq hA τ, norm_smul]

/-- **Preconditioner defect condition-number identity**: when `IsUnit A` and `0 < ‖A‖`,
$\|I - (A - \tau I) A^{-1}\| = (\|\tau\| / \|A\|) \cdot \kappa_2(A)$. -/
theorem opNorm_precondDefect_eq_condNumber {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : IsUnit A) (hAnorm : 0 < ‖A‖) (τ : 𝕜) :
    ‖(1 : Matrix I I 𝕜) - (A - τ • 1) * A⁻¹‖ = (‖τ‖ / ‖A‖) * A.l2CondNumber := by
  rw [opNorm_precondDefect_eq hA τ, Matrix.l2CondNumber_def]
  have hAne : ‖A‖ ≠ 0 := hAnorm.ne'
  field_simp

end PreconditionerPerturbation

section PreconditionedShiftedSystem
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I]

/-- Algebraic identity for right-preconditioning by $A^{-1}$: when `IsUnit A`,
$(A - \tau I)(A^{-1} Y) = (I - \tau A^{-1}) Y$. -/
theorem precondOperator_mul_inv_eq [CommRing 𝕜] {A : Matrix I I 𝕜} (hA : IsUnit A) (τ : 𝕜)
    {q : ℕ} (Y : Matrix I (Fin q) 𝕜) :
    (A - τ • (1 : Matrix I I 𝕜)) * (A⁻¹ * Y) = (1 - τ • A⁻¹) * Y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_nonsing_inv A hdet, Matrix.smul_mul,
    Matrix.one_mul]

/-- **Preconditioned system equivalence**: when `IsUnit A`, $Y$ solves $(I - \tau A^{-1}) Y = B$
if and only if $X = A^{-1} Y$ solves $(A - \tau I) X = B$. -/
theorem precondShiftedSystem_iff [CommRing 𝕜] {A : Matrix I I 𝕜} (hA : IsUnit A) (τ : 𝕜)
    {q : ℕ} (B Y : Matrix I (Fin q) 𝕜) :
    (1 - τ • A⁻¹) * Y = B ↔ (A - τ • (1 : Matrix I I 𝕜)) * (A⁻¹ * Y) = B := by
  rw [precondOperator_mul_inv_eq hA τ Y]

/-- **Unpreconditioned residual equality**: when `IsUnit A`, the residual of the recovered
solution $X = A^{-1} Y$ for $(A - \tau I) X = B$ equals $B - (I - \tau A^{-1}) Y$. -/
theorem precondBlockFOM_unprecond_residual_eq [CommRing 𝕜] {A : Matrix I I 𝕜} (hA : IsUnit A)
    (τ : 𝕜) {q : ℕ} (B Y : Matrix I (Fin q) 𝕜) :
    B - (A - τ • (1 : Matrix I I 𝕜)) * (A⁻¹ * Y) = B - (1 - τ • A⁻¹) * Y := by
  rw [precondOperator_mul_inv_eq hA τ Y]

/-- **Remark 4.1 (Spectral mapping under $I - \tau A^{-1}$)**: if `IsUnit A` and $A v = \mu v$
with $v \ne 0$, then $\mu \ne 0$, $A^{-1} v = \mu^{-1} v$, and
$(I - \tau A^{-1}) v = (1 - \tau / \mu) v$. -/
theorem precond_eigenvalue_clustering [Field 𝕜] {A : Matrix I I 𝕜} (hA : IsUnit A)
    {v : I → 𝕜} {μ : 𝕜} (hv_eig : A *ᵥ v = μ • v) (hv_ne : v ≠ 0) (τ : 𝕜) :
    μ ≠ 0 ∧ A⁻¹ *ᵥ v = μ⁻¹ • v ∧ (1 - τ • A⁻¹) *ᵥ v = (1 - τ / μ) • v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hμ : μ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hv_eig
    have hv0 : v = 0 := by
      calc v = (1 : Matrix I I 𝕜) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet]
        _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
        _ = 0 := by rw [hv_eig, Matrix.mulVec_zero]
    exact hv_ne hv0
  have hinv : A⁻¹ *ᵥ v = μ⁻¹ • v := by
    calc A⁻¹ *ᵥ v = A⁻¹ *ᵥ ((μ⁻¹ * μ) • v) := by rw [inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • (A⁻¹ *ᵥ (μ • v)) := by rw [← smul_smul, Matrix.mulVec_smul]
      _ = μ⁻¹ • (A⁻¹ *ᵥ (A *ᵥ v)) := by rw [← hv_eig]
      _ = μ⁻¹ • ((A⁻¹ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec v A⁻¹ A]
      _ = μ⁻¹ • v := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hpre : (1 - τ • A⁻¹) *ᵥ v = (1 - τ / μ) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hinv, smul_smul,
      ← div_eq_mul_inv, sub_smul, one_smul]
  exact ⟨hμ, hinv, hpre⟩

/-- Preconditioned block Krylov subspace inclusion for all shifts $\tau$:
$\mathcal{K}_m(I - \tau A^{-1}, V_1) \le \mathcal{K}_m(A^{-1}, V_1)$. -/
theorem precondBlockKrylovSubspace_le {J : Type*} [CommRing 𝕜] (A : Matrix I I 𝕜)
    (V₁ : Matrix I J 𝕜) (τ : 𝕜) (m : ℕ) :
    (1 - τ • A⁻¹).blockKrylovSubspace V₁ m ≤ A⁻¹.blockKrylovSubspace V₁ m :=
  Matrix.blockKrylovSubspace_one_sub_smul_le τ A⁻¹ V₁ m

/-- **Preconditioned block Krylov subspace invariance**: for any nonzero shift $\tau \ne 0$,
$\mathcal{K}_m(I - \tau A^{-1}, V_1) = \mathcal{K}_m(A^{-1}, V_1)$. -/
theorem precondBlockKrylovSubspace_eq {J : Type*} [Field 𝕜] (A : Matrix I I 𝕜)
    (V₁ : Matrix I J 𝕜) {τ : 𝕜} (hτ : τ ≠ 0) (m : ℕ) :
    (1 - τ • A⁻¹).blockKrylovSubspace V₁ m = A⁻¹.blockKrylovSubspace V₁ m :=
  Matrix.blockKrylovSubspace_one_sub_smul_of_isUnit hτ.isUnit A⁻¹ V₁ m

end PreconditionedShiftedSystem

section PreconditionedBlockFOM
variable {I : Type*} [DecidableEq I] {m p q : ℕ} {𝕜 : Type*} [Fintype I]

private lemma isBlockHessenberg_one_sub_smul [Ring 𝕜]
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} (hH : H.IsBlockHessenberg) (τ : 𝕜) :
    (1 - τ • H).IsBlockHessenberg := by
  rw [Matrix.isBlockHessenberg_iff] at hH ⊢
  intro i j r c hij
  have hne : (i, r) ≠ (j, c) := fun h ↦ by
    have := congrArg (fun x : Fin m × Fin p ↦ (x.1 : ℕ)) h
    dsimp at this; omega
  simp [hne, hH i j r c hij]

section CommRingPrecond
variable [CommRing 𝕜] [StarRing 𝕜]

/-- Block Arnoldi decomposition for $I - \tau A^{-1}$ induced by a block Arnoldi decomposition
of $A^{-1}$. -/
theorem precondBlockArnoldi_decomp {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (1 - τ • A⁻¹).IsBlockArnoldiDecomp V (1 - τ • H) V_next (-τ • H_sub) := by
  rw [Matrix.isBlockArnoldiDecomp_iff] at hArn ⊢
  refine ⟨hArn.1, hArn.2.1, hArn.2.2.1, isBlockHessenberg_one_sub_smul hArn.2.2.2.1 τ, ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, hArn.2.2.2.2, smul_add, Matrix.mul_smul, Matrix.smul_mul, neg_smul,
    ← sub_eq_add_neg, sub_add_eq_sub_sub]

/-- Preconditioned block Arnoldi matrix recurrence:
$(I - \tau A^{-1}) \mathcal{V}_m =
\mathcal{V}_m (I - \tau \mathcal{H}_m) + V_{m+1} (-\tau H_{m+1,m}) E_m^{\mathrm{T}}$. -/
theorem precondBlockArnoldi_recurrence {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (1 - τ • A⁻¹) * V =
      V * (1 - τ • H) + V_next * (-τ • H_sub) * (Matrix.lastBlockProj m p 𝕜)ᵀ :=
  (Matrix.isBlockArnoldiDecomp_iff.mp (precondBlockArnoldi_decomp hArn τ)).2.2.2.2

/-- Extended preconditioned block Arnoldi recurrence:
$(I - \tau A^{-1}) \mathcal{V}_m =
\mathcal{V}_{m+1} (\widetilde{I}_m - \tau \widetilde{\mathcal{H}}_m)$. -/
theorem precondBlockArnoldi_append_recurrence {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (1 - τ • A⁻¹) * V =
      Matrix.blockAppendCol V V_next *
        (Matrix.blockEyePad m p 𝕜 - τ • Matrix.blockExtendHessenberg H H_sub) :=
  hArn.one_sub_smul_mul_eq_append τ

/-- **Preconditioned cycle Galerkin orthogonality equivalence (`PSBFOM-DR`)**: when
$B - (I - \tau A^{-1}) Y_0 = \mathcal{V}_m E_1 \widehat{R}$, $Z$ satisfies the block FOM
Galerkin condition for $(I - \tau A^{-1}, B, Y_0)$ iff
$(I - \tau \mathcal{H}_m) Z = E_1 \widehat{R}$. -/
theorem precondBlockFOM_iff_projected {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B Y₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (1 - τ • A⁻¹) * Y₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    (Z : Matrix (Fin m × Fin p) (Fin q) 𝕜) :
    Matrix.IsBlockFOMSol (1 - τ • A⁻¹) B Y₀ V Z ↔
      (1 - τ • H) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat := by
  have hPre := Matrix.isBlockArnoldiDecomp_iff.mp (precondBlockArnoldi_decomp hArn τ)
  exact Matrix.isBlockFOMSol_iff_projected hPre.1 hPre.2.2.1 hPre.2.2.2.2 hR0 Z

/-- **Positive-sign preconditioned block FOM residual identity**: when
$(I - \tau \mathcal{H}_m) Z = E_1 \widehat{R}$,
$B - (I - \tau A^{-1})(Y_0 + \mathcal{V}_m Z) =
\tau V_{m+1}(H_{m+1,m} E_m^{\mathrm{T}} Z)$. -/
theorem precondBlockFOM_residual_eq {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B Y₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (1 - τ • A⁻¹) * Y₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜}
    (hZ : (1 - τ • H) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat) :
    B - (1 - τ • A⁻¹) * (Y₀ + V * Z) =
      τ • (V_next * (H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * Z)) := by
  rw [Matrix.blockFOM_residual_eq (precondBlockArnoldi_recurrence hArn τ) hR0 hZ,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_neg]

end CommRingPrecond

section RCLikePrecond
variable [RCLike 𝕜]

open scoped Matrix.Norms.Frobenius in
/-- **Preconditioned block FOM Frobenius residual norm identity**: when
$(I - \tau \mathcal{H}_m) Z = E_1 \widehat{R}$,
$\|B - (I - \tau A^{-1})(Y_0 + \mathcal{V}_m Z)\|_F =
\|\tau\| \cdot \|H_{m+1,m} E_m^{\mathrm{T}} Z\|_F$. -/
theorem precondBlockFOM_residual_frobenius_norm {A : Matrix I I 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜)
    {B Y₀ : Matrix I (Fin q) 𝕜} {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hR0 : B - (1 - τ • A⁻¹) * Y₀ = V * (Matrix.firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜}
    (hZ : (1 - τ • H) * Z = Matrix.firstBlockProj m p 𝕜 * R_hat) :
    ‖B - ((1 : Matrix I I 𝕜) - τ • A⁻¹) * (Y₀ + V * Z)‖ =
      ‖τ‖ * ‖H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * Z‖ := by
  rw [Matrix.blockFOM_residual_frobenius_norm (Matrix.isBlockArnoldiDecomp_iff.mp hArn).2.1
    (precondBlockArnoldi_recurrence hArn τ) hR0 hZ,
    Matrix.smul_mul, Matrix.smul_mul, norm_smul, norm_neg]

/-- **Multi-shift residual collinearity (`PSBFOM-DR`)**: across any family of shifts
`τ : Fin ν → 𝕜`, all preconditioned FOM residuals share the same $p$-dimensional range
`LinearMap.range V_next.toEuclideanLin`. -/
theorem precondBlockFOM_multiShift_collinear {ν : ℕ} {A : Matrix I I 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub) (τ : Fin ν → 𝕜) (B : Matrix I (Fin q) 𝕜)
    (Y₀ : Fin ν → Matrix I (Fin q) 𝕜) (R_hat : Fin ν → Matrix (Fin p) (Fin q) 𝕜)
    (Z : Fin ν → Matrix (Fin m × Fin p) (Fin q) 𝕜)
    (hR0 : ∀ s : Fin ν,
      B - ((1 : Matrix I I 𝕜) - τ s • A⁻¹) * Y₀ s =
        V * (Matrix.firstBlockProj m p 𝕜 * R_hat s))
    (hZ : ∀ s : Fin ν, (1 - τ s • H) * Z s = Matrix.firstBlockProj m p 𝕜 * R_hat s)
    (s : Fin ν) (j : Fin q) :
    WithLp.toLp 2
        (fun i : I ↦ (B - ((1 : Matrix I I 𝕜) - τ s • A⁻¹) * (Y₀ s + V * Z s)) i j) ∈
      LinearMap.range V_next.toEuclideanLin :=
  Matrix.blockFOM_residual_collinear_cols (precondBlockArnoldi_recurrence hArn (τ s))
    (hR0 s) (hZ s) j

end RCLikePrecond

/-- **Deflated restarting for `PSBFOM-DR`**: given a block Arnoldi decomposition
$(\mathcal{V}_m, \mathcal{H}_m, V_{m+1}, H_{m+1,m})$ of $A^{-1}$ and an orthonormal basis $P_k$ of
a $k$-dimensional $\mathcal{H}_m$-invariant subspace ($\mathcal{H}_m P_k = P_k S_k$), the restarted
bases $\mathcal{V}_{k+p}^{\mathrm{new}}$ and $\mathcal{V}_k^{\mathrm{new}}$ have unitary columns
and satisfy $(I - \tau A^{-1}) \mathcal{V}_k^{\mathrm{new}} = \mathcal{V}_{k+p}^{\mathrm{new}}
(\begin{bmatrix} I_k \\ 0 \end{bmatrix} - \tau \widetilde{\mathcal{H}}_k^{\mathrm{new}})$ for all
$\tau \in 𝕜$. -/
theorem psbfom_deflatedRestart {k : ℕ} [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜} {V_next : Matrix I (Fin p) 𝕜}
    {H_sub : Matrix (Fin p) (Fin p) 𝕜} (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin k) 𝕜} (hP : P.IsUnitaryCols)
    {S : Matrix (Fin k) (Fin k) 𝕜} (hinv : H * P = P * S) :
    let V_new := Matrix.blockAppendCol V V_next * Matrix.blockRestartExt P
    let V_k_new := V * P
    let H_k_new := (Matrix.blockRestartExt P)ᴴ * Matrix.blockExtendHessenberg H H_sub * P
    V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
      (∀ j₁ j₂ : Fin k, H_k_new (Sum.inl j₁) j₂ = (Pᴴ * H * P) j₁ j₂) ∧
      (∀ r : Fin p, ∀ j : Fin k,
        H_k_new (Sum.inr r) j = (H_sub * (Matrix.lastBlockProj m p 𝕜)ᵀ * P) r j) ∧
      A⁻¹ * V_k_new = V_new * H_k_new ∧
      ∀ τ : 𝕜, (1 - τ • A⁻¹) * V_k_new =
        V_new * (blockRestartTopProj k p 𝕜 - τ • H_k_new) := by
  intro V_new V_k_new H_k_new
  obtain ⟨hVnew, hVk, htop, hbot, hrel⟩ := hArn.deflatedRestart hP hinv
  refine ⟨hVnew, hVk, htop, hbot, hrel, fun τ ↦ ?_⟩
  have htop_proj : V_new * blockRestartTopProj k p 𝕜 = V_k_new := by
    dsimp only [V_new, V_k_new]
    rw [Matrix.mul_assoc, blockRestartExt_mul_blockRestartTopProj,
      Matrix.blockAppendCol_mul_blockPadTop]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, hrel,
    htop_proj]

private lemma inv_map_ofReal (A : Matrix I I ℝ) :
    (A.map Complex.ofReal)⁻¹ = (A⁻¹).map Complex.ofReal := by
  have hdet : (A.map Complex.ofReal).det = Complex.ofReal A.det :=
    (RingHom.map_det Complex.ofRealHom A).symm
  have hadj : (A.map Complex.ofReal).adjugate = A.adjugate.map Complex.ofReal :=
    (RingHom.map_adjugate Complex.ofRealHom A).symm
  rw [Matrix.inv_def, Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
    ← Complex.ofReal_inv]
  ext i j; simp [Complex.ofReal_mul]

/-- **Real arithmetic preservation in `PSBFOM-DR` under complex shifts**: when $A$ and the
block Arnoldi/deflation matrices for $A^{-1}$ are real, the deflated restart matrices are real and
their `Complex.ofReal` lifts simultaneously satisfy
$(I - \tau A_{\mathbb{C}}^{-1}) \mathcal{V}_{k, \mathbb{C}}^{\mathrm{new}} =
\mathcal{V}_{k+p, \mathbb{C}}^{\mathrm{new}}
(\begin{bmatrix} I_k \\ 0 \end{bmatrix} -
\tau \widetilde{\mathcal{H}}_{k, \mathbb{C}}^{\mathrm{new}})$
for all complex shifts $\tau \in \mathbb{C}$. -/
theorem psbfom_real_arithmetic_under_complex_shifts {k : ℕ}
    {A : Matrix I I ℝ} {V : Matrix I (Fin m × Fin p) ℝ}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ} {V_next : Matrix I (Fin p) ℝ}
    {H_sub : Matrix (Fin p) (Fin p) ℝ} (hArn : A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin k) ℝ} (hP : P.IsUnitaryCols)
    {S : Matrix (Fin k) (Fin k) ℝ} (hinv : H * P = P * S) :
    let V_new := Matrix.blockAppendCol V V_next * Matrix.blockRestartExt P
    let V_k_new := V * P
    let H_k_new := (Matrix.blockRestartExt P)ᴴ * Matrix.blockExtendHessenberg H H_sub * P
    V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
      (V_new.map Complex.ofReal).IsUnitaryCols ∧
      (V_k_new.map Complex.ofReal).IsUnitaryCols ∧
      ∀ τ : ℂ,
        (1 - τ • (A.map Complex.ofReal)⁻¹) * (V_k_new.map Complex.ofReal) =
          (V_new.map Complex.ofReal) *
            (blockRestartTopProj k p ℂ - τ • H_k_new.map Complex.ofReal) := by
  intro V_new V_k_new H_k_new
  obtain ⟨hVnew, hVk, -, -, hrel, -⟩ := psbfom_deflatedRestart hArn hP hinv
  have hrelC : (A.map Complex.ofReal)⁻¹ * V_k_new.map Complex.ofReal =
      V_new.map Complex.ofReal * H_k_new.map Complex.ofReal := by
    rw [inv_map_ofReal A, map_ofReal_mul, map_ofReal_mul, hrel]
  have htopC :
      V_new.map Complex.ofReal * blockRestartTopProj k p ℂ = V_k_new.map Complex.ofReal := by
    rw [← blockRestartTopProj_map_ofReal, map_ofReal_mul]; congr 1; dsimp only [V_new, V_k_new]
    rw [Matrix.mul_assoc, blockRestartExt_mul_blockRestartTopProj,
      Matrix.blockAppendCol_mul_blockPadTop]
  refine ⟨hVnew, hVk, isUnitaryCols_map_ofReal hVnew, isUnitaryCols_map_ofReal hVk, fun τ ↦ ?_⟩
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, hrelC,
    htopC]

open scoped Matrix.Norms.L2Operator in
/-- **Non-vacuity witness on `Fin 4`**: exhibits a concrete invertible `4 × 4` real matrix `A`,
a small shift `τ` with `‖τ‖ < ‖A‖`, a `3`-step `1`-block Arnoldi decomposition of `A⁻¹`, and a
`1`-dimensional invariant subspace `P` satisfying all `PSBFOM-DR` hypotheses jointly. -/
theorem psbfom_nonvacuity_witness :
    let V : Matrix (Fin 4) (Fin 3 × Fin 1) ℝ :=
      Matrix.of fun i (b, _) ↦ if (i : ℕ) = (b : ℕ) then 1 else 0
    let H : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
      Matrix.diagonal fun (b, _) ↦ ![(1 / 2 : ℝ), 1 / 3, 1 / 5] b
    let V_next : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : ℕ) = 3 then 1 else 0
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      V * H * Vᴴ + V_next * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Matrix.lastBlockProj 3 1 ℝ)ᵀ * Vᴴ +
        V_next * (1 : Matrix (Fin 1) (Fin 1) ℝ) * V_nextᴴ
    let P : Matrix (Fin 3 × Fin 1) (Fin 1) ℝ := Matrix.blockColProj 3 1 2 ℝ
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 5 : ℝ))
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsUnit A ∧ A⁻¹ = B ∧ ‖(1 / 10 : ℝ)‖ < ‖A‖ ∧
        A⁻¹.IsBlockArnoldiDecomp V H V_next 1 ∧ P.IsUnitaryCols ∧ H * P = P * S := by
  intro V H V_next B P S
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [V]
  have hVn : V_next.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext c₁ c₂
    rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases c₁; fin_cases c₂; simp [V_next]
  have hVVn : Vᴴ * V_next = 0 := by
    ext ⟨b, r⟩ c; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases b <;> (fin_cases r; fin_cases c; simp [V, V_next])
  have hVnV : V_nextᴴ * V = 0 := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hVVn
  have hH : H.IsBlockHessenberg := by
    rw [Matrix.isBlockHessenberg_iff]; intro i j r c hij
    have hne : (i, r) ≠ (j, c) := fun h ↦ by
      have := congrArg (fun x : Fin 3 × Fin 1 ↦ (x.1 : ℕ)) h; dsimp at this; omega
    simp [H, Matrix.diagonal_apply_ne _ hne]
  have hBArn : B.IsBlockArnoldiDecomp V H V_next 1 := by
    rw [Matrix.isBlockArnoldiDecomp_iff]; refine ⟨hV, hVn, hVVn, hH, ?_⟩
    have hV1 : Vᴴ * V = 1 := Matrix.isUnitaryCols_iff.mp hV
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (V * H), hV1, Matrix.mul_one,
      Matrix.mul_assoc _ Vᴴ V, hV1, Matrix.mul_one,
      Matrix.mul_assoc _ V_nextᴴ V, hVnV, Matrix.mul_zero, add_zero]
  set B₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1 / 2, 0, 0, 0], ![0, 1 / 3, 0, 0], ![0, 0, 1 / 5, 0], ![0, 0, 1, 1]]
  have hB_eq : B = B₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, B₀, V, H, V_next, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.blockColProj_def, Finset.filter_singleton]
  set A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![2, 0, 0, 0], ![0, 3, 0, 0], ![0, 0, 5, 0], ![0, 0, -5, 1]]
  have hBA : B * A = 1 := by
    rw [hB_eq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (dsimp [B₀, A]; norm_num)
  have hA_unit : IsUnit A := isUnit_iff_exists_inv'.mpr ⟨B, hBA⟩
  have hA_inv : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have hnorm : ‖(1 / 10 : ℝ)‖ < ‖A‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hAe₀ : ‖A.toEuclideanLin e₀‖ = 2 := by
      have hvec : A.toEuclideanLin e₀ = (2 : ℝ) • e₀ := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, A, Matrix.toLpLin_apply]
      rw [hvec, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by norm_num)]
    have hle : 2 ≤ ‖A‖ := by
      have hop := A.l2_opNorm_mulVec e₀
      have hconv :
          ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (A *ᵥ e₀.ofLp)‖ = ‖A.toEuclideanLin e₀‖ := rfl
      rw [hconv, hAe₀, he₀, mul_one] at hop; exact hop
    rw [Real.norm_of_nonneg (by norm_num)]; linarith
  have hP : P.IsUnitaryCols := Matrix.blockColProj_isUnitaryCols 3 1 2 ℝ
  have hHP : H * P = P * S := by
    ext ⟨b, r⟩ c
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases b <;> (fin_cases r; fin_cases c; simp [H, P, S])
  exact ⟨A, hA_unit, hA_inv, hnorm, hA_inv ▸ hBArn, hP, hHP⟩

end PreconditionedBlockFOM

end Papers.arxiv_1405_0707
