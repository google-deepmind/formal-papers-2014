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
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Analysis, Conditioning Bounds, and Fractional Diffusion Verification

Formalization under standard Lean axioms of the rational approximation error decomposition,
inexact-inverse perturbation bounds, minimum singular value conditioning criteria, benchmark
Frobenius error, Riemann–Liouville fractional diffusion PDE/ODE verification, and a joint `6 × 6`
non-vacuity and separation witness for preconditioned and shifted block FOM on matrix exponentials.

## Main declarations

- `Papers.«arxiv-1405.0707».cfApproxSum`, `Papers.«arxiv-1405.0707».cf_total_error_le_frob`,
  `Papers.«arxiv-1405.0707».cf_total_error_le_l2`: Carathéodory–Fejér partial-fraction rational
  approximation sum and total error bounds in Frobenius and Euclidean operator norms.
- `Papers.«arxiv-1405.0707».inexact_Y_sub_eq`, `Papers.«arxiv-1405.0707».inexact_factor_eq`,
  `Papers.«arxiv-1405.0707».inexact_X_sub_linear_eq`,
  `Papers.«arxiv-1405.0707».inexact_X_sub_eq_inv`,
  `Papers.«arxiv-1405.0707».inexact_X_sub_firstOrder_expansion`,
  `Papers.«arxiv-1405.0707».theorem_4_3_l2_opNorm`,
  `Papers.«arxiv-1405.0707».theorem_4_3_frobenius`: non-commutative, non-asymptotic inexact-inverse
  perturbation identities and relative error bounds.
- `Papers.«arxiv-1405.0707».remark_4_3_inv_opNorm_eq_inv_minSingularValue`,
  `Papers.«arxiv-1405.0707».remark_4_3_sufficient_small`: minimum singular value characterization
  of the preconditioned resolvent norm and sufficient smallness criterion.
- `Papers.«arxiv-1405.0707».relFrobeniusError`,
  `Papers.«arxiv-1405.0707».riemannLiouvilleIntegral`,
  `Papers.«arxiv-1405.0707».riemannLiouvilleDerivTwo`,
  `Papers.«arxiv-1405.0707».riemannLiouvilleDerivTwo_cube`,
  `Papers.«arxiv-1405.0707».example_5_3_pde_verification`,
  `Papers.«arxiv-1405.0707».example_5_3_variation_of_constants`,
  `Papers.«arxiv-1405.0707».example_5_3_ode_solution`: relative Frobenius error metric and
  Riemann–Liouville fractional diffusion equation PDE and semidiscrete variation-of-constants
  verification.
- `Papers.«arxiv-1405.0707».joint_witness_fin_six`: explicit concrete non-diagonal `6 × 6`
  (`m = 2`, `p = 2`) witness with complex conjugate shifts simultaneously satisfying all
  hypotheses and conclusions of the block Arnoldi, block FOM/GMRES, Ritz-residual, and
  inexact-inverse perturbation theorems.

## Source correspondence

- `PreFOM-14-5-6.tex`, `arXiv:1405.0707v1`:
  - Section 4.2, Eqs. (4.21)–(4.22): `cfApproxSum`, `cf_total_error_le_frob`,
    `cf_total_error_le_l2`.
  - Section 4.2, Theorem 4.3 & Eqs. (4.23)–(4.26): `inexact_Y_sub_eq`, `inexact_factor_eq`,
    `inexact_X_sub_linear_eq`, `inexact_X_sub_eq_inv`, `inexact_X_sub_firstOrder_expansion`,
    `theorem_4_3_l2_opNorm_cleared`, `theorem_4_3_l2_opNorm`, `theorem_4_3_frobenius_cleared`,
    `theorem_4_3_frobenius`.
  - Section 4.2, Remark 4.2 (identifiers `remark_4_3_*` correspond to compiled Remark 4.2):
    `remark_4_3_inv_opNorm_eq_inv_minSingularValue`, `remark_4_3_sufficient_small`,
    `remark_4_3_sufficient_small_of_ne_zero`.
  - Section 5, Eq. (5.1) & Example 5.3, Eqs. (5.2)–(5.4): `relFrobeniusError`,
    `riemannLiouvilleIntegral`, `riemannLiouvilleDerivTwo`, `riemannLiouvilleDerivTwo_cube`,
    `example_5_3_pde_verification`, `example_5_3_variation_of_constants`,
    `semidiscreteFDESol`, `example_5_3_ode_solution`, `joint_witness_fin_six`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1405_0707

/-! ### 1. Total Rational and Shifted-Solve Error Decomposition -/

section CaratheodoryFejerError

/-- Partial-fraction rational approximation sum
$\omega_0 B + \sum_{i=1}^{\nu} \omega_i (A - \tau_i I)^{-1} B$ for `exp A * B`. -/
noncomputable def cfApproxSum {I : Type*} {ν p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    Matrix I (Fin p) 𝕜 :=
  ω₀ • B + ∑ i : Fin ν, ω i • ((A - τ i • 1)⁻¹ * B)

/-- Definitional expansion of `cfApproxSum`. -/
theorem cfApproxSum_def {I : Type*} {ν p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜]
    (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    cfApproxSum ω₀ ω τ A B = ω₀ • B + ∑ i : Fin ν, ω i • ((A - τ i • 1)⁻¹ * B) := rfl

/-- On zero right-hand side `B = 0`, `cfApproxSum` vanishes. -/
@[simp] theorem cfApproxSum_zero_right {I : Type*} {ν p : ℕ} {𝕜 : Type*} [Fintype I]
    [DecidableEq I] [CommRing 𝕜] (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) :
    cfApproxSum ω₀ ω τ A (0 : Matrix I (Fin p) 𝕜) = 0 := by
  simp [cfApproxSum_def]

/-- With zero weights, `cfApproxSum` vanishes. -/
@[simp] theorem cfApproxSum_zero_weights {I : Type*} {ν p : ℕ} {𝕜 : Type*} [Fintype I]
    [DecidableEq I] [CommRing 𝕜] (τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) :
    cfApproxSum (0 : 𝕜) (0 : Fin ν → 𝕜) τ A B = 0 := by
  simp [cfApproxSum_def]

private lemma cfApproxSum_sub_eq {I : Type*} {ν p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    {X X_tilde : Fin ν → Matrix I (Fin p) 𝕜} {Z_tilde : Matrix I (Fin p) 𝕜}
    (hshift : ∀ i : Fin ν, IsUnit (A - τ i • 1))
    (hX : ∀ i : Fin ν, (A - τ i • 1) * X i = B)
    (hZ : Z_tilde = ω₀ • B + ∑ i : Fin ν, ω i • X_tilde i) :
    cfApproxSum ω₀ ω τ A B - Z_tilde = ∑ i : Fin ν, ω i • (X i - X_tilde i) := by
  have hinv : ∀ i : Fin ν, (A - τ i • 1)⁻¹ * B = X i := fun i ↦ by
    have hdet : IsUnit (A - τ i • 1).det := (A - τ i • 1).isUnit_iff_isUnit_det.mp (hshift i)
    rw [← hX i, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (A - τ i • 1) hdet, Matrix.one_mul]
  rw [cfApproxSum_def, hZ]
  simp_rw [hinv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]

/-- Total rational plus shifted-solve error decomposition in the Frobenius norm. -/
theorem cf_total_error_le_frob {I : Type*} {ν p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    [DecidableEq I] (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    {X X_tilde : Fin ν → Matrix I (Fin p) 𝕜} {Z_tilde : Matrix I (Fin p) 𝕜}
    (hshift : ∀ i : Fin ν, IsUnit (A - τ i • 1))
    (hX : ∀ i : Fin ν, (A - τ i • 1) * X i = B)
    (hZ : Z_tilde = ω₀ • B + ∑ i : Fin ν, ω i • X_tilde i) :
    open scoped Matrix.Norms.Frobenius in
    ‖NormedSpace.exp A * B - Z_tilde‖ ≤
      ‖NormedSpace.exp A * B - cfApproxSum ω₀ ω τ A B‖ +
        ∑ i : Fin ν, ‖ω i‖ * ‖X i - X_tilde i‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [← sub_add_sub_cancel _ (cfApproxSum ω₀ ω τ A B) _,
    cfApproxSum_sub_eq ω₀ ω τ A B hshift hX hZ]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_smul _ _)) _)

/-- Total rational plus shifted-solve error decomposition in the Euclidean operator norm. -/
theorem cf_total_error_le_l2 {I : Type*} {ν p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    [DecidableEq I] (ω₀ : 𝕜) (ω τ : Fin ν → 𝕜) (A : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    {X X_tilde : Fin ν → Matrix I (Fin p) 𝕜} {Z_tilde : Matrix I (Fin p) 𝕜}
    (hshift : ∀ i : Fin ν, IsUnit (A - τ i • 1))
    (hX : ∀ i : Fin ν, (A - τ i • 1) * X i = B)
    (hZ : Z_tilde = ω₀ • B + ∑ i : Fin ν, ω i • X_tilde i) :
    open scoped Matrix.Norms.L2Operator in
    ‖NormedSpace.exp A * B - Z_tilde‖ ≤
      ‖NormedSpace.exp A * B - cfApproxSum ω₀ ω τ A B‖ +
        ∑ i : Fin ν, ‖ω i‖ * ‖X i - X_tilde i‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← sub_add_sub_cancel _ (cfApproxSum ω₀ ω τ A B) _,
    cfApproxSum_sub_eq ω₀ ω τ A B hshift hX hZ]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_smul _ _)) _)

end CaratheodoryFejerError

/-! ### 2. Inexact-Inverse Perturbation Analysis -/

section InexactInverseAlgebra

variable {I : Type*} {p : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜]

/-- Difference of preconditioned right-hand sides `Y_tilde_i - Y_i = τ_i • (X_tilde_i - X_i)`,
valid for all shifts `τ_i` (including `τ_i = 0`) without commutativity assumptions. -/
theorem inexact_Y_sub_eq (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) (τ_i : 𝕜)
    (hRi : IsUnit (1 - τ_i • A⁻¹)) (hRti : IsUnit (1 - τ_i • Ainv_tilde)) :
    let Y_i := (1 - τ_i • A⁻¹)⁻¹ * B
    let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i
    let X_tilde_i := Ainv_tilde * Y_tilde_i
    Y_tilde_i - Y_i = τ_i • (X_tilde_i - X_i) := by
  dsimp only
  set Y_i := (1 - τ_i • A⁻¹)⁻¹ * B; set Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
  have hdet1 : IsUnit (1 - τ_i • A⁻¹).det := (1 - τ_i • A⁻¹).isUnit_iff_isUnit_det.mp hRi
  have hdet2 : IsUnit (1 - τ_i • Ainv_tilde).det :=
    (1 - τ_i • Ainv_tilde).isUnit_iff_isUnit_det.mp hRti
  have hB1 : Y_i - τ_i • (A⁻¹ * Y_i) = B := by
    calc
      Y_i - τ_i • (A⁻¹ * Y_i) = (1 - τ_i • A⁻¹) * Y_i := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = B := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 - τ_i • A⁻¹) hdet1, Matrix.one_mul]
  have hB2 : Y_tilde_i - τ_i • (Ainv_tilde * Y_tilde_i) = B := by
    calc
      Y_tilde_i - τ_i • (Ainv_tilde * Y_tilde_i) = (1 - τ_i • Ainv_tilde) * Y_tilde_i := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = B := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 - τ_i • Ainv_tilde) hdet2,
          Matrix.one_mul]
  rw [smul_sub]
  linear_combination (norm := abel) hB2 - hB1

/-- Exact multiplicative factorization `(1 - τ_i • A⁻¹) * (1 - τ_i • (R_i * F)) =
1 - τ_i • Ainv_tilde`. -/
theorem inexact_factor_eq (A Ainv_tilde : Matrix I I 𝕜) (τ_i : 𝕜)
    (hRi : IsUnit (1 - τ_i • A⁻¹)) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹
    let F := Ainv_tilde - A⁻¹
    (1 - τ_i • A⁻¹) * (1 - τ_i • (R_i * F)) = 1 - τ_i • Ainv_tilde := by
  dsimp only
  have hdet1 : IsUnit (1 - τ_i • A⁻¹).det := (1 - τ_i • A⁻¹).isUnit_iff_isUnit_det.mp hRi
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (1 - τ_i • A⁻¹) hdet1, Matrix.one_mul, smul_sub]
  abel

/-- Non-commutative linear perturbation equation for `X_tilde_i - X_i`, valid for all shifts
`τ_i` without dividing by `τ_i`. -/
theorem inexact_X_sub_linear_eq (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) (τ_i : 𝕜)
    (hRi : IsUnit (1 - τ_i • A⁻¹)) (hRti : IsUnit (1 - τ_i • Ainv_tilde)) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    (1 - τ_i • (R_i * F)) * (X_tilde_i - X_i) = R_i * F * Y_i ∧
      (IsUnit A → (1 - τ_i • (R_i * F)) * (X_tilde_i - X_i) = R_i * F * A * X_i) := by
  dsimp only
  set R_i := (1 - τ_i • A⁻¹)⁻¹; set F := Ainv_tilde - A⁻¹
  set Y_i := R_i * B; set Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
  set X_i := A⁻¹ * Y_i; set X_tilde_i := Ainv_tilde * Y_tilde_i
  have hdet1 : IsUnit (1 - τ_i • A⁻¹).det := (1 - τ_i • A⁻¹).isUnit_iff_isUnit_det.mp hRi
  have hY : Y_tilde_i - Y_i = τ_i • (X_tilde_i - X_i) :=
    inexact_Y_sub_eq A Ainv_tilde B τ_i hRi hRti
  have h1 : (1 - τ_i • A⁻¹) * (X_tilde_i - X_i) = F * Y_tilde_i := by
    have hsplit : X_tilde_i - X_i = A⁻¹ * (Y_tilde_i - Y_i) + F * Y_tilde_i := by
      have hAt : Ainv_tilde = A⁻¹ + F := (add_sub_cancel A⁻¹ Ainv_tilde).symm
      rw [show X_tilde_i = (A⁻¹ + F) * Y_tilde_i by rw [← hAt], Matrix.add_mul, Matrix.mul_sub]
      abel
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    calc
      (X_tilde_i - X_i) - τ_i • (A⁻¹ * (X_tilde_i - X_i))
        = (X_tilde_i - X_i) - A⁻¹ * (τ_i • (X_tilde_i - X_i)) := by rw [Matrix.mul_smul]
      _ = (X_tilde_i - X_i) - A⁻¹ * (Y_tilde_i - Y_i) := by rw [hY]
      _ = F * Y_tilde_i := by rw [hsplit, add_sub_cancel_left]
  have h2 : X_tilde_i - X_i = R_i * F * Y_tilde_i := by
    calc
      X_tilde_i - X_i = R_i * ((1 - τ_i • A⁻¹) * (X_tilde_i - X_i)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 - τ_i • A⁻¹) hdet1, Matrix.one_mul]
      _ = R_i * F * Y_tilde_i := by rw [h1, Matrix.mul_assoc]
  have hmain : (1 - τ_i • (R_i * F)) * (X_tilde_i - X_i) = R_i * F * Y_i := by
    have hYt : Y_tilde_i = Y_i + τ_i • (X_tilde_i - X_i) := by linear_combination (norm := abel) hY
    calc
      (1 - τ_i • (R_i * F)) * (X_tilde_i - X_i)
        = (X_tilde_i - X_i) - τ_i • ((R_i * F) * (X_tilde_i - X_i)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = (R_i * F) * Y_tilde_i - (R_i * F) * (τ_i • (X_tilde_i - X_i)) := by
          rw [h2, Matrix.mul_smul]
      _ = (R_i * F) * (Y_tilde_i - τ_i • (X_tilde_i - X_i)) := (Matrix.mul_sub _ _ _).symm
      _ = R_i * F * Y_i := by rw [hYt, add_sub_cancel_right]
  refine ⟨hmain, fun hA ↦ ?_⟩
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAX : A * X_i = Y_i := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
  rw [hmain, ← hAX, Matrix.mul_assoc (R_i * F) A X_i]

/-- Exact inverse formula for the solution perturbation `X_tilde_i - X_i`. -/
theorem inexact_X_sub_eq_inv (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜) (τ_i : 𝕜)
    (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hEi : IsUnit (1 - τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹)))) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    X_tilde_i - X_i = (1 - τ_i • (R_i * F))⁻¹ * R_i * F * Y_i ∧
      (IsUnit A → X_tilde_i - X_i = (1 - τ_i • (R_i * F))⁻¹ * R_i * F * A * X_i) := by
  extract_lets R_i F Y_i Y_tilde_i X_i X_tilde_i
  have hRti : IsUnit (1 - τ_i • Ainv_tilde) := by
    rw [← inexact_factor_eq A Ainv_tilde τ_i hRi]; exact hRi.mul hEi
  have hdetE : IsUnit (1 - τ_i • (R_i * F)).det :=
    (1 - τ_i • (R_i * F)).isUnit_iff_isUnit_det.mp hEi
  obtain ⟨hlin, _⟩ := inexact_X_sub_linear_eq A Ainv_tilde B τ_i hRi hRti
  have hinv_eq : X_tilde_i - X_i = (1 - τ_i • (R_i * F))⁻¹ * R_i * F * Y_i := by
    calc
      X_tilde_i - X_i = (1 - τ_i • (R_i * F))⁻¹ * ((1 - τ_i • (R_i * F)) * (X_tilde_i - X_i)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 - τ_i • (R_i * F)) hdetE,
          Matrix.one_mul]
      _ = (1 - τ_i • (R_i * F))⁻¹ * (R_i * F * Y_i) := by rw [hlin]
      _ = (1 - τ_i • (R_i * F))⁻¹ * R_i * F * Y_i := by simp only [Matrix.mul_assoc]
  refine ⟨hinv_eq, fun hA ↦ ?_⟩
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAX : A * X_i = Y_i := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
  rw [hinv_eq, ← hAX]; simp only [Matrix.mul_assoc]

/-- Exact first-order plus quadratic-remainder expansion of `X_tilde_i - X_i`. -/
theorem inexact_X_sub_firstOrder_expansion (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    (τ_i : 𝕜) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hEi : IsUnit (1 - τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹)))) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹; let E_i := τ_i • (R_i * F)
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    X_tilde_i - X_i = R_i * F * Y_i + (1 - E_i)⁻¹ * (E_i * (R_i * F * Y_i)) := by
  extract_lets R_i F E_i Y_i Y_tilde_i X_i X_tilde_i
  have hdetE : IsUnit (1 - E_i).det := (1 - E_i).isUnit_iff_isUnit_det.mp hEi
  have hinv_id : 1 + (1 - E_i)⁻¹ * E_i = (1 - E_i)⁻¹ := by
    calc
      1 + (1 - E_i)⁻¹ * E_i = (1 - E_i)⁻¹ * (1 - E_i) + (1 - E_i)⁻¹ * E_i := by
        rw [Matrix.nonsing_inv_mul (1 - E_i) hdetE]
      _ = (1 - E_i)⁻¹ * ((1 - E_i) + E_i) := (Matrix.mul_add _ _ _).symm
      _ = (1 - E_i)⁻¹ := by rw [sub_add_cancel, Matrix.mul_one]
  obtain ⟨hinv_eq, -⟩ := inexact_X_sub_eq_inv A Ainv_tilde B τ_i hRi hEi
  have hinv_eq' : X_tilde_i - X_i = (1 - E_i)⁻¹ * (R_i * F * Y_i) := by
    rw [hinv_eq, Matrix.mul_assoc (L := (1 - E_i)⁻¹), Matrix.mul_assoc (L := (1 - E_i)⁻¹)]
  calc
    X_tilde_i - X_i = (1 - E_i)⁻¹ * (R_i * F * Y_i) := hinv_eq'
    _ = (1 + (1 - E_i)⁻¹ * E_i) * (R_i * F * Y_i) := by rw [hinv_id]
    _ = R_i * F * Y_i + (1 - E_i)⁻¹ * (E_i * (R_i * F * Y_i)) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (1 - E_i)⁻¹ E_i]

end InexactInverseAlgebra

section InexactInverseBounds

open scoped Matrix.Norms.L2Operator

variable {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- Automatic invertibility and resolvent norm bound under `‖τ_i • (R_i * F)‖ < 1`. -/
theorem theorem_4_3_isUnit_and_inv_norm_le (A Ainv_tilde : Matrix I I 𝕜) (τ_i : 𝕜)
    (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hsmall : ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹))‖ < 1) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    IsUnit (1 - τ_i • (R_i * F)) ∧ IsUnit (1 - τ_i • Ainv_tilde) ∧
      ‖(1 - τ_i • (R_i * F))⁻¹‖ ≤ (1 - ‖τ_i • (R_i * F)‖)⁻¹ := by
  dsimp only
  set R_i := (1 - τ_i • A⁻¹)⁻¹
  set F := Ainv_tilde - A⁻¹
  set E_i := τ_i • (R_i * F)
  have hone_le : ‖(1 : Matrix I I 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hprod_lt : ‖(1 : Matrix I I 𝕜)⁻¹‖ * ‖-E_i‖ < 1 := by
    rw [inv_one, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg E_i) hone_le).trans_lt hsmall
  obtain ⟨hunit_add, hinv_le⟩ :=
    Matrix.isUnit_add_and_l2_opNorm_inv_le (isUnit_one : IsUnit (1 : Matrix I I 𝕜)) hprod_lt
  have hEi : IsUnit (1 - E_i) := by rwa [sub_eq_add_neg]
  have hRti : IsUnit (1 - τ_i • Ainv_tilde) := by
    rw [← inexact_factor_eq A Ainv_tilde τ_i hRi]
    exact hRi.mul hEi
  refine ⟨hEi, hRti, ?_⟩
  rw [sub_eq_add_neg]
  refine hinv_le.trans ?_
  rw [inv_one, norm_neg, ← one_div]
  have hden_pos : 0 < 1 - ‖E_i‖ := sub_pos.mpr hsmall
  have hden1_pos : 0 < 1 - ‖(1 : Matrix I I 𝕜)‖ * ‖E_i‖ :=
    sub_pos.mpr ((mul_le_of_le_one_left (norm_nonneg E_i) hone_le).trans_lt hsmall)
  have hnum_le : ‖(1 : Matrix I I 𝕜)‖ / (1 - ‖(1 : Matrix I I 𝕜)‖ * ‖E_i‖) ≤
      1 / (1 - ‖(1 : Matrix I I 𝕜)‖ * ‖E_i‖) :=
    div_le_div_of_nonneg_right hone_le hden1_pos.le
  have hden_le : 1 / (1 - ‖(1 : Matrix I I 𝕜)‖ * ‖E_i‖) ≤ 1 / (1 - ‖E_i‖) :=
    one_div_le_one_div_of_le hden_pos (sub_le_sub_left
      (mul_le_of_le_one_left (norm_nonneg E_i) hone_le) 1)
  exact hnum_le.trans hden_le

/-- Cleared-denominator Euclidean operator-norm bound for inexact inverse perturbation. -/
theorem theorem_4_3_l2_opNorm_cleared (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    (τ_i : 𝕜) (hA : IsUnit A) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hsmall : ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹))‖ < 1) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    (1 - ‖τ_i • (R_i * F)‖) * ‖X_tilde_i - X_i‖ * ‖A⁻¹‖ ≤
      A.l2CondNumber * ‖(1 - τ_i • A⁻¹)⁻¹‖ * ‖F‖ * ‖X_i‖ := by
  extract_lets R_i F Y_i Y_tilde_i X_i X_tilde_i
  set E_i := τ_i • (R_i * F)
  obtain ⟨hEi, -, hinv_le⟩ := theorem_4_3_isUnit_and_inv_norm_le A Ainv_tilde τ_i hRi hsmall
  obtain ⟨-, hX_eq⟩ := inexact_X_sub_eq_inv A Ainv_tilde B τ_i hRi hEi
  have hden_pos : 0 < 1 - ‖E_i‖ := sub_pos.mpr hsmall
  have hnorm_sub : ‖X_tilde_i - X_i‖ ≤ (1 - ‖E_i‖)⁻¹ * ‖R_i‖ * ‖F‖ * ‖A‖ * ‖X_i‖ := by
    rw [hX_eq hA]
    calc
      ‖(1 - E_i)⁻¹ * R_i * F * A * X_i‖
        ≤ ‖(1 - E_i)⁻¹ * R_i * F * A‖ * ‖X_i‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(1 - E_i)⁻¹ * R_i * F‖ * ‖A‖ * ‖X_i‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖(1 - E_i)⁻¹ * R_i‖ * ‖F‖ * ‖A‖ * ‖X_i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖(1 - E_i)⁻¹‖ * ‖R_i‖ * ‖F‖ * ‖A‖ * ‖X_i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (1 - ‖E_i‖)⁻¹ * ‖R_i‖ * ‖F‖ * ‖A‖ * ‖X_i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
            (norm_nonneg _)
  have hcleared1 : (1 - ‖E_i‖) * ‖X_tilde_i - X_i‖ ≤ ‖R_i‖ * ‖F‖ * ‖A‖ * ‖X_i‖ := by
    have hne := hden_pos.ne'
    exact (mul_le_mul_of_nonneg_left hnorm_sub hden_pos.le).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_right hcleared1 (norm_nonneg A⁻¹)).trans_eq ?_
  rw [A.l2CondNumber_def]; ring

private lemma rel_perturbation_of_cleared {normA normAinv normR normF normE normDiff normX : ℝ}
    (h1le : 1 ≤ normA * normAinv) (hAinv_nn : 0 ≤ normAinv)
    (hX_pos : 0 < normX) (hsmall : normE < 1)
    (hcleared : (1 - normE) * normDiff * normAinv ≤ (normA * normAinv) * normR * normF * normX) :
    normDiff / normX ≤ (1 - normE)⁻¹ * ((normA * normAinv) * normR * (normF / normAinv)) := by
  have hAinv_pos : 0 < normAinv := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hAinv_nn, mul_zero] at h1le; linarith
  have hden_pos : 0 < 1 - normE := sub_pos.mpr hsmall
  rw [div_le_iff₀ hX_pos]
  have hle1 : normDiff ≤
      ((normA * normAinv) * normR * normF * normX) / ((1 - normE) * normAinv) :=
    (le_div_iff₀ (mul_pos hden_pos hAinv_pos)).mpr
      ((by ring : normDiff * ((1 - normE) * normAinv) =
        (1 - normE) * normDiff * normAinv).trans_le hcleared)
  refine hle1.trans_eq ?_
  have h1 := hden_pos.ne'; have h2 := hAinv_pos.ne'; field_simp

/-- Relative Euclidean operator-norm perturbation bound for inexact inverse solves. -/
theorem theorem_4_3_l2_opNorm [Nonempty I] (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    (τ_i : 𝕜) (hA : IsUnit A) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hsmall : ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹))‖ < 1)
    (hXi : A⁻¹ * ((1 - τ_i • A⁻¹)⁻¹ * B) ≠ 0) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    ‖X_tilde_i - X_i‖ / ‖X_i‖ ≤
      (1 - ‖τ_i • (R_i * F)‖)⁻¹ * (A.l2CondNumber * ‖(1 - τ_i • A⁻¹)⁻¹‖ * (‖F‖ / ‖A⁻¹‖)) := by
  extract_lets R_i F Y_i Y_tilde_i X_i X_tilde_i
  rw [A.l2CondNumber_def]
  exact rel_perturbation_of_cleared
    (A.l2CondNumber_def ▸ Matrix.one_le_l2CondNumber hA) (norm_nonneg A⁻¹) (norm_pos_iff.mpr hXi)
    hsmall ((A.l2CondNumber_def ▸
      theorem_4_3_l2_opNorm_cleared A Ainv_tilde B τ_i hA hRi hsmall))

private lemma frobenius_norm_sq_eq {r' s' : Type*} [Fintype r'] [Fintype s']
    (Z : Matrix r' s' 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖Z‖ ^ 2 = ∑ j : s', ∑ i : r', ‖Z i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm]
  simp_rw [Real.rpow_two]

private lemma frobenius_norm_mul_le_l2_opNorm {m' n' k' : Type*} [Fintype m'] [Fintype n']
    [Fintype k'] [DecidableEq n'] (M : Matrix m' n' 𝕜) (X : Matrix n' k' 𝕜) :
    @norm (Matrix m' k' 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm (M * X) ≤
      ‖M‖ * @norm (Matrix n' k' 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm X := by
  have hnonneg : 0 ≤ ‖M‖ *
      @norm (Matrix n' k' 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm X :=
    mul_nonneg (norm_nonneg M)
      (@norm_nonneg (Matrix n' k' 𝕜)
        Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup X)
  refine (sq_le_sq₀
    (@norm_nonneg (Matrix m' k' 𝕜)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup (M * X))
    hnonneg).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq (M * X), frobenius_norm_sq_eq X, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace 𝕜 n' := WithLp.toLp 2 (fun i : n' ↦ X i j)
  have hcol : ∑ i : m', ‖(M * X) i j‖ ^ 2 =
      ‖(EuclideanSpace.equiv m' 𝕜).symm (M *ᵥ xj)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hxj : ∑ i : n', ‖X i j‖ ^ 2 = ‖xj‖ ^ 2 := (EuclideanSpace.norm_sq_eq xj).symm
  rw [hcol, hxj, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec xj) 2

/-- Cleared-denominator Frobenius-norm perturbation bound with spectral operator constants. -/
theorem theorem_4_3_frobenius_cleared (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    (τ_i : 𝕜) (hA : IsUnit A) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hsmall : ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹))‖ < 1) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    (1 - ‖τ_i • (R_i * F)‖) *
        @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (X_tilde_i - X_i) * ‖A⁻¹‖ ≤
      A.l2CondNumber * ‖(1 - τ_i • A⁻¹)⁻¹‖ * ‖F‖ *
        @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm X_i := by
  extract_lets R_i F Y_i Y_tilde_i X_i X_tilde_i
  set E_i := τ_i • (R_i * F)
  obtain ⟨hEi, -, hinv_le⟩ := theorem_4_3_isUnit_and_inv_norm_le A Ainv_tilde τ_i hRi hsmall
  obtain ⟨-, hX_eq⟩ := inexact_X_sub_eq_inv A Ainv_tilde B τ_i hRi hEi
  have hden_pos : 0 < 1 - ‖E_i‖ := sub_pos.mpr hsmall
  have hfrob_le := frobenius_norm_mul_le_l2_opNorm ((1 - E_i)⁻¹ * R_i * F * A) X_i
  rw [← hX_eq hA] at hfrob_le
  have hop_le : ‖(1 - E_i)⁻¹ * R_i * F * A‖ ≤ (1 - ‖E_i‖)⁻¹ * ‖R_i‖ * ‖F‖ * ‖A‖ := by
    calc
      ‖(1 - E_i)⁻¹ * R_i * F * A‖
        ≤ ‖(1 - E_i)⁻¹ * R_i * F‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(1 - E_i)⁻¹ * R_i‖ * ‖F‖ * ‖A‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖(1 - E_i)⁻¹‖ * ‖R_i‖ * ‖F‖ * ‖A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (1 - ‖E_i‖)⁻¹ * ‖R_i‖ * ‖F‖ * ‖A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            hinv_le (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hnorm_sub := hfrob_le.trans (mul_le_mul_of_nonneg_right hop_le
    (@norm_nonneg (Matrix I (Fin p) 𝕜)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup X_i))
  have hcleared1 : (1 - ‖E_i‖) *
      @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm (X_tilde_i - X_i) ≤
      ‖R_i‖ * ‖F‖ * ‖A‖ *
        @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm X_i := by
    have hne := hden_pos.ne'
    exact (mul_le_mul_of_nonneg_left hnorm_sub hden_pos.le).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_right hcleared1 (norm_nonneg A⁻¹)).trans_eq ?_
  rw [A.l2CondNumber_def]; ring

/-- Non-asymptotic relative Frobenius-norm perturbation bound with spectral operator constants. -/
theorem theorem_4_3_frobenius [Nonempty I] (A Ainv_tilde : Matrix I I 𝕜) (B : Matrix I (Fin p) 𝕜)
    (τ_i : 𝕜) (hA : IsUnit A) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hsmall : ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * (Ainv_tilde - A⁻¹))‖ < 1)
    (hXi : A⁻¹ * ((1 - τ_i • A⁻¹)⁻¹ * B) ≠ 0) :
    let R_i := (1 - τ_i • A⁻¹)⁻¹; let F := Ainv_tilde - A⁻¹
    let Y_i := R_i * B; let Y_tilde_i := (1 - τ_i • Ainv_tilde)⁻¹ * B
    let X_i := A⁻¹ * Y_i; let X_tilde_i := Ainv_tilde * Y_tilde_i
    @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm (X_tilde_i - X_i) /
        @norm (Matrix I (Fin p) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm X_i ≤
      (1 - ‖τ_i • (R_i * F)‖)⁻¹ * (A.l2CondNumber * ‖(1 - τ_i • A⁻¹)⁻¹‖ * (‖F‖ / ‖A⁻¹‖)) := by
  extract_lets R_i F Y_i Y_tilde_i X_i X_tilde_i
  rw [A.l2CondNumber_def]
  exact rel_perturbation_of_cleared
    (A.l2CondNumber_def ▸ Matrix.one_le_l2CondNumber hA) (norm_nonneg A⁻¹)
    ((@norm_pos_iff (Matrix I (Fin p) 𝕜)
      Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup _).mpr hXi)
    hsmall ((A.l2CondNumber_def ▸
      theorem_4_3_frobenius_cleared A Ainv_tilde B τ_i hA hRi hsmall))

end InexactInverseBounds

/-! ### 3. Minimum Singular Value Resolvent Norm & Sufficient Smallness -/

section Remark43

open scoped Matrix.Norms.L2Operator

/-- On `Fin n` with `[NeZero n]`, if `1 - τ_i • A⁻¹` is invertible, then its minimum singular
value is strictly positive and `‖(1 - τ_i • A⁻¹)⁻¹‖ = ((1 - τ_i • A⁻¹).minSingularValue)⁻¹`. -/
theorem remark_4_3_inv_opNorm_eq_inv_minSingularValue {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (τ_i : 𝕜) (hRi : IsUnit (1 - τ_i • A⁻¹)) :
    0 < (1 - τ_i • A⁻¹).minSingularValue ∧
      ‖(1 - τ_i • A⁻¹)⁻¹‖ = ((1 - τ_i • A⁻¹).minSingularValue)⁻¹ := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact ⟨Matrix.singularValues_pred_pos_of_isUnit hRi,
    Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hRi⟩

/-- Product form of the sufficient smallness criterion: if
`‖τ_i‖ * ‖F‖ < (1 - τ_i • A⁻¹).minSingularValue`, then `‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * F)‖ < 1`. -/
theorem remark_4_3_sufficient_small {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (A F : Matrix (Fin n) (Fin n) 𝕜) (τ_i : 𝕜) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hF : ‖τ_i‖ * ‖F‖ < (1 - τ_i • A⁻¹).minSingularValue) :
    ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * F)‖ < 1 := by
  obtain ⟨hσ_pos, hinv⟩ := remark_4_3_inv_opNorm_eq_inv_minSingularValue A τ_i hRi
  calc
    ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * F)‖
      = ‖τ_i‖ * ‖(1 - τ_i • A⁻¹)⁻¹ * F‖ := norm_smul _ _
    _ ≤ ‖τ_i‖ * (‖(1 - τ_i • A⁻¹)⁻¹‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ((1 - τ_i • A⁻¹).minSingularValue)⁻¹ * (‖τ_i‖ * ‖F‖) := by rw [hinv]; ring
    _ < ((1 - τ_i • A⁻¹).minSingularValue)⁻¹ * (1 - τ_i • A⁻¹).minSingularValue :=
        mul_lt_mul_of_pos_left hF (inv_pos.mpr hσ_pos)
    _ = 1 := inv_mul_cancel₀ hσ_pos.ne'

/-- Division form of the sufficient smallness criterion when `τ_i ≠ 0`. -/
theorem remark_4_3_sufficient_small_of_ne_zero {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (A F : Matrix (Fin n) (Fin n) 𝕜) {τ_i : 𝕜} (hτ : τ_i ≠ 0) (hRi : IsUnit (1 - τ_i • A⁻¹))
    (hF : ‖F‖ < (1 - τ_i • A⁻¹).minSingularValue / ‖τ_i‖) :
    ‖τ_i • ((1 - τ_i • A⁻¹)⁻¹ * F)‖ < 1 :=
  remark_4_3_sufficient_small A F τ_i hRi
    ((lt_div_iff₀' (norm_pos_iff.mpr hτ)).mp hF)

end Remark43

/-! ### 4. Benchmark Error Metric and Fractional Diffusion Verification -/

section BenchmarkAndExample53

open scoped Matrix.Norms.Frobenius in
/-- Relative Frobenius error `‖Z - Z_tilde‖_F / ‖Z‖_F` used in numerical benchmarks. -/
noncomputable def relFrobeniusError {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    (Z Z_tilde : Matrix I (Fin p) 𝕜) : ℝ :=
  ‖Z - Z_tilde‖ / ‖Z‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `relFrobeniusError`. -/
theorem relFrobeniusError_def {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    (Z Z_tilde : Matrix I (Fin p) 𝕜) :
    relFrobeniusError Z Z_tilde = ‖Z - Z_tilde‖ / ‖Z‖ := rfl

/-- The relative Frobenius error of an exact match `Z_tilde = Z` vanishes. -/
@[simp] theorem relFrobeniusError_self {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    (Z : Matrix I (Fin p) 𝕜) : relFrobeniusError Z Z = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [relFrobeniusError_def]

/-- `relFrobeniusError` is unconditionally nonnegative. -/
theorem relFrobeniusError_nonneg {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    (Z Z_tilde : Matrix I (Fin p) 𝕜) : 0 ≤ relFrobeniusError Z Z_tilde := by
  open scoped Matrix.Norms.Frobenius in
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For `Z ≠ 0`, `relFrobeniusError Z Z_tilde = 0` if and only if `Z = Z_tilde`. -/
theorem relFrobeniusError_eq_zero_iff {I : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype I]
    {Z : Matrix I (Fin p) 𝕜} (hZ : Z ≠ 0) (Z_tilde : Matrix I (Fin p) 𝕜) :
    relFrobeniusError Z Z_tilde = 0 ↔ Z = Z_tilde := by
  open scoped Matrix.Norms.Frobenius in
  rw [relFrobeniusError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hZ), Or.inl⟩

/-- Left Riemann–Liouville fractional integral of order $\alpha$ on $(0, \infty)$:
${}_0 I_x^\alpha f(x) = \Gamma(\alpha)^{-1} \int_0^x (x - s)^{\alpha - 1} f(s) \, \mathrm{d}s$. -/
noncomputable def riemannLiouvilleIntegral (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in (0 : ℝ)..x, (x - s) ^ (α - 1) * f s

/-- Left Riemann–Liouville fractional derivative of order $\beta \in (1, 2)$:
${}_0 D_x^\beta f(x) = \frac{\mathrm{d}^2}{\mathrm{d}x^2} \bigl({}_0 I_x^{2 - \beta} f\bigr)(x)$. -/
noncomputable def riemannLiouvilleDerivTwo (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (riemannLiouvilleIntegral (2 - β) f)) x

private lemma riemannLiouvilleIntegral_cube {β a : ℝ} (hβ2 : β < 2) (ha : 0 < a) :
    riemannLiouvilleIntegral (2 - β) (fun s ↦ s ^ 3) a =
      (Real.Gamma 4 / Real.Gamma (6 - β)) * a ^ (5 - β) := by
  have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 4) (t := ((2 - β : ℝ) : ℂ))
    (by norm_num) (by rw [Complex.ofReal_re]; linarith)
  have haddC : (4 : ℂ) + ((2 - β : ℝ) : ℂ) = ((6 - β : ℝ) : ℂ) := by push_cast; ring
  have h2 := Complex.betaIntegral_scaled 4 ((2 - β : ℝ) : ℂ) ha
  have hint :
      ∫ s in (0 : ℝ)..a, (s : ℂ) ^ ((4 : ℂ) - 1) * ((a : ℂ) - s) ^ (((2 - β : ℝ) : ℂ) - 1) =
        ((∫ s in (0 : ℝ)..a, (a - s) ^ ((2 - β) - 1) * s ^ 3 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_of_le ha.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs1 : (s : ℂ) ^ ((4 : ℂ) - 1) = ((s ^ 3 : ℝ) : ℂ) := by
      rw [show (4 : ℂ) - 1 = (3 : ℕ) by norm_num, Complex.cpow_natCast, Complex.ofReal_pow]
    have hs2 : ((a : ℂ) - s) ^ (((2 - β : ℝ) : ℂ) - 1) =
        (((a - s) ^ ((2 - β) - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub,
        show ((2 - β : ℝ) : ℂ) - 1 = (((2 - β) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (sub_nonneg.mpr hs.2)]
    rw [hs1, hs2, ← Complex.ofReal_mul, mul_comm]
  have hrhs2 : (a : ℂ) ^ ((4 : ℂ) + ((2 - β : ℝ) : ℂ) - 1) = ((a ^ (5 - β) : ℝ) : ℂ) := by
    rw [show (4 : ℂ) + ((2 - β : ℝ) : ℂ) - 1 = ((5 - β : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ha.le]
  have hg6 : Real.Gamma (6 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbeta : Complex.betaIntegral 4 ((2 - β : ℝ) : ℂ) =
      ((Real.Gamma 4 * Real.Gamma (2 - β) / Real.Gamma (6 - β) : ℝ) : ℂ) := by
    rw [haddC] at h1
    rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, h1,
      mul_div_cancel_left₀ _ (by rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr hg6)]
  rw [hint, hrhs2, hbeta, ← Complex.ofReal_mul, Complex.ofReal_inj] at h2
  rw [riemannLiouvilleIntegral, h2]
  field_simp

/-- Left Riemann–Liouville fractional derivative of order $\beta < 2$ of $x \mapsto x^3$
on $(0, \infty)$: ${}_0 D_x^\beta (x^3) = \frac{\Gamma(4)}{\Gamma(4-\beta)} x^{3-\beta}$. -/
theorem riemannLiouvilleDerivTwo_cube {β x : ℝ} (hβ2 : β < 2) (hx0 : 0 < x) :
    riemannLiouvilleDerivTwo β (fun s ↦ s ^ 3) x =
      (Real.Gamma 4 / Real.Gamma (4 - β)) * x ^ (3 - β) := by
  have hd1 : ∀ a : ℝ, 0 < a →
      HasDerivAt (riemannLiouvilleIntegral (2 - β) (fun s ↦ s ^ 3))
        ((Real.Gamma 4 / Real.Gamma (5 - β)) * a ^ (4 - β)) a := by
    intro a ha
    have hev : riemannLiouvilleIntegral (2 - β) (fun s ↦ s ^ 3) =ᶠ[nhds a]
        fun y ↦ (Real.Gamma 4 / Real.Gamma (6 - β)) * y ^ (5 - β) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha) fun y hy ↦
        riemannLiouvilleIntegral_cube hβ2 hy
    have hpow := (Real.hasDerivAt_rpow_const (p := 5 - β) (Or.inl ha.ne')).const_mul
      (Real.Gamma 4 / Real.Gamma (6 - β))
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    have h5 : (5 : ℝ) - β ≠ 0 := by linarith
    rw [show (6 : ℝ) - β = (5 - β) + 1 by ring, Real.Gamma_add_one h5,
      show (5 : ℝ) - β - 1 = 4 - β by ring]
    field_simp
  have hev2 : deriv (riemannLiouvilleIntegral (2 - β) (fun s ↦ s ^ 3)) =ᶠ[nhds x]
      fun y ↦ (Real.Gamma 4 / Real.Gamma (5 - β)) * y ^ (4 - β) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx0) fun y hy ↦ (hd1 y hy).deriv
  have hpow2 := (Real.hasDerivAt_rpow_const (p := 4 - β) (Or.inl hx0.ne')).const_mul
    (Real.Gamma 4 / Real.Gamma (5 - β))
  have hd2 := hpow2.congr_of_eventuallyEq hev2
  rw [riemannLiouvilleDerivTwo, hd2.deriv]
  have h4 : (4 : ℝ) - β ≠ 0 := by linarith
  rw [show (5 : ℝ) - β = (4 - β) + 1 by ring, Real.Gamma_add_one h4,
    show (4 : ℝ) - β - 1 = 3 - β by ring]
  field_simp

/-- Exact analytical solution verification for the fractional diffusion initial-boundary value
problem with $u(x,t) = e^{-t} x^3$, $d(x) = \frac{\Gamma(4-\beta)}{6} x^{1+\beta}$,
$q(x,t) = -(1+x)e^{-t}x^3$, and Riemann–Liouville fractional derivative
$\frac{\partial^\beta}{\partial x^\beta}(e^{-t} x^3) =
e^{-t} \frac{\Gamma(4)}{\Gamma(4-\beta)} x^{3-\beta}$ on $x \in (0, 1)$, $\beta \in (1, 2)$. -/
theorem example_5_3_pde_verification {β x : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hx0 : 0 < x)
    (hx1 : x < 1) (t : ℝ) :
    let d : ℝ → ℝ := fun y ↦ Real.Gamma (4 - β) / 6 * y ^ (1 + β)
    let q : ℝ → ℝ → ℝ := fun y s ↦ -(1 + y) * Real.exp (-s) * y ^ 3
    HasDerivAt (fun s ↦ Real.exp (-s) * x ^ 3)
        (d x * (Real.exp (-t) * riemannLiouvilleDerivTwo β (fun s ↦ s ^ 3) x) + q x t) t ∧
      Real.exp (-t) * (0 : ℝ) ^ 3 = 0 ∧
      Real.exp (-t) * (1 : ℝ) ^ 3 = Real.exp (-t) ∧
      Real.exp (-(0 : ℝ)) * x ^ 3 = x ^ 3 ∧
      0 < d x ∧ d x < Real.Gamma (4 - β) / 6 := by
  dsimp only
  rw [riemannLiouvilleDerivTwo_cube hβ2 hx0]
  have hgamma4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]; norm_num
  have hg4b_pos : 0 < Real.Gamma (4 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hrpow : x ^ (1 + β) * x ^ (3 - β) = x ^ 4 := by
    rw [← Real.rpow_add hx0, show (1 + β) + (3 - β) = (4 : ℕ) by ring, Real.rpow_natCast]
  have hrhs :
      (Real.Gamma (4 - β) / 6 * x ^ (1 + β)) *
          (Real.exp (-t) * ((Real.Gamma 4 / Real.Gamma (4 - β)) * x ^ (3 - β))) +
        -(1 + x) * Real.exp (-t) * x ^ 3 = -Real.exp (-t) * x ^ 3 := by
    have h6 : (Real.Gamma (4 - β) / 6) * (Real.Gamma 4 / Real.Gamma (4 - β)) = 1 := by
      rw [hgamma4, div_mul_div_cancel₀ (by norm_num : (6 : ℝ) ≠ 0), div_self hg4b_pos.ne']
    calc
      (Real.Gamma (4 - β) / 6 * x ^ (1 + β)) *
          (Real.exp (-t) * ((Real.Gamma 4 / Real.Gamma (4 - β)) * x ^ (3 - β))) +
        -(1 + x) * Real.exp (-t) * x ^ 3
        = ((Real.Gamma (4 - β) / 6) * (Real.Gamma 4 / Real.Gamma (4 - β))) * Real.exp (-t) *
            (x ^ (1 + β) * x ^ (3 - β)) - (1 + x) * Real.exp (-t) * x ^ 3 := by ring
      _ = 1 * Real.exp (-t) * x ^ 4 - (1 + x) * Real.exp (-t) * x ^ 3 := by rw [h6, hrpow]
      _ = -Real.exp (-t) * x ^ 3 := by ring
  have hderiv : HasDerivAt (fun s ↦ Real.exp (-s) * x ^ 3) (-Real.exp (-t) * x ^ 3) t := by
    simpa [mul_comm, mul_assoc] using ((hasDerivAt_id t).neg.exp).mul_const (x ^ 3)
  have hd_pos : 0 < Real.Gamma (4 - β) / 6 * x ^ (1 + β) :=
    mul_pos (div_pos hg4b_pos (by norm_num)) (Real.rpow_pos_of_pos hx0 _)
  have hd_lt : Real.Gamma (4 - β) / 6 * x ^ (1 + β) < Real.Gamma (4 - β) / 6 := by
    simpa using mul_lt_mul_of_pos_left
      (Real.rpow_lt_one hx0.le hx1 (by linarith : 0 < 1 + β)) (div_pos hg4b_pos (by norm_num))
  refine ⟨hrhs ▸ hderiv, by simp, by simp, by simp, hd_pos, hd_lt⟩

open scoped Matrix.Norms.L2Operator in
/-- Variation-of-constants integral identity for the semidiscrete fractional diffusion ODE
$\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = A \mathbf{u}(t) + e^{-t} \widetilde{\mathbf{b}}$. -/
theorem example_5_3_variation_of_constants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA1 : IsUnit (A + 1)) (u₀ b_tilde : Matrix (Fin n) (Fin 1) ℝ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde) =
      (NormedSpace.exp (t • A) - Real.exp (-t) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        ((A + 1)⁻¹ * b_tilde)) ∧
      (NormedSpace.exp (t • A) * u₀ +
        ∫ τ in (0 : ℝ)..t, Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde) =
      NormedSpace.exp (t • A) * (u₀ + (A + 1)⁻¹ * b_tilde) -
        Real.exp (-t) • ((A + 1)⁻¹ * b_tilde)) := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  set v : Matrix (Fin n) (Fin 1) ℝ := (A + 1)⁻¹ * b_tilde
  have hdet : IsUnit (A + 1).det := (A + 1).isUnit_iff_isUnit_det.mp hA1
  have hAv : v + A * v = b_tilde := by
    calc
      v + A * v = (A + 1) * v := by rw [Matrix.add_mul, Matrix.one_mul]; abel
      _ = b_tilde := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (A + 1) hdet, Matrix.one_mul]
  let mulV : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin 1) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M * v
        map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ v
        map_smul' := fun r M ↦ Matrix.smul_mul r M v }
      ‖v‖ (fun M ↦ (Matrix.l2_opNorm_mul M v).trans_eq (mul_comm _ _))
  let g : ℝ → Matrix (Fin n) (Fin 1) ℝ :=
    fun τ ↦ -(Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * v))
  have hg : ∀ τ : ℝ,
      HasDerivAt g (Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde)) τ := by
    intro τ
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-τ) * (-1)) τ :=
      (hasDerivAt_id τ).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A))
        ((-1 : ℝ) • (NormedSpace.exp ((t - τ) • A) * A)) τ := by
      have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1 : ℝ) τ := by
        simpa [sub_eq_add_neg, add_comm] using
          ((hasDerivAt_id τ).const_mul (-1 : ℝ)).const_add t
      exact (_root_.hasDerivAt_exp_smul_const A (t - τ)).scomp τ hsub
    have h3 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) * v)
        (mulV ((-1 : ℝ) • (NormedSpace.exp ((t - τ) • A) * A))) τ :=
      mulV.hasFDerivAt.comp_hasDerivAt τ h2
    refine (h1.smul h3).neg.congr_deriv ?_
    have hmulV_val : mulV ((-1 : ℝ) • (NormedSpace.exp ((t - τ) • A) * A)) =
        -(NormedSpace.exp ((t - τ) • A) * (A * v)) := by
      change ((-1 : ℝ) • (NormedSpace.exp ((t - τ) • A) * A)) * v =
        -(NormedSpace.exp ((t - τ) • A) * (A * v))
      simp [Matrix.mul_assoc]
    rw [hmulV_val]
    calc
      -(Real.exp (-τ) • -(NormedSpace.exp ((t - τ) • A) * (A * v)) +
          (Real.exp (-τ) * (-1)) • (NormedSpace.exp ((t - τ) • A) * v))
        = Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * v) +
            Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * (A * v)) := by
          simp only [mul_neg_one, neg_smul, smul_neg, neg_add_rev, neg_neg]
      _ = Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * (v + A * v)) := by
          rw [← smul_add, ← Matrix.mul_add]
      _ = Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde) := by rw [hAv]
  have hcont : Continuous
      (fun τ : ℝ ↦ Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde)) := by
    refine Continuous.smul (Real.continuous_exp.comp continuous_neg) ?_
    let mulB : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin 1) ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M * b_tilde
          map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ b_tilde
          map_smul' := fun r M ↦ Matrix.smul_mul r M b_tilde }
        ‖b_tilde‖ (fun M ↦ (Matrix.l2_opNorm_mul M b_tilde).trans_eq (mul_comm _ _))
    exact mulB.continuous.comp
      (NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hg τ) (hcont.intervalIntegrable 0 t)
  have hint_eq :
      ∫ τ in (0 : ℝ)..t,
          Real.exp (-τ) • (NormedSpace.exp ((t - τ) • A) * b_tilde) =
        (NormedSpace.exp (t • A) -
          Real.exp (-t) • (1 : Matrix (Fin n) (Fin n) ℝ)) * v := by
    rw [hint]
    simp only [g, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, neg_zero,
      Real.exp_zero, one_smul, sub_zero, Matrix.sub_mul, Matrix.smul_mul]
    abel
  refine ⟨hint_eq, ?_⟩
  rw [hint_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add]; abel

open scoped Matrix.Norms.L2Operator in
/-- Closed-form solution of the semidiscrete fractional diffusion initial value problem. -/
noncomputable def semidiscreteFDESol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ b_tilde : Matrix (Fin n) (Fin 1) ℝ) (t : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  NormedSpace.exp (t • A) * (u₀ + (A + 1)⁻¹ * b_tilde) -
    Real.exp (-t) • ((A + 1)⁻¹ * b_tilde)

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `semidiscreteFDESol`. -/
theorem semidiscreteFDESol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ b_tilde : Matrix (Fin n) (Fin 1) ℝ) (t : ℝ) :
    semidiscreteFDESol A u₀ b_tilde t =
      NormedSpace.exp (t • A) * (u₀ + (A + 1)⁻¹ * b_tilde) -
        Real.exp (-t) • ((A + 1)⁻¹ * b_tilde) := rfl

open scoped Matrix.Norms.L2Operator in
/-- Initial value and ODE verification for `semidiscreteFDESol`. -/
theorem example_5_3_ode_solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : IsUnit (A + 1))
    (u₀ b_tilde : Matrix (Fin n) (Fin 1) ℝ) :
    semidiscreteFDESol A u₀ b_tilde 0 = u₀ ∧
      ∀ t : ℝ, HasDerivAt (semidiscreteFDESol A u₀ b_tilde)
        (A * semidiscreteFDESol A u₀ b_tilde t + Real.exp (-t) • b_tilde) t := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  set v : Matrix (Fin n) (Fin 1) ℝ := (A + 1)⁻¹ * b_tilde
  have hdet : IsUnit (A + 1).det := (A + 1).isUnit_iff_isUnit_det.mp hA1
  have hAv : A * v + v = b_tilde := by
    calc
      A * v + v = (A + 1) * v := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = b_tilde := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (A + 1) hdet, Matrix.one_mul]
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [semidiscreteFDESol_def]
  · let mulW : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin 1) ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M * (u₀ + v)
          map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ (u₀ + v)
          map_smul' := fun r M ↦ Matrix.smul_mul r M (u₀ + v) }
        ‖u₀ + v‖ (fun M ↦ (Matrix.l2_opNorm_mul M (u₀ + v)).trans_eq (mul_comm _ _))
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * (u₀ + v))
        (mulW (A * NormedSpace.exp (t • A))) t :=
      mulW.hasFDerivAt.comp_hasDerivAt t (_root_.hasDerivAt_exp_smul_const' A t)
    have hrem : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • v) ((-Real.exp (-t)) • v) t :=
      ((hasDerivAt_id t).neg.exp.congr_deriv (mul_neg_one _)).smul_const v
    have hsub := hexp.sub hrem
    refine hsub.congr_deriv ?_
    have hmulW_val : mulW (A * NormedSpace.exp (t • A)) =
        A * NormedSpace.exp (t • A) * (u₀ + v) := rfl
    rw [hmulW_val, semidiscreteFDESol_def]
    calc
      A * NormedSpace.exp (t • A) * (u₀ + v) - (-Real.exp (-t)) • v
        = A * (NormedSpace.exp (t • A) * (u₀ + v) - Real.exp (-t) • v) +
            Real.exp (-t) • (A * v + v) := by
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
            smul_add, neg_smul, sub_neg_eq_add,
            Matrix.mul_assoc (L := A) (M := NormedSpace.exp (t • A)) (N := u₀),
            Matrix.mul_assoc (L := A) (M := NormedSpace.exp (t • A)) (N := v)]
          abel
      _ = A * (NormedSpace.exp (t • A) * (u₀ + v) - Real.exp (-t) • v) +
            Real.exp (-t) • b_tilde := by rw [hAv]

end BenchmarkAndExample53

/-! ### 5. Joint `6 × 6` Intended-Domain Non-Vacuity and Separation Witness -/

section JointSixWitness

private lemma inv_mul_eq_zero {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : IsUnit U)
    {X : Matrix (Fin m) (Fin n) ℝ} (h : U⁻¹ * X = 0) : X = 0 := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  rw [← Matrix.one_mul X, ← Matrix.mul_nonsing_inv U hdet, Matrix.mul_assoc, h, Matrix.mul_zero]

private def mat2x2DiagBlocks (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun x y ↦
    if x.2 = 0 ∧ y.2 = 0 then
      (if x.1 = 0 then (if y.1 = 0 then a₀ else b₀) else if y.1 = 0 then c₀ else d₀)
    else if x.2 = 1 ∧ y.2 = 1 then
      (if x.1 = 0 then (if y.1 = 0 then a₁ else b₁) else if y.1 = 0 then c₁ else d₁)
    else 0

private def mat2x2ColBlocks (u₀ v₀ u₁ v₁ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun x c ↦
    if x.2 = 0 ∧ c = 0 then (if x.1 = 0 then u₀ else v₀)
    else if x.2 = 1 ∧ c = 1 then (if x.1 = 0 then u₁ else v₁)
    else 0

private def witnessSixB₀ : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0],
              ![0, 1, 0, 5, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1]]

private noncomputable def witnessSixA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![1 / 2, 0, 0, 0, 0, 0], ![0, -1 / 2, 0, 0, 0, 0], ![-1 / 6, 0, 1 / 3, 0, 0, 0],
              ![0, 1 / 10, 0, 1 / 5, 0, 0], ![1 / 6, 0, -1 / 3, 0, 1, 0],
              ![0, -1 / 10, 0, -1 / 5, 0, 1]]

private noncomputable def witnessSixAPlusOneInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![2 / 3, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![1 / 12, 0, 3 / 4, 0, 0, 0],
              ![0, -1 / 6, 0, 5 / 6, 0, 0], ![-1 / 24, 0, 1 / 8, 0, 1 / 2, 0],
              ![0, 1 / 12, 0, 1 / 12, 0, 1 / 2]]

private def witnessSixV : Matrix (Fin 6) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i x ↦ if (i : ℕ) = 2 * (x.1 : ℕ) + (x.2 : ℕ) then 1 else 0

private def witnessSixVNext : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if (i : ℕ) = 4 + (r : ℕ) then 1 else 0

private def witnessSixH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  mat2x2DiagBlocks 2 0 1 3 (-2) 0 1 5

private noncomputable def witnessSixP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  mat2x2DiagBlocks 1 0 (-1) 1 1 0 (-1 / 7) 1

private noncomputable def witnessSixPInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  mat2x2DiagBlocks 1 0 1 1 1 0 (1 / 7) 1

private def witnessSixMu : Fin 2 × Fin 2 → ℝ := fun x ↦
  if x = (0, 0) then 2 else if x = (0, 1) then -2 else if x = (1, 0) then 3 else 5

private noncomputable def witnessSixM₁Inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  mat2x2DiagBlocks 2 0 2 4 (2 / 3) 0 (-2 / 3) (-4)

private noncomputable def witnessSixM₂Inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  mat2x2DiagBlocks (4 / 3) 0 (4 / 15) (8 / 5) (4 / 5) 0 (4 / 15) (8 / 3)

private noncomputable def witnessSixZgmres₁ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  mat2x2ColBlocks (16 / 9) (8 / 9) (48 / 73) (-24 / 73)

private noncomputable def witnessSixZgmres₂ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  mat2x2ColBlocks (1248 / 937) (240 / 937) (800 / 1001) (240 / 1001)

private noncomputable def witnessSixW₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (![1 / 15, -1 / 5] : Fin 2 → ℝ)

private lemma witnessSix_inv_and_arnoldi :
    IsUnit witnessSixA ∧ witnessSixA⁻¹ = witnessSixB₀ ∧ IsUnit (witnessSixA + 1) ∧
      witnessSixB₀.IsBlockArnoldiDecomp witnessSixV witnessSixH witnessSixVNext 1 ∧
      witnessSixH = witnessSixP * Matrix.diagonal witnessSixMu * witnessSixP⁻¹ ∧
      IsUnit witnessSixP := by
  have hBA : witnessSixB₀ * witnessSixA = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (dsimp [witnessSixB₀, witnessSixA]; norm_num)
  have hA_unit : IsUnit witnessSixA := isUnit_iff_exists_inv'.mpr ⟨witnessSixB₀, hBA⟩
  have hA_inv : witnessSixA⁻¹ = witnessSixB₀ := Matrix.inv_eq_left_inv hBA
  have hA1_mul : (witnessSixA + 1) * witnessSixAPlusOneInv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (dsimp [witnessSixA, witnessSixAPlusOneInv]; norm_num)
  have hA1_unit : IsUnit (witnessSixA + 1) :=
    isUnit_iff_exists_inv.mpr ⟨witnessSixAPlusOneInv, hA1_mul⟩
  have hV : witnessSixV.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [witnessSixV]
  have hVn : witnessSixVNext.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [witnessSixVNext]
  have hVVn : witnessSixVᴴ * witnessSixVNext = 0 := by
    ext ⟨b, r⟩ c; rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases b <;> fin_cases r <;> fin_cases c <;> simp [witnessSixV, witnessSixVNext]
  have hH : witnessSixH.IsBlockHessenberg := fun _ _ _ _ hij ↦ by omega
  have hArn : witnessSixB₀.IsBlockArnoldiDecomp witnessSixV witnessSixH witnessSixVNext 1 := by
    refine ⟨hV, hVn, hVVn, hH, ?_⟩
    ext i ⟨b, r⟩
    rw [Matrix.mul_one, Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_two]
    fin_cases i <;> fin_cases b <;> fin_cases r <;>
      simp [witnessSixB₀, witnessSixV, witnessSixH, mat2x2DiagBlocks, witnessSixVNext]
  have hPP : witnessSixP * witnessSixPInv = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    (fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [witnessSixP, witnessSixPInv, mat2x2DiagBlocks]); norm_num
  have hP_unit : IsUnit witnessSixP := isUnit_iff_exists_inv.mpr ⟨witnessSixPInv, hPP⟩
  have hP_inv : witnessSixP⁻¹ = witnessSixPInv := Matrix.inv_eq_right_inv hPP
  have hSpec : witnessSixH = witnessSixP * Matrix.diagonal witnessSixMu * witnessSixP⁻¹ := by
    rw [hP_inv]; ext ⟨i, r⟩ ⟨j, c⟩
    (fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [witnessSixH, witnessSixP, witnessSixPInv, mat2x2DiagBlocks, witnessSixMu,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]) <;>
      norm_num
  exact ⟨hA_unit, hA_inv, hA1_unit, hArn, hSpec, hP_unit⟩

private lemma witnessSix_mext_apply (τ : ℝ) (b : Fin 3) (r j c : Fin 2) :
    Matrix.blockEyePad 2 2 ℝ (b, r) (j, c) -
        τ * Matrix.blockExtendHessenberg witnessSixH 1 (b, r) (j, c) =
      if r = c then
        if (b : ℕ) = (j : ℕ) then
          1 - τ * (if j = 0 then (if r = 0 then 2 else -2) else if r = 0 then 3 else 5)
        else if (b : ℕ) = (j : ℕ) + 1 then -τ else 0
      else 0 := by
  rw [Matrix.blockEyePad_def, Matrix.blockExtendHessenberg_def]
  rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · simp only [Matrix.add_apply, Matrix.blockPadTop_apply_castSucc,
      Matrix.blockPadBottom_apply_castSucc, add_zero]
    fin_cases b' <;> fin_cases r <;> fin_cases j <;> fin_cases c <;>
      simp [witnessSixH, mat2x2DiagBlocks]
  · simp only [Matrix.add_apply, Matrix.blockPadTop_apply_last,
      Matrix.blockPadBottom_apply_last, zero_add]
    fin_cases r <;> fin_cases j <;> fin_cases c <;> simp [Matrix.mul_apply, Matrix.one_apply]

private lemma witnessSix_gmres_ls₁ :
    (Matrix.blockEyePad 2 2 ℝ -
        (1 / 4 : ℝ) • Matrix.blockExtendHessenberg witnessSixH 1).IsMatrixLeastSquaresSol
      (Matrix.firstBlockProj 3 2 ℝ) witnessSixZgmres₁ := by
  rw [Matrix.isMatrixLeastSquaresSol_iff_normal_eq]; ext ⟨i, r⟩ c
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    star_trivial, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, witnessSix_mext_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [witnessSixZgmres₁, mat2x2ColBlocks] <;> norm_num

private lemma witnessSix_gmres_ls₂ :
    (Matrix.blockEyePad 2 2 ℝ -
        (1 / 8 : ℝ) • Matrix.blockExtendHessenberg witnessSixH 1).IsMatrixLeastSquaresSol
      (Matrix.firstBlockProj 3 2 ℝ) witnessSixZgmres₂ := by
  rw [Matrix.isMatrixLeastSquaresSol_iff_normal_eq]; ext ⟨i, r⟩ c
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    star_trivial, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, witnessSix_mext_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [witnessSixZgmres₂, mat2x2ColBlocks] <;> norm_num

private lemma witnessSix_fom_gmres_and_restart :
    let τ₁ : ℝ := 1 / 4
    let τ₂ : ℝ := 1 / 8
    let H_sub : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M_ext₁ := Matrix.blockEyePad 2 2 ℝ - τ₁ • Matrix.blockExtendHessenberg witnessSixH H_sub
    let M_ext₂ := Matrix.blockEyePad 2 2 ℝ - τ₂ • Matrix.blockExtendHessenberg witnessSixH H_sub
    let Z_fom₁ := (1 - τ₁ • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ
    let Z_fom₂ := (1 - τ₂ • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ
    let G₁ := Matrix.firstBlockProj 3 2 ℝ - M_ext₁ * Z_fom₁
    let P_k : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.blockColProj 2 2 1 ℝ
    let S_k : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![3, 5] : Fin 2 → ℝ)
    IsUnit (1 - τ₁ • witnessSixH) ∧
      IsUnit (1 - τ₂ • witnessSixH) ∧
      (1 - τ₁ • witnessSixH)⁻¹ = witnessSixM₁Inv ∧
      Matrix.firstBlockProj 3 2 ℝ - M_ext₂ * Z_fom₂ = G₁ * witnessSixW₂ ∧
      P_k.IsUnitaryCols ∧ witnessSixH * P_k = P_k * S_k := by
  dsimp only
  set τ₁ : ℝ := 1 / 4; set τ₂ : ℝ := 1 / 8; set H_sub : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hM₁_mul : (1 - τ₁ • witnessSixH) * witnessSixM₁Inv = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [witnessSixH, witnessSixM₁Inv, mat2x2DiagBlocks, τ₁] <;> norm_num
  have hM₁_unit : IsUnit (1 - τ₁ • witnessSixH) :=
    isUnit_iff_exists_inv.mpr ⟨witnessSixM₁Inv, hM₁_mul⟩
  have hM₁_inv : (1 - τ₁ • witnessSixH)⁻¹ = witnessSixM₁Inv := Matrix.inv_eq_right_inv hM₁_mul
  have hM₂_mul : (1 - τ₂ • witnessSixH) * witnessSixM₂Inv = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [witnessSixH, witnessSixM₂Inv, mat2x2DiagBlocks, τ₂] <;> norm_num
  have hM₂_unit : IsUnit (1 - τ₂ • witnessSixH) :=
    isUnit_iff_exists_inv.mpr ⟨witnessSixM₂Inv, hM₂_mul⟩
  have hCollin :
      Matrix.firstBlockProj 3 2 ℝ -
          (Matrix.blockEyePad 2 2 ℝ - τ₂ • Matrix.blockExtendHessenberg witnessSixH H_sub) *
            ((1 - τ₂ • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ) =
        (Matrix.firstBlockProj 3 2 ℝ -
          (Matrix.blockEyePad 2 2 ℝ - τ₁ • Matrix.blockExtendHessenberg witnessSixH H_sub) *
            ((1 - τ₁ • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ)) * witnessSixW₂ := by
    rw [hM₁_inv, Matrix.inv_eq_right_inv hM₂_mul,
      Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def,
      Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def]
    ext ⟨b, r⟩ c
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · have h1 : ∀ c' : Fin 2,
          (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - τ₁ • witnessSixH) *
            (witnessSixM₁Inv * Matrix.firstBlockProj 2 2 ℝ)) (b', r) c' =
            Matrix.firstBlockProj 2 2 ℝ (b', r) c' := fun c' ↦ by
        rw [← Matrix.mul_assoc, hM₁_mul, Matrix.one_mul]
      have h2 :
          (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - τ₂ • witnessSixH) *
            (witnessSixM₂Inv * Matrix.firstBlockProj 2 2 ℝ)) (b', r) c =
            Matrix.firstBlockProj 2 2 ℝ (b', r) c := by
        rw [← Matrix.mul_assoc, hM₂_mul, Matrix.one_mul]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.blockPadTop_def,
        Matrix.blockPadBottom_def, Matrix.of_apply, Fin.lastCases_castSucc, add_zero]
      change Matrix.firstBlockProj 3 2 ℝ (b'.castSucc, r) c -
          (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - τ₂ • witnessSixH) *
            (witnessSixM₂Inv * Matrix.firstBlockProj 2 2 ℝ)) (b', r) c =
        ∑ x : Fin 2, (Matrix.firstBlockProj 3 2 ℝ (b'.castSucc, r) x -
          (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - τ₁ • witnessSixH) *
            (witnessSixM₁Inv * Matrix.firstBlockProj 2 2 ℝ)) (b', r) x) *
            witnessSixW₂ x c
      rw [h2]; simp_rw [h1]; simp
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.blockPadTop_def,
        Matrix.blockPadBottom_def, Matrix.of_apply, Fin.lastCases_last, zero_add]
      fin_cases r <;> fin_cases c <;>
        simp [witnessSixM₁Inv, witnessSixM₂Inv, witnessSixW₂, mat2x2DiagBlocks, τ₁, τ₂,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        norm_num
  have hPk : (Matrix.blockColProj 2 2 1 ℝ).IsUnitaryCols :=
    Matrix.blockColProj_isUnitaryCols 2 2 1 ℝ
  have hHPk : witnessSixH * Matrix.blockColProj 2 2 1 ℝ =
      Matrix.blockColProj 2 2 1 ℝ * Matrix.diagonal (![3, 5] : Fin 2 → ℝ) := by
    ext ⟨b, r⟩ c
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases b <;> fin_cases r <;> fin_cases c <;> simp [witnessSixH, mat2x2DiagBlocks]
  exact ⟨hM₁_unit, hM₂_unit, hM₁_inv, hCollin, hPk, hHPk⟩

private lemma witnessSix_complex_conjugate_cf (B : Matrix (Fin 6) (Fin 2) ℝ) :
    let ω₀ : ℝ := 1
    let ω : ℂ := 1 + 2 * Complex.I
    let τ : ℂ := (1 / 100 : ℝ) + (1 / 100 : ℝ) * Complex.I
    cfApproxSum (ω₀ : ℂ) ![ω, star ω] ![τ, star τ]
        (witnessSixA.map Complex.ofReal) (B.map Complex.ofReal) =
      (ω₀ • B + (2 : ℝ) •
        (ω • ((witnessSixA.map Complex.ofReal - τ • 1)⁻¹ * B.map Complex.ofReal)).map
          Complex.re).map Complex.ofReal := by
  dsimp only
  set ω₀ : ℝ := 1; set ω : ℂ := 1 + 2 * Complex.I
  set τ : ℂ := (1 / 100 : ℝ) + (1 / 100 : ℝ) * Complex.I
  have hconj :
      (witnessSixA.map Complex.ofReal - star τ • (1 : Matrix (Fin 6) (Fin 6) ℂ))⁻¹ *
          B.map Complex.ofReal =
        ((witnessSixA.map Complex.ofReal - τ • (1 : Matrix (Fin 6) (Fin 6) ℂ))⁻¹ *
          B.map Complex.ofReal).map star := by
    have hmat : witnessSixA.map Complex.ofReal - star τ • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
        (witnessSixA.map Complex.ofReal - τ • (1 : Matrix (Fin 6) (Fin 6) ℂ)).map star := by
      ext i j; by_cases hij : i = j <;> simp [hij, RCLike.star_def]
    have hinv_star : ∀ M : Matrix (Fin 6) (Fin 6) ℂ, (M.map star)⁻¹ = (M⁻¹).map star :=
      fun M ↦ by
        have hstar : M.map star = (Mᴴ)ᵀ := rfl
        rw [hstar, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]; rfl
    rw [hmat, hinv_star]
    conv_lhs => rw [show B.map Complex.ofReal = (B.map Complex.ofReal).map star from by
      ext i j; simp [RCLike.star_def]]
    ext i j; simp [Matrix.mul_apply, RCLike.star_def]
  rw [cfApproxSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hconj]
  ext i c
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, RCLike.star_def, ← map_mul]
  set z : ℂ := ω * ((witnessSixA.map Complex.ofReal - τ • 1)⁻¹ * B.map Complex.ofReal) i c
  change (ω₀ : ℂ) * (B i c : ℂ) + (z + star z) = (ω₀ : ℂ) * (B i c : ℂ) + 2 * (z.re : ℂ)
  rw [RCLike.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

private def witnessSixB : Matrix (Fin 6) (Fin 2) ℝ := witnessSixV * Matrix.firstBlockProj 2 2 ℝ
private def witnessSixPk : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.blockColProj 2 2 1 ℝ
private def witnessSixVnew : Matrix (Fin 6) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.blockAppendCol witnessSixV witnessSixVNext * Matrix.blockRestartExt witnessSixPk
private def witnessSixVkNew : Matrix (Fin 6) (Fin 2) ℝ := witnessSixV * witnessSixPk
private def witnessSixHkNew : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
  (Matrix.blockRestartExt witnessSixPk)ᴴ * Matrix.blockExtendHessenberg witnessSixH 1 *
    witnessSixPk

private lemma matrix_map_ofReal_mul {l m n : Type*} [Fintype m]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
  ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Joint `6 × 6` non-vacuity and separation witness**: exhibits a concrete non-diagonal,
non-symmetric invertible `6 × 6` real matrix `A` (`m = 2`, `p = 2`) with complex conjugate shifts,
non-coordinate eigenvector `v ≠ 0`, `2`-step `2`-block Arnoldi decomposition of `A⁻¹`, strict
FOM/GMRES least-squares separation (`Z_gmres₁ ≠ Z_fom₁`), multi-shift residual collinearity,
nonzero Ritz residual, `k = 2` deflated restarting with complex-shift real arithmetic preservation,
conjugate-pair Carathéodory–Fejér symmetry, Remark 4.2 conditioning and Theorem 4.3
`ℓ₂`/Frobenius inexact-inverse perturbation bounds, and Example 5.3 ODE solvability. -/
theorem joint_witness_fin_six :
    ∃ (A Ainv_tilde : Matrix (Fin 6) (Fin 6) ℝ) (V : Matrix (Fin 6) (Fin 2 × Fin 2) ℝ)
      (H P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (μ : Fin 2 × Fin 2 → ℝ)
      (V_next : Matrix (Fin 6) (Fin 2) ℝ) (B : Matrix (Fin 6) (Fin 2) ℝ)
      (Z_gmres₁ Z_gmres₂ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) (W₂ : Matrix (Fin 2) (Fin 2) ℝ),
      let τ₁ : ℝ := 1 / 4
      let τ₂ : ℝ := 1 / 8
      let τ₀ : ℝ := 1 / 100
      let Z_fom₁ := (1 - τ₁ • H)⁻¹ * Matrix.firstBlockProj 2 2 ℝ
      let Z_fom₂ := (1 - τ₂ • H)⁻¹ * Matrix.firstBlockProj 2 2 ℝ
      let P_k : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.blockColProj 2 2 1 ℝ
      let V_new := Matrix.blockAppendCol V V_next * Matrix.blockRestartExt P_k
      let V_k_new := V * P_k
      let H_k_new := (Matrix.blockRestartExt P_k)ᴴ * Matrix.blockExtendHessenberg H 1 * P_k
      let R_0 := (1 - τ₀ • A⁻¹)⁻¹
      let X_0 := A⁻¹ * (R_0 * B)
      let X_tilde_0 := Ainv_tilde * ((1 - τ₀ • Ainv_tilde)⁻¹ * B)
      let vEig : Fin 6 → ℝ := ![1, 0, -1, 0, -1, 0]
      let ω_c : ℂ := 1 + 2 * Complex.I
      let τ_c : ℂ := (1 / 100 : ℝ) + (1 / 100 : ℝ) * Complex.I
      IsUnit A ∧ A 2 0 ≠ 0 ∧ A 0 2 = 0 ∧
        vEig ≠ 0 ∧ A *ᵥ vEig = (1 / 2 : ℝ) • vEig ∧
        A⁻¹.IsBlockArnoldiDecomp V H V_next 1 ∧
        H = P * Matrix.diagonal μ * P⁻¹ ∧ IsUnit P ∧
        IsUnit (1 - τ₁ • H) ∧ IsUnit (1 - τ₂ • H) ∧
        (Matrix.blockEyePad 2 2 ℝ -
            τ₁ • Matrix.blockExtendHessenberg H 1).IsMatrixLeastSquaresSol
          (Matrix.firstBlockProj 3 2 ℝ) Z_gmres₁ ∧
        (Matrix.blockEyePad 2 2 ℝ -
            τ₂ • Matrix.blockExtendHessenberg H 1).IsMatrixLeastSquaresSol
          (Matrix.firstBlockProj 3 2 ℝ) Z_gmres₂ ∧
        Z_gmres₁ ≠ Z_fom₁ ∧
        Matrix.firstBlockProj 3 2 ℝ -
            (Matrix.blockEyePad 2 2 ℝ - τ₂ • Matrix.blockExtendHessenberg H 1) * Z_fom₂ =
          (Matrix.firstBlockProj 3 2 ℝ -
            (Matrix.blockEyePad 2 2 ℝ - τ₁ • Matrix.blockExtendHessenberg H 1) * Z_fom₁) * W₂ ∧
        (¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          Matrix.firstBlockProj 3 2 ℝ -
              (Matrix.blockEyePad 2 2 ℝ - τ₂ • Matrix.blockExtendHessenberg H 1) * Z_gmres₂ =
            (Matrix.firstBlockProj 3 2 ℝ -
              (Matrix.blockEyePad 2 2 ℝ - τ₁ • Matrix.blockExtendHessenberg H 1) * Z_gmres₁) *
              W) ∧
        A⁻¹ * (V * P) - (V * P) * Matrix.diagonal μ ≠ 0 ∧
        B - (1 - τ₁ • A⁻¹) * (V * Z_fom₁) ≠ 0 ∧
        V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
        A⁻¹ * V_k_new = V_new * H_k_new ∧
        (∀ τ : ℂ,
          (1 - τ • (A.map Complex.ofReal)⁻¹) * (V_k_new.map Complex.ofReal) =
            (V_new.map Complex.ofReal) *
              ((V_newᴴ * V_k_new).map Complex.ofReal - τ • H_k_new.map Complex.ofReal)) ∧
        cfApproxSum (1 : ℂ) ![ω_c, star ω_c] ![τ_c, star τ_c]
            (A.map Complex.ofReal) (B.map Complex.ofReal) =
          ((1 : ℝ) • B + (2 : ℝ) •
            (ω_c • ((A.map Complex.ofReal - τ_c • 1)⁻¹ *
              B.map Complex.ofReal)).map Complex.re).map Complex.ofReal ∧
        Ainv_tilde ≠ A⁻¹ ∧
        ‖τ₀‖ * ‖Ainv_tilde - A⁻¹‖ < (1 - τ₀ • A⁻¹).minSingularValue ∧
        ‖τ₀ • (R_0 * (Ainv_tilde - A⁻¹))‖ < 1 ∧
        X_0 ≠ 0 ∧ 0 < relFrobeniusError X_0 X_tilde_0 ∧
        IsUnit (A + 1) := by
  obtain ⟨hA_unit, hA_inv, hA1_unit, hBArn, hSpec, hP_unit⟩ := witnessSix_inv_and_arnoldi
  obtain ⟨hM₁_unit, hM₂_unit, hM₁_inv, hCollin, hPk, hHPk⟩ := witnessSix_fom_gmres_and_restart
  have hLS₁ := witnessSix_gmres_ls₁
  have hLS₂ := witnessSix_gmres_ls₂
  have hArn : witnessSixA⁻¹.IsBlockArnoldiDecomp witnessSixV witnessSixH witnessSixVNext 1 :=
    hA_inv ▸ hBArn
  have hA20 : witnessSixA 2 0 ≠ 0 := by simp [witnessSixA]
  have hA02 : witnessSixA 0 2 = 0 := by simp [witnessSixA]
  have hvEig_ne : (![1, 0, -1, 0, -1, 0] : Fin 6 → ℝ) ≠ 0 := by
    intro h0; have h00 := congrFun h0 0; norm_num at h00
  have hvEig_mul :
      witnessSixA *ᵥ (![1, 0, -1, 0, -1, 0] : Fin 6 → ℝ) =
        (1 / 2 : ℝ) • (![1, 0, -1, 0, -1, 0] : Fin 6 → ℝ) := by
    ext i; rw [Matrix.mulVec_eq_sum, Fin.sum_univ_six]
    (fin_cases i <;> simp [witnessSixA]) <;> norm_num
  have hZ_ne : witnessSixZgmres₁ ≠
      (1 - (1 / 4 : ℝ) • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ := by
    rw [hM₁_inv]; intro hEq; have h00 := congrFun (congrFun hEq (0, 0)) 0
    simp [witnessSixZgmres₁, witnessSixM₁Inv, mat2x2DiagBlocks, mat2x2ColBlocks, Matrix.mul_apply,
      Matrix.blockColProj_def, Fintype.sum_prod_type, Fin.sum_univ_two] at h00
    norm_num at h00
  have hGmresNotCollin :
      ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.firstBlockProj 3 2 ℝ -
            (Matrix.blockEyePad 2 2 ℝ - (1 / 8 : ℝ) • Matrix.blockExtendHessenberg witnessSixH 1) *
              witnessSixZgmres₂ =
          (Matrix.firstBlockProj 3 2 ℝ -
            (Matrix.blockEyePad 2 2 ℝ - (1 / 4 : ℝ) • Matrix.blockExtendHessenberg witnessSixH 1) *
              witnessSixZgmres₁) * W := by
    rintro ⟨W, hW⟩
    rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def,
      Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def] at hW
    have h00 := congrFun (congrFun hW ((0 : Fin 2).castSucc, 0)) 0
    have h10 := congrFun (congrFun hW ((1 : Fin 2).castSucc, 0)) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.blockPadTop_def,
      Matrix.blockPadBottom_def, Matrix.of_apply, Fin.lastCases_castSucc] at h00 h10
    simp [witnessSixH, witnessSixZgmres₁, witnessSixZgmres₂, mat2x2DiagBlocks, mat2x2ColBlocks,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h00 h10
    linarith
  have hRitz_ne : witnessSixA⁻¹ * (witnessSixV * witnessSixP) -
      (witnessSixV * witnessSixP) * Matrix.diagonal witnessSixMu ≠ 0 := by
    rw [hA_inv]; intro h0; have h40 := congrFun (congrFun h0 4) (0, 0)
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply] at h40
    simp [witnessSixB₀, witnessSixV, witnessSixP, mat2x2DiagBlocks, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_two] at h40
  have hRfom_ne :
      witnessSixB -
          (1 - (1 / 4 : ℝ) • witnessSixA⁻¹) *
            (witnessSixV * ((1 - (1 / 4 : ℝ) • witnessSixH)⁻¹ * Matrix.firstBlockProj 2 2 ℝ)) ≠
        0 := by
    rw [hA_inv, hM₁_inv]; intro h0; have h40 := congrFun (congrFun h0 4) 0
    simp [witnessSixB, witnessSixB₀, witnessSixV, witnessSixM₁Inv, mat2x2DiagBlocks,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_two,
      Matrix.blockColProj_def] at h40
  obtain ⟨hVnew, hVk, -, -, hrel⟩ := hArn.deflatedRestart hPk hHPk
  change witnessSixVnew.IsUnitaryCols at hVnew
  change witnessSixVkNew.IsUnitaryCols at hVk
  change witnessSixA⁻¹ * witnessSixVkNew = witnessSixVnew * witnessSixHkNew at hrel
  have hVk_eq : witnessSixVnewᴴ * witnessSixVkNew =
      Matrix.of fun row j ↦ Sum.elim (fun i ↦ if i = j then (1 : ℝ) else 0) (fun _ ↦ 0) row := by
    have hGram : witnessSixVnewᴴ * witnessSixVnew = 1 := Matrix.isUnitaryCols_iff.mp hVnew
    ext row j
    have hcol : ∀ k : Fin 6, witnessSixVkNew k j = witnessSixVnew k (Sum.inl j) := fun k ↦
      (Matrix.blockAppendCol_mul_blockRestartExt_inl witnessSixV witnessSixVNext witnessSixPk
        k j).symm
    rcases row with i | r
    · simpa [Matrix.mul_apply, Matrix.one_apply, hcol] using
        congrFun (congrFun hGram (Sum.inl i)) (Sum.inl j)
    · simpa [Matrix.mul_apply, Matrix.one_apply, hcol] using
        congrFun (congrFun hGram (Sum.inr r)) (Sum.inl j)
  have hTop_mul : witnessSixVnew * (witnessSixVnewᴴ * witnessSixVkNew) = witnessSixVkNew := by
    rw [hVk_eq]; ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [witnessSixVnew, witnessSixVkNew]
  have hComplex : ∀ τ : ℂ,
      (1 - τ • (witnessSixA.map Complex.ofReal)⁻¹) * (witnessSixVkNew.map Complex.ofReal) =
        (witnessSixVnew.map Complex.ofReal) *
          ((witnessSixVnewᴴ * witnessSixVkNew).map Complex.ofReal -
            τ • witnessSixHkNew.map Complex.ofReal) := by
    intro τ
    have hinvC : (witnessSixA.map Complex.ofReal)⁻¹ = (witnessSixA⁻¹).map Complex.ofReal := by
      have hdetC : (witnessSixA.map Complex.ofReal).det = Complex.ofReal witnessSixA.det :=
        (RingHom.map_det Complex.ofRealHom witnessSixA).symm
      have hadjC : (witnessSixA.map Complex.ofReal).adjugate =
          witnessSixA.adjugate.map Complex.ofReal :=
        (RingHom.map_adjugate Complex.ofRealHom witnessSixA).symm
      rw [Matrix.inv_def, Matrix.inv_def, hdetC, hadjC, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
        ← Complex.ofReal_inv]
      ext i j; simp [Complex.ofReal_mul]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, hinvC,
      matrix_map_ofReal_mul, matrix_map_ofReal_mul, hrel, matrix_map_ofReal_mul, hTop_mul]
  set τ₀ : ℝ := 1 / 100
  set Ainv_tilde : Matrix (Fin 6) (Fin 6) ℝ := witnessSixA⁻¹ + τ₀ • 1
  have hAinv_tilde_ne : Ainv_tilde ≠ witnessSixA⁻¹ := by
    intro h0
    have hsub : (τ₀ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) = 0 := by
      simpa [Ainv_tilde] using sub_eq_zero.mpr h0
    have h00 := congrFun (congrFun hsub 0) 0; simp [τ₀] at h00
  have hB₀_norm : ‖witnessSixA⁻¹‖ ≤ 7 := by
    rw [hA_inv, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin 6, (∑ j : Fin 6, witnessSixB₀ i j * x j) ^ 2 ≤
        (∑ j : Fin 6, (witnessSixB₀ i j) ^ 2) * (∑ j : Fin 6, (x j) ^ 2) := fun i ↦
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ witnessSixB₀ i j) (fun j ↦ x j)
    have hsum : ∑ i : Fin 6, ∑ j : Fin 6, (witnessSixB₀ i j) ^ 2 ≤ (7 : ℝ) ^ 2 := by
      simp [witnessSixB₀, Fin.sum_univ_six]; norm_num
    rw [show (∑ i : Fin 6, ‖((Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℝ)) witnessSixB₀ x) i‖ ^ 2) =
        ∑ i : Fin 6, (∑ j : Fin 6, witnessSixB₀ i j * x j) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]]
    calc
      ∑ i : Fin 6, (∑ j : Fin 6, witnessSixB₀ i j * x j) ^ 2
        ≤ ∑ i : Fin 6, (∑ j : Fin 6, (witnessSixB₀ i j) ^ 2) * (∑ j : Fin 6, (x j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin 6, ∑ j : Fin 6, (witnessSixB₀ i j) ^ 2) * (∑ j : Fin 6, (x j) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (7 : ℝ) ^ 2 * ∑ j : Fin 6, ‖x j‖ ^ 2 := by
            simpa using mul_le_mul_of_nonneg_right hsum
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))
  have hone_le : ‖(1 : Matrix (Fin 6) (Fin 6) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hprod_le : ‖(1 : Matrix (Fin 6) (Fin 6) ℝ)‖ * ((1 / 100 : ℝ) * ‖witnessSixA⁻¹‖) ≤
      7 / 100 := by
    have h := mul_le_mul hone_le
      (mul_le_mul_of_nonneg_left hB₀_norm (by norm_num : (0 : ℝ) ≤ 1 / 100))
      (by positivity) zero_le_one
    linarith
  have hprod_lt : ‖(1 : Matrix (Fin 6) (Fin 6) ℝ)⁻¹‖ * ‖-(τ₀ • witnessSixA⁻¹)‖ < 1 := by
    rw [inv_one, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ τ₀)]; linarith
  obtain ⟨hR₀_unit, hR₀_le⟩ :=
    Matrix.isUnit_add_and_l2_opNorm_inv_le (isUnit_one : IsUnit (1 : Matrix (Fin 6) (Fin 6) ℝ))
      hprod_lt
  have hR₀_unit' : IsUnit (1 - τ₀ • witnessSixA⁻¹) := by rwa [sub_eq_add_neg]
  have hR₀_norm : ‖(1 - τ₀ • witnessSixA⁻¹)⁻¹‖ ≤ 100 / 93 := by
    rw [sub_eq_add_neg]; refine hR₀_le.trans ?_
    rw [inv_one, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ τ₀)]
    exact (div_le_div₀ zero_le_one hone_le (by norm_num : (0 : ℝ) < 1 - 7 / 100)
      (by linarith)).trans_eq (by norm_num)
  obtain ⟨hσ_pos, hσ_inv⟩ :=
    remark_4_3_inv_opNorm_eq_inv_minSingularValue witnessSixA τ₀ hR₀_unit'
  have hF_norm : ‖Ainv_tilde - witnessSixA⁻¹‖ ≤ 1 / 100 := by
    have hsub : Ainv_tilde - witnessSixA⁻¹ = τ₀ • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      simp [Ainv_tilde]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ τ₀)]
    exact mul_le_of_le_one_right (by norm_num) hone_le
  have hSigma_lt :
      ‖τ₀‖ * ‖Ainv_tilde - witnessSixA⁻¹‖ < (1 - τ₀ • witnessSixA⁻¹).minSingularValue := by
    have h1 : ‖τ₀‖ * ‖Ainv_tilde - witnessSixA⁻¹‖ ≤ (1 / 100 : ℝ) * (1 / 100) := by
      rw [Real.norm_of_nonneg (by norm_num : 0 ≤ τ₀)]
      exact mul_le_mul_of_nonneg_left hF_norm (by norm_num)
    have hR₀_pos : 0 < ‖(1 - τ₀ • witnessSixA⁻¹)⁻¹‖ := by rw [hσ_inv]; exact inv_pos.mpr hσ_pos
    have hσ_lb : (93 / 100 : ℝ) ≤ (1 - τ₀ • witnessSixA⁻¹).minSingularValue := by
      have hle := one_div_le_one_div_of_le hR₀_pos hR₀_norm
      rw [hσ_inv] at hle; simp only [one_div, inv_inv] at hle; exact hle.trans_eq' (by norm_num)
    linarith
  have hSmall₀ : ‖τ₀ • ((1 - τ₀ • witnessSixA⁻¹)⁻¹ * (Ainv_tilde - witnessSixA⁻¹))‖ < 1 :=
    remark_4_3_sufficient_small witnessSixA (Ainv_tilde - witnessSixA⁻¹) τ₀ hR₀_unit' hSigma_lt
  obtain ⟨hEi₀, -, -⟩ :=
    theorem_4_3_isUnit_and_inv_norm_le witnessSixA Ainv_tilde τ₀ hR₀_unit' hSmall₀
  set X_0 := witnessSixA⁻¹ * ((1 - τ₀ • witnessSixA⁻¹)⁻¹ * witnessSixB)
  set X_tilde_0 := Ainv_tilde * ((1 - τ₀ • Ainv_tilde)⁻¹ * witnessSixB)
  have hX0_ne : X_0 ≠ 0 := by
    intro h0
    have hB0 : witnessSixB = 0 :=
      inv_mul_eq_zero hR₀_unit'
        (inv_mul_eq_zero hA_unit (by simpa [X_0, Matrix.mul_assoc] using h0))
    have h00 := congrFun (congrFun hB0 0) 0
    simp [witnessSixB, witnessSixV, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.blockColProj_def] at h00
  have hXdiff_ne : X_tilde_0 - X_0 ≠ 0 := by
    obtain ⟨-, hX_eq⟩ := inexact_X_sub_eq_inv witnessSixA Ainv_tilde witnessSixB τ₀ hR₀_unit' hEi₀
    rw [hX_eq hA_unit]; intro h0
    set E_0 := τ₀ • ((1 - τ₀ • witnessSixA⁻¹)⁻¹ * (Ainv_tilde - witnessSixA⁻¹))
    have h1 : (Ainv_tilde - witnessSixA⁻¹) * (witnessSixA * X_0) = 0 :=
      inv_mul_eq_zero hR₀_unit'
        (inv_mul_eq_zero hEi₀ (by simpa only [E_0, Matrix.mul_assoc] using h0))
    have hsubF : Ainv_tilde - witnessSixA⁻¹ = τ₀ • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      simp [Ainv_tilde]
    rw [hsubF, Matrix.smul_mul, Matrix.one_mul] at h1
    have hAX : witnessSixA * X_0 = 0 := (smul_eq_zero.mp h1).resolve_left (by norm_num [τ₀])
    have hdetA : IsUnit witnessSixA.det := (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
    exact hX0_ne (by
      rw [← Matrix.one_mul X_0, ← Matrix.nonsing_inv_mul _ hdetA, Matrix.mul_assoc, hAX,
        Matrix.mul_zero])
  have hRelErr_pos : 0 < relFrobeniusError X_0 X_tilde_0 := by
    open scoped Matrix.Norms.Frobenius in
    rw [relFrobeniusError_def]
    exact div_pos
      ((@norm_pos_iff (Matrix (Fin 6) (Fin 2) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup _).mpr
        (sub_ne_zero.mpr (sub_ne_zero.mp hXdiff_ne).symm))
      ((@norm_pos_iff (Matrix (Fin 6) (Fin 2) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup _).mpr hX0_ne)
  exact ⟨witnessSixA, Ainv_tilde, witnessSixV, witnessSixH, witnessSixP, witnessSixMu,
    witnessSixVNext, witnessSixB, witnessSixZgmres₁, witnessSixZgmres₂, witnessSixW₂,
    hA_unit, hA20, hA02, hvEig_ne, hvEig_mul, hArn, hSpec, hP_unit, hM₁_unit, hM₂_unit, hLS₁,
    hLS₂, hZ_ne, hCollin, hGmresNotCollin, hRitz_ne, hRfom_ne, hVnew, hVk, hrel, hComplex,
    witnessSix_complex_conjugate_cf witnessSixB, hAinv_tilde_ne, hSigma_lt, hSmall₀, hX0_ne,
    hRelErr_pos, hA1_unit⟩

end JointSixWitness

end Papers.arxiv_1405_0707
