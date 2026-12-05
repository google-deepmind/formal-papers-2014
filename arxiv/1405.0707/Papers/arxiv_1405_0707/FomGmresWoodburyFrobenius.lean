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

public import Papers.arxiv_1405_0707.FomGmresWoodbury

/-!
# FOM–GMRES Frobenius Norm Bounds and Joint Non-Vacuity Witness

Formalization under standard Lean axioms of the Frobenius-norm bounds for the
Sherman–Morrison–Woodbury FOM–GMRES solution differences and Ritz-pair residual representation,
together with a joint `Fin 3` (`m = 2, p = 1`) non-vacuity witness over `[RCLike 𝕜]`, from
`PreFOM-14-5-6.tex`, Section 4.2 (`arXiv:1405.0707v1`):

1. **Frobenius-norm bounds (`FrobeniusBounds`)**: isometric projection bound
   `frobenius_norm_firstBlockProj_mul_le`, seed-system Woodbury difference bounds
   `theorem_4_1_seed_frobenius_diff_le`, additional-system Woodbury difference bounds
   `theorem_4_1_additional_frobenius_diff_le`, and Ritz-pair FOM residual Frobenius norm bound
   `theorem_4_2_ritz_residual_norm_le`.
2. **Joint non-vacuity witness (`NonVacuityWitness`)**: `exists_fomGmresWoodbury_witnesses`,
   simultaneously realizing all hypotheses of the seed-system Woodbury relation, additional-system
   Schur/Woodbury collinearity relation, and Ritz-pair residual theorems on a non-diagonal `H`.

## Main declarations

- `frobenius_norm_firstBlockProj_mul_le`
- `theorem_4_1_seed_frobenius_diff_le`
- `theorem_4_1_additional_frobenius_diff_le`
- `theorem_4_2_ritz_residual_norm_le`
- `exists_fomGmresWoodbury_witnesses`

## Source correspondence

Corresponds to `PreFOM-14-5-6.tex` (`arXiv:1405.0707v1`), Section 4.2:
- Theorem 4.1 (Eqs. (4.13) and (4.16)) norm bounds: `theorem_4_1_seed_frobenius_diff_le`,
  `theorem_4_1_additional_frobenius_diff_le`.
- Theorem 4.2 (Eq. (4.17)) residual norm bound: `theorem_4_2_ritz_residual_norm_le`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix (blockEyePad blockExtendHessenberg firstBlockProj lastBlockProj)

namespace Papers.arxiv_1405_0707

/-! ### 1. Frobenius Norm Bounds for Woodbury Differences and Ritz Residuals -/

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius in
/-- Multiplying a `p × p` matrix on the left by `firstBlockProj m p 𝕜` does not increase
its Frobenius norm. -/
theorem frobenius_norm_firstBlockProj_mul_le {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (R_hat : Matrix (Fin p) (Fin p) 𝕜) : ‖firstBlockProj m p 𝕜 * R_hat‖ ≤ ‖R_hat‖ := by
  by_cases hm : 0 < m
  · exact (Matrix.firstBlockProj_isUnitaryCols hm p 𝕜).frobenius_norm_mul_left R_hat |>.le
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    have h0 : firstBlockProj 0 p 𝕜 = 0 := by rw [Matrix.firstBlockProj_def]; simp
    rw [h0, Matrix.zero_mul, norm_zero]; exact norm_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm difference bound for the seed system (`i = 1`)**: assuming `0 < m` and
`IsUnit (1 - τ₁ • H)`, for
$Z_{\mathrm{fom}} = (I_{mp} - \tau_1 \mathcal{H}_m)^{-1} E_1 \widehat{R}_1$,
any least-squares solution $Z_{\mathrm{gmres}}$ satisfies
$\|Z_{\mathrm{gmres}} - Z_{\mathrm{fom}}\|_F \le \|\Omega_1\|_{2 \to 2} \|Z_{\mathrm{fom}}\|_F$
and
$\|Z_{\mathrm{gmres}} - Z_{\mathrm{fom}}\|_F \le \|\Omega_1\|_F \|Z_{\mathrm{fom}}\|_F$. -/
theorem theorem_4_1_seed_frobenius_diff_le {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 0 < m)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) (τ₁ : 𝕜)
    (hM₁ : IsUnit (1 - τ₁ • H)) (R_hat₁ : Matrix (Fin p) (Fin p) 𝕜)
    (Z_gmres : Matrix (Fin m × Fin p) (Fin p) 𝕜)
    (hLS : (blockEyePad m p 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
      (firstBlockProj (m + 1) p 𝕜 * R_hat₁) Z_gmres) :
    let Z_fom : Matrix (Fin m × Fin p) (Fin p) 𝕜 :=
      (1 - τ₁ • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat₁)
    ‖Z_gmres - Z_fom‖ ≤
        ‖(seedOmega1 H H_sub τ₁).toEuclideanLin.toContinuousLinearMap‖ * ‖Z_fom‖ ∧
      ‖Z_gmres - Z_fom‖ ≤ ‖seedOmega1 H H_sub τ₁‖ * ‖Z_fom‖ := by
  dsimp only
  set Z_fom := (1 - τ₁ • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat₁)
  have hSub : Z_gmres = Z_fom - seedOmega1 H H_sub τ₁ * Z_fom :=
    (theorem_4_1_seed_sub hm H H_sub τ₁ hM₁ R_hat₁ Z_gmres).mp hLS
  have hDiff : Z_gmres - Z_fom = -(seedOmega1 H H_sub τ₁ * Z_fom) := by
    rw [hSub, sub_sub_cancel_left]
  rw [hDiff, norm_neg]
  exact ⟨Matrix.frobenius_norm_mul_le_opNorm_mul _ _, Matrix.frobenius_norm_mul _ _⟩

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm difference bound for additional systems (`i = 2, ..., ν`)**: assuming
`0 < m` and invertibility of $\Psi_2$, $I_{mp} - \tau_i \mathcal{H}_m$, and the Schur complement,
any collinearity solution $(Z_{\mathrm{gmres}}, W_i)$ satisfies
$\|Z_{\mathrm{gmres}} - Z_{\mathrm{fom},i}\|_F \le
  \|\Omega_i\|_{2 \to 2} \|Z_{\mathrm{fom},i}\|_F$
and
$\|Z_{\mathrm{gmres}} - Z_{\mathrm{fom},i}\|_F \le
  \|\Omega_i\|_F \|Z_{\mathrm{fom},i}\|_F$. -/
theorem theorem_4_1_additional_frobenius_diff_le {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 0 < m)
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
    ‖Z_gmres - Z_fom_i‖ ≤
        ‖(addOmega H H_sub G₁ τ_i).toEuclideanLin.toContinuousLinearMap‖ * ‖Z_fom_i‖ ∧
      ‖Z_gmres - Z_fom_i‖ ≤ ‖addOmega H H_sub G₁ τ_i‖ * ‖Z_fom_i‖ := by
  dsimp only
  set Z_fom_i := (1 - τ_i • H)⁻¹ * (firstBlockProj m p 𝕜 * R_hat_i)
  have hSub : Z_gmres = Z_fom_i - addOmega H H_sub G₁ τ_i * Z_fom_i :=
    theorem_4_1_additional_sub hm H H_sub G₁ τ_i hPsi2 hMi hSchur R_hat_i Z_gmres W_i hEq
  have hDiff : Z_gmres - Z_fom_i = -(addOmega H H_sub G₁ τ_i * Z_fom_i) := by
    rw [hSub, sub_sub_cancel_left]
  rw [hDiff, norm_neg]
  exact ⟨Matrix.frobenius_norm_mul_le_opNorm_mul _ _, Matrix.frobenius_norm_mul _ _⟩

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius residual norm bound via Ritz-pair residuals**:
$\|R_i^{\mathrm{FOM}}\|_F$ is bounded above by
$|\tau_i| \cdot \|R_{\mathrm{ritz}}\|_F \cdot
  \|(P (I_{mp} - \tau_i \Lambda))^{-1}\|_{2 \to 2} \cdot \|\widehat{R}_i\|_F$. -/
theorem theorem_4_2_ritz_residual_norm_le {I : Type*} {m p : ℕ} {𝕜 : Type*} [Fintype I]
    [DecidableEq I] [RCLike 𝕜] {A : Matrix I I 𝕜} {B Y₀ : Matrix I (Fin p) 𝕜}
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
    ‖R_fom‖ ≤ ‖τ_i‖ * ‖R_ritz‖ *
      ‖(P * (1 - τ_i • Matrix.diagonal μ))⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖R_hat_i‖ := by
  dsimp only
  set R_ritz := A⁻¹ * (V * P) - (V * P) * Matrix.diagonal μ
  set M_inv := (P * (1 - τ_i • Matrix.diagonal μ))⁻¹
  rw [(theorem_4_2_ritz_residual hArn hSpec hP τ_i hMi R_hat_i hR0).1, norm_smul]
  have h1 := Matrix.frobenius_norm_mul (R_ritz * M_inv) (firstBlockProj m p 𝕜 * R_hat_i)
  have h2 := Matrix.frobenius_norm_mul_le_mul_opNorm R_ritz M_inv
  have h3 := frobenius_norm_firstBlockProj_mul_le (m := m) R_hat_i
  have hprod := h1.trans (mul_le_mul h2 h3 (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg τ_i)).trans_eq (by ring)

end FrobeniusBounds

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def mat2x1 {𝕜 : Type*} (a₀₀ a₀₁ a₁₀ a₁₁ : 𝕜) :
    Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
  Matrix.of fun x y ↦
    match x.1.1, y.1.1 with
    | 0, 0 => a₀₀
    | 0, _ => a₀₁
    | _, 0 => a₁₀
    | _, _ => a₁₁

private lemma fin2x1_ext {𝕜 : Type*} {M N : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜}
    (h : ∀ i j : Fin 2, M (i, 0) (j, 0) = N (i, 0) (j, 0)) : M = N := by
  ext ⟨i, r⟩ ⟨j, c⟩; fin_cases r; fin_cases c; exact h i j

private lemma mat2x1_mul {𝕜 : Type*} [CommRing 𝕜] (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : 𝕜) :
    mat2x1 a₀₀ a₀₁ a₁₀ a₁₁ * mat2x1 b₀₀ b₀₁ b₁₀ b₁₁ =
      mat2x1 (a₀₀ * b₀₀ + a₀₁ * b₁₀) (a₀₀ * b₀₁ + a₀₁ * b₁₁)
        (a₁₀ * b₀₀ + a₁₁ * b₁₀) (a₁₀ * b₀₁ + a₁₁ * b₁₁) := by
  refine fin2x1_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [mat2x1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma mat2x1_isUnit {𝕜 : Type*} [CommRing 𝕜]
    (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : 𝕜)
    (h : a₀₀ * b₀₀ + a₀₁ * b₁₀ = 1 ∧ a₀₀ * b₀₁ + a₀₁ * b₁₁ = 0 ∧
         a₁₀ * b₀₀ + a₁₁ * b₁₀ = 0 ∧ a₁₀ * b₀₁ + a₁₁ * b₁₁ = 1 ∧
         b₀₀ * a₀₀ + b₀₁ * a₁₀ = 1 ∧ b₀₀ * a₀₁ + b₀₁ * a₁₁ = 0 ∧
         b₁₀ * a₀₀ + b₁₁ * a₁₀ = 0 ∧ b₁₀ * a₀₁ + b₁₁ * a₁₁ = 1) :
    IsUnit (mat2x1 a₀₀ a₀₁ a₁₀ a₁₁) := by
  rcases h with ⟨h00, h01, h10, h11, k00, k01, k10, k11⟩
  refine ⟨⟨mat2x1 a₀₀ a₀₁ a₁₀ a₁₁, mat2x1 b₀₀ b₀₁ b₁₀ b₁₁, ?_, ?_⟩, rfl⟩ <;>
  · rw [mat2x1_mul]; refine fin2x1_ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [mat2x1, *]

private lemma one_sub_smul_mat2x1 {𝕜 : Type*} [CommRing 𝕜] (τ a₀₀ a₀₁ a₁₀ a₁₁ : 𝕜) :
    (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜) - τ • mat2x1 a₀₀ a₀₁ a₁₀ a₁₁ =
      mat2x1 (1 - τ * a₀₀) (-(τ * a₀₁)) (-(τ * a₁₀)) (1 - τ * a₁₁) := by
  refine fin2x1_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [mat2x1]

private noncomputable def witnessV (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    Matrix (Fin 3) (Fin 2 × Fin 1) 𝕜 :=
  Matrix.of fun i x ↦ if (i : ℕ) = (x.1 : ℕ) then 1 else 0

private noncomputable def witnessVNext (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    Matrix (Fin 3) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 2 then 1 else 0

private def witnessH (𝕜 : Type*) [OfNat 𝕜 0] [OfNat 𝕜 1] [OfNat 𝕜 2] [OfNat 𝕜 3] :
    Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
  mat2x1 2 0 1 3

private noncomputable def witnessA (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (witnessV 𝕜 * witnessH 𝕜 * (witnessV 𝕜)ᴴ +
    witnessVNext 𝕜 * (1 : Matrix (Fin 1) (Fin 1) 𝕜) * (lastBlockProj 2 1 𝕜)ᵀ * (witnessV 𝕜)ᴴ +
    witnessVNext 𝕜 * (witnessVNext 𝕜)ᴴ)⁻¹

private lemma witness_arnoldi_spec (𝕜 : Type*) [RCLike 𝕜] :
    let V := witnessV 𝕜
    let V_next := witnessVNext 𝕜
    let H := witnessH 𝕜
    let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 := mat2x1 1 0 (-1) 1
    let μ : Fin 2 × Fin 1 → 𝕜 := fun x ↦ if (x.1 : ℕ) = 0 then 2 else 3
    let H_sub : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    (witnessA 𝕜)⁻¹.IsBlockArnoldiDecomp V H V_next H_sub ∧
      H = P * Matrix.diagonal μ * P⁻¹ ∧ IsUnit P := by
  dsimp only
  set V := witnessV 𝕜; set V_next := witnessVNext 𝕜; set H := witnessH 𝕜
  let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 := mat2x1 1 0 (-1) 1
  let P_inv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 := mat2x1 1 0 1 1
  let μ : Fin 2 × Fin 1 → 𝕜 := fun x ↦ if (x.1 : ℕ) = 0 then (2 : 𝕜) else (3 : 𝕜)
  let H_sub : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let A_inv : Matrix (Fin 3) (Fin 3) 𝕜 :=
    V * H * Vᴴ + V_next * H_sub * (lastBlockProj 2 1 𝕜)ᵀ * Vᴴ + V_next * V_nextᴴ
  have hP_unit : IsUnit P := mat2x1_isUnit 1 0 (-1) 1 1 0 1 1 (by norm_num)
  have hP_inv : P⁻¹ = P_inv := Matrix.inv_eq_right_inv <| by
    rw [mat2x1_mul]; refine fin2x1_ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [mat2x1]
  have hSpec : H = P * Matrix.diagonal μ * P⁻¹ := by
    rw [hP_inv]; refine fin2x1_ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [H, witnessH, P, P_inv, μ, mat2x1, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    norm_num
  have hA_unit : IsUnit A_inv := by
    let A_orig : Matrix (Fin 3) (Fin 3) 𝕜 :=
      Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (2 : 𝕜)⁻¹
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then (-1 : 𝕜) / 6
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (3 : 𝕜)⁻¹
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then (1 : 𝕜) / 6
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then (-1 : 𝕜) / 3
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then (1 : 𝕜) else 0
    refine ⟨⟨A_inv, A_orig, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A_inv, A_orig, V, witnessV, V_next, witnessVNext, H, witnessH, H_sub, mat2x1,
          Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      all_goals norm_num
  have hA_inv : (witnessA 𝕜)⁻¹ = A_inv := by
    change A_inv⁻¹⁻¹ = A_inv
    exact Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul A_inv ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit))
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; refine fin2x1_ext fun b₁ b₂ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases b₁ <;> fin_cases b₂ <;> simp [V, witnessV]
  have hVn : V_next.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext c₁ c₂; fin_cases c₁; fin_cases c₂
    simp [V_next, witnessVNext, Matrix.mul_apply, Fin.sum_univ_three]
  have hVVn : Vᴴ * V_next = 0 := by
    ext ⟨b, r⟩ c; fin_cases r; fin_cases c; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases b <;> simp [V, witnessV, V_next, witnessVNext]
  have hH : H.IsBlockHessenberg := fun i j _ _ hij ↦ by fin_cases i <;> fin_cases j <;> omega
  refine ⟨⟨hV, hVn, hVVn, hH, ?_⟩, hSpec, hP_unit⟩
  rw [hA_inv]
  have hV1 : Vᴴ * V = 1 := Matrix.isUnitaryCols_iff.mp hV
  have hVnV : V_nextᴴ * V = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose V, ← Matrix.conjTranspose_mul, hVVn,
      Matrix.conjTranspose_zero]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (V * H), hV1, Matrix.mul_one,
    Matrix.mul_assoc _ Vᴴ V, hV1, Matrix.mul_one, Matrix.mul_assoc V_next V_nextᴴ V, hVnV,
    Matrix.mul_zero, add_zero]

private lemma witness_collin (𝕜 : Type*) [RCLike 𝕜] :
    let H := witnessH 𝕜
    let H_sub : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let τ₁ : 𝕜 := (4 : 𝕜)⁻¹
    let τ₂ : 𝕜 := (8 : 𝕜)⁻¹
    let R_hat₁ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let R_hat₂ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let Z₁ : Matrix (Fin 2 × Fin 1) (Fin 1) 𝕜 :=
      Matrix.of fun x _ ↦ if (x.1 : ℕ) = 0 then (16 : 𝕜) / 9 else (8 : 𝕜) / 9
    let Z₂ : Matrix (Fin 2 × Fin 1) (Fin 1) 𝕜 :=
      Matrix.of fun x _ ↦ if (x.1 : ℕ) = 0 then (96 : 𝕜) / 73 else (16 : 𝕜) / 73
    let W₂ : Matrix (Fin 1) (Fin 1) 𝕜 := ((9 : 𝕜) / 73) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)
    let G₁ := firstBlockProj 3 1 𝕜 * R_hat₁ -
      (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub) * Z₁
    IsUnit (1 - τ₁ • H) ∧
      (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj 3 1 𝕜 * R_hat₁) Z₁ ∧
      IsUnit (addPsi2 G₁) ∧
      IsUnit (1 - τ₂ • H) ∧
      IsUnit ((1 - τ₂ • H) + τ₂ • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)) ∧
      firstBlockProj 3 1 𝕜 * R_hat₂ -
        (blockEyePad 2 1 𝕜 - τ₂ • blockExtendHessenberg H H_sub) * Z₂ = G₁ * W₂ := by
  dsimp only
  set H := witnessH 𝕜
  let H_sub : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let τ₁ : 𝕜 := (4 : 𝕜)⁻¹
  let τ₂ : 𝕜 := (8 : 𝕜)⁻¹
  let R_hat₁ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let R_hat₂ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let Z₁ : Matrix (Fin 2 × Fin 1) (Fin 1) 𝕜 :=
    Matrix.of fun x _ ↦ if (x.1 : ℕ) = 0 then (16 : 𝕜) / 9 else (8 : 𝕜) / 9
  let Z₂ : Matrix (Fin 2 × Fin 1) (Fin 1) 𝕜 :=
    Matrix.of fun x _ ↦ if (x.1 : ℕ) = 0 then (96 : 𝕜) / 73 else (16 : 𝕜) / 73
  let W₂ : Matrix (Fin 1) (Fin 1) 𝕜 := ((9 : 𝕜) / 73) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)
  let M₁_inv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 := mat2x1 2 0 2 4
  have hM₁_mul : (1 - τ₁ • H) * M₁_inv = 1 := by
    dsimp only [H, witnessH, τ₁, M₁_inv]; rw [one_sub_smul_mat2x1, mat2x1_mul]
    refine fin2x1_ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [mat2x1] <;> norm_num
  have hM₁_left : M₁_inv * (1 - τ₁ • H) = 1 := by
    dsimp only [H, witnessH, τ₁, M₁_inv]; rw [one_sub_smul_mat2x1, mat2x1_mul]
    refine fin2x1_ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [mat2x1] <;> norm_num
  have hM₁_unit : IsUnit (1 - τ₁ • H) := ⟨⟨1 - τ₁ • H, M₁_inv, hM₁_mul, hM₁_left⟩, rfl⟩
  have hM₁H_inv : ((1 - τ₁ • H)ᴴ)⁻¹ = M₁_invᴴ := Matrix.inv_eq_right_inv <| by
    rw [← Matrix.conjTranspose_mul, hM₁_left, Matrix.conjTranspose_one]
  have hZ₁_ls : (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
      (firstBlockProj 3 1 𝕜 * R_hat₁) Z₁ := by
    rw [seed_gmres_normal_eq_iff (by decide : 0 < 2) H H_sub τ₁ hM₁_unit R_hat₁ Z₁,
      seedGamma1_def, seedGamma2Transpose_def, hM₁H_inv]
    ext ⟨b, r⟩ c; fin_cases r; fin_cases c
    fin_cases b <;>
      simp [H, witnessH, H_sub, M₁_inv, Z₁, R_hat₁, τ₁, mat2x1, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, map_inv₀, map_pow, map_ofNat]
    all_goals norm_num
  set G₁ : Matrix (Fin 3 × Fin 1) (Fin 1) 𝕜 :=
    firstBlockProj 3 1 𝕜 * R_hat₁ - (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub) * Z₁
  have hG₁_eq : G₁ = Matrix.of fun x _ ↦
      if (x.1 : ℕ) = 0 then (1 : 𝕜) / 9 else (2 : 𝕜) / 9 := by
    dsimp only [G₁]
    rw [Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def]
    ext ⟨b, r⟩ c; fin_cases r; fin_cases c
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    induction b using Fin.lastCases with
    | cast b' =>
      simp only [Matrix.blockPadTop_apply_castSucc, Matrix.blockPadBottom_apply_castSucc]
      fin_cases b' <;> simp [H, witnessH, mat2x1, Z₁, R_hat₁, τ₁] <;> norm_num
    | last =>
      simp only [Matrix.blockPadTop_apply_last, Matrix.blockPadBottom_apply_last]
      simp [H_sub, Z₁, R_hat₁, τ₁]; norm_num
  have hPsi2_eq : addPsi2 G₁ = ((2 : 𝕜) / 9) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    rw [addPsi2_def, hG₁_eq]; ext r c; fin_cases r; fin_cases c; simp
  have hPsi2_unit : IsUnit (addPsi2 G₁) := by
    rw [hPsi2_eq]; refine ⟨⟨((2 : 𝕜) / 9) • 1, ((9 : 𝕜) / 2) • 1, ?_, ?_⟩, rfl⟩ <;>
    · ext r c; fin_cases r; fin_cases c; simp
  have hPsi2_inv : (addPsi2 G₁)⁻¹ = ((9 : 𝕜) / 2) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    rw [hPsi2_eq]; exact Matrix.inv_eq_right_inv <| by ext r c; fin_cases r; fin_cases c; simp
  have hPsi1_eq : addPsi1 G₁ = Matrix.of fun x _ ↦
      if (x.1 : ℕ) = 0 then (1 : 𝕜) / 9 else (2 : 𝕜) / 9 := by
    rw [addPsi1_def, hG₁_eq]; ext ⟨b, r⟩ c; fin_cases r; fin_cases c; fin_cases b <;> simp
  have hPsi3_eq : addPsi3Transpose H_sub G₁ = Matrix.of fun _ x ↦
      if (x.1 : ℕ) = 0 then (0 : 𝕜) else (9 : 𝕜) / 2 := by
    rw [addPsi3Transpose_def, hPsi2_inv]
    ext r ⟨b, c⟩; fin_cases r; fin_cases c; fin_cases b <;> simp [Matrix.mul_apply, H_sub]
  have hM₂ : IsUnit (1 - τ₂ • H) := by
    dsimp only [H, witnessH, τ₂]; rw [one_sub_smul_mat2x1]
    exact mat2x1_isUnit _ _ _ _ ((4 : 𝕜) / 3) 0 ((4 : 𝕜) / 15) ((8 : 𝕜) / 5) (by norm_num)
  have hSchur : IsUnit ((1 - τ₂ • H) + τ₂ • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)) := by
    have hProd : addPsi1 G₁ * addPsi3Transpose H_sub G₁ = mat2x1 0 ((1 : 𝕜) / 2) 0 1 := by
      rw [hPsi1_eq, hPsi3_eq]; refine fin2x1_ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [mat2x1, Matrix.mul_apply]; norm_num
    have hSum : (1 - τ₂ • H) + τ₂ • (addPsi1 G₁ * addPsi3Transpose H_sub G₁) =
        mat2x1 ((3 : 𝕜) / 4) ((1 : 𝕜) / 16) ((-1 : 𝕜) / 8) ((3 : 𝕜) / 4) := by
      rw [hProd]; dsimp only [H, witnessH, τ₂]; rw [one_sub_smul_mat2x1]
      refine fin2x1_ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [mat2x1] <;> norm_num
    rw [hSum]
    exact mat2x1_isUnit ((3 : 𝕜) / 4) ((1 : 𝕜) / 16) ((-1 : 𝕜) / 8) ((3 : 𝕜) / 4)
      ((96 : 𝕜) / 73) ((-8 : 𝕜) / 73) ((16 : 𝕜) / 73) ((96 : 𝕜) / 73) (by norm_num)
  have hCollin : firstBlockProj 3 1 𝕜 * R_hat₂ -
      (blockEyePad 2 1 𝕜 - τ₂ • blockExtendHessenberg H H_sub) * Z₂ = G₁ * W₂ := by
    rw [hG₁_eq, Matrix.blockEyePad_sub_smul_blockExtendHessenberg, Matrix.blockExtendHessenberg_def]
    ext ⟨b, r⟩ c; fin_cases r; fin_cases c
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    induction b using Fin.lastCases with
    | cast b' =>
      simp only [Matrix.blockPadTop_apply_castSucc, Matrix.blockPadBottom_apply_castSucc]
      fin_cases b' <;> simp [H, witnessH, mat2x1, Z₂, W₂, R_hat₂, τ₂] <;> norm_num
    | last =>
      simp only [Matrix.blockPadTop_apply_last, Matrix.blockPadBottom_apply_last]
      simp [H_sub, Z₂, W₂, R_hat₂, τ₂]; norm_num
  exact ⟨hM₁_unit, hZ₁_ls, hPsi2_unit, hM₂, hSchur, hCollin⟩

/-- Concrete `Fin 3` (`m = 2, p = 1`) non-vacuity witness over `[RCLike 𝕜]` simultaneously
satisfying all hypotheses of the seed-system Woodbury relation, additional-system Schur/Woodbury
collinearity relation, and Ritz-pair residual representation with a non-diagonal `H`. -/
theorem exists_fomGmresWoodbury_witnesses (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 3) (Fin 3) 𝕜) (V : Matrix (Fin 3) (Fin 2 × Fin 1) 𝕜)
      (H P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜) (μ : Fin 2 × Fin 1 → 𝕜)
      (V_next : Matrix (Fin 3) (Fin 1) 𝕜) (H_sub : Matrix (Fin 1) (Fin 1) 𝕜)
      (τ₁ τ₂ : 𝕜) (R_hat₁ R_hat₂ : Matrix (Fin 1) (Fin 1) 𝕜)
      (Z₁ Z₂ : Matrix (Fin 2 × Fin 1) (Fin 1) 𝕜) (W₂ : Matrix (Fin 1) (Fin 1) 𝕜),
      let G₁ := firstBlockProj 3 1 𝕜 * R_hat₁ -
        (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub) * Z₁
      A⁻¹.IsBlockArnoldiDecomp V H V_next H_sub ∧
      H = P * Matrix.diagonal μ * P⁻¹ ∧
      IsUnit P ∧
      IsUnit (1 - τ₁ • H) ∧
      (blockEyePad 2 1 𝕜 - τ₁ • blockExtendHessenberg H H_sub).IsMatrixLeastSquaresSol
        (firstBlockProj 3 1 𝕜 * R_hat₁) Z₁ ∧
      IsUnit (addPsi2 G₁) ∧
      IsUnit (1 - τ₂ • H) ∧
      IsUnit ((1 - τ₂ • H) + τ₂ • (addPsi1 G₁ * addPsi3Transpose H_sub G₁)) ∧
      firstBlockProj 3 1 𝕜 * R_hat₂ -
        (blockEyePad 2 1 𝕜 - τ₂ • blockExtendHessenberg H H_sub) * Z₂ = G₁ * W₂ := by
  obtain ⟨hArn, hSpec, hP⟩ := witness_arnoldi_spec 𝕜
  obtain ⟨hM₁, hZ₁, hPsi2, hM₂, hSchur, hCollin⟩ := witness_collin 𝕜
  exact ⟨witnessA 𝕜, witnessV 𝕜, witnessH 𝕜, mat2x1 1 0 (-1) 1,
    (fun x ↦ if (x.1 : ℕ) = 0 then 2 else 3), witnessVNext 𝕜, 1, (4 : 𝕜)⁻¹, (8 : 𝕜)⁻¹, 1, 1,
    Matrix.of (fun x _ ↦ if (x.1 : ℕ) = 0 then (16 : 𝕜) / 9 else (8 : 𝕜) / 9),
    Matrix.of (fun x _ ↦ if (x.1 : ℕ) = 0 then (96 : 𝕜) / 73 else (16 : 𝕜) / 73),
    ((9 : 𝕜) / 73) • (1 : Matrix (Fin 1) (Fin 1) 𝕜),
    hArn, hSpec, hP, hM₁, hZ₁, hPsi2, hM₂, hSchur, hCollin⟩

end NonVacuityWitness

end Papers.arxiv_1405_0707
