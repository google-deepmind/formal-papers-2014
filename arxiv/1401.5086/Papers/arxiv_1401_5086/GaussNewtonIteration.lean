module

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus
public import Papers.arxiv_1401_5086.Multivariate
public import Papers.arxiv_1401_5086.GaussNewton

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss–Newton Iteration: Gram-Inverse Expansion, Local Contraction, and Counterexample

Formalizes Propositions 4.5 and 4.6 from `arXiv:1401.5086v1` (`Submitted.tex` §4.1, L1107–1229):
block Gram-inverse expansion of `Jᴴ * J`, `Jᴴ *ᵥ W`, and `gaussNewtonMap B f z`; stationary
fixed-point derivative bounds and `√2`-corrected local convergence; and a counterexample refuting
the literal unscaled inequality at `Submitted.tex:1119`. Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-1401.5086».weierstrassJacobian_conjTranspose_mul_self`,
  `Papers.«arxiv-1401.5086».weierstrassJacobian_conjTranspose_mulVec_coeffVec`,
  `Papers.«arxiv-1401.5086».gaussNewtonMap_eq_sum_gramInv`.
- `Papers.«arxiv-1401.5086».gaussNewtonMap_fixedPt_of_stat`,
  `Papers.«arxiv-1401.5086».fderiv_gaussNewtonMap_at_stat`,
  `Papers.«arxiv-1401.5086».stackedWirtingerBlock`,
  `Papers.«arxiv-1401.5086».norm_fderiv_gaussNewtonMap_le_sqrt_two_block`,
  `Papers.«arxiv-1401.5086».gaussNewtonMap_attractive_of_fderiv_lt_one`,
  `Papers.«arxiv-1401.5086».gaussNewtonMap_attractive_of_sqrt_two_block_lt_one`,
  `Papers.«arxiv-1401.5086».gaussNewtonMap_prop45_counterexample`.

## Source correspondence

- `Submitted.tex` §4.1 (Proposition 4.5 `GaussNewtonIteration`/`ineq`, L1107–L1170;
  Proposition 4.6 `G-Nformula`/`MultIt2`, L1174–L1229).

## Implementation notes

- At `Submitted.tex:1119–1128` and `1163–1169` (Proposition 4.5), the unscaled condition
  `‖J(ξ)†‖^2 * ‖[∂J(ξ) | \bar∂J(ξ)]‖ * ‖W(ξ)‖ < 1` omits the `√2` factor linking a vector
  `v` to `(v, \bar v)` in the 2-norm and does not ensure `ξ` is attractive or Lyapunov stable
  (`gaussNewtonMap_prop45_counterexample`).
-/

public section

namespace Papers.arxiv_1401_5086

open Complex ComplexConjugate Matrix TauCeti
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### Proposition 4.6: Block Gram-Inverse Formula for the Gauss–Newton Step -/
section Prop46

private theorem blockVandermonde_pinv_conjTranspose_mul_pinv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin k × Fin n)} (hz_reg : splitPoints z ∈ multJointRegLocus B k) :
    (blockVandermonde B (splitPoints z)).pinvᴴ * (blockVandermonde B (splitPoints z)).pinv =
      Matrix.blockDiagonal' fun t ↦ (multGram (B t) (splitPoints z))⁻¹ := by
  have hunit : ∀ t : Fin N, IsUnit (multGram (B t) (splitPoints z)) := fun t ↦ by
    rw [multGram_eq_mul_conjTranspose, Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card]
    simpa [mem_multRegLocus_iff] using mem_multJointRegLocus_iff.mp hz_reg t
  have hmul : blockVandermonde B (splitPoints z) * (blockVandermonde B (splitPoints z))ᴴ =
      Matrix.blockDiagonal' fun t ↦ multGram (B t) (splitPoints z) := by
    rw [blockVandermonde_def, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    congr 1; ext t i j; exact (multGram_eq_mul_conjTranspose _ _).symm ▸ rfl
  rw [← inv_self_mul_conjTranspose_eq ((blockVandermonde_rank_eq_card_iff B _).mpr hz_reg), hmul]
  exact inv_blockDiagonal' hunit

/-- **Proposition 4.6 (normal matrix decomposition)**:
`J(z)ᴴ * J(z) = ∑ t, D_t(z)ᴴ * M_{B_t}(z)⁻¹ * D_t(z)`. -/
theorem weierstrassJacobian_conjTranspose_mul_self {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz_reg : splitPoints z ∈ multJointRegLocus B k) :
    (weierstrassJacobian B f z)ᴴ * weierstrassJacobian B f z =
      ∑ t : Fin N, (multResidualBlockJac B f (splitPoints z) t)ᴴ *
        (multGram (B t) (splitPoints z))⁻¹ * multResidualBlockJac B f (splitPoints z) t := by
  rw [weierstrassJacobian_eq_pinv_mul hB hf hz_reg, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blockVandermonde B (splitPoints z)).pinvᴴ,
    blockVandermonde_pinv_conjTranspose_mul_pinv hz_reg, ← Matrix.mul_assoc]
  ext a b; rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) ?_ (residualBlockJac_apply B f z t i b)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single t]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, residualBlockJac_apply, Matrix.blockDiagonal'_apply_eq]
  · exact fun s hst ↦ Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_ne
      (fun t ↦ (multGram (B t) (splitPoints z))⁻¹) (k := s) (k' := t) j i hst, mul_zero]

/-- **Proposition 4.6 (gradient right-hand side)**:
`J(z)ᴴ *ᵥ W(z) = ∑ t, D_t(z)ᴴ *ᵥ (M_{B_t}(z)⁻¹ *ᵥ f_t(z))`. -/
theorem weierstrassJacobian_conjTranspose_mulVec_coeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz_reg : splitPoints z ∈ multJointRegLocus B k) :
    (weierstrassJacobian B f z)ᴴ *ᵥ (weierstrassCoeffVec B f z).ofLp =
      ∑ t : Fin N, (multResidualBlockJac B f (splitPoints z) t)ᴴ *ᵥ
        ((multGram (B t) (splitPoints z))⁻¹ *ᵥ fun i ↦ f t (splitPoints z i)) := by
  rw [weierstrassJacobian_eq_pinv_mul hB hf hz_reg, Matrix.conjTranspose_mul,
    weierstrassCoeffVec_def, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec
      (evalVec f (splitPoints z)).ofLp, blockVandermonde_pinv_conjTranspose_mul_pinv hz_reg]
  ext a; rw [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.conjTranspose_apply,
    residualBlockJac_apply, blockDiagonal'_mulVec, evalVec_apply]

/-- **Proposition 4.6 (`G-Nformula` / `MultIt2`)**: explicit block Gram-inverse formula for
`gaussNewtonMap B f z` at a regular full-column-rank point `z`. -/
theorem gaussNewtonMap_eq_sum_gramInv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz_reg : splitPoints z ∈ multJointRegLocus B k)
    (hz_rank : (weierstrassJacobian B f z).rank = Fintype.card (Fin k × Fin n)) :
    gaussNewtonMap B f z =
      z - WithLp.toLp 2
        ((∑ t : Fin N, (multResidualBlockJac B f (splitPoints z) t)ᴴ *
            (multGram (B t) (splitPoints z))⁻¹ * multResidualBlockJac B f (splitPoints z) t)⁻¹ *ᵥ
          (∑ t : Fin N, (multResidualBlockJac B f (splitPoints z) t)ᴴ *ᵥ
            ((multGram (B t) (splitPoints z))⁻¹ *ᵥ fun i ↦ f t (splitPoints z i)))) := by
  rw [gaussNewtonMap_def, pinv_eq_of_rank_eq_card_cols hz_rank, ← Matrix.mulVec_mulVec,
    weierstrassJacobian_conjTranspose_mul_self hB hf hz_reg,
    weierstrassJacobian_conjTranspose_mulVec_coeffVec hB hf hz_reg]

end Prop46

/-! ### Proposition 4.5: Stationary Fixed Points, Fréchet Derivative, and Contraction -/
section Prop45

/-- Any full-column-rank stationary point `J(ξ)ᴴ *ᵥ W(ξ) = 0` is a fixed point of
`gaussNewtonMap B f`. -/
theorem gaussNewtonMap_fixedPt_of_stat {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0) :
    gaussNewtonMap B f ξ = ξ := by
  rw [gaussNewtonMap_def, pinv_eq_of_rank_eq_card_cols hξ_rank, ← Matrix.mulVec_mulVec,
    hξ_stat, Matrix.mulVec_zero]; simp

/-- Wirtinger derivative `∂(J† W)(ξ)` at a full-column-rank stationary point `ξ`. -/
theorem wirtingerDeriv_pinv_jacobian_mulVec_at_stat {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    wirtingerDeriv (fun w ↦ WithLp.toLp 2
        ((weierstrassJacobian B f w).pinv *ᵥ (weierstrassCoeffVec B f w).ofLp)) ξ v =
      v + WithLp.toLp 2 (((weierstrassJacobian B f ξ)ᴴ * weierstrassJacobian B f ξ)⁻¹ *ᵥ
        ((conjWirtingerDeriv (weierstrassJacobian B f) ξ v)ᴴ *ᵥ
          (weierstrassCoeffVec B f ξ).ofLp)) := by
  let J := @weierstrassJacobian N n k m B f; let W := @weierstrassCoeffVec N n k m B f
  have hJ := differentiableAt_weierstrassJacobian hB hf hξ_reg
  have hW := differentiableAt_weierstrassCoeffVec hB hf hξ_reg
  have hJh := hJ.hasFDerivAt.conjTranspose.differentiableAt
  have hJJ_unit : IsUnit ((J ξ)ᴴ * J ξ) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr hξ_rank
  have hJJinv :=
    ((hJh.hasFDerivAt.matrix_mul hJ.hasFDerivAt).matrix_inv hJJ_unit).differentiableAt
  have hJW := (hasFDerivAt_toLp_matrix_mulVec hJh.hasFDerivAt hW.hasFDerivAt).differentiableAt
  have hev : (fun w ↦ WithLp.toLp 2 ((J w).pinv *ᵥ (W w).ofLp)) =ᶠ[𝓝 ξ] fun w ↦
      WithLp.toLp 2 (((J w)ᴴ * J w)⁻¹ *ᵥ (WithLp.toLp 2 ((J w)ᴴ *ᵥ (W w).ofLp)).ofLp) :=
    Filter.Eventually.mono (hJ.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_cols hξ_rank))
      fun w hw ↦ by dsimp only; rw [WithLp.ofLp_toLp, pinv_eq_of_rank_eq_card_cols hw,
        Matrix.mulVec_mulVec]
  rw [hev.wirtingerDeriv_eq, wirtingerDeriv_matrix_mulVec_apply hJJinv hJW v, WithLp.ofLp_toLp,
    hξ_stat, Matrix.mulVec_zero, zero_add, wirtingerDeriv_matrix_mulVec_apply hJh hW v,
    wirtingerDeriv_conjTranspose_apply hJ v, ← weierstrassJacobian_mulVec_eq_wirtingerDeriv hW v]
  apply WithLp.ofLp_injective 2; simp only [WithLp.ofLp_add]
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJJ_unit)
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_add,
    show (J ξ)ᴴ *ᵥ (J ξ *ᵥ v.ofLp) = ((J ξ)ᴴ * J ξ) *ᵥ v.ofLp from Matrix.mulVec_mulVec _ _ _]
  dsimp only [J] at hinv ⊢; rw [Matrix.mulVec_mulVec v.ofLp, hinv, Matrix.one_mulVec, add_comm]

/-- Real differentiability of `gaussNewtonMap B f` at any regular full-column-rank point `ξ`. -/
theorem differentiableAt_gaussNewtonMap {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n)) :
    DifferentiableAt ℝ (gaussNewtonMap B f) ξ := by
  rw [funext (gaussNewtonMap_def B f)]
  have hJ := differentiableAt_weierstrassJacobian hB hf hξ_reg
  exact differentiableAt_id.sub (hasFDerivAt_toLp_matrix_mulVec
    (differentiableAt_pinv_of_rank_eq_card_cols hJ hξ_rank).hasFDerivAt
    (differentiableAt_weierstrassCoeffVec hB hf hξ_reg).hasFDerivAt).differentiableAt

/-- Pointwise formula for the real Fréchet derivative of `gaussNewtonMap B f` at a regular
full-column-rank stationary point `ξ`. -/
theorem fderiv_gaussNewtonMap_at_stat {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    fderiv ℝ (gaussNewtonMap B f) ξ v =
      WithLp.toLp 2 (-(((weierstrassJacobian B f ξ)ᴴ * weierstrassJacobian B f ξ)⁻¹ *ᵥ
        ((fderiv ℝ (weierstrassJacobian B f) ξ v)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp))) := by
  let P : EuclideanSpace ℂ (Fin k × Fin n) → EuclideanSpace ℂ (Fin k × Fin n) := fun w ↦
    WithLp.toLp 2 ((weierstrassJacobian B f w).pinv *ᵥ (weierstrassCoeffVec B f w).ofLp)
  have hP : DifferentiableAt ℝ P ξ := (funext fun w ↦ by rw [gaussNewtonMap_def, sub_sub_cancel] :
    P = fun w ↦ w - gaussNewtonMap B f w) ▸
    differentiableAt_id.sub (differentiableAt_gaussNewtonMap hB hf hξ_reg hξ_rank)
  rw [show gaussNewtonMap B f = id - P from funext (gaussNewtonMap_def B f),
    fderiv_sub differentiableAt_id hP, sub_apply, fderiv_id, ContinuousLinearMap.id_apply,
    ← wirtingerDeriv_add_conjWirtingerDeriv P ξ v,
    wirtingerDeriv_pinv_jacobian_mulVec_at_stat hB hf hξ_reg hξ_rank hξ_stat v,
    conjWirtingerDeriv_pinv_jacobian_mulVec hB hf hξ_reg hξ_rank hξ_stat v]
  apply WithLp.ofLp_injective 2; simp only [WithLp.ofLp_sub, WithLp.ofLp_add]
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    show ∀ a b c : Fin k × Fin n → ℂ, a - (a + b + c) = -(b + c) from fun _ _ _ ↦ by abel,
    ← Matrix.mulVec_add, ← Matrix.add_mulVec, ← Matrix.conjTranspose_add,
    add_comm (conjWirtingerDeriv (weierstrassJacobian B f) ξ v),
    TauCeti.wirtingerDeriv_add_conjWirtingerDeriv]

/-- Explicit `HasFDerivAt` statement for `gaussNewtonMap B f` at a regular full-column-rank
stationary point `ξ`. -/
theorem hasFDerivAt_gaussNewtonMap_at_stat {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0) :
    HasFDerivAt (gaussNewtonMap B f)
      (-((mulVecLeftCLM ((weierstrassJacobian B f ξ)ᴴ * weierstrassJacobian B f ξ)⁻¹).comp
        ((mulVecRightCLM (weierstrassCoeffVec B f ξ)).comp
          ((Matrix.conjTransposeCLM (Σ t : Fin N, Fin (m t)) (Fin k × Fin n)).comp
            (fderiv ℝ (weierstrassJacobian B f) ξ))))) ξ := by
  refine (differentiableAt_gaussNewtonMap hB hf hξ_reg hξ_rank).hasFDerivAt.congr_fderiv ?_
  ext v ij; rw [fderiv_gaussNewtonMap_at_stat hB hf hξ_reg hξ_rank hξ_stat v]; simp

/-- Operator-norm bound on `fderiv ℝ (gaussNewtonMap B f) ξ` at a stationary point:
`‖D N_W(ξ)‖ ≤ ‖J(ξ)†‖^2 * ‖D J(ξ)‖ * ‖W(ξ)‖`. -/
theorem norm_fderiv_gaussNewtonMap_le {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0) :
    ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ ≤ ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
      ‖fderiv ℝ (weierstrassJacobian B f) ξ‖ * ‖weierstrassCoeffVec B f ξ‖ := by
  let Jξ := weierstrassJacobian B f ξ; let Wξ := weierstrassCoeffVec B f ξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let y : EuclideanSpace ℂ (Fin k × Fin n) := WithLp.toLp 2 ((Jξᴴ * Jξ)⁻¹ *ᵥ
    (WithLp.toLp 2 ((fderiv ℝ (weierstrassJacobian B f) ξ v)ᴴ *ᵥ Wξ.ofLp)).ofLp)
  rw [show fderiv ℝ (gaussNewtonMap B f) ξ v = -y from
    fderiv_gaussNewtonMap_at_stat hB hf hξ_reg hξ_rank hξ_stat v, norm_neg]
  calc ‖y‖ ≤ ‖(Jξᴴ * Jξ)⁻¹‖ * (‖(fderiv ℝ (weierstrassJacobian B f) ξ v)ᴴ‖ * ‖Wξ‖) :=
        (Matrix.l2_opNorm_mulVec _ _).trans (by gcongr; exact Matrix.l2_opNorm_mulVec _ _)
    _ ≤ ‖Jξ.pinv‖ ^ 2 * (‖fderiv ℝ (weierstrassJacobian B f) ξ‖ * ‖v‖ * ‖Wξ‖) := by
        rw [l2_opNorm_inv_conjTranspose_mul_self hξ_rank, Matrix.l2_opNorm_conjTranspose]
        gcongr; exact (fderiv ℝ (weierstrassJacobian B f) ξ).le_opNorm v
    _ = _ := by ring

/-- Wirtinger-split operator-norm bound on `fderiv ℝ (gaussNewtonMap B f) ξ`:
`‖D N_W(ξ)‖ ≤ ‖J(ξ)†‖^2 * (‖∂ J(ξ)‖ + ‖\bar∂ J(ξ)‖) * ‖W(ξ)‖`. -/
theorem norm_fderiv_gaussNewtonMap_le_wirtinger {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0) :
    ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ ≤ ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
      (‖wirtingerDeriv (weierstrassJacobian B f) ξ‖ +
        ‖conjWirtingerDeriv (weierstrassJacobian B f) ξ‖) * ‖weierstrassCoeffVec B f ξ‖ := by
  refine (norm_fderiv_gaussNewtonMap_le hB hf hξ_reg hξ_rank hξ_stat).trans ?_
  gcongr; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (weierstrassJacobian B f) ξ v, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((wirtingerDeriv _ ξ).le_opNorm v)
    ((conjWirtingerDeriv _ ξ).le_opNorm v))

private theorem norm_toLp_star {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (star x.ofLp)‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

/-- Stacked block-Wirtinger operator `[∂J(ξ) | \bar∂J(ξ)]` acting on `PiLp 2` pairs `(u₀, u₁)`
via `u ↦ ∂J(ξ)(u 0) + \bar∂J(ξ)(\bar{u 1})`, which is `ℂ`-linear. -/
noncomputable def stackedWirtingerBlock {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (ξ : EuclideanSpace ℂ (Fin k × Fin n)) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin k × Fin n)) →L[ℂ]
      Matrix (Σ t : Fin N, Fin (m t)) (Fin k × Fin n) ℂ :=
  let J := @weierstrassJacobian N n k m B f
  LinearMap.mkContinuous
    { toFun := fun u ↦
        wirtingerDeriv J ξ (u 0) + conjWirtingerDeriv J ξ (WithLp.toLp 2 (star (u 1).ofLp))
      map_add' := fun u v ↦ by
        rw [show (u + v) 0 = u 0 + v 0 from rfl, show WithLp.toLp 2 (star ((u + v) 1).ofLp) =
          WithLp.toLp 2 (star (u 1).ofLp) + WithLp.toLp 2 (star (v 1).ofLp) from
          WithLp.ofLp_injective 2 (by ext; simp), map_add, map_add]; abel
      map_smul' := fun c u ↦ by
        rw [show (c • u) 0 = c • u 0 from rfl, show WithLp.toLp 2 (star ((c • u) 1).ofLp) =
          (starRingEnd ℂ c) • WithLp.toLp 2 (star (u 1).ofLp) from
          WithLp.ofLp_injective 2 (by ext; simp), (wirtingerDeriv J ξ).map_smul,
          (conjWirtingerDeriv J ξ).map_smulₛₗ, RingHom.id_apply, Complex.conj_conj, smul_add] }
    (‖wirtingerDeriv J ξ‖ + ‖conjWirtingerDeriv J ξ‖) fun u ↦ by
      refine (norm_add_le _ _).trans ?_; rw [add_mul]
      exact add_le_add (((wirtingerDeriv J ξ).le_opNorm _).trans
        (by gcongr; exact PiLp.norm_apply_le u 0)) (((conjWirtingerDeriv J ξ).le_opNorm _).trans
        (by gcongr; exact (norm_toLp_star (u 1)).trans_le (PiLp.norm_apply_le u 1)))

/-- Definitional formula for `stackedWirtingerBlock`. -/
theorem stackedWirtingerBlock_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (ξ : EuclideanSpace ℂ (Fin k × Fin n)) :
    ⇑(stackedWirtingerBlock B f ξ) = fun u ↦
      wirtingerDeriv (weierstrassJacobian B f) ξ (u 0) +
        conjWirtingerDeriv (weierstrassJacobian B f) ξ (WithLp.toLp 2 (star (u 1).ofLp)) := by rfl

/-- Pointwise evaluation of `stackedWirtingerBlock`. -/
@[simp]
theorem stackedWirtingerBlock_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (ξ : EuclideanSpace ℂ (Fin k × Fin n))
    (u : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin k × Fin n))) :
    stackedWirtingerBlock B f ξ u =
      wirtingerDeriv (weierstrassJacobian B f) ξ (u 0) +
        conjWirtingerDeriv (weierstrassJacobian B f) ξ (WithLp.toLp 2 (star (u 1).ofLp)) := by rfl

/-- Sharp `√2`-factor bound on `‖fderiv ℝ (weierstrassJacobian B f) ξ‖` via
`stackedWirtingerBlock B f ξ`. -/
theorem norm_fderiv_weierstrassJacobian_le_sqrt_two_block {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (ξ : EuclideanSpace ℂ (Fin k × Fin n)) :
    ‖fderiv ℝ (weierstrassJacobian B f) ξ‖ ≤ Real.sqrt 2 * ‖stackedWirtingerBlock B f ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let u : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin k × Fin n)) :=
    WithLp.toLp 2 ![v, WithLp.toLp 2 (star v.ofLp)]
  have hu_norm : ‖u‖ = Real.sqrt 2 * ‖v‖ := (sq_eq_sq₀ (norm_nonneg u) (by positivity)).mp (by
    rw [PiLp.norm_sq_eq_of_L2]; change ∑ i : Fin 2, ‖u i‖ ^ 2 = _
    rw [Fin.sum_univ_two, show u 0 = v from rfl, show u 1 = WithLp.toLp 2 (star v.ofLp) from rfl,
      norm_toLp_star, mul_pow, Real.sq_sqrt zero_le_two]; ring)
  have heq : fderiv ℝ (weierstrassJacobian B f) ξ v = stackedWirtingerBlock B f ξ u := by
    rw [stackedWirtingerBlock_apply, show u 0 = v from rfl, show WithLp.toLp 2 (star (u 1).ofLp)
      = v from WithLp.ofLp_injective 2 (by ext ij; change star (star (v ij)) = v ij; simp),
      TauCeti.wirtingerDeriv_add_conjWirtingerDeriv]
  exact heq ▸ ((stackedWirtingerBlock B f ξ).le_opNorm u).trans_eq (by rw [hu_norm]; ring)

/-- **Sharp `√2`-corrected Proposition 4.5 derivative bound**:
`‖D N_W(ξ)‖ ≤ √2 * ‖J(ξ)†‖^2 * ‖[∂J(ξ) | \bar∂J(ξ)]‖ * ‖W(ξ)‖`. -/
theorem norm_fderiv_gaussNewtonMap_le_sqrt_two_block {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0) :
    ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ ≤ Real.sqrt 2 * ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
      ‖stackedWirtingerBlock B f ξ‖ * ‖weierstrassCoeffVec B f ξ‖ :=
  (norm_fderiv_gaussNewtonMap_le hB hf hξ_reg hξ_rank hξ_stat).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_fderiv_weierstrassJacobian_le_sqrt_two_block B f ξ) (sq_nonneg _))
      (norm_nonneg _)).trans_eq (by ring))

/-- General local contraction and attractiveness criterion at a fixed point `g ξ = ξ` where
`HasFDerivAt g g' ξ` and `‖g'‖ < 1`. -/
theorem attractive_fixedPt_of_fderiv_norm_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {g' : E →L[ℝ] E} {ξ : E}
    (hg_fix : g ξ = ξ) (hg_deriv : HasFDerivAt g g' ξ) (_hg_norm : ‖g'‖ < 1) :
    ∀ c ∈ Set.Ioo ‖g'‖ 1, ∃ r > 0, ∀ z ∈ Metric.ball ξ r,
      ‖g z - ξ‖ ≤ c * ‖z - ξ‖ ∧ (∀ m : ℕ, ‖g^[m] z - ξ‖ ≤ c ^ m * ‖z - ξ‖) ∧
        Filter.Tendsto (fun m ↦ g^[m] z) Filter.atTop (nhds ξ) := by
  intro c ⟨hc_lo, hc_hi⟩
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hg_deriv.isLittleO (sub_pos.mpr hc_lo))
  have hc_nn : 0 ≤ c := le_trans (norm_nonneg g') hc_lo.le
  have hstep : ∀ w ∈ Metric.ball ξ r, ‖g w - ξ‖ ≤ c * ‖w - ξ‖ := fun w hw ↦ by
    have hrem := hr_bound w hw; rw [hg_fix] at hrem
    have htri := (norm_add_le (g w - ξ - g' (w - ξ)) (g' (w - ξ))).trans
      (add_le_add hrem (g'.le_opNorm _))
    rw [sub_add_cancel] at htri; linarith
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  have hiter : ∀ m : ℕ, g^[m] z ∈ Metric.ball ξ r ∧ ‖g^[m] z - ξ‖ ≤ c ^ m * ‖z - ξ‖ := fun m ↦ by
    induction m with | zero => simpa using hz | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, Function.iterate_succ_apply']
        exact ((hstep _ ih.1).trans (mul_le_mul_of_nonneg_right hc_hi.le
          (norm_nonneg _))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using ih.1)
      · rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (hstep _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hc_nn)
  exact ⟨hstep z hz, fun m ↦ (hiter m).2, tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_hi).mul_const ‖z - ξ‖)
      (fun _ ↦ norm_nonneg _) fun m ↦ (hiter m).2)⟩

/-- Local contraction and convergence of `gaussNewtonMap B f` at a regular stationary point `ξ`
whenever `‖fderiv ℝ (gaussNewtonMap B f) ξ‖ < 1`. -/
theorem gaussNewtonMap_attractive_of_fderiv_lt_one {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0)
    (hlt : ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ < 1) :
    ∀ c ∈ Set.Ioo ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ 1, ∃ r > 0, ∀ z ∈ Metric.ball ξ r,
      ‖gaussNewtonMap B f z - ξ‖ ≤ c * ‖z - ξ‖ ∧
        (∀ s : ℕ, ‖(gaussNewtonMap B f)^[s] z - ξ‖ ≤ c ^ s * ‖z - ξ‖) ∧
        Filter.Tendsto (fun s ↦ (gaussNewtonMap B f)^[s] z) Filter.atTop (nhds ξ) :=
  attractive_fixedPt_of_fderiv_norm_lt_one (gaussNewtonMap_fixedPt_of_stat hξ_rank hξ_stat)
    (differentiableAt_gaussNewtonMap hB hf hξ_reg hξ_rank).hasFDerivAt hlt

/-- **Sharp `√2`-corrected Proposition 4.5**: at a regular full-column-rank stationary point `ξ`,
if `√2 * ‖J(ξ)†‖^2 * ‖stackedWirtingerBlock B f ξ‖ * ‖W(ξ)‖ < 1`, then `ξ` is an attractive
fixed point of `gaussNewtonMap B f` with geometric convergence in a neighborhood. -/
theorem gaussNewtonMap_attractive_of_sqrt_two_block_lt_one {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hB : ∀ t r, IsEntireOn n (B t r))
    (hf : ∀ t, IsEntireOn n (f t)) {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0)
    (hlt : Real.sqrt 2 * ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
      ‖stackedWirtingerBlock B f ξ‖ * ‖weierstrassCoeffVec B f ξ‖ < 1) :
    ∀ c ∈ Set.Ioo (Real.sqrt 2 * ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
        ‖stackedWirtingerBlock B f ξ‖ * ‖weierstrassCoeffVec B f ξ‖) 1,
      ∃ r > 0, ∀ z ∈ Metric.ball ξ r, ‖gaussNewtonMap B f z - ξ‖ ≤ c * ‖z - ξ‖ ∧
        (∀ s : ℕ, ‖(gaussNewtonMap B f)^[s] z - ξ‖ ≤ c ^ s * ‖z - ξ‖) ∧
        Filter.Tendsto (fun s ↦ (gaussNewtonMap B f)^[s] z) Filter.atTop (nhds ξ) :=
  let hle := norm_fderiv_gaussNewtonMap_le_sqrt_two_block hB hf hξ_reg hξ_rank hξ_stat
  fun c ⟨hc_lo, hc_hi⟩ ↦ gaussNewtonMap_attractive_of_fderiv_lt_one hB hf hξ_reg hξ_rank
    hξ_stat (lt_of_le_of_lt hle hlt) c ⟨lt_of_le_of_lt hle hc_lo, hc_hi⟩

end Prop45

/-! ### Counterexample to Literal Proposition 4.5 -/
section Counterexample

private theorem matrix_map_star_mul {a b c : Type*} [Fintype b]
    (X : Matrix a b ℂ) (Y : Matrix b c ℂ) : X.map star * Y.map star = (X * Y).map star := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private theorem pinv_map_star {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℂ) :
    (A.map star).pinv = A.pinv.map star := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [matrix_map_star_mul, matrix_map_star_mul, Matrix.mul_pinv_mul_self]
  · rw [matrix_map_star_mul, matrix_map_star_mul, Matrix.pinv_mul_self_mul_pinv]
  all_goals rw [matrix_map_star_mul, Matrix.IsHermitian]; ext i j; rw [Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.map_apply, star_star]
  · exact ((Matrix.isHermitian_mul_pinv A).apply j i).symm
  · exact ((Matrix.isHermitian_pinv_mul A).apply j i).symm

private abbrev exM (t : Fin 2) : ℕ := if t.val = 0 then 2 else 1

private noncomputable def exB : ∀ t : Fin 2, Fin (exM t) → EuclideanSpace ℂ (Fin 1) → ℂ
  | 0 => ![fun _ ↦ 1, fun x ↦ x 0]
  | 1 => ![fun _ ↦ 1]

private noncomputable def exf : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ
  | 0 => fun x ↦ 1 - (1 / 2 : ℂ) * (x 0) ^ 2
  | 1 => fun x ↦ (5 / 4 : ℂ) * x 0

private noncomputable def exCLM : EuclideanSpace ℂ (Fin 1 × Fin 1) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (0, 0)).comp (EuclideanSpace.equiv (Fin 1 × Fin 1) ℂ :
    EuclideanSpace ℂ (Fin 1 × Fin 1) →L[ℂ] (Fin 1 × Fin 1) → ℂ)

@[simp]
private theorem exCLM_apply (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) : exCLM z = z (0, 0) := rfl

private noncomputable def exDenom (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) : ℂ :=
  1 + exCLM z * star (exCLM z)

private theorem exDenom_ne_zero (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) : exDenom z ≠ 0 := by
  intro hz; have hre := congrArg Complex.re hz; simp only [exDenom, exCLM_apply,
    Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.zero_re] at hre
  nlinarith [sq_nonneg (z (0, 0)).re, sq_nonneg (z (0, 0)).im]

@[elab_as_elim]
private theorem ex_fin2_cases {P : Fin 2 → Prop} (t : Fin 2) (h0 : P 0) (h1 : P 1) : P t := by
  fin_cases t <;> assumption

@[elab_as_elim]
private theorem ex_sigma_cases {P : (Σ t : Fin 2, Fin (exM t)) → Prop}
    (r : Σ t : Fin 2, Fin (exM t)) (h00 : P ⟨0, (0 : Fin (exM 0))⟩)
    (h01 : P ⟨0, (1 : Fin (exM 0))⟩) (h10 : P ⟨1, (0 : Fin (exM 1))⟩) : P r := by
  rcases r with ⟨t, i⟩; fin_cases t <;> fin_cases i <;> assumption

private theorem ex_sum_sigma {α : Type*} [AddCommMonoid α]
    (g : (Σ t : Fin 2, Fin (exM t)) → α) : (∑ r, g r) =
      g ⟨0, (0 : Fin (exM 0))⟩ + g ⟨0, (1 : Fin (exM 0))⟩ + g ⟨1, (0 : Fin (exM 1))⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]; change (∑ i : Fin 2, _) + (∑ i : Fin 1, _) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one]

private theorem ex_sum_prod {α : Type*} [AddCommMonoid α] (g : Fin 1 × Fin 1 → α) :
    (∑ ij : Fin 1 × Fin 1, g ij) = g (0, 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]

private theorem ex_mem_jointRegLocus (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) :
    splitPoints z ∈ multJointRegLocus exB 1 := by
  refine mem_multJointRegLocus_iff.mpr fun t ↦ ?_; rw [mem_multRegLocus_iff]
  change (multVandermonde (exB t) (splitPoints z)).rank = Fintype.card (Fin 1)
  rw [← Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fin_one, Matrix.mul_apply]; induction t using ex_fin2_cases
  · change IsUnit (∑ j : Fin 2, _); rw [Fin.sum_univ_two]; simp [exB, multVandermonde_apply,
      splitPoints_apply]; simpa [exDenom] using exDenom_ne_zero z
  · change IsUnit (∑ j : Fin 1, _); simp [exB, multVandermonde_apply]

private theorem exW_entries (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) :
    weierstrassCoeffVec exB exf z ⟨0, (0 : Fin (exM 0))⟩ =
        (1 - (1 / 2 : ℂ) * exCLM z ^ 2) * (exDenom z)⁻¹ ∧
      weierstrassCoeffVec exB exf z ⟨0, (1 : Fin (exM 0))⟩ =
        star (exCLM z) * ((1 - (1 / 2 : ℂ) * exCLM z ^ 2) * (exDenom z)⁻¹) ∧
      weierstrassCoeffVec exB exf z ⟨1, (0 : Fin (exM 1))⟩ = (5 / 4 : ℂ) * exCLM z := by
  have hrank t : (multVandermonde (exB t) (splitPoints z)).rank = Fintype.card (Fin 1) := by
    simpa [mem_multRegLocus_iff] using mem_multJointRegLocus_iff.mp (ex_mem_jointRegLocus z) t
  have hgram0 : (multVandermonde (exB 0) (splitPoints z) *
      (multVandermonde (exB 0) (splitPoints z))ᴴ)⁻¹ = Matrix.of fun _ _ ↦ (exDenom z)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
      Matrix.of_apply, Matrix.one_apply_eq]; change (∑ r : Fin 2, _) * (exDenom z)⁻¹ = 1
    rw [Fin.sum_univ_two]; simp [exB, multVandermonde_apply, splitPoints_apply]
    simpa [exDenom] using mul_inv_cancel₀ (exDenom_ne_zero z)
  have hgram1 : (multVandermonde (exB 1) (splitPoints z) *
      (multVandermonde (exB 1) (splitPoints z))ᴴ)⁻¹ = Matrix.of fun _ _ ↦ (1 : ℂ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, exB])
  refine ⟨?_, ?_, ?_⟩ <;> [rw [weierstrassCoeffVec_apply, pinv_eq_of_rank_eq_card_rows (hrank 0),
      hgram0]; rw [weierstrassCoeffVec_apply, pinv_eq_of_rank_eq_card_rows (hrank 0), hgram0];
      rw [weierstrassCoeffVec_apply, pinv_eq_of_rank_eq_card_rows (hrank 1), hgram1]] <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, exB, exf, multVandermonde_apply] <;> ring

private theorem ex_isEntire :
    (∀ t r, IsEntireOn 1 (exB t r)) ∧ (∀ t, IsEntireOn 1 (exf t)) := by
  have hc1 : AnalyticOnNhd ℂ (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) Set.univ :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp (EuclideanSpace.equiv (Fin 1) ℂ :
      EuclideanSpace ℂ (Fin 1) →L[ℂ] Fin 1 → ℂ)).analyticOnNhd Set.univ
  refine ⟨fun t r ↦ isEntireOn_iff.mpr ?_, fun t ↦ isEntireOn_iff.mpr ?_⟩
  · induction t using ex_fin2_cases <;> fin_cases r <;>
      first | exact analyticOnNhd_const | simpa [exB] using hc1
  · induction t using ex_fin2_cases <;> first
      | exact analyticOnNhd_const.sub (analyticOnNhd_const.mul (hc1.pow 2))
      | exact analyticOnNhd_const.mul hc1

private theorem ex_linearIndependent : ∀ t, LinearIndependent ℂ (exB t) := fun t ↦ by
  induction t using ex_fin2_cases <;> refine Fintype.linearIndependent_iff.mpr fun c hc r ↦ ?_
  · have hz0 := congrFun hc 0; have hz1 := congrFun hc (EuclideanSpace.single 0 (1 : ℂ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz0 hz1
    have h0 : c 0 = 0 := by
      change (∑ x : Fin 2, c x * exB 0 x 0) = 0 at hz0; simpa [exB, Fin.sum_univ_two] using hz0
    have h1 : c 0 + c 1 = 0 := by
      change (∑ x : Fin 2, c x * exB 0 x (EuclideanSpace.single 0 1)) = 0 at hz1
      simpa [exB, Fin.sum_univ_two] using hz1
    rw [h0, zero_add] at h1; fin_cases r <;> assumption
  · fin_cases r; have hz0 := congrFun hc (0 : EuclideanSpace ℂ (Fin 1))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz0
    change (∑ x : Fin 1, c x * exB 1 x 0) = 0 at hz0; simpa [exB, Fin.sum_univ_one] using hz0

private theorem exJ_at_all (z : EuclideanSpace ℂ (Fin 1 × Fin 1)) :
    weierstrassJacobian exB exf z ⟨0, (0 : Fin (exM 0))⟩ (0, 0) =
        (1 - (1 / 2 : ℂ) * exCLM z ^ 2) * (-(exDenom z ^ 2)⁻¹ * star (exCLM z)) +
          (-exCLM z) * (exDenom z)⁻¹ ∧
      weierstrassJacobian exB exf z ⟨0, (1 : Fin (exM 0))⟩ (0, 0) =
        star (exCLM z) * weierstrassJacobian exB exf z ⟨0, (0 : Fin (exM 0))⟩ (0, 0) ∧
      weierstrassJacobian exB exf z ⟨1, (0 : Fin (exM 1))⟩ (0, 0) = (5 / 4 : ℂ) := by
  let cLR := exCLM.restrictScalars ℝ; let cStar := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp cLR
  let e₀ : EuclideanSpace ℂ (Fin 1 × Fin 1) := EuclideanSpace.single (0, 0) (1 : ℂ)
  have hW00_fd : HasFDerivAt
      (fun w ↦ (1 - (1 / 2 : ℂ) * exCLM w ^ 2) * (exDenom w)⁻¹) _ z :=
    ((hasFDerivAt_const (1 : ℂ) z).sub ((((hasDerivAt_pow 2 (exCLM z)).hasFDerivAt.comp z
      exCLM.hasFDerivAt).restrictScalars ℝ).const_mul (1 / 2 : ℂ))).fun_mul
      (((hasDerivAt_inv (exDenom_ne_zero z)).hasFDerivAt.restrictScalars ℝ).comp z
        ((hasFDerivAt_const (1 : ℂ) z).fun_add (cLR.hasFDerivAt.fun_mul cStar.hasFDerivAt)))
  have hW00_eq : (fun w ↦ weierstrassCoeffVec exB exf w ⟨0, (0 : Fin (exM 0))⟩) =
      fun w ↦ (1 - (1 / 2 : ℂ) * exCLM w ^ 2) * (exDenom w)⁻¹ := funext fun w ↦ (exW_entries w).1
  refine ⟨?_, ?_, ?_⟩
  · rw [weierstrassJacobian_apply, hW00_eq, TauCeti.wirtingerDeriv_apply, hW00_fd.fderiv]
    apply Complex.ext <;> simp [cLR, cStar, smul_eq_mul] <;> ring
  · have hcs : wirtingerDeriv cStar z e₀ = 0 := by
      rw [TauCeti.wirtingerDeriv_apply, cStar.hasFDerivAt.fderiv]
      apply Complex.ext <;> simp [cStar, cLR, e₀]
    rw [weierstrassJacobian_apply,
      show (fun w ↦ weierstrassCoeffVec exB exf w ⟨0, (1 : Fin (exM 0))⟩) =
        fun w ↦ cStar w • weierstrassCoeffVec exB exf w ⟨0, (0 : Fin (exM 0))⟩ from
        funext fun w ↦ by rw [(exW_entries w).2.1, ← (exW_entries w).1, smul_eq_mul]; rfl,
      TauCeti.wirtingerDeriv_smul_apply cStar.differentiableAt
        (hW00_eq.symm ▸ hW00_fd.differentiableAt) e₀, hcs]
    simp [weierstrassJacobian_apply, smul_eq_mul, cStar, cLR, e₀]
  · rw [weierstrassJacobian_apply, show (fun w ↦ weierstrassCoeffVec exB exf w
        ⟨1, (0 : Fin (exM 1))⟩) = ⇑((5 / 4 : ℂ) • exCLM) from funext fun w ↦ (exW_entries w).2.2,
      (((5 / 4 : ℂ) • exCLM).differentiableAt (x := z)).wirtingerDeriv_eq_fderiv,
      ContinuousLinearMap.fderiv]; simp

private theorem exJ_fderiv_zero (v : EuclideanSpace ℂ (Fin 1 × Fin 1))
    (r : Σ t : Fin 2, Fin (exM t)) (ij : Fin 1 × Fin 1) :
    fderiv ℝ (weierstrassJacobian exB exf) 0 v r ij =
      if r = ⟨0, (0 : Fin (exM 0))⟩ then -star (v (0, 0)) - v (0, 0) else 0 := by
  let cLR := exCLM.restrictScalars ℝ; let cStar := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp cLR
  have hdenom_diff : DifferentiableAt ℝ exDenom 0 :=
    (differentiableAt_const _).add (cLR.differentiableAt.fun_mul cStar.differentiableAt)
  have h00_fd : HasFDerivAt (fun z ↦
      weierstrassJacobian exB exf z ⟨0, (0 : Fin (exM 0))⟩ (0, 0)) (-cStar - cLR) 0 := by
    rw [show (fun z ↦ weierstrassJacobian exB exf z ⟨0, (0 : Fin (exM 0))⟩ (0, 0)) = fun z ↦
      ((1 - (1 / 2 : ℂ) * exCLM z ^ 2) * -(exDenom z ^ 2)⁻¹) * cStar z + (-cLR z) * (exDenom z)⁻¹
      from funext fun z ↦ by rw [(exJ_at_all z).1]; simp [cStar, cLR]; ring]
    exact (((((differentiableAt_const _).sub ((cLR.differentiableAt.pow 2).const_mul _)).mul
      ((hdenom_diff.pow 2).inv (pow_ne_zero 2 (exDenom_ne_zero 0))).neg).hasFDerivAt.mul
      cStar.hasFDerivAt).fun_add ((-cLR).hasFDerivAt.mul
      (hdenom_diff.inv (exDenom_ne_zero 0)).hasFDerivAt)).congr_fderiv
      (by ext w; simp [exDenom, cStar, cLR]; ring)
  have hfd : HasFDerivAt (weierstrassJacobian exB exf)
      (((matrixOfCLM (Σ t : Fin 2, Fin (exM t)) (Fin 1 × Fin 1)).restrictScalars ℝ).comp
        (ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun _ ↦
          if r = ⟨0, (0 : Fin (exM 0))⟩ then -cStar - cLR else 0)) 0 := by
    refine hasFDerivAt_matrix_of_entries fun r' ij' ↦ ?_
    obtain rfl : ij' = (0, 0) := Subsingleton.elim _ _; induction r' using ex_sigma_cases
    · simpa using h00_fd
    · rw [show (fun z ↦ weierstrassJacobian exB exf z ⟨0, (1 : Fin (exM 0))⟩ (0, 0)) =
        fun z ↦ cStar z * weierstrassJacobian exB exf z ⟨0, (0 : Fin (exM 0))⟩ (0, 0) from
        funext fun z ↦ by rw [(exJ_at_all z).2.1]; rfl]
      exact (cStar.hasFDerivAt.mul h00_fd).congr_fderiv
        (by ext w; rw [(exJ_at_all 0).1]; simp [cStar, cLR])
    · rw [show (fun z ↦ weierstrassJacobian exB exf z ⟨1, (0 : Fin (exM 1))⟩ (0, 0)) =
        fun _ ↦ (5 / 4 : ℂ) from funext fun z ↦ (exJ_at_all z).2.2]
      exact hasFDerivAt_const (𝕜 := ℝ) (5 / 4 : ℂ) _
  obtain rfl : ij = (0, 0) := Subsingleton.elim _ _
  rw [hfd.fderiv]; induction r using ex_sigma_cases <;> simp [matrixOfCLM_apply, cStar, cLR]

/-- **Refutation of literal Proposition 4.5 (`Submitted.tex:1119`, `ineq`)**:
there exists an entire over-constrained system (`N = 2, n = 1, k = 1`) and a regular
full-column-rank stationary point `ξ = 0` where the paper's unscaled block-norm inequality
`‖J(ξ)†‖^2 * ‖stackedWirtingerBlock B f ξ‖ * ‖W(ξ)‖ < 1` holds strictly (`16 √2 / 25 < 1`),
yet `fderiv ℝ (gaussNewtonMap B f) ξ e₀ = (32 / 25) • e₀`,
`1 < ‖fderiv ℝ (gaussNewtonMap B f) ξ‖`, and `ξ` is unstable (neither Lyapunov stable nor
attractive). -/
theorem gaussNewtonMap_prop45_counterexample :
    ∃ (m : Fin 2 → ℕ)
      (B : ∀ t : Fin 2, Fin (m t) → EuclideanSpace ℂ (Fin 1) → ℂ)
      (f : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ) (ξ : EuclideanSpace ℂ (Fin 1 × Fin 1)),
      1 < 2 ∧ (∀ t r, IsEntireOn 1 (B t r)) ∧ (∀ t, IsEntireOn 1 (f t)) ∧
      (∀ t, LinearIndependent ℂ (B t)) ∧ splitPoints ξ ∈ multJointRegLocus B 1 ∧
      (weierstrassJacobian B f ξ).rank = Fintype.card (Fin 1 × Fin 1) ∧
      (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0 ∧
      ‖(weierstrassJacobian B f ξ).pinv‖ ^ 2 *
          ‖stackedWirtingerBlock B f ξ‖ * ‖weierstrassCoeffVec B f ξ‖ < 1 ∧
      fderiv ℝ (gaussNewtonMap B f) ξ (EuclideanSpace.single (0, 0) (1 : ℂ)) =
        (32 / 25 : ℝ) • EuclideanSpace.single (0, 0) (1 : ℂ) ∧
      1 < ‖fderiv ℝ (gaussNewtonMap B f) ξ‖ ∧
      ∃ ε > 0, ∀ δ > 0, ∃ z ∈ Metric.ball ξ δ, ∃ s : ℕ,
        ε ≤ ‖(gaussNewtonMap B f)^[s] z - ξ‖ := by
  let ξ : EuclideanSpace ℂ (Fin 1 × Fin 1) := 0
  let e₀ : EuclideanSpace ℂ (Fin 1 × Fin 1) := EuclideanSpace.single (0, 0) (1 : ℂ)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h1n (v : EuclideanSpace ℂ (Fin 1 × Fin 1)) : ‖v (0, 0)‖ = ‖v‖ := (sq_eq_sq₀
    (norm_nonneg _) (norm_nonneg _)).mp (by rw [EuclideanSpace.norm_sq_eq, ex_sum_prod])
  have hWξ : ∀ r, weierstrassCoeffVec exB exf ξ r =
      if r = ⟨0, (0 : Fin (exM 0))⟩ then (1 : ℂ) else 0 := fun r ↦ by
    induction r using ex_sigma_cases <;> [rw [(exW_entries ξ).1];
      rw [(exW_entries ξ).2.1]; rw [(exW_entries ξ).2.2]] <;> simp [ξ, exDenom]
  have hJξ : ∀ r ij, weierstrassJacobian exB exf ξ r ij =
      if r = ⟨1, (0 : Fin (exM 1))⟩ then (5 / 4 : ℂ) else 0 := fun r ij ↦ by
    obtain rfl : ij = (0, 0) := Subsingleton.elim _ _; induction r using ex_sigma_cases <;>
      [rw [(exJ_at_all ξ).1]; rw [(exJ_at_all ξ).2.1]; rw [(exJ_at_all ξ).2.2]] <;> simp [ξ]
  have hJJξ : (weierstrassJacobian exB exf ξ)ᴴ * weierstrassJacobian exB exf ξ =
      Matrix.of fun _ _ ↦ (25 / 16 : ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ex_sum_sigma, hJξ]; simp; norm_num
  have hJξ_rank : (weierstrassJacobian exB exf ξ).rank = Fintype.card (Fin 1 × Fin 1) := by
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card, hJJξ]
    refine ⟨⟨_, Matrix.of fun _ _ ↦ (16 / 25 : ℂ), ?_, ?_⟩, rfl⟩
    all_goals ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  have hJξ_stat :
      (weierstrassJacobian exB exf ξ)ᴴ *ᵥ (weierstrassCoeffVec exB exf ξ).ofLp = 0 := by
    ext ij; fin_cases ij; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      ex_sum_sigma, hJξ, hWξ]; simp
  have hJJ_inv : ((weierstrassJacobian exB exf ξ)ᴴ * weierstrassJacobian exB exf ξ)⁻¹ =
      Matrix.of fun _ _ ↦ (16 / 25 : ℂ) := Matrix.inv_eq_right_inv
    (by rw [hJJξ]; ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply])
  have hpinv_sq : ‖(weierstrassJacobian exB exf ξ).pinv‖ ^ 2 ≤ (16 / 25 : ℝ) := by
    rw [← l2_opNorm_inv_conjTranspose_mul_self hJξ_rank, hJJ_inv, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    change ‖WithLp.toLp 2 ((Matrix.of fun _ _ ↦ (16 / 25 : ℂ)) *ᵥ y.ofLp)‖ ≤ _
    rw [← h1n _, PiLp.toLp_apply]; simp [Matrix.mulVec, dotProduct, ex_sum_prod, h1n y]
  have hWξ_norm : ‖weierstrassCoeffVec exB exf ξ‖ = 1 := (sq_eq_sq₀ (norm_nonneg _)
    zero_le_one).mp (by rw [EuclideanSpace.norm_sq_eq, ex_sum_sigma, hWξ, hWξ, hWξ]; norm_num)
  have hblock_norm : ‖stackedWirtingerBlock exB exf ξ‖ ≤ Real.sqrt 2 := by
    have h01 : (⟨0, (1 : Fin (exM 0))⟩ : Σ t, Fin (exM t)) ≠ ⟨0, 0⟩ := by decide
    have h10 : (⟨1, (0 : Fin (exM 1))⟩ : Σ t, Fin (exM t)) ≠ ⟨0, 0⟩ := by decide
    have hb : ∀ u r ij, stackedWirtingerBlock exB exf ξ u r ij = if r = ⟨0, (0 : Fin (exM 0))⟩
        then -(u 0 (0, 0) + u 1 (0, 0)) else 0 := fun u r ij ↦ by
      rw [stackedWirtingerBlock_apply, Matrix.add_apply, TauCeti.wirtingerDeriv_apply,
        TauCeti.conjWirtingerDeriv_apply]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, ξ, exJ_fderiv_zero]
      split_ifs <;> [apply Complex.ext <;> simp [smul_eq_mul] <;> ring; simp]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun u ↦ ?_
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖WithLp.toLp 2 ((stackedWirtingerBlock exB exf ξ u) *ᵥ x.ofLp)‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, ex_sum_sigma]
    simp only [Matrix.mulVec, dotProduct, ex_sum_prod, hb, ite_true, h01, h10, ite_false,
      zero_mul, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul, norm_neg, h1n x]
    have hu_sq : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; change ∑ i : Fin 2, ‖u i‖ ^ 2 = _; rw [Fin.sum_univ_two]
    have htri : ‖u 0 (0, 0) + u 1 (0, 0)‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
      nlinarith [(norm_add_le (u 0 (0, 0)) (u 1 (0, 0))).trans_eq (by rw [h1n, h1n]),
        sq_nonneg (‖u 0‖ - ‖u 1‖), norm_nonneg (u 0 (0, 0) + u 1 (0, 0))]
    simp_rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith [sq_nonneg ‖x‖]
  have hineq : ‖(weierstrassJacobian exB exf ξ).pinv‖ ^ 2 * ‖stackedWirtingerBlock exB exf ξ‖ *
      ‖weierstrassCoeffVec exB exf ξ‖ < 1 := lt_of_le_of_lt (by rw [hWξ_norm]; gcongr :
      _ ≤ (16 / 25 : ℝ) * Real.sqrt 2 * 1) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) <| by
    rw [mul_one, mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  have hderiv_e0 : fderiv ℝ (gaussNewtonMap exB exf) ξ e₀ = (32 / 25 : ℝ) • e₀ := by
    rw [fderiv_gaussNewtonMap_at_stat ex_isEntire.1 ex_isEntire.2 (ex_mem_jointRegLocus ξ)
      hJξ_rank hJξ_stat e₀]; apply WithLp.ofLp_injective 2; ext ij; fin_cases ij
    simp only [Pi.neg_apply, hJJ_inv, Matrix.mulVec, dotProduct, ex_sum_prod, Matrix.of_apply,
      ex_sum_sigma, Matrix.conjTranspose_apply, ξ, exJ_fderiv_zero, hWξ, e₀]; norm_num
  have hnorm_gt : 1 < ‖fderiv ℝ (gaussNewtonMap exB exf) ξ‖ := by
    have hge := (fderiv ℝ (gaussNewtonMap exB exf) ξ).le_opNorm e₀
    rw [hderiv_e0, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one] at hge
    linarith
  let φ : ℝ → ℝ := fun t ↦ (gaussNewtonMap exB exf (t • e₀) (0, 0)).re
  have hφ_real : ∀ t : ℝ, gaussNewtonMap exB exf (t • e₀) = φ t • e₀ := fun t ↦ by
    have hc : exCLM (t • e₀) = (t : ℂ) := by simp [e₀, Complex.real_smul]
    have hW_real : star (weierstrassCoeffVec exB exf (t • e₀)).ofLp =
        (weierstrassCoeffVec exB exf (t • e₀)).ofLp := by
      ext r; simp only [Pi.star_apply]; induction r using ex_sigma_cases <;> [
        rw [(exW_entries _).1]; rw [(exW_entries _).2.1]; rw [(exW_entries _).2.2]] <;>
        simp [exDenom, hc]
    have hJ_real : (weierstrassJacobian exB exf (t • e₀)).map star =
        weierstrassJacobian exB exf (t • e₀) := by
      ext r ij; obtain rfl : ij = (0, 0) := Subsingleton.elim _ _; rw [Matrix.map_apply]
      induction r using ex_sigma_cases <;> [rw [(exJ_at_all _).1];
        rw [(exJ_at_all _).2.1, (exJ_at_all _).1]; rw [(exJ_at_all _).2.2]] <;> simp [exDenom, hc]
    have him : (gaussNewtonMap exB exf (t • e₀) (0, 0)).im = 0 := Complex.conj_eq_iff_im.mp (by
      change star (gaussNewtonMap exB exf (t • e₀) (0, 0)) = _
      rw [gaussNewtonMap_def, PiLp.sub_apply, WithLp.ofLp_toLp, star_sub,
        show star ((t • e₀) (0, 0)) = (t • e₀) (0, 0) by simp [e₀, Complex.real_smul]]
      congr 1; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg₂ (· * ·) (congrFun hW_real r)
        (by simpa [Matrix.map_apply] using congrFun (congrFun ((pinv_map_star _).symm.trans
          (congrArg Matrix.pinv hJ_real)) (0, 0)) r))
    apply WithLp.ofLp_injective 2; ext ij; fin_cases ij
    apply Complex.ext <;> simp [φ, him, e₀, Complex.real_smul]
  have hφ_iter (s : ℕ) (t : ℝ) : (gaussNewtonMap exB exf)^[s] (t • e₀) = (φ^[s] t) • e₀ := by
    induction s generalizing t with | zero => rfl | succ s ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hφ_real t, ih]
  have hφ_0 : φ 0 = 0 := by simpa [φ, ξ] using congrArg Complex.re (congrFun (congrArg
    WithLp.ofLp (gaussNewtonMap_fixedPt_of_stat hJξ_rank hJξ_stat)) (0, 0))
  have hφ_deriv : HasDerivAt φ (32 / 25) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      rw [show (fun t : ℝ ↦ t • e₀) = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight e₀) from rfl]
      simpa using ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀).hasFDerivAt.hasDerivAt
    exact (by simp [hderiv_e0, e₀] : (Complex.reCLM.comp (exCLM.restrictScalars ℝ))
      (fderiv ℝ (gaussNewtonMap exB exf) ξ e₀) = (32 / 25 : ℝ)) ▸
      (Complex.reCLM.comp (exCLM.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt 0
        ((by simpa [ξ] using (differentiableAt_gaussNewtonMap ex_isEntire.1 ex_isEntire.2
          (ex_mem_jointRegLocus ξ) hJξ_rank).hasFDerivAt : HasFDerivAt
          (gaussNewtonMap exB exf) _ ((0 : ℝ) • e₀)).comp_hasDerivAt 0 hline)
  obtain ⟨ε, hε_pos, hε_bound⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hφ_deriv.isLittleO (by norm_num : (0 : ℝ) < 32 / 25 - 11 / 10))
  refine ⟨exM, exB, exf, ξ, Nat.one_lt_two, ex_isEntire.1, ex_isEntire.2, ex_linearIndependent,
    ex_mem_jointRegLocus ξ, hJξ_rank, hJξ_stat, hineq, hderiv_e0, hnorm_gt, ε, hε_pos,
    fun δ hδ_pos ↦ ?_⟩
  let t : ℝ := min (δ / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  refine ⟨t • e₀, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show ξ = 0 from rfl, sub_zero, norm_smul,
      Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  · by_contra h_bounded; push Not at h_bounded
    have h_abs (s : ℕ) : |φ^[s] t| < ε := by simpa [hφ_iter s t, show ξ = 0 from rfl,
      norm_smul, Real.norm_eq_abs, he0_norm] using h_bounded s
    have hgrowth (s : ℕ) : (11 / 10 : ℝ) ^ s * t ≤ φ^[s] t := by
      induction s with | zero => simp | succ s ih =>
        have hp : 0 < φ^[s] t := lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) s) ht_pos) ih
        have hle := hε_bound (φ^[s] t) (by
          simpa [Real.dist_eq, abs_of_pos hp] using lt_of_le_of_lt (le_abs_self _) (h_abs s))
        rw [hφ_0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp.le,
          abs_le] at hle; rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (by linarith [hle.1])
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 11 / 10)).atTop_mul_const
        ht_pos) ε)
    linarith [hgrowth N, hN N le_rfl, le_abs_self (φ^[N] t), h_abs N]

end Counterexample

end Papers.arxiv_1401_5086
