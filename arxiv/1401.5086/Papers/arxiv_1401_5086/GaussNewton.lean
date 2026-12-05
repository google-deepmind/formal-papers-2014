module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus
public import Papers.arxiv_1401_5086.Multivariate
public import Papers.arxiv_1401_5086.Univariate
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Gauss-Newton Method Carriers and Wirtinger Identities

This module formalizes the Gauss-Newton matrix/vector carriers, smoothness, and Wirtinger
derivative calculus from Section 4.1 of `arXiv:1401.5086v1`:

- Block-Vandermonde and Weierstrass coefficient-vector carriers, Wirtinger Jacobian `J = ∂W`,
  and the Gauss-Newton iteration map `N_W(z) = z - J(z)† W(z)`.
- Smoothness (`ContDiffAt ℝ ⊤`) and Wirtinger derivative formulas for `W` and `J` on the joint
  regular locus: Lemma 4.1 (`JacobianOfC`), Lemma 4.2 (`(∂W^*/∂z_i) V† = 0`), Corollary 4.3
  (`(∂W^*/∂z_i) W = 0`, `(∂W^*/∂z_i) J = 0`, `∂‖W‖^2/∂z_i = W^* (∂W/∂z_i)`), and Corollary 4.4.

## Main declarations

- `Papers.«arxiv-1401.5086».evalVec`, `Papers.«arxiv-1401.5086».blockVandermonde`,
  `Papers.«arxiv-1401.5086».weierstrassCoeffVec`,
  `Papers.«arxiv-1401.5086».weierstrassJacobian`,
  `Papers.«arxiv-1401.5086».gaussNewtonMap`,
  `Papers.«arxiv-1401.5086».multResidualBlockJac`,
  `Papers.«arxiv-1401.5086».residualBlockJac`.
- `Papers.«arxiv-1401.5086».contDiffAt_weierstrassCoeffVec`,
  `Papers.«arxiv-1401.5086».contDiffAt_weierstrassJacobian`,
  `Papers.«arxiv-1401.5086».weierstrassJacobian_eq_pinv_mul`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_weierstrassCoeffVec_eq`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_weierstrassCoeffRow_mul_pinv`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_weierstrassCoeffVec_inner_eq_zero`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_weierstrassCoeffVec_orth_jacobian`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_normSq_weierstrassCoeffVec`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_pinv_jacobian_mulVec`.

## Source correspondence

- `Submitted.tex` §4.1 (Lemma 4.1 `JacobianOfC`, Lemma 4.2, Corollary 4.3, Corollary 4.4,
  L995–L1101).
-/

public section

namespace Papers.arxiv_1401_5086

open Complex ComplexConjugate Matrix TauCeti
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### Block-Vandermonde, Weierstrass Coefficient Vector, and Gauss-Newton Carriers -/

section GaussNewtonCarriers

/-- Evaluation vector `F(z) = (f_t(z_i))_{(t, i)}` in `EuclideanSpace ℂ (Σ _ : Fin N, Fin k)`. -/
noncomputable def evalVec {N n k : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
  WithLp.toLp 2 fun ⟨t, i⟩ ↦ f t (z i)

/-- Definitional formula for `evalVec`. -/
theorem evalVec_def {N n k : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    evalVec f z = WithLp.toLp 2 fun ⟨t, i⟩ ↦ f t (z i) := by
  rfl

/-- Coordinate evaluation of `evalVec`. -/
@[simp, grind =]
theorem evalVec_apply {N n k : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) (i : Fin k) :
    evalVec f z ⟨t, i⟩ = f t (z i) := by
  rfl

/-- Block-diagonal generalized Vandermonde matrix `V(z) = blockDiagonal' (t ↦ V_{B_t}(z))`. -/
def blockVandermonde {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    Matrix (Σ _ : Fin N, Fin k) (Σ t : Fin N, Fin (m t)) ℂ :=
  Matrix.blockDiagonal' fun t ↦ multVandermonde (B t) z

/-- Definitional formula for `blockVandermonde`. -/
theorem blockVandermonde_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    blockVandermonde B z = Matrix.blockDiagonal' fun t ↦ multVandermonde (B t) z := by
  rfl

/-- Entrywise evaluation of `blockVandermonde` on diagonal blocks. -/
@[simp, grind =]
theorem blockVandermonde_apply_eq {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) (i : Fin k) (r : Fin (m t)) :
    blockVandermonde B z ⟨t, i⟩ ⟨t, r⟩ = B t r (z i) := by
  rw [blockVandermonde_def, Matrix.blockDiagonal'_apply_eq, multVandermonde_apply]

/-- Entrywise vanishing of `blockVandermonde` on off-diagonal blocks. -/
theorem blockVandermonde_apply_ne {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) {t s : Fin N} (hts : t ≠ s)
    (i : Fin k) (r : Fin (m s)) :
    blockVandermonde B z ⟨t, i⟩ ⟨s, r⟩ = 0 := by
  rw [blockVandermonde_def]
  exact Matrix.blockDiagonal'_apply_ne (fun s ↦ multVandermonde (B s) z) i r hts

/-- Full row rank of `blockVandermonde B z` holds iff `z ∈ multJointRegLocus B k`. -/
theorem blockVandermonde_rank_eq_card_iff {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    (blockVandermonde B z).rank = Fintype.card (Σ _ : Fin N, Fin k) ↔
      z ∈ multJointRegLocus B k := by
  rw [blockVandermonde_def, rank_blockDiagonal'_eq_card_iff, mem_multJointRegLocus_iff]
  simp [mem_multRegLocus_iff]

/-- Global Weierstrass coefficient vector `W(z) = V(z)† F(z)` representing the coefficients of
`multWeierstrassMap B f (splitPoints z)` in the bases `B_1, ..., B_N`. -/
noncomputable def weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    EuclideanSpace ℂ (Σ t : Fin N, Fin (m t)) :=
  WithLp.toLp 2 ((blockVandermonde B (splitPoints z)).pinv *ᵥ (evalVec f (splitPoints z)).ofLp)

/-- Definitional formula for `weierstrassCoeffVec`. -/
theorem weierstrassCoeffVec_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    weierstrassCoeffVec B f z =
      WithLp.toLp 2
        ((blockVandermonde B (splitPoints z)).pinv *ᵥ (evalVec f (splitPoints z)).ofLp) := by
  rfl

/-- Blockwise coordinate formula for `weierstrassCoeffVec`:
`W(z)_{t, r} = (V_{B_t}(z)† f_t)_r`. -/
theorem weierstrassCoeffVec_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) (t : Fin N) (r : Fin (m t)) :
    weierstrassCoeffVec B f z ⟨t, r⟩ =
      ((multVandermonde (B t) (splitPoints z)).pinv *ᵥ (fun i ↦ f t (splitPoints z i))) r := by
  rw [weierstrassCoeffVec_def, PiLp.toLp_apply, blockVandermonde_def, blockDiagonal'_pinv,
    blockDiagonal'_mulVec]
  rfl

/-- Squared Euclidean norm of `weierstrassCoeffVec B f z` equals the perturbation norm squared
`multPerturbNormSq B (multWeierstrassMap B f (splitPoints z))`. -/
theorem norm_sq_weierstrassCoeffVec_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    ‖weierstrassCoeffVec B f z‖ ^ 2 =
      multPerturbNormSq B (multWeierstrassMap B f (splitPoints z)) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, multPerturbNormSq_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [multWeierstrassMap_apply,
    basisCoeffNormSq_eq_of_linearIndependent (hB t) (multInterp_eq_basisLinearComb (B t) _ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [weierstrassCoeffVec_apply]

/-- On `multJointRegLocus B k`, `V(z) *ᵥ W(z) = F(z)`. -/
theorem blockVandermonde_mulVec_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    blockVandermonde B (splitPoints z) *ᵥ (weierstrassCoeffVec B f z).ofLp =
      (evalVec f (splitPoints z)).ofLp := by
  rw [weierstrassCoeffVec_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    mul_pinv_eq_one_of_rank_eq_card_rows ((blockVandermonde_rank_eq_card_iff B _).mpr hz),
    Matrix.one_mulVec]

/-- Wirtinger Jacobian matrix `J(z) = ∂W(z)` with `(r, ij)` entry `∂W_r / ∂z_{ij}`. -/
noncomputable def weierstrassJacobian {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    Matrix (Σ t : Fin N, Fin (m t)) (Fin k × Fin n) ℂ :=
  Matrix.of fun r ij ↦
    wirtingerDeriv (fun w ↦ weierstrassCoeffVec B f w r) z (EuclideanSpace.single ij 1)

/-- Definitional formula for `weierstrassJacobian`. -/
theorem weierstrassJacobian_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    weierstrassJacobian B f z = Matrix.of fun r ij ↦
      wirtingerDeriv (fun w ↦ weierstrassCoeffVec B f w r) z (EuclideanSpace.single ij 1) := by
  rfl

/-- Entrywise evaluation of `weierstrassJacobian`. -/
@[simp, grind =]
theorem weierstrassJacobian_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) (r : Σ t : Fin N, Fin (m t)) (ij : Fin k × Fin n) :
    weierstrassJacobian B f z r ij =
      wirtingerDeriv (fun w ↦ weierstrassCoeffVec B f w r) z (EuclideanSpace.single ij 1) := by
  rfl

/-- Matrix-vector action of `weierstrassJacobian B f z` equals `TauCeti.wirtingerDeriv W z`. -/
theorem weierstrassJacobian_mulVec_eq_wirtingerDeriv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hW : DifferentiableAt ℝ (weierstrassCoeffVec B f) z)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    WithLp.toLp 2 (weierstrassJacobian B f z *ᵥ v.ofLp) =
      wirtingerDeriv (weierstrassCoeffVec B f) z v := by
  apply WithLp.ofLp_injective 2
  ext r
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have hv : v = ∑ ij : Fin k × Fin n, v ij • EuclideanSpace.single ij (1 : ℂ) := by
    apply WithLp.ofLp_injective 2
    ext ab
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
  calc
    ∑ ij : Fin k × Fin n, weierstrassJacobian B f z r ij * v ij
        = ∑ ij : Fin k × Fin n, v ij *
            wirtingerDeriv (weierstrassCoeffVec B f) z (EuclideanSpace.single ij 1) r := by
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [weierstrassJacobian_apply, ← wirtingerDeriv_euclideanSpace_apply hW, mul_comm]
    _ = wirtingerDeriv (weierstrassCoeffVec B f) z
          (∑ ij : Fin k × Fin n, v ij • EuclideanSpace.single ij (1 : ℂ)) r := by
      rw [map_sum]
      simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    _ = wirtingerDeriv (weierstrassCoeffVec B f) z v r := by rw [← hv]

/-- Gauss-Newton iteration map `N_W(z) = z - J(z)† W(z)` on `EuclideanSpace ℂ (Fin k × Fin n)`. -/
noncomputable def gaussNewtonMap {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    EuclideanSpace ℂ (Fin k × Fin n) :=
  z - WithLp.toLp 2 ((weierstrassJacobian B f z).pinv *ᵥ (weierstrassCoeffVec B f z).ofLp)

/-- Definitional formula for `gaussNewtonMap`. -/
theorem gaussNewtonMap_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    gaussNewtonMap B f z =
      z - WithLp.toLp 2 ((weierstrassJacobian B f z).pinv *ᵥ (weierstrassCoeffVec B f z).ofLp) := by
  rfl

/-- Block `D_t` of size `k × (k * n)` whose `i`-th row has `(f_t - p_t)'(z_i)` in block `i`. -/
noncomputable def multResidualBlockJac {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) :
    Matrix (Fin k) (Fin k × Fin n) ℂ :=
  Matrix.of fun i ij ↦
    if i = ij.1 then
      fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i) (EuclideanSpace.single ij.2 1)
    else 0

/-- Definitional formula for `multResidualBlockJac`. -/
theorem multResidualBlockJac_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) :
    multResidualBlockJac B f z t = Matrix.of fun i ij ↦
      if i = ij.1 then
        fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i)
          (EuclideanSpace.single ij.2 1)
      else 0 := by
  rfl

/-- Entrywise evaluation of `multResidualBlockJac`. -/
@[simp, grind =]
theorem multResidualBlockJac_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) (i : Fin k) (ij : Fin k × Fin n) :
    multResidualBlockJac B f z t i ij =
      if i = ij.1 then
        fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i)
          (EuclideanSpace.single ij.2 1)
      else 0 := by
  rfl

/-- Stacked residual Jacobian matrix `∇F - (∇V) W` of size `(N * k) × (k * n)`. -/
noncomputable def residualBlockJac {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    Matrix (Σ _ : Fin N, Fin k) (Fin k × Fin n) ℂ :=
  Matrix.of fun ti ij ↦ multResidualBlockJac B f (splitPoints z) ti.1 ti.2 ij

/-- Definitional formula for `residualBlockJac`. -/
theorem residualBlockJac_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    residualBlockJac B f z =
      Matrix.of fun ti ij ↦ multResidualBlockJac B f (splitPoints z) ti.1 ti.2 ij := by
  rfl

/-- Entrywise evaluation of `residualBlockJac`. -/
@[simp, grind =]
theorem residualBlockJac_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) (t : Fin N) (i : Fin k) (ij : Fin k × Fin n) :
    residualBlockJac B f z ⟨t, i⟩ ij = multResidualBlockJac B f (splitPoints z) t i ij := by
  rfl

end GaussNewtonCarriers

/-! ### Smoothness and Wirtinger Derivatives of `evalVec`, `blockVandermonde`, `W`, and `J` -/

section SmoothnessAndRegularity

private theorem contDiffAt_wirtingerDeriv_apply {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {x : V} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g x) (hmn : m + 1 ≤ n) (v : V) :
    ContDiffAt ℝ m (fun z ↦ wirtingerDeriv g z v) x := by
  have h (w : V) : ContDiffAt ℝ m (fun z ↦ fderiv ℝ g z w) x :=
    (hg.fderiv_right hmn).clm_apply contDiffAt_const
  simp only [TauCeti.wirtingerDeriv_apply]
  exact ((h v).sub ((h (I • v)).const_smul I)).const_smul _

/-- Continuous `ℂ`-linear projection extracting the `i`-th node `splitPoints z i` from
`z : EuclideanSpace ℂ (Fin k × Fin n)`. -/
noncomputable def splitPointCLM (k n : ℕ) (i : Fin k) :
    EuclideanSpace ℂ (Fin k × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ splitPoints z i
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2
        ext j
        simp [splitPoints_apply]
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2
        ext j
        simp [splitPoints_apply] }
    1
    fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [LinearMap.coe_mk, AddHom.coe_mk, splitPoints_apply]
      refine Finset.single_le_sum (f := fun s ↦ ∑ j : Fin n, ‖z (s, j)‖ ^ 2) ?_
        (Finset.mem_univ i)
      intro s _
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem splitPointCLM_apply (k n : ℕ) (i : Fin k) (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    splitPointCLM k n i z = splitPoints z i := by
  rfl

theorem splitPointCLM_single_eq (k n : ℕ) (i : Fin k) (j : Fin n) :
    splitPointCLM k n i (EuclideanSpace.single (i, j) (1 : ℂ)) = EuclideanSpace.single j 1 := by
  apply WithLp.ofLp_injective 2
  ext j'
  simp [splitPointCLM_apply, splitPoints_apply, Prod.mk.injEq]

theorem splitPointCLM_single_ne (k n : ℕ) {i i' : Fin k} (h : i ≠ i') (j : Fin n) :
    splitPointCLM k n i (EuclideanSpace.single (i', j) (1 : ℂ)) = 0 := by
  apply WithLp.ofLp_injective 2
  ext j'
  simp [splitPointCLM_apply, splitPoints_apply, Prod.mk.injEq, h]

private theorem isEntireOn_comp_splitPoint {n k : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : IsEntireOn n g) (i : Fin k) (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    AnalyticAt ℂ (fun w ↦ g (splitPoints w i)) z := by
  have hg_at : AnalyticAt ℂ g (splitPointCLM k n i z) := by
    rw [splitPointCLM_apply]
    exact (isEntireOn_iff.mp hg) (splitPoints z i) (Set.mem_univ _)
  have hcomp : AnalyticAt ℂ (fun w ↦ g (splitPointCLM k n i w)) z :=
    hg_at.comp ((splitPointCLM k n i).analyticAt z)
  simpa only [splitPointCLM_apply] using hcomp

private theorem hasFDerivAt_complex_comp_splitPoint {n k : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : IsEntireOn n g) (i : Fin k) (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    HasFDerivAt (fun w ↦ g (splitPoints w i))
      ((fderiv ℂ g (splitPoints z i)).comp (splitPointCLM k n i)) z :=
  ((isEntireOn_iff.mp hg) (splitPoints z i)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp z (splitPointCLM k n i).hasFDerivAt

theorem differentiableAt_complex_evalVec {N n k : ℕ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hf : ∀ t, IsEntireOn n (f t))
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    DifferentiableAt ℂ (fun w ↦ evalVec f (splitPoints w)) z := by
  rw [differentiableAt_complex_euclideanSpace_iff]
  rintro ⟨t, i⟩
  exact (isEntireOn_comp_splitPoint (hf t) i z).differentiableAt

theorem contDiffAt_evalVec {N n k : ℕ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} (hf : ∀ t, IsEntireOn n (f t))
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    ContDiffAt ℝ ⊤ (fun w ↦ evalVec f (splitPoints w)) z := by
  let symmCLM : ((Σ _ : Fin N, Fin k) → ℂ) →L[ℝ] EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
    ((EuclideanSpace.equiv (Σ _ : Fin N, Fin k) ℂ).symm :
      ((Σ _ : Fin N, Fin k) → ℂ) →L[ℂ] EuclideanSpace ℂ (Σ _ : Fin N, Fin k)).restrictScalars ℝ
  have hpi : ContDiffAt ℝ ⊤ (fun w (ti : Σ _ : Fin N, Fin k) ↦ f ti.1 (splitPoints w ti.2)) z :=
    contDiffAt_pi.mpr fun ⟨t, i⟩ ↦
      ((isEntireOn_comp_splitPoint (hf t) i z).contDiffAt (n := ⊤)).restrict_scalars ℝ
  exact symmCLM.contDiff.contDiffAt.comp z hpi

theorem differentiableAt_complex_blockVandermonde {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    DifferentiableAt ℂ (fun w ↦ blockVandermonde B (splitPoints w)) z := by
  rw [differentiableAt_complex_matrix_iff]
  rintro ⟨t, i⟩ ⟨s, r⟩
  by_cases hst : t = s
  · subst hst
    simpa only [blockVandermonde_apply_eq] using
      (isEntireOn_comp_splitPoint (hB t r) i z).differentiableAt
  · have hzero : (fun w ↦ blockVandermonde B (splitPoints w) ⟨t, i⟩ ⟨s, r⟩) = fun _ ↦ (0 : ℂ) := by
      ext w
      exact blockVandermonde_apply_ne B (splitPoints w) hst i r
    rw [hzero]
    exact differentiableAt_const _

theorem contDiffAt_blockVandermonde {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    ContDiffAt ℝ ⊤ (fun w ↦ blockVandermonde B (splitPoints w)) z := by
  rw [contDiffAt_matrix_iff]
  rintro ⟨t, i⟩ ⟨s, r⟩
  by_cases hst : t = s
  · subst hst
    simpa only [blockVandermonde_apply_eq] using
      ((isEntireOn_comp_splitPoint (hB t r) i z).contDiffAt (n := ⊤)).restrict_scalars ℝ
  · have hzero : (fun w ↦ blockVandermonde B (splitPoints w) ⟨t, i⟩ ⟨s, r⟩) = fun _ ↦ (0 : ℂ) := by
      ext w
      exact blockVandermonde_apply_ne B (splitPoints w) hst i r
    rw [hzero]
    exact contDiffAt_const

theorem contDiffAt_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    ContDiffAt ℝ ⊤ (weierstrassCoeffVec B f) z := by
  have hV : ContDiffAt ℝ ⊤ (fun w ↦ blockVandermonde B (splitPoints w)) z :=
    contDiffAt_blockVandermonde hB z
  have hP : ContDiffAt ℝ ⊤ (fun w ↦ (blockVandermonde B (splitPoints w)).pinv) z :=
    contDiffAt_pinv_of_rank_eq_card_rows hV ((blockVandermonde_rank_eq_card_iff B _).mpr hz)
  have hF : ContDiffAt ℝ ⊤ (fun w ↦ evalVec f (splitPoints w)) z :=
    contDiffAt_evalVec hf z
  exact (isBoundedBilinearMap_toLp_mulVec.contDiff.contDiffAt).comp z (hP.prodMk hF)

theorem differentiableAt_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    DifferentiableAt ℝ (weierstrassCoeffVec B f) z :=
  (contDiffAt_weierstrassCoeffVec hB hf hz).differentiableAt (by simp)

theorem contDiffAt_weierstrassJacobian {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    ContDiffAt ℝ ⊤ (weierstrassJacobian B f) z := by
  rw [contDiffAt_matrix_iff]
  intro r ij
  have hW : ContDiffAt ℝ ⊤ (fun w ↦ weierstrassCoeffVec B f w r) z := by
    let proj : EuclideanSpace ℂ (Σ t : Fin N, Fin (m t)) →L[ℝ] ℂ :=
      ((ContinuousLinearMap.proj r).comp
        (EuclideanSpace.equiv (Σ t : Fin N, Fin (m t)) ℂ :
          EuclideanSpace ℂ (Σ t : Fin N, Fin (m t)) →L[ℂ]
            (Σ t : Fin N, Fin (m t)) → ℂ)).restrictScalars ℝ
    exact proj.contDiff.contDiffAt.comp z (contDiffAt_weierstrassCoeffVec hB hf hz)
  simpa only [weierstrassJacobian_apply] using
    contDiffAt_wirtingerDeriv_apply hW (by simp) (EuclideanSpace.single ij 1)

theorem differentiableAt_weierstrassJacobian {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    DifferentiableAt ℝ (weierstrassJacobian B f) z :=
  (contDiffAt_weierstrassJacobian hB hf hz).differentiableAt (by simp)

end SmoothnessAndRegularity

/-! ### Lemma 4.1, Lemma 4.2, Corollary 4.3, and Corollary 4.4 -/

section WirtingerIdentities

private theorem eventually_rank_blockVandermonde {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    ∀ᶠ w in 𝓝 z,
      (blockVandermonde B (splitPoints w)).rank = Fintype.card (Σ _ : Fin N, Fin k) :=
  (differentiableAt_complex_blockVandermonde hB z).continuousAt
    (IsOpen.mem_nhds isOpen_rank_eq_card_rows ((blockVandermonde_rank_eq_card_iff B _).mpr hz))

private theorem weierstrassCoeffVec_eventuallyEq_gram_mulVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    weierstrassCoeffVec B f =ᶠ[𝓝 z] fun w ↦
      WithLp.toLp 2 ((blockVandermonde B (splitPoints w))ᴴ *ᵥ
        (((blockVandermonde B (splitPoints w) * (blockVandermonde B (splitPoints w))ᴴ)⁻¹) *ᵥ
          (evalVec f (splitPoints w)).ofLp)) := by
  refine (eventually_rank_blockVandermonde hB hz).mono fun w hw ↦ ?_
  rw [weierstrassCoeffVec_def, pinv_eq_of_rank_eq_card_rows hw, ← Matrix.mulVec_mulVec]

/-- **Lemma 4.1 (`JacobianOfC`)** in vector form: on the joint regular locus,
`∂W(z) v = V(z)† (∂F(z) v - (∂V(z) v) W(z))`. -/
theorem wirtingerDeriv_weierstrassCoeffVec_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    wirtingerDeriv (weierstrassCoeffVec B f) z v =
      WithLp.toLp 2 ((blockVandermonde B (splitPoints z)).pinv *ᵥ
        ((wirtingerDeriv (fun w ↦ evalVec f (splitPoints w)) z v).ofLp -
          (wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w)) z v) *ᵥ
            (weierstrassCoeffVec B f z).ofLp)) := by
  let V : EuclideanSpace ℂ (Fin k × Fin n) →
      Matrix (Σ _ : Fin N, Fin k) (Σ t : Fin N, Fin (m t)) ℂ :=
    fun w ↦ blockVandermonde B (splitPoints w)
  let F : EuclideanSpace ℂ (Fin k × Fin n) → EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
    fun w ↦ evalVec f (splitPoints w)
  let M : EuclideanSpace ℂ (Fin k × Fin n) →
      Matrix (Σ _ : Fin N, Fin k) (Σ _ : Fin N, Fin k) ℂ :=
    fun w ↦ V w * (V w)ᴴ
  let G : EuclideanSpace ℂ (Fin k × Fin n) → EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
    fun w ↦ WithLp.toLp 2 ((M w)⁻¹ *ᵥ (F w).ofLp)
  have hV_c : DifferentiableAt ℂ V z := differentiableAt_complex_blockVandermonde hB z
  have hV_r : DifferentiableAt ℝ V z := hV_c.restrictScalars ℝ
  have hF_r : DifferentiableAt ℝ F z := (differentiableAt_complex_evalVec hf z).restrictScalars ℝ
  have hVh_r : DifferentiableAt ℝ (fun w ↦ (V w)ᴴ) z :=
    hV_r.hasFDerivAt.conjTranspose.differentiableAt
  have hM_r : DifferentiableAt ℝ M z :=
    (hV_r.hasFDerivAt.matrix_mul hVh_r.hasFDerivAt).differentiableAt
  have hM_unit : IsUnit (M z) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr
      ((blockVandermonde_rank_eq_card_iff B _).mpr hz)
  have hMinv_r : DifferentiableAt ℝ (fun w ↦ (M w)⁻¹) z :=
    (hM_r.hasFDerivAt.matrix_inv hM_unit).differentiableAt
  have hG_r : DifferentiableAt ℝ G z :=
    (hasFDerivAt_toLp_matrix_mulVec hMinv_r.hasFDerivAt hF_r.hasFDerivAt).differentiableAt
  have hVh_wirt : wirtingerDeriv (fun w ↦ (V w)ᴴ) z v = 0 := by
    rw [wirtingerDeriv_conjTranspose_eq_zero hV_c]
    rfl
  have hW_eq : weierstrassCoeffVec B f =ᶠ[𝓝 z] fun w ↦ WithLp.toLp 2 ((V w)ᴴ *ᵥ (G w).ofLp) :=
    weierstrassCoeffVec_eventuallyEq_gram_mulVec hB hz
  have hMG_eq : F =ᶠ[𝓝 z] fun w ↦ WithLp.toLp 2 (M w *ᵥ (G w).ofLp) := by
    refine (eventually_rank_blockVandermonde hB hz).mono fun w hw ↦ ?_
    have hUw : IsUnit (M w) :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr hw
    apply WithLp.ofLp_injective 2
    dsimp only [G, M]
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (M w) ((Matrix.isUnit_iff_isUnit_det _).mp hUw), Matrix.one_mulVec]
  have hdW : wirtingerDeriv (weierstrassCoeffVec B f) z v =
      WithLp.toLp 2 ((V z)ᴴ *ᵥ (wirtingerDeriv G z v).ofLp) := by
    rw [hW_eq.wirtingerDeriv_eq]
    rw [wirtingerDeriv_matrix_mulVec_apply hVh_r hG_r v, hVh_wirt, Matrix.zero_mulVec, zero_add]
  have hdF : wirtingerDeriv F z v =
      WithLp.toLp 2 (wirtingerDeriv M z v *ᵥ (G z).ofLp + M z *ᵥ (wirtingerDeriv G z v).ofLp) := by
    rw [hMG_eq.wirtingerDeriv_eq]
    exact wirtingerDeriv_matrix_mulVec_apply hM_r hG_r v
  have hdM : wirtingerDeriv M z v = wirtingerDeriv V z v * (V z)ᴴ := by
    rw [wirtingerDeriv_matrix_mul_apply hV_r hVh_r v, hVh_wirt, Matrix.mul_zero, add_zero]
  have hVG : (V z)ᴴ *ᵥ (G z).ofLp = (weierstrassCoeffVec B f z).ofLp := by
    have hz_eq := hW_eq.self_of_nhds
    exact (congrArg WithLp.ofLp hz_eq).symm
  have hdF_sol : M z *ᵥ (wirtingerDeriv G z v).ofLp =
      (wirtingerDeriv F z v).ofLp - wirtingerDeriv V z v *ᵥ (weierstrassCoeffVec B f z).ofLp := by
    have hof := congrArg WithLp.ofLp hdF
    rw [WithLp.ofLp_toLp, hdM, ← Matrix.mulVec_mulVec, hVG] at hof
    exact eq_sub_of_add_eq' hof.symm
  have hdG_sol : (wirtingerDeriv G z v).ofLp =
      (M z)⁻¹ *ᵥ ((wirtingerDeriv F z v).ofLp -
        wirtingerDeriv V z v *ᵥ (weierstrassCoeffVec B f z).ofLp) := by
    have hmul := congrArg (fun u ↦ (M z)⁻¹ *ᵥ u) hdF_sol
    rwa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (M z) ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit),
      Matrix.one_mulVec] at hmul
  rw [hdW, hdG_sol, Matrix.mulVec_mulVec,
    ← pinv_eq_of_rank_eq_card_rows ((blockVandermonde_rank_eq_card_iff B _).mpr hz)]

/-- Entrywise identity equating `residualBlockJac B f z` with `∂F(z) - (∂V(z)) W(z)`. -/
theorem residualBlockJac_eq_evalDeriv_sub_vandermondeDeriv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    (z : EuclideanSpace ℂ (Fin k × Fin n)) (t : Fin N) (i : Fin k) (ij : Fin k × Fin n) :
    residualBlockJac B f z ⟨t, i⟩ ij =
      wirtingerDeriv (fun w ↦ evalVec f (splitPoints w)) z (EuclideanSpace.single ij 1) ⟨t, i⟩ -
        (wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w)) z
          (EuclideanSpace.single ij 1) *ᵥ (weierstrassCoeffVec B f z).ofLp) ⟨t, i⟩ := by
  let v := EuclideanSpace.single ij (1 : ℂ)
  have hF_c : DifferentiableAt ℂ (fun w ↦ evalVec f (splitPoints w)) z :=
    differentiableAt_complex_evalVec hf z
  have hF_r : DifferentiableAt ℝ (fun w ↦ evalVec f (splitPoints w)) z := hF_c.restrictScalars ℝ
  have hF_entry : wirtingerDeriv (fun w ↦ evalVec f (splitPoints w)) z v ⟨t, i⟩ =
      if i = ij.1 then fderiv ℂ (f t) (splitPoints z i) (EuclideanSpace.single ij.2 1) else 0 := by
    rw [wirtingerDeriv_euclideanSpace_apply hF_r]
    have hfun : (fun w ↦ evalVec f (splitPoints w) ⟨t, i⟩) = fun w ↦ f t (splitPoints w i) :=
      funext fun w ↦ evalVec_apply f (splitPoints w) t i
    have hc : DifferentiableAt ℂ (fun w ↦ f t (splitPoints w i)) z :=
      (isEntireOn_comp_splitPoint (hf t) i z).differentiableAt
    rw [hfun, hc.wirtingerDeriv_eq_fderiv, (hasFDerivAt_complex_comp_splitPoint (hf t) i z).fderiv,
      ContinuousLinearMap.comp_apply]
    by_cases hii' : i = ij.1
    · subst hii'
      rw [splitPointCLM_single_eq]
      simp only [ite_true]
    · rw [splitPointCLM_single_ne k n hii', map_zero]
      simp only [hii', ite_false]
  have hV_c : DifferentiableAt ℂ (fun w ↦ blockVandermonde B (splitPoints w)) z :=
    differentiableAt_complex_blockVandermonde hB z
  have hV_r : DifferentiableAt ℝ (fun w ↦ blockVandermonde B (splitPoints w)) z :=
    hV_c.restrictScalars ℝ
  have hV_mul :
      (wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w)) z v *ᵥ
          (weierstrassCoeffVec B f z).ofLp) ⟨t, i⟩ =
        if i = ij.1 then
          ∑ r : Fin (m t),
            fderiv ℂ (B t r) (splitPoints z i) (EuclideanSpace.single ij.2 1) *
              weierstrassCoeffVec B f z ⟨t, r⟩
        else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single t]
    · simp_rw [wirtingerDeriv_matrix_apply hV_r]
      have hterm : ∀ r : Fin (m t),
          wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w) ⟨t, i⟩ ⟨t, r⟩) z v *
            weierstrassCoeffVec B f z ⟨t, r⟩ =
          if i = ij.1 then
            fderiv ℂ (B t r) (splitPoints z i) (EuclideanSpace.single ij.2 1) *
              weierstrassCoeffVec B f z ⟨t, r⟩
          else 0 := fun r ↦ by
        simp_rw [blockVandermonde_apply_eq]
        have hc : DifferentiableAt ℂ (fun w ↦ B t r (splitPoints w i)) z :=
          (isEntireOn_comp_splitPoint (hB t r) i z).differentiableAt
        rw [hc.wirtingerDeriv_eq_fderiv, (hasFDerivAt_complex_comp_splitPoint (hB t r) i z).fderiv,
          ContinuousLinearMap.comp_apply]
        by_cases hii' : i = ij.1
        · subst hii'
          rw [splitPointCLM_single_eq]
          simp only [ite_true]
        · rw [splitPointCLM_single_ne k n hii', map_zero, zero_mul]
          simp only [hii', ite_false]
      simp_rw [hterm]
      split_ifs <;> simp
    · intro s hst
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [wirtingerDeriv_matrix_apply hV_r]
      have hzero : (fun w ↦ blockVandermonde B (splitPoints w) ⟨t, i⟩ ⟨s, r⟩) = fun _ ↦ 0 := by
        ext w
        exact blockVandermonde_apply_ne B (splitPoints w) hst.symm i r
      rw [hzero, TauCeti.wirtingerDeriv_apply]
      simp
  have hp_fderiv :
      fderiv ℂ (multWeierstrassMap B f (splitPoints z) t) (splitPoints z i)
          (EuclideanSpace.single ij.2 1) =
        ∑ r : Fin (m t),
          fderiv ℂ (B t r) (splitPoints z i) (EuclideanSpace.single ij.2 1) *
            weierstrassCoeffVec B f z ⟨t, r⟩ := by
    have hp_eq : multWeierstrassMap B f (splitPoints z) t =
        fun x ↦ ∑ r : Fin (m t), weierstrassCoeffVec B f z ⟨t, r⟩ * B t r x := by
      ext x
      rw [multWeierstrassMap_apply, multInterp_eq_basisLinearComb, basisLinearComb_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [weierstrassCoeffVec_apply]
    have hsum_deriv : HasFDerivAt
        (fun x ↦ ∑ r : Fin (m t), weierstrassCoeffVec B f z ⟨t, r⟩ * B t r x)
        (∑ r : Fin (m t),
          weierstrassCoeffVec B f z ⟨t, r⟩ • fderiv ℂ (B t r) (splitPoints z i))
        (splitPoints z i) :=
      HasFDerivAt.fun_sum fun r _ ↦
        ((isEntireOn_iff.mp (hB t r)) (splitPoints z i)
          (Set.mem_univ _)).differentiableAt.hasFDerivAt.const_mul _
    rw [hp_eq, hsum_deriv.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  have hsub_fderiv :
      fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f (splitPoints z) t x) (splitPoints z i)
          (EuclideanSpace.single ij.2 1) =
        fderiv ℂ (f t) (splitPoints z i) (EuclideanSpace.single ij.2 1) -
          fderiv ℂ (multWeierstrassMap B f (splitPoints z) t) (splitPoints z i)
            (EuclideanSpace.single ij.2 1) := by
    have hft :=
      ((isEntireOn_iff.mp (hf t)) (splitPoints z i) (Set.mem_univ _)).differentiableAt
    have hpt : DifferentiableAt ℂ (multWeierstrassMap B f (splitPoints z) t) (splitPoints z i) := by
      have hp_eq : multWeierstrassMap B f (splitPoints z) t =
          fun x ↦ ∑ r : Fin (m t), weierstrassCoeffVec B f z ⟨t, r⟩ * B t r x := by
        ext x
        rw [multWeierstrassMap_apply, multInterp_eq_basisLinearComb, basisLinearComb_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [weierstrassCoeffVec_apply]
      rw [hp_eq]
      exact DifferentiableAt.fun_sum fun r _ ↦
        (((isEntireOn_iff.mp (hB t r)) (splitPoints z i)
          (Set.mem_univ _)).differentiableAt).const_mul _
    rw [fderiv_fun_sub hft hpt, sub_apply]
  rw [residualBlockJac_apply, multResidualBlockJac_apply, hF_entry, hV_mul]
  by_cases hii' : i = ij.1
  · subst hii'
    simp only [ite_true, hsub_fderiv, hp_fderiv]
  · simp [hii']

/-- **Lemma 4.1 (`JacobianOfC`)** in matrix form: `J(z) = V(z)† * residualBlockJac B f z`. -/
theorem weierstrassJacobian_eq_pinv_mul {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    weierstrassJacobian B f z =
      (blockVandermonde B (splitPoints z)).pinv * residualBlockJac B f z := by
  have hW : DifferentiableAt ℝ (weierstrassCoeffVec B f) z :=
    differentiableAt_weierstrassCoeffVec hB hf hz
  ext r ij
  rw [weierstrassJacobian_apply, ← wirtingerDeriv_euclideanSpace_apply hW,
    wirtingerDeriv_weierstrassCoeffVec_eq hB hf hz (EuclideanSpace.single ij 1),
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ti _ ↦ ?_
  rcases ti with ⟨t, i⟩
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact (residualBlockJac_eq_evalDeriv_sub_vandermondeDeriv hB hf z t i ij).symm

/-- Explicit formula for `conjWirtingerDeriv W z v` showing it lies in `range (1 - V† V)`. -/
theorem conjWirtingerDeriv_weierstrassCoeffVec_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    conjWirtingerDeriv (weierstrassCoeffVec B f) z v =
      WithLp.toLp 2
        ((1 - (blockVandermonde B (splitPoints z)).pinv * blockVandermonde B (splitPoints z)) *ᵥ
          ((wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w)) z v)ᴴ *ᵥ
            ((blockVandermonde B (splitPoints z) *
              (blockVandermonde B (splitPoints z))ᴴ)⁻¹ *ᵥ
              (evalVec f (splitPoints z)).ofLp))) := by
  let V : EuclideanSpace ℂ (Fin k × Fin n) →
      Matrix (Σ _ : Fin N, Fin k) (Σ t : Fin N, Fin (m t)) ℂ :=
    fun w ↦ blockVandermonde B (splitPoints w)
  let F : EuclideanSpace ℂ (Fin k × Fin n) → EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
    fun w ↦ evalVec f (splitPoints w)
  let M : EuclideanSpace ℂ (Fin k × Fin n) →
      Matrix (Σ _ : Fin N, Fin k) (Σ _ : Fin N, Fin k) ℂ :=
    fun w ↦ V w * (V w)ᴴ
  let G : EuclideanSpace ℂ (Fin k × Fin n) → EuclideanSpace ℂ (Σ _ : Fin N, Fin k) :=
    fun w ↦ WithLp.toLp 2 ((M w)⁻¹ *ᵥ (F w).ofLp)
  have hV_c : DifferentiableAt ℂ V z := differentiableAt_complex_blockVandermonde hB z
  have hV_r : DifferentiableAt ℝ V z := hV_c.restrictScalars ℝ
  have hF_c : DifferentiableAt ℂ F z := differentiableAt_complex_evalVec hf z
  have hF_r : DifferentiableAt ℝ F z := hF_c.restrictScalars ℝ
  have hVh_r : DifferentiableAt ℝ (fun w ↦ (V w)ᴴ) z :=
    hV_r.hasFDerivAt.conjTranspose.differentiableAt
  have hM_r : DifferentiableAt ℝ M z :=
    (hV_r.hasFDerivAt.matrix_mul hVh_r.hasFDerivAt).differentiableAt
  have hM_unit : IsUnit (M z) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr
      ((blockVandermonde_rank_eq_card_iff B _).mpr hz)
  have hMinv_r : DifferentiableAt ℝ (fun w ↦ (M w)⁻¹) z :=
    (hM_r.hasFDerivAt.matrix_inv hM_unit).differentiableAt
  have hG_r : DifferentiableAt ℝ G z :=
    (hasFDerivAt_toLp_matrix_mulVec hMinv_r.hasFDerivAt hF_r.hasFDerivAt).differentiableAt
  have hV_cw : conjWirtingerDeriv V z v = 0 := by
    rw [hV_c.conjWirtingerDeriv_eq_zero]
    rfl
  have hF_cw : conjWirtingerDeriv F z v = 0 := by
    rw [hF_c.conjWirtingerDeriv_eq_zero]
    rfl
  have hVh_cw : conjWirtingerDeriv (fun w ↦ (V w)ᴴ) z v = (wirtingerDeriv V z v)ᴴ :=
    conjWirtingerDeriv_conjTranspose_apply hV_r v
  have hM_cw : conjWirtingerDeriv M z v = V z * (wirtingerDeriv V z v)ᴴ := by
    rw [conjWirtingerDeriv_matrix_mul_apply hV_r hVh_r v, hV_cw, hVh_cw, Matrix.zero_mul, zero_add]
  have hMinv_cw : conjWirtingerDeriv (fun w ↦ (M w)⁻¹) z v =
      -(M z)⁻¹ * (V z * (wirtingerDeriv V z v)ᴴ) * (M z)⁻¹ := by
    rw [conjWirtingerDeriv_matrix_inv_apply hM_r hM_unit v, hM_cw]
  have hG_cw : conjWirtingerDeriv G z v =
      WithLp.toLp 2 ((-(M z)⁻¹ * V z) *ᵥ ((wirtingerDeriv V z v)ᴴ *ᵥ (G z).ofLp)) := by
    rw [conjWirtingerDeriv_matrix_mulVec_apply hMinv_r hF_r v, hF_cw, WithLp.ofLp_zero,
      Matrix.mulVec_zero, add_zero, hMinv_cw]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    dsimp only [G]
    rw [WithLp.ofLp_toLp]
    simp only [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have hW_eq : weierstrassCoeffVec B f =ᶠ[𝓝 z] fun w ↦ WithLp.toLp 2 ((V w)ᴴ *ᵥ (G w).ofLp) :=
    weierstrassCoeffVec_eventuallyEq_gram_mulVec hB hz
  rw [hW_eq.conjWirtingerDeriv_eq, conjWirtingerDeriv_matrix_mulVec_apply hVh_r hG_r v, hVh_cw,
    hG_cw]
  apply WithLp.ofLp_injective 2
  have hpinv : (V z).pinv = (V z)ᴴ * (M z)⁻¹ :=
    pinv_eq_of_rank_eq_card_rows ((blockVandermonde_rank_eq_card_iff B _).mpr hz)
  let u := (wirtingerDeriv V z v)ᴴ *ᵥ ((M z)⁻¹ *ᵥ (F z).ofLp)
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  have hG_ofLp : (G z).ofLp = (M z)⁻¹ *ᵥ (F z).ofLp := rfl
  change (wirtingerDeriv V z v)ᴴ *ᵥ (G z).ofLp +
      (V z)ᴴ *ᵥ ((-(M z)⁻¹ * V z) *ᵥ ((wirtingerDeriv V z v)ᴴ *ᵥ (G z).ofLp)) =
    (1 - (V z).pinv * V z) *ᵥ u
  rw [hG_ofLp]
  have hu₁ : (wirtingerDeriv V z v)ᴴ *ᵥ ((M z)⁻¹ *ᵥ (F z).ofLp) = u := rfl
  have hu₂ : (V z)ᴴ *ᵥ ((-(M z)⁻¹ * V z) *ᵥ u) = -(((V z).pinv * V z) *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← hpinv,
      Matrix.neg_mulVec]
  rw [hu₁, hu₂, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

/-- **Lemma 4.2** (`Submitted.tex:1045`): `(∂W^* / ∂z_i) V† = 0` in vector row-product form. -/
theorem conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v).ofLp ᵥ*
      (blockVandermonde B (splitPoints z)).pinv = 0 := by
  let V := blockVandermonde B (splitPoints z)
  let u := (wirtingerDeriv (fun w ↦ blockVandermonde B (splitPoints w)) z v)ᴴ *ᵥ
    ((V * Vᴴ)⁻¹ *ᵥ (evalVec f (splitPoints z)).ofLp)
  change star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v).ofLp ᵥ* V.pinv = 0
  have hcw : (conjWirtingerDeriv (weierstrassCoeffVec B f) z v).ofLp =
      (1 - V.pinv * V) *ᵥ u := by
    rw [conjWirtingerDeriv_weierstrassCoeffVec_eq hB hf hz v, WithLp.ofLp_toLp]
  have hherm : (1 - V.pinv * V)ᴴ = 1 - V.pinv * V := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (Matrix.isHermitian_pinv_mul V).eq]
  rw [hcw, Matrix.star_mulVec, Matrix.vecMul_vecMul, hherm, Matrix.sub_mul, Matrix.one_mul,
    Matrix.pinv_mul_self_mul_pinv, sub_self, Matrix.vecMul_zero]

/-- Wirtinger derivative of complex conjugation: `∂(star ∘ g) = star ∘ (\bar∂ g)`. -/
private theorem wirtingerDeriv_star_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    wirtingerDeriv (fun w ↦ star (g w)) x v = star (conjWirtingerDeriv g x v) := by
  have hc : HasFDerivAt (fun w ↦ star (g w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hg.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.star_def, smul_eq_mul, map_add, map_mul, map_inv₀,
    map_ofNat, Complex.conj_I]
  ring

/-- **Lemma 4.2** (`Submitted.tex:1045`) in literal 1-row matrix derivative form:
`∂(W^*)/∂v * V† = 0`. -/
theorem wirtingerDeriv_weierstrassCoeffRow_mul_pinv {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    wirtingerDeriv
        (fun w ↦ Matrix.of fun (_ : Fin 1) (r : Σ t : Fin N, Fin (m t)) ↦
          star (weierstrassCoeffVec B f w r)) z v *
      (blockVandermonde B (splitPoints z)).pinv = 0 := by
  let WRow : EuclideanSpace ℂ (Fin k × Fin n) →
      Matrix (Fin 1) (Σ t : Fin N, Fin (m t)) ℂ :=
    fun w ↦ Matrix.of fun _ r ↦ star (weierstrassCoeffVec B f w r)
  have hW_r : DifferentiableAt ℝ (weierstrassCoeffVec B f) z :=
    differentiableAt_weierstrassCoeffVec hB hf hz
  have hcomp : ∀ r : Σ t : Fin N, Fin (m t),
      DifferentiableAt ℝ (fun w ↦ weierstrassCoeffVec B f w r) z :=
    fun r ↦ (differentiableAt_euclideanSpace_iff.mp hW_r) r
  have hWRow_r : DifferentiableAt ℝ WRow z := by
    rw [differentiableAt_matrix_iff]
    intro _ r
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z (hcomp r)
  have horth := conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv hB hf hz v
  change wirtingerDeriv WRow z v * (blockVandermonde B (splitPoints z)).pinv = 0
  ext a ti
  fin_cases a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h0 := congrFun horth ti
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at h0
  calc
    ∑ r : Σ t : Fin N, Fin (m t),
        wirtingerDeriv WRow z v 0 r * (blockVandermonde B (splitPoints z)).pinv r ti
        = ∑ r : Σ t : Fin N, Fin (m t),
            star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) *
              (blockVandermonde B (splitPoints z)).pinv r ti := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [wirtingerDeriv_matrix_apply hWRow_r]
      have hstar : wirtingerDeriv (fun w ↦ WRow w 0 r) z v =
          star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) := by
        simpa only [WRow, Matrix.of_apply, conjWirtingerDeriv_euclideanSpace_apply hW_r] using
          wirtingerDeriv_star_apply (hcomp r) v
      rw [hstar]
    _ = 0 := h0

/-- **Corollary 4.3 (i)** (`Submitted.tex:1081`): `⟪\bar∂W(z) v, W(z)⟫_ℂ = 0`, i.e.,
`(∂W^*/∂z_i) W = 0`. -/
theorem conjWirtingerDeriv_weierstrassCoeffVec_inner_eq_zero {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    ⟪conjWirtingerDeriv (weierstrassCoeffVec B f) z v, weierstrassCoeffVec B f z⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, weierstrassCoeffVec_def,
    WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
    conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv hB hf hz v, zero_dotProduct]

/-- **Corollary 4.3 (ii)** (`Submitted.tex:1081`): `J(z)ᴴ *ᵥ \bar∂W(z) v = 0`, equivalent to
`(∂W^*/∂z_i) J = 0`. -/
theorem conjWirtingerDeriv_weierstrassCoeffVec_orth_jacobian {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    (weierstrassJacobian B f z)ᴴ *ᵥ
      (conjWirtingerDeriv (weierstrassCoeffVec B f) z v).ofLp = 0 := by
  have hrow : star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v).ofLp ᵥ*
      weierstrassJacobian B f z = 0 := by
    rw [weierstrassJacobian_eq_pinv_mul hB hf hz, ← Matrix.vecMul_vecMul,
      conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv hB hf hz v, Matrix.zero_vecMul]
  have hstar := congrArg star hrow
  simpa [Matrix.star_vecMul] using hstar

/-- **Corollary 4.3 (iii)** (`Submitted.tex:1081`):
`∂(‖W‖^2)/∂z_i = ⟪W, ∂W/∂z_i⟫_ℂ = W^* (∂W/∂z_i)`. -/
theorem wirtingerDeriv_normSq_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    wirtingerDeriv (fun w ↦ (‖weierstrassCoeffVec B f w‖ ^ 2 : ℂ)) z v =
      ⟪weierstrassCoeffVec B f z, wirtingerDeriv (weierstrassCoeffVec B f) z v⟫_ℂ := by
  have hW : DifferentiableAt ℝ (weierstrassCoeffVec B f) z :=
    differentiableAt_weierstrassCoeffVec hB hf hz
  have hcomp : ∀ r : Σ t : Fin N, Fin (m t),
      DifferentiableAt ℝ (fun w ↦ weierstrassCoeffVec B f w r) z :=
    fun r ↦ (differentiableAt_euclideanSpace_iff.mp hW) r
  have hnorm : (fun w : EuclideanSpace ℂ (Fin k × Fin n) ↦
        (‖weierstrassCoeffVec B f w‖ ^ 2 : ℂ)) =
      fun w : EuclideanSpace ℂ (Fin k × Fin n) ↦ ∑ r : Σ t : Fin N, Fin (m t),
        star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r := by
    ext w
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
  have hstar_diff : ∀ r : Σ t : Fin N, Fin (m t),
      DifferentiableAt ℝ (fun w ↦ star (weierstrassCoeffVec B f w r)) z :=
    fun r ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z (hcomp r)
  have hprod_diff : ∀ r : Σ t : Fin N, Fin (m t),
      DifferentiableAt ℝ
        (fun w ↦ star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z :=
    fun r ↦ (hstar_diff r).mul (hcomp r)
  have hsum_wirt :
      wirtingerDeriv
          (fun w ↦ ∑ r : Σ t : Fin N, Fin (m t),
            star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z =
        ∑ r : Σ t : Fin N, Fin (m t),
          wirtingerDeriv
            (fun w ↦ star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z := by
    ext u
    simp only [TauCeti.wirtingerDeriv_apply, sum_apply]
    have hfd : fderiv ℝ
        (fun w ↦ ∑ r : Σ t : Fin N, Fin (m t),
          star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z =
        ∑ r : Σ t : Fin N, Fin (m t),
          fderiv ℝ (fun w ↦ star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z :=
      (HasFDerivAt.fun_sum fun r _ ↦ (hprod_diff r).hasFDerivAt).fderiv
    rw [hfd]
    simp only [sum_apply, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [hnorm, hsum_wirt, sum_apply]
  have hterm : ∀ r : Σ t : Fin N, Fin (m t),
      wirtingerDeriv
          (fun w ↦ star (weierstrassCoeffVec B f w r) * weierstrassCoeffVec B f w r) z v =
        star (weierstrassCoeffVec B f z r) *
            wirtingerDeriv (weierstrassCoeffVec B f) z v r +
          star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) *
            weierstrassCoeffVec B f z r := fun r ↦ by
    have hsmul := TauCeti.wirtingerDeriv_smul_apply (hstar_diff r) (hcomp r) v
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, wirtingerDeriv_star_apply (hcomp r) v, wirtingerDeriv_euclideanSpace_apply hW,
      conjWirtingerDeriv_euclideanSpace_apply hW]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ r : Σ t : Fin N, Fin (m t),
      star (weierstrassCoeffVec B f z r) *
        wirtingerDeriv (weierstrassCoeffVec B f) z v r) =
      ⟪weierstrassCoeffVec B f z, wirtingerDeriv (weierstrassCoeffVec B f) z v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have h2 : (∑ r : Σ t : Fin N, Fin (m t),
      star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) *
        weierstrassCoeffVec B f z r) = 0 := by
    have h0 := conjWirtingerDeriv_weierstrassCoeffVec_inner_eq_zero hB hf hz v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
    calc
      ∑ r, star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) *
          weierstrassCoeffVec B f z r
          = ∑ r, weierstrassCoeffVec B f z r *
              star (conjWirtingerDeriv (weierstrassCoeffVec B f) z v r) :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = 0 := h0
  rw [h1, h2, add_zero]

/-- **Corollary 4.4** (`Submitted.tex:1088–1101`): at a stationary point `ξ` where
`J(ξ)ᴴ *ᵥ W(ξ) = 0` and `J(ξ)` has full column rank `k * n`,
`\bar∂(J† W)(ξ) v = (J(ξ)ᴴ J(ξ))⁻¹ (∂J(ξ) v)ᴴ W(ξ)`. -/
theorem conjWirtingerDeriv_pinv_jacobian_mulVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {ξ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hξ_reg : splitPoints ξ ∈ multJointRegLocus B k)
    (hξ_rank : (weierstrassJacobian B f ξ).rank = Fintype.card (Fin k × Fin n))
    (hξ_stat : (weierstrassJacobian B f ξ)ᴴ *ᵥ (weierstrassCoeffVec B f ξ).ofLp = 0)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    conjWirtingerDeriv
        (fun w ↦ WithLp.toLp 2
          ((weierstrassJacobian B f w).pinv *ᵥ (weierstrassCoeffVec B f w).ofLp)) ξ v =
      WithLp.toLp 2
        (((weierstrassJacobian B f ξ)ᴴ * weierstrassJacobian B f ξ)⁻¹ *ᵥ
          ((wirtingerDeriv (weierstrassJacobian B f) ξ v)ᴴ *ᵥ
            (weierstrassCoeffVec B f ξ).ofLp)) := by
  let J := @weierstrassJacobian N n k m B f
  let W := @weierstrassCoeffVec N n k m B f
  have hJ_r : DifferentiableAt ℝ J ξ := differentiableAt_weierstrassJacobian hB hf hξ_reg
  have hW_r : DifferentiableAt ℝ W ξ := differentiableAt_weierstrassCoeffVec hB hf hξ_reg
  have hJh_r : DifferentiableAt ℝ (fun w ↦ (J w)ᴴ) ξ :=
    hJ_r.hasFDerivAt.conjTranspose.differentiableAt
  have hJJ_r : DifferentiableAt ℝ (fun w ↦ (J w)ᴴ * J w) ξ :=
    (hJh_r.hasFDerivAt.matrix_mul hJ_r.hasFDerivAt).differentiableAt
  have hJJ_unit : IsUnit ((J ξ)ᴴ * J ξ) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr hξ_rank
  have hJJinv_r : DifferentiableAt ℝ (fun w ↦ ((J w)ᴴ * J w)⁻¹) ξ :=
    (hJJ_r.hasFDerivAt.matrix_inv hJJ_unit).differentiableAt
  have hJW_r : DifferentiableAt ℝ (fun w ↦ WithLp.toLp 2 ((J w)ᴴ *ᵥ (W w).ofLp)) ξ :=
    (hasFDerivAt_toLp_matrix_mulVec hJh_r.hasFDerivAt hW_r.hasFDerivAt).differentiableAt
  have hopen_rank : ∀ᶠ w in 𝓝 ξ, (J w).rank = Fintype.card (Fin k × Fin n) :=
    hJ_r.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_cols hξ_rank)
  have hev : (fun w ↦ WithLp.toLp 2 ((J w).pinv *ᵥ (W w).ofLp)) =ᶠ[𝓝 ξ]
      fun w ↦ WithLp.toLp 2 (((J w)ᴴ * J w)⁻¹ *ᵥ
        (WithLp.toLp 2 ((J w)ᴴ *ᵥ (W w).ofLp)).ofLp) := by
    refine hopen_rank.mono fun w hw ↦ ?_
    dsimp only
    rw [WithLp.ofLp_toLp, pinv_eq_of_rank_eq_card_cols hw, Matrix.mulVec_mulVec]
  rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_matrix_mulVec_apply hJJinv_r hJW_r v,
    WithLp.ofLp_toLp, hξ_stat, Matrix.mulVec_zero, zero_add,
    conjWirtingerDeriv_matrix_mulVec_apply hJh_r hW_r v,
    conjWirtingerDeriv_conjTranspose_apply hJ_r v,
    conjWirtingerDeriv_weierstrassCoeffVec_orth_jacobian hB hf hξ_reg v, add_zero,
    WithLp.ofLp_toLp]

end WirtingerIdentities

end Papers.arxiv_1401_5086
