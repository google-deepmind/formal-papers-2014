module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus
public import Papers.arxiv_1401_5086.Multivariate
public import Papers.arxiv_1401_5086.GaussNewton

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Multivariate Simplified Gauss–Newton Method and Pointwise-Minimum Fixed-Point Theorem

This module formalizes Section 4.2 of `arXiv:1401.5086v1`, developing the multivariate
simplified Gauss–Newton iteration and proving that local pointwise minimizers of the Weierstrass
perturbation objective are fixed points:

- Componentwise residual Jacobian `nodeResidualJac` (`J_z(z_i)`) and simplified Gauss–Newton step
  `multSimpStep` (Definition 4.8, `gmEWi`).
- Block-diagonal reduction of `residualBlockJac` (`residualBlockJac_submatrix_eq_blockDiagonal'`),
  full column-rank equivalence (`rank_residualBlockJac_eq_card_iff`), and exact equality between
  the stacked formula `SimpGNFormula` and `multSimpStep` (`simpGNFormula_eq_multSimpStep`).
- Complex differentiability and partial-derivative formula for the square-basis multivariate
  interpolant (Lemma 4.7, `PartialFormula`: `multInterp_differentiableAt_complex`,
  `multInterp_partial_eq`, `multInterp_hasFDerivAt_complex`).
- Stationarity and fixed-point theorem for local pointwise minima (Theorem 4.9,
  `MultSimpTheorem`: `multSimpStep_isFixedPt_of_localPointwiseMin`), common-roots fixed-point
  theorem (`multSimpStep_isFixedPt_of_common_roots`), and an inconsistent joint non-vacuity
  witness (`exists_multSimpStep_nonvacuous_fixedPt`).

## Source correspondence

- `Submitted.tex` §4.2 (`SimpGNFormula`, L1237–L1247; `MultAssump`, L1250–L1252;
  `PartialFormula`, L1256–L1269; `simpGN` / `gmEWi`, L1273–L1289;
  `MultSimpTheorem` / `MultPointwise` / `FixpointClaim`, L1294–L1321).

## Implementation notes

- At `Submitted.tex:1297`, `1299`, and `1310`, the printed display
  `|p_1(\vz, \tilde{\z}_i)|^2 + \cdots + |p_1(\vz, \tilde{\z}_i)|^2` repeats the subscript `1`
  for the intended sum `∑ t : Fin N, ‖p_t(z, ztilde_i)‖ ^ 2` (matching `Submitted.tex:1314`).
-/

public section

namespace Papers.arxiv_1401_5086

open Complex ComplexConjugate Matrix
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Topology

/-! ### Componentwise Reduction of `SimpGNFormula` and Definition 4.8 (`simpGN`) -/

section NodeResidualAndReduction

/-- Nodewise `N × n` Jacobian matrix `J_z(z_i)` of the residual map `x ↦ f(x) - p(z, x)` at
node `z i` (Definition 4.8, `Submitted.tex:1281`). -/
noncomputable def nodeResidualJac {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) : Matrix (Fin N) (Fin n) ℂ :=
  Matrix.of fun t j ↦
    fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i) (EuclideanSpace.single j 1)

/-- Definitional formula for `nodeResidualJac`. -/
theorem nodeResidualJac_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) :
    nodeResidualJac B f z i = Matrix.of fun t j ↦
      fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i)
        (EuclideanSpace.single j 1) := by
  rfl

/-- Entrywise evaluation of `nodeResidualJac`. -/
@[simp, grind =]
theorem nodeResidualJac_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) (t : Fin N) (j : Fin n) :
    nodeResidualJac B f z i t j =
      fderiv ℂ (fun x ↦ f t x - multWeierstrassMap B f z t x) (z i)
        (EuclideanSpace.single j 1) := by
  rfl

/-- Multivariate simplified Gauss–Newton iteration step
`z_i' = z_i - J_z(z_i)† f(z_i)` (Definition 4.8, `gmEWi`, `Submitted.tex:1286`). -/
noncomputable def multSimpStep {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) : Fin k → EuclideanSpace ℂ (Fin n) :=
  fun i ↦ z i - WithLp.toLp 2 ((nodeResidualJac B f z i).pinv *ᵥ (fun t ↦ f t (z i)))

/-- Definitional formula for `multSimpStep`. -/
theorem multSimpStep_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    multSimpStep B f z = fun i ↦
      z i - WithLp.toLp 2 ((nodeResidualJac B f z i).pinv *ᵥ (fun t ↦ f t (z i))) := by
  rfl

/-- Nodewise evaluation of `multSimpStep`. -/
@[simp, grind =]
theorem multSimpStep_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) :
    multSimpStep B f z i =
      z i - WithLp.toLp 2 ((nodeResidualJac B f z i).pinv *ᵥ (fun t ↦ f t (z i))) := by
  rfl

private theorem submatrix_mul_equiv {α β γ α' β' γ' R : Type*} [Semiring R]
    [Fintype β] [Fintype β']
    (A : Matrix α β R) (B : Matrix β γ R)
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) :
    A.submatrix e₁ e₂ * B.submatrix e₂ e₃ = (A * B).submatrix e₁ e₃ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂ fun j ↦ A (e₁ i) j * B j (e₃ k)

private theorem isHermitian_submatrix_equiv {α α' R : Type*} [Star R]
    {A : Matrix α α R} (hA : A.IsHermitian) (e : α' ≃ α) :
    (A.submatrix e e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact congrArg (fun M : Matrix α α R ↦ M (e i) (e j)) hA.eq

/-- Reindexing rows and columns by equivalences commutes with Moore–Penrose pseudoinversion:
`(A.submatrix eRow eCol).pinv = A.pinv.submatrix eCol eRow`. -/
theorem pinv_submatrix_equiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n ℂ) (eRow : m' ≃ m) (eCol : n' ≃ n) :
    (A.submatrix eRow eCol).pinv = A.pinv.submatrix eCol eRow := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv A A.pinv eRow eCol eRow,
      submatrix_mul_equiv (A * A.pinv) A eRow eRow eCol, Matrix.mul_pinv_mul_self]
  · rw [submatrix_mul_equiv A.pinv A eCol eRow eCol,
      submatrix_mul_equiv (A.pinv * A) A.pinv eCol eCol eRow, Matrix.pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv A A.pinv eRow eCol eRow]
    exact isHermitian_submatrix_equiv (Matrix.isHermitian_mul_pinv A) eRow
  · rw [submatrix_mul_equiv A.pinv A eCol eRow eCol]
    exact isHermitian_submatrix_equiv (Matrix.isHermitian_pinv_mul A) eCol

private def sigmaSwap (α β : Type*) : (Σ _ : α, β) ≃ (Σ _ : β, α) where
  toFun p := ⟨p.2, p.1⟩
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Permuting the row and column indices of `residualBlockJac B f z` turns it into the block
diagonal matrix of nodewise residual Jacobians `nodeResidualJac B f (splitPoints z)`. -/
theorem residualBlockJac_submatrix_eq_blockDiagonal' {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    (residualBlockJac B f z).submatrix
        (Equiv.mk (fun p : Σ _ : Fin k, Fin N ↦ ⟨p.2, p.1⟩)
          (fun p : Σ _ : Fin N, Fin k ↦ ⟨p.2, p.1⟩) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Equiv.sigmaEquivProd (Fin k) (Fin n)) =
      Matrix.blockDiagonal' (nodeResidualJac B f (splitPoints z)) := by
  ext ⟨i, t⟩ ⟨i', j⟩
  by_cases hii' : i = i'
  · subst hii'
    simp [Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.submatrix_apply, Equiv.coe_fn_mk, Equiv.sigmaEquivProd_apply,
      residualBlockJac_apply, multResidualBlockJac_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hii'),
      Matrix.blockDiagonal'_apply_ne (nodeResidualJac B f (splitPoints z)) t j hii']

private theorem mulVec_injective_submatrix_iff {α β α' β' R : Type*} [Semiring R]
    [Fintype β] [Fintype β'] (A : Matrix α β R) (eRow : α' ≃ α) (eCol : β' ≃ β) :
    Function.Injective (A.submatrix eRow eCol).mulVec ↔ Function.Injective A.mulVec := by
  have hmul : ∀ (v : β' → R) (i' : α'),
      ((A.submatrix eRow eCol) *ᵥ v) i' = (A *ᵥ (v ∘ eCol.symm)) (eRow i') := fun v i' ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    have hs := Equiv.sum_comp eCol fun j ↦ A (eRow i') j * v (eCol.symm j)
    simpa only [Equiv.symm_apply_apply] using hs
  constructor
  · intro hinj x₁ x₂ hx
    have hx' :
        (A.submatrix eRow eCol) *ᵥ (x₁ ∘ eCol) = (A.submatrix eRow eCol) *ᵥ (x₂ ∘ eCol) := by
      ext i'
      rw [hmul, hmul]
      have hx1 : (x₁ ∘ eCol) ∘ eCol.symm = x₁ := by ext j; simp
      have hx2 : (x₂ ∘ eCol) ∘ eCol.symm = x₂ := by ext j; simp
      rw [hx1, hx2, hx]
    have hcomp := hinj hx'
    ext j
    simpa using congrFun hcomp (eCol.symm j)
  · intro hinj v₁ v₂ hv
    have hv' : A *ᵥ (v₁ ∘ eCol.symm) = A *ᵥ (v₂ ∘ eCol.symm) := by
      ext i
      have h1 := congrFun hv (eRow.symm i)
      rw [hmul, hmul, Equiv.apply_symm_apply] at h1
      exact h1
    have hcomp := hinj hv'
    ext j'
    simpa using congrFun hcomp (eCol j')

/-- `residualBlockJac B f z` has full column rank `k * n` if and only if each nodewise residual
Jacobian `nodeResidualJac B f (splitPoints z) i` has full column rank `n`. -/
theorem rank_residualBlockJac_eq_card_iff {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    (residualBlockJac B f z).rank = Fintype.card (Fin k × Fin n) ↔
      ∀ i : Fin k, (nodeResidualJac B f (splitPoints z) i).rank = Fintype.card (Fin n) := by
  let eRow : (Σ _ : Fin k, Fin N) ≃ (Σ _ : Fin N, Fin k) := sigmaSwap (Fin k) (Fin N)
  let eCol : (Σ _ : Fin k, Fin n) ≃ (Fin k × Fin n) := Equiv.sigmaEquivProd (Fin k) (Fin n)
  rw [Matrix.rank_eq_card_iff_mulVec_injective,
    ← mulVec_injective_submatrix_iff (residualBlockJac B f z) eRow eCol]
  have hsub : (residualBlockJac B f z).submatrix eRow eCol =
      Matrix.blockDiagonal' (nodeResidualJac B f (splitPoints z)) :=
    residualBlockJac_submatrix_eq_blockDiagonal' B f z
  rw [hsub, ← Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.rank_conjTranspose,
    Matrix.blockDiagonal'_conjTranspose, rank_blockDiagonal'_eq_card_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.rank_conjTranspose]

/-- The global stacked simplified Gauss–Newton formula (`SimpGNFormula`, `Submitted.tex:1246`)
reduces componentwise to `multSimpStep` (`gmEWi`, `Submitted.tex:1286`), even without assuming
`m t = k`. -/
theorem simpGNFormula_eq_multSimpStep {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    splitPoints (z - WithLp.toLp 2 ((residualBlockJac B f z).pinv *ᵥ
      (evalVec f (splitPoints z)).ofLp)) = multSimpStep B f (splitPoints z) := by
  let eRow : (Σ _ : Fin k, Fin N) ≃ (Σ _ : Fin N, Fin k) := sigmaSwap (Fin k) (Fin N)
  let eCol : (Σ _ : Fin k, Fin n) ≃ (Fin k × Fin n) := Equiv.sigmaEquivProd (Fin k) (Fin n)
  have hpinv : ((residualBlockJac B f z).submatrix eRow eCol).pinv =
      (residualBlockJac B f z).pinv.submatrix eCol eRow :=
    pinv_submatrix_equiv (residualBlockJac B f z) eRow eCol
  have hsub : (residualBlockJac B f z).submatrix eRow eCol =
      Matrix.blockDiagonal' (nodeResidualJac B f (splitPoints z)) :=
    residualBlockJac_submatrix_eq_blockDiagonal' B f z
  ext i j
  simp only [WithLp.ofLp_sub, Pi.sub_apply, splitPoints_apply, multSimpStep_apply]
  congr 1
  calc
    ((residualBlockJac B f z).pinv *ᵥ (evalVec f (splitPoints z)).ofLp) (i, j)
        = ∑ ti : Σ _ : Fin N, Fin k,
            (residualBlockJac B f z).pinv (eCol ⟨i, j⟩) ti *
              (evalVec f (splitPoints z)).ofLp ti := rfl
    _ = ∑ it : Σ _ : Fin k, Fin N,
          ((residualBlockJac B f z).pinv.submatrix eCol eRow) ⟨i, j⟩ it *
            (evalVec f (splitPoints z)).ofLp (eRow it) := by
        exact (Equiv.sum_comp eRow fun ti ↦
          (residualBlockJac B f z).pinv (eCol ⟨i, j⟩) ti *
            (evalVec f (splitPoints z)).ofLp ti).symm
    _ = ∑ it : Σ _ : Fin k, Fin N,
          (Matrix.blockDiagonal' (nodeResidualJac B f (splitPoints z))).pinv ⟨i, j⟩ it *
            f it.2 (splitPoints z it.1) := by
        rw [← hpinv, hsub]
        refine Finset.sum_congr rfl fun it _ ↦ ?_
        rw [show (evalVec f (splitPoints z)).ofLp (eRow it) = f it.2 (splitPoints z it.1) from
          evalVec_apply f (splitPoints z) it.2 it.1]
    _ = ((Matrix.blockDiagonal' fun s ↦ (nodeResidualJac B f (splitPoints z) s).pinv) *ᵥ
          (fun it : Σ _ : Fin k, Fin N ↦ f it.2 (splitPoints z it.1))) ⟨i, j⟩ := by
        rw [blockDiagonal'_pinv]
        rfl
    _ = ((nodeResidualJac B f (splitPoints z) i).pinv *ᵥ
          (fun t ↦ f t (splitPoints z i))) j :=
        blockDiagonal'_mulVec (fun s ↦ (nodeResidualJac B f (splitPoints z) s).pinv)
          (fun it ↦ f it.2 (splitPoints z it.1)) i j

end NodeResidualAndReduction

/-! ### Lemma 4.7 (`PartialFormula`) -/

section PartialDerivativeFormula

private theorem isUnit_submatrix_multVandermonde {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) :
    IsUnit ((multVandermonde B z).submatrix id e.symm) := by
  let A : Matrix (Fin k) (Fin k) ℂ := (multVandermonde B z).submatrix id e.symm
  have hvecV : Function.Injective (multVandermonde B z).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp (by simpa [mem_multRegLocus_iff] using hz)
  have hvecA : Function.Injective A.vecMul := fun v₁ v₂ hv ↦ hvecV (by
    ext r; simpa [A, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using congrFun hv (e r))
  have hgram : IsUnit (A * Aᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr
      ((Matrix.rank_eq_card_iff_vecMul_injective A).mpr hvecA)
  have hdet : IsUnit (A.det * Aᴴ.det) := by
    simpa [Matrix.det_mul] using (Matrix.isUnit_iff_isUnit_det (A * Aᴴ)).mp hgram
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet)

private theorem mem_multRegLocus_of_isUnit_submatrix {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hu : IsUnit ((multVandermonde B w).submatrix id e.symm)) :
    w ∈ multRegLocus B k := by
  rw [mem_multRegLocus_iff]; obtain ⟨u, hu'⟩ := hu
  have hvecA : Function.Injective ((multVandermonde B w).submatrix id e.symm).vecMul :=
    fun v₁ v₂ hv ↦ by
      have hmul := congrArg (fun a ↦ a ᵥ* (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ)) hv
      simpa [← hu', Matrix.vecMul_vecMul, Units.mul_inv] using hmul
  have hvecV : Function.Injective (multVandermonde B w).vecMul := fun v₁ v₂ hv ↦
    hvecA (by ext r; simpa [Matrix.vecMul, dotProduct] using congrFun hv (e.symm r))
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hvecV

private theorem pinv_multVandermonde_of_isUnit_submatrix {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hu : IsUnit ((multVandermonde B w).submatrix id e.symm)) :
    (multVandermonde B w).pinv = Matrix.of fun (r : Fin m) (s : Fin k) ↦
      ((multVandermonde B w).submatrix id e.symm)⁻¹ (e r) s := by
  let A := (multVandermonde B w).submatrix id e.symm
  let P : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun r s ↦ A⁻¹ (e r) s
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hVP : multVandermonde B w * P = 1 := by
    ext s t
    have hmul : (A * A⁻¹) s t = (1 : Matrix (Fin k) (Fin k) ℂ) s t := by
      rw [Matrix.mul_nonsing_inv A hdet]
    rw [Matrix.mul_apply, ← hmul, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [A, P]
  have hPV : P * multVandermonde B w = 1 := by
    ext r₁ r₂
    have hmul : (A⁻¹ * A) (e r₁) (e r₂) = (1 : Matrix (Fin k) (Fin k) ℂ) (e r₁) (e r₂) := by
      rw [Matrix.nonsing_inv_mul A hdet]
    simpa [A, P, Matrix.mul_apply, Matrix.one_apply] using hmul
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr
    ⟨by rw [hVP, Matrix.one_mul], by rw [hPV, Matrix.one_mul],
      by rw [hVP]; exact Matrix.isHermitian_one, by rw [hPV]; exact Matrix.isHermitian_one⟩

private theorem eventually_isUnit_submatrix_multVandermonde {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) :
    ∀ᶠ w in 𝓝 z, IsUnit ((multVandermonde B w).submatrix id e.symm) := by
  let A : (Fin k → EuclideanSpace ℂ (Fin n)) → Matrix (Fin k) (Fin k) ℂ :=
    fun w ↦ (multVandermonde B w).submatrix id e.symm
  have hcontA : Continuous A := by
    have hmap : A = fun w ↦
        matrixOfCLM (Fin k) (Fin k) (fun s r ↦ B (e.symm r) (w s)) := by
      ext w s r; simp [A, matrixOfCLM_apply, multVandermonde_apply]
    rw [hmap]
    exact (matrixOfCLM (Fin k) (Fin k)).continuous.comp
      (continuous_pi fun s ↦ continuous_pi fun r ↦
        ((isEntireOn_iff.mp (hB (e.symm r))).continuous).comp (continuous_apply s))
  have hopen : IsOpen {M : Matrix (Fin k) (Fin k) ℂ | M.det ≠ 0} :=
    isOpen_ne.preimage continuous_matrix_det
  have hz_det : (A z).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_multVandermonde e hz))
  have hev : ∀ᶠ w in 𝓝 z, (A w).det ≠ 0 :=
    hcontA.continuousAt.preimage_mem_nhds (hopen.mem_nhds hz_det)
  exact hev.mono fun w hw ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)

private theorem differentiableAt_complex_submatrix_multVandermonde_inv {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) :
    DifferentiableAt ℂ (fun w ↦ ((multVandermonde B w).submatrix id e.symm)⁻¹) z := by
  let A : (Fin k → EuclideanSpace ℂ (Fin n)) → Matrix (Fin k) (Fin k) ℂ :=
    fun w ↦ (multVandermonde B w).submatrix id e.symm
  have hA : DifferentiableAt ℂ A z := by
    rw [differentiableAt_complex_matrix_iff]
    intro s r
    have hBr : DifferentiableAt ℂ (B (e.symm r)) (z s) :=
      ((isEntireOn_iff.mp (hB (e.symm r))) (z s) (Set.mem_univ _)).differentiableAt
    let proj_s : (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearMap.proj s
    simpa [A, multVandermonde_apply, Function.comp_def, proj_s] using
      hBr.comp z proj_s.differentiableAt
  obtain ⟨u, hu⟩ := isUnit_submatrix_multVandermonde e hz
  have hinv_ring : DifferentiableAt ℂ (Ring.inverse : Matrix (Fin k) (Fin k) ℂ → _) (A z) := by
    have hAz : A z = (u : Matrix (Fin k) (Fin k) ℂ) := hu.symm
    rw [hAz]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
  have hfun : (fun w ↦ (A w)⁻¹) = fun w ↦ Ring.inverse (A w) := by
    ext w; rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun]; exact hinv_ring.comp z hA

private theorem differentiableAt_multSubmatrixCoeff {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsEntireOn n f)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) (r : Fin m) :
    DifferentiableAt ℂ
      (fun w ↦ (((multVandermonde B w).submatrix id e.symm)⁻¹ *ᵥ
        (fun s ↦ f (w s))) (e r)) z := by
  have hAinv := differentiableAt_complex_submatrix_multVandermonde_inv e hB hz
  have hsum : (fun w ↦ (((multVandermonde B w).submatrix id e.symm)⁻¹ *ᵥ
      (fun s ↦ f (w s))) (e r)) =
      fun w ↦ ∑ s : Fin k, ((multVandermonde B w).submatrix id e.symm)⁻¹ (e r) s *
        f (w s) := rfl
  rw [hsum]
  refine DifferentiableAt.fun_sum fun s _ ↦ ?_
  have hentry : DifferentiableAt ℂ
      (fun w ↦ ((multVandermonde B w).submatrix id e.symm)⁻¹ (e r) s) z := by
    simpa only [Function.comp_def, matrixEntryCLM_apply] using
      (matrixEntryCLM (e r) s).differentiableAt.comp z hAinv
  have hfs : DifferentiableAt ℂ (fun w ↦ f (w s)) z := by
    have hf_at : DifferentiableAt ℂ f (z s) :=
      ((isEntireOn_iff.mp hf) (z s) (Set.mem_univ _)).differentiableAt
    let proj_s : (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearMap.proj s
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, proj_s] using
      hf_at.comp z proj_s.differentiableAt
  exact hentry.mul hfs

private theorem multInterp_eval_eq_of_isUnit_submatrix {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (e : Fin m ≃ Fin k)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hw : IsUnit ((multVandermonde B w).submatrix id e.symm))
    (y : EuclideanSpace ℂ (Fin n)) :
    multInterp B w (fun s ↦ f (w s)) y =
      ∑ r : Fin m, (((multVandermonde B w).submatrix id e.symm)⁻¹ *ᵥ
        (fun s ↦ f (w s))) (e r) * B r y := by
  rw [multInterp_eq_basisLinearComb, basisLinearComb_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [pinv_multVandermonde_of_isUnit_submatrix e hw]; rfl

/-- Complex differentiability of `w ↦ multInterp B w (fun s ↦ f (w s)) x` at
`z ∈ multRegLocus B k` when `m = k` and `B r`, `f` are entire. -/
theorem multInterp_differentiableAt_complex {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (hcard : m = k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsEntireOn n f)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k)
    (x : EuclideanSpace ℂ (Fin n)) :
    DifferentiableAt ℂ (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) z := by
  let e : Fin m ≃ Fin k := Fin.castOrderIso hcard |>.toEquiv
  let c : (Fin k → EuclideanSpace ℂ (Fin n)) → Fin m → ℂ :=
    fun w r ↦ (((multVandermonde B w).submatrix id e.symm)⁻¹ *ᵥ (fun s ↦ f (w s))) (e r)
  have hev_eq : (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : Fin m, c w r * B r x :=
    (eventually_isUnit_submatrix_multVandermonde e hB hz).mono fun w hw ↦
      multInterp_eval_eq_of_isUnit_submatrix e f hw x
  exact (DifferentiableAt.fun_sum fun r _ ↦
    (differentiableAt_multSubmatrixCoeff e hB hf hz r).mul_const _).congr_of_eventuallyEq hev_eq

/-- **Lemma 4.7 (`PartialFormula`, `Submitted.tex:1256–1269`)**: complex differentiability and
`(i, j)`-th partial derivative of `w ↦ multInterp B w (fun s ↦ f (w s)) x` at
`z ∈ multRegLocus B k` when `m = k`. -/
theorem multInterp_partial_eq {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (hcard : m = k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsEntireOn n f)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k)
    (i : Fin k) (j : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    DifferentiableAt ℂ (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) z ∧
      fderiv ℂ (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) z
          (Pi.single i (EuclideanSpace.single j 1)) =
        fderiv ℂ (fun y ↦ f y - multInterp B z (fun s ↦ f (z s)) y) (z i)
            (EuclideanSpace.single j 1) *
          multLagrange B z i x := by
  refine ⟨multInterp_differentiableAt_complex hcard hB hf hz x, ?_⟩
  let e : Fin m ≃ Fin k := Fin.castOrderIso hcard |>.toEquiv
  let c : (Fin k → EuclideanSpace ℂ (Fin n)) → Fin m → ℂ :=
    fun w r ↦ (((multVandermonde B w).submatrix id e.symm)⁻¹ *ᵥ (fun s ↦ f (w s))) (e r)
  have hc_diff : ∀ r : Fin m, DifferentiableAt ℂ (fun w ↦ c w r) z :=
    fun r ↦ differentiableAt_multSubmatrixCoeff e hB hf hz r
  have hev_unit := eventually_isUnit_submatrix_multVandermonde e hB hz
  have hev_eq : (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : Fin m, c w r * B r x :=
    hev_unit.mono fun w hw ↦ multInterp_eval_eq_of_isUnit_submatrix e f hw x
  let u : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j 1
  let v : Fin k → EuclideanSpace ℂ (Fin n) := Pi.single i u
  let d_coeff : Fin m → ℂ := fun r ↦ fderiv ℂ (fun w ↦ c w r) z v
  let alpha : ℂ := fderiv ℂ (fun y ↦ f y - multInterp B z (fun s ↦ f (z s)) y) (z i) u
  let r_coeff : Fin m → ℂ := fun r ↦ alpha * (multVandermonde B z).pinv r i
  let D : EuclideanSpace ℂ (Fin n) → ℂ := basisLinearComb B d_coeff
  let R : EuclideanSpace ℂ (Fin n) → ℂ := basisLinearComb B r_coeff
  have hR_eq : ∀ y : EuclideanSpace ℂ (Fin n), R y = alpha * multLagrange B z i y := fun y ↦ by
    simp only [R, r_coeff, basisLinearComb_apply, multLagrange_apply, Finset.mul_sum, mul_assoc]
  have hfderiv_eq_D : fderiv ℂ (fun w ↦ multInterp B w (fun s ↦ f (w s)) x) z v = D x := by
    rw [hev_eq.fderiv_eq]
    have hfsum : HasFDerivAt (fun w ↦ ∑ r : Fin m, c w r * B r x)
        (∑ r : Fin m, B r x • fderiv ℂ (fun w ↦ c w r) z) z :=
      HasFDerivAt.fun_sum fun r _ ↦ by
        simpa only [mul_comm (c _ r) (B r x)] using (hc_diff r).hasFDerivAt.const_mul _
    rw [hfsum.fderiv]; simp [D, d_coeff, mul_comm]
  have hFz_eq : ∀ y : EuclideanSpace ℂ (Fin n),
      multInterp B z (fun s ↦ f (z s)) y = ∑ r : Fin m, c z r * B r y :=
    fun y ↦ multInterp_eval_eq_of_isUnit_submatrix e f (isUnit_submatrix_multVandermonde e hz) y
  have hFz_diff : ∀ t : Fin k,
      DifferentiableAt ℂ (multInterp B z (fun s ↦ f (z s))) (z t) := fun t ↦ by
    have hfun : multInterp B z (fun s ↦ f (z s)) = fun y ↦ ∑ r : Fin m, c z r * B r y :=
      funext hFz_eq
    rw [hfun]
    exact DifferentiableAt.fun_sum fun r _ ↦
      (((isEntireOn_iff.mp (hB r)) (z t) (Set.mem_univ _)).differentiableAt).const_mul _
  have hc_eval_eq : ∀ t : Fin k, D (z t) = R (z t) := by
    intro t
    have hev_t : (fun w ↦ ∑ r : Fin m, c w r * B r (w t)) =ᶠ[𝓝 z] fun w ↦ f (w t) :=
      hev_unit.mono fun w hw ↦ by
        dsimp only
        rw [← multInterp_eval_eq_of_isUnit_submatrix e f hw (w t),
          multInterp_eval_node (mem_multRegLocus_of_isUnit_submatrix e hw)]
    let proj_t : (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearMap.proj t
    have hL_deriv : HasFDerivAt (fun w ↦ ∑ r : Fin m, c w r * B r (w t))
        (∑ r : Fin m, (B r (z t) • fderiv ℂ (fun w ↦ c w r) z +
          c z r • (fderiv ℂ (B r) (z t)).comp proj_t)) z := by
      refine HasFDerivAt.fun_sum fun r _ ↦ ?_
      have hBr : HasFDerivAt (fun w ↦ B r (w t)) ((fderiv ℂ (B r) (z t)).comp proj_t) z :=
        ((isEntireOn_iff.mp (hB r)) (z t)
          (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp z proj_t.hasFDerivAt
      refine ((hc_diff r).hasFDerivAt.mul hBr).congr_fderiv ?_
      ext w'; simp [add_comm]
    have hR_deriv : HasFDerivAt (fun w ↦ f (w t)) ((fderiv ℂ f (z t)).comp proj_t) z :=
      ((isEntireOn_iff.mp hf) (z t)
        (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp z proj_t.hasFDerivAt
    have hfeq := congrArg (fun L : (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℂ] ℂ ↦ L v)
      (hL_deriv.fderiv.symm.trans (hev_t.fderiv_eq.trans hR_deriv.fderiv))
    have hFz_deriv : fderiv ℂ (multInterp B z (fun s ↦ f (z s))) (z t) (v t) =
        ∑ r : Fin m, c z r * fderiv ℂ (B r) (z t) (v t) := by
      have hfun : multInterp B z (fun s ↦ f (z s)) = fun y ↦ ∑ r : Fin m, c z r * B r y :=
        funext hFz_eq
      have hsum : HasFDerivAt (fun y ↦ ∑ r : Fin m, c z r * B r y)
          (∑ r : Fin m, c z r • fderiv ℂ (B r) (z t)) (z t) :=
        HasFDerivAt.fun_sum fun r _ ↦
          ((isEntireOn_iff.mp (hB r)) (z t)
            (Set.mem_univ _)).differentiableAt.hasFDerivAt.const_mul _
      rw [hfun, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [_root_.smul_eq_mul]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, _root_.smul_eq_mul, Finset.sum_add_distrib] at hfeq
    have hsum1 : ∑ r : Fin m, B r (z t) * fderiv ℂ (fun w ↦ c w r) z v = D (z t) := by
      simp [D, d_coeff, mul_comm]
    change ∑ r : Fin m, B r (z t) * fderiv ℂ (fun w ↦ c w r) z v +
        ∑ r : Fin m, c z r * fderiv ℂ (B r) (z t) (v t) = fderiv ℂ f (z t) (v t) at hfeq
    rw [hsum1, ← hFz_deriv] at hfeq
    rw [hR_eq, multLagrange_eval_node hz i t]
    by_cases hit : t = i
    · subst hit
      have hv : v t = u := by simp [v]
      have hft := ((isEntireOn_iff.mp hf) (z t) (Set.mem_univ _)).differentiableAt
      rw [hv] at hfeq
      dsimp only [alpha]
      rw [fderiv_fun_sub hft (hFz_diff t), sub_apply]
      simp [eq_sub_of_add_eq hfeq]
    · have hv : v t = 0 := by simp [v, hit]
      rw [hv, map_zero, map_zero, add_zero] at hfeq
      simp [hfeq, Ne.symm hit]
  have hDR : ∀ r : Fin m, d_coeff r = r_coeff r := by
    have hQ_mul : ((multVandermonde B z).submatrix id e.symm) *ᵥ
        (fun s : Fin k ↦ d_coeff (e.symm s) - r_coeff (e.symm s)) = 0 := by
      ext t
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        multVandermonde_apply, Pi.zero_apply]
      rw [Equiv.sum_comp e.symm fun r ↦ B r (z t) * (d_coeff r - r_coeff r)]
      calc
        ∑ r : Fin m, B r (z t) * (d_coeff r - r_coeff r)
            = D (z t) - R (z t) := by
          simp only [D, R, basisLinearComb_apply, mul_sub, Finset.sum_sub_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        _ = 0 := sub_eq_zero.mpr (hc_eval_eq t)
    obtain ⟨u_mat, hu_mat⟩ := isUnit_submatrix_multVandermonde e hz
    have hmul := congrArg (fun y ↦ (↑u_mat⁻¹ : Matrix (Fin k) (Fin k) ℂ) *ᵥ y) hQ_mul
    simp only [Matrix.mulVec_mulVec, ← hu_mat, Units.inv_mul, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    intro r
    have hr0 := congrFun hmul (e r)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at hr0
    exact sub_eq_zero.mp hr0
  have hDxRx : D x = R x := by
    simp only [D, R, basisLinearComb_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hDR r]
  rw [hfderiv_eq_D, hDxRx, hR_eq]

/-- Explicit complex Fréchet derivative `HasFDerivAt` of
`w ↦ multInterp B w (fun s ↦ f (w s)) x` at `z ∈ multRegLocus B k` when `m = k`. -/
theorem multInterp_hasFDerivAt_complex {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (hcard : m = k)
    (hB : ∀ r : Fin m, IsEntireOn n (B r))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsEntireOn n f)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k)
    (x : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt
      (fun w ↦ multInterp B w (fun s ↦ f (w s)) x)
      (∑ i : Fin k, ∑ j : Fin n,
        (fderiv ℂ (fun y ↦ f y - multInterp B z (fun s ↦ f (z s)) y) (z i)
            (EuclideanSpace.single j 1) *
          multLagrange B z i x) •
          ((((ContinuousLinearMap.proj j).comp
            (EuclideanSpace.equiv (Fin n) ℂ :
              EuclideanSpace ℂ (Fin n) →L[ℂ] Fin n → ℂ))).comp
            (ContinuousLinearMap.proj i :
              (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n))))
      z := by
  refine (multInterp_differentiableAt_complex hcard hB hf hz x).hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : v = ∑ i : Fin k, ∑ j : Fin n,
      v i j • Pi.single i (EuclideanSpace.single j (1 : ℂ)) := by
    ext a b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
      simp
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia.symm]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, _root_.smul_eq_mul,
    (multInterp_partial_eq hcard hB hf hz _ _ x).2,
    FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  rfl

end PartialDerivativeFormula

/-! ### Theorem 4.9 (`MultSimpTheorem`) and Joint Non-Vacuity -/

section SimplifiedFixedPointTheorem

private theorem hasFDerivAt_norm_sq_complex_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E → ℂ} {L : E →L[ℂ] ℂ} {z : E} (hh : HasFDerivAt h L z) :
    HasFDerivAt (fun w ↦ ‖h w‖ ^ 2)
      ((2 : ℝ) • ((Complex.reCLM.comp (star (h z) • ContinuousLinearMap.id ℝ ℂ)).comp
        (L.restrictScalars ℝ))) z := by
  have hre : (fun w ↦ ‖h w‖ ^ 2) = ⇑Complex.reCLM ∘ ((fun w ↦ star (h w)) * h) := by
    ext w; simp [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
  have hconj : HasFDerivAt (fun w ↦ star (h w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (L.restrictScalars ℝ)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hh.restrictScalars ℝ)
  have hre_deriv := Complex.reCLM.hasFDerivAt.comp z (hconj.mul (hh.restrictScalars ℝ))
  rw [← hre] at hre_deriv
  refine hre_deriv.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, Complex.add_re,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  have hre_conj : (h z * (Complex.conjCLE : ℂ →L[ℝ] ℂ) (L v)).re = (star (h z) * L v).re := by
    have hstar :
        starRingEnd ℂ (star (h z) * L v) = h z * (Complex.conjCLE : ℂ →L[ℝ] ℂ) (L v) := by
      simp
    rw [← hstar, Complex.conj_re]
  rw [hre_conj]; ring

/-- Normal equation `(nodeResidualJac B f z i)ᴴ *ᵥ (fun t ↦ f t (z i)) = 0` (`FixpointClaim`,
`Submitted.tex:1303–1306`) at a local pointwise minimum on `multJointRegLocus B k`. -/
theorem nodeResidualJac_conjTranspose_mulVec_eq_zero_of_localPointwiseMin {N n k : ℕ}
    {m : Fin N → ℕ} {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (hm : ∀ t : Fin N, m t = k)
    (hB : ∀ t : Fin N, ∀ r : Fin (m t), IsEntireOn n (B t r))
    (hf : ∀ t : Fin N, IsEntireOn n (f t))
    (hz : z ∈ multJointRegLocus B k)
    (hmin : ∃ U : Set (Fin k → EuclideanSpace ℂ (Fin n)), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin k,
        (∑ t : Fin N, ‖multWeierstrassMap B f z t (ztilde i)‖ ^ 2) ≤
          (∑ t : Fin N, ‖multWeierstrassMap B f z' t (ztilde i)‖ ^ 2))
    (i : Fin k) :
    (nodeResidualJac B f z i)ᴴ *ᵥ (fun t ↦ f t (z i)) = 0 := by
  obtain ⟨U, hU_open, hzU, hU_min⟩ := hmin
  have hreg := mem_multJointRegLocus_iff.mp hz
  let P : Fin N → (Fin k → EuclideanSpace ℂ (Fin n)) → ℂ :=
    fun t w ↦ multInterp (B t) w (fun s ↦ f t (w s)) (z i)
  let φ : (Fin k → EuclideanSpace ℂ (Fin n)) → ℝ := fun w ↦ ∑ t : Fin N, ‖P t w‖ ^ 2
  have hφ_eq : φ = fun w ↦ ∑ t : Fin N, ‖multWeierstrassMap B f w t (z i)‖ ^ 2 := by
    ext w; simp [φ, P, multWeierstrassMap_apply]
  have hfderiv0 : fderiv ℝ φ z = 0 := by
    rw [hφ_eq]
    exact (IsMinOn.isLocalMin (fun w hw ↦ hU_min z hzU w hw i)
      (hU_open.mem_nhds hzU)).fderiv_eq_zero
  have hP_diff : ∀ t : Fin N, DifferentiableAt ℂ (P t) z := fun t ↦
    multInterp_differentiableAt_complex (hm t) (hB t) (hf t) (hreg t) (z i)
  have hφ : HasFDerivAt φ
      (∑ t : Fin N, (2 : ℝ) •
        ((Complex.reCLM.comp (star (P t z) • ContinuousLinearMap.id ℝ ℂ)).comp
          ((fderiv ℂ (P t) z).restrictScalars ℝ))) z :=
    HasFDerivAt.fun_sum fun t _ ↦
      hasFDerivAt_norm_sq_complex_of_hasFDerivAt (hP_diff t).hasFDerivAt
  have hre_zero : ∀ v : Fin k → EuclideanSpace ℂ (Fin n),
      (∑ t : Fin N, star (P t z) * fderiv ℂ (P t) z v).re = 0 := fun v ↦ by
    have h0 := congrArg (fun L : (Fin k → EuclideanSpace ℂ (Fin n)) →L[ℝ] ℝ ↦ L v)
      (hφ.fderiv.symm.trans hfderiv0)
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, ContinuousLinearMap.id_apply,
      zero_apply, smul_eq_mul] at h0
    have h0' : 2 * (∑ t : Fin N, (star (P t z) * fderiv ℂ (P t) z v).re) = 0 := by
      simpa only [Finset.mul_sum] using h0
    rw [Complex.re_sum]
    linarith
  ext j
  let v : Fin k → EuclideanSpace ℂ (Fin n) := Pi.single i (EuclideanSpace.single j 1)
  have him_zero : (∑ t : Fin N, star (P t z) * fderiv ℂ (P t) z v).im = 0 := by
    have hI : (∑ t : Fin N, star (P t z) * fderiv ℂ (P t) z (Complex.I • v)).re =
        -(∑ t : Fin N, star (P t z) * fderiv ℂ (P t) z v).im := by
      simp only [map_smul, _root_.smul_eq_mul, Complex.re_sum, Complex.im_sum,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.star_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    linarith [hre_zero (Complex.I • v)]
  have hprod0 : ∑ t : Fin N, star (P t z) * fderiv ℂ (P t) z v = 0 :=
    Complex.ext ((hre_zero v).trans Complex.zero_re.symm) (him_zero.trans Complex.zero_im.symm)
  have hPz : ∀ t : Fin N, P t z = f t (z i) := fun t ↦
    multInterp_eval_node (hreg t) (fun s ↦ f t (z s)) i
  have hPd : ∀ t : Fin N, fderiv ℂ (P t) z v = nodeResidualJac B f z i t j := fun t ↦ by
    have hpart := (multInterp_partial_eq (hm t) (hB t) (hf t) (hreg t) i j (z i)).2
    have hL : multLagrange (B t) z i (z i) = 1 := by
      simpa using multLagrange_eval_node (hreg t) i i
    rw [hL, mul_one] at hpart
    simpa only [P, v, nodeResidualJac_apply, multWeierstrassMap_apply] using hpart
  simp_rw [hPz, hPd] at hprod0
  have hstar := congrArg star hprod0
  simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using hstar

/-- **Theorem 4.9 (`MultSimpTheorem`, `Submitted.tex:1294–1321`)**: if `m t = k` for all `t`,
`B t r` and `f t` are entire, `z ∈ multJointRegLocus B k`, each `nodeResidualJac B f z i` has full
column rank `n`, and `z` satisfies the local pointwise-minimum condition, then `z` is a fixed
point of `multSimpStep B f`. -/
theorem multSimpStep_isFixedPt_of_localPointwiseMin {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (hm : ∀ t : Fin N, m t = k)
    (hB : ∀ t : Fin N, ∀ r : Fin (m t), IsEntireOn n (B t r))
    (hf : ∀ t : Fin N, IsEntireOn n (f t))
    (hz : z ∈ multJointRegLocus B k)
    (hrank : ∀ i : Fin k, (nodeResidualJac B f z i).rank = Fintype.card (Fin n))
    (hmin : ∃ U : Set (Fin k → EuclideanSpace ℂ (Fin n)), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin k,
        (∑ t : Fin N, ‖multWeierstrassMap B f z t (ztilde i)‖ ^ 2) ≤
          (∑ t : Fin N, ‖multWeierstrassMap B f z' t (ztilde i)‖ ^ 2)) :
    multSimpStep B f z = z := by
  funext i
  have hnorm := nodeResidualJac_conjTranspose_mulVec_eq_zero_of_localPointwiseMin
    hm hB hf hz hmin i
  rw [multSimpStep_apply, pinv_eq_of_rank_eq_card_cols (hrank i), ← Matrix.mulVec_mulVec, hnorm,
    Matrix.mulVec_zero, show WithLp.toLp 2 (0 : Fin n → ℂ) = 0 from rfl, sub_zero]

/-- Any tuple of common roots of `f` is a fixed point of `multSimpStep B f`. -/
theorem multSimpStep_isFixedPt_of_common_roots {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (hroots : ∀ t : Fin N, ∀ i : Fin k, f t (z i) = 0) :
    multSimpStep B f z = z := by
  funext i
  have hvec : (fun t : Fin N ↦ f t (z i)) = 0 := funext fun t ↦ hroots t i
  rw [multSimpStep_apply, hvec, Matrix.mulVec_zero,
    show WithLp.toLp 2 (0 : Fin n → ℂ) = 0 from rfl, sub_zero]

private theorem isEntireOn_const (n : ℕ) (c : ℂ) :
    IsEntireOn n (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) := by
  rw [isEntireOn_iff]
  exact analyticOnNhd_const

private theorem isEntireOn_coord (n : ℕ) (j : Fin n) :
    IsEntireOn n (fun x : EuclideanSpace ℂ (Fin n) ↦ x j) := by
  rw [isEntireOn_iff]
  let : NormedSpace ℂ ℂ := RCLike.innerProductSpace.toNormedSpace
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ x j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c x ↦ by simp [smul_eq_mul] }
      1
      fun x ↦ by
        rw [one_mul]
        exact PiLp.norm_apply_le x j
  exact L.analyticOnNhd Set.univ

/-- Joint non-vacuity witness for `multSimpStep_isFixedPt_of_localPointwiseMin` (`N = 2 > n = 1`,
`k = 1`): constant bases `B _ 0 _ = 1`, entire inconsistent system `f 0 x = x 0 - 1`,
`f 1 x = x 0 + 1`, and node tuple `z = ![0]` satisfying all hypotheses of Theorem 4.9 while
`f 0 (z 0) ≠ 0` and `f 1 (z 0) ≠ 0`. -/
theorem exists_multSimpStep_nonvacuous_fixedPt :
    ∃ (B : ∀ _ : Fin 2, Fin 1 → EuclideanSpace ℂ (Fin 1) → ℂ)
      (f : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ)
      (z : Fin 1 → EuclideanSpace ℂ (Fin 1)),
      1 < 2 ∧
      (∀ t : Fin 2, ∀ r : Fin 1, IsEntireOn 1 (B t r)) ∧
      (∀ t : Fin 2, IsEntireOn 1 (f t)) ∧
      z ∈ multJointRegLocus B 1 ∧
      (∀ i : Fin 1, (nodeResidualJac B f z i).rank = Fintype.card (Fin 1)) ∧
      (∃ U : Set (Fin 1 → EuclideanSpace ℂ (Fin 1)), IsOpen U ∧ z ∈ U ∧
        ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin 1,
          (∑ t : Fin 2, ‖multWeierstrassMap B f z t (ztilde i)‖ ^ 2) ≤
            (∑ t : Fin 2, ‖multWeierstrassMap B f z' t (ztilde i)‖ ^ 2)) ∧
      f 0 (z 0) ≠ 0 ∧ f 1 (z 0) ≠ 0 ∧
      multSimpStep B f z = z := by
  let B : ∀ _ : Fin 2, Fin 1 → EuclideanSpace ℂ (Fin 1) → ℂ := fun _ _ _ ↦ 1
  let f : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun t x ↦
    if t = 0 then x 0 - 1 else x 0 + 1
  let z : Fin 1 → EuclideanSpace ℂ (Fin 1) := ![0]
  have hB_ent : ∀ t : Fin 2, ∀ r : Fin 1, IsEntireOn 1 (B t r) :=
    fun _ _ ↦ isEntireOn_const 1 1
  have hf_ent : ∀ t : Fin 2, IsEntireOn 1 (f t) := fun t ↦ by
    rw [isEntireOn_iff]
    have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases ht with rfl | rfl
    · change AnalyticOnNhd ℂ (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0 - 1) Set.univ
      exact (isEntireOn_iff.mp (isEntireOn_coord 1 0)).sub
        (isEntireOn_iff.mp (isEntireOn_const 1 1))
    · change AnalyticOnNhd ℂ (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0 + 1) Set.univ
      exact (isEntireOn_iff.mp (isEntireOn_coord 1 0)).add
        (isEntireOn_iff.mp (isEntireOn_const 1 1))
  have hreg_all : ∀ w : Fin 1 → EuclideanSpace ℂ (Fin 1), w ∈ multJointRegLocus B 1 := fun w ↦
    mem_multJointRegLocus_iff.mpr fun t ↦ by
      rw [mem_multRegLocus_iff]
      refine Matrix.rank_of_det_ne_zero ?_
      simp [B, multVandermonde_apply]
  have hL_one : ∀ (t : Fin 2) (w : Fin 1 → EuclideanSpace ℂ (Fin 1))
      (x : EuclideanSpace ℂ (Fin 1)),
      multLagrange (B t) w 0 x = 1 := fun t w x ↦ by
    have hV : multVandermonde (B t) w = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [B, multVandermonde_apply]
    simp [multLagrange_apply, hV, B]
  have hW_eval : ∀ (w : Fin 1 → EuclideanSpace ℂ (Fin 1)) (t : Fin 2)
      (x : EuclideanSpace ℂ (Fin 1)),
      multWeierstrassMap B f w t x = f t (w 0) := fun w t x ↦ by
    rw [multWeierstrassMap_apply, multInterp_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hL_one t w x, mul_one]
  have hrank : ∀ i : Fin 1, (nodeResidualJac B f z i).rank = Fintype.card (Fin 1) := by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hJ : nodeResidualJac B f z 0 = Matrix.of ![![(1 : ℂ)], ![1]] := by
      ext t j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hcoord : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0)
          ((ContinuousLinearMap.proj 0).comp
            (EuclideanSpace.equiv (Fin 1) ℂ :
              EuclideanSpace ℂ (Fin 1) →L[ℂ] Fin 1 → ℂ)) (z 0) :=
        ((ContinuousLinearMap.proj 0).comp
          (EuclideanSpace.equiv (Fin 1) ℂ :
            EuclideanSpace ℂ (Fin 1) →L[ℂ] Fin 1 → ℂ)).hasFDerivAt
      have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · have hfun : (fun x ↦ f 0 x - multWeierstrassMap B f z 0 x) =
            fun x ↦ x 0 - (1 + f 0 (z 0)) := by
          ext x; rw [hW_eval z 0 x]; simp [f]
        rw [nodeResidualJac_apply, hfun, (hcoord.sub_const _).fderiv]
        simp
      · have hfun : (fun x ↦ f 1 x - multWeierstrassMap B f z 1 x) =
            fun x ↦ x 0 + (1 - f 1 (z 0)) := by
          ext x; rw [hW_eval z 1 x]; simp [f]; ring
        rw [nodeResidualJac_apply, hfun, (hcoord.add_const _).fderiv]
        simp
    rw [hJ, ← Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have hdet : ((Matrix.of ![![(1 : ℂ)], ![1]])ᴴ * Matrix.of ![![(1 : ℂ)], ![1]]).det = 2 := by
      simp [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hdet]
    norm_num
  have hmin : ∃ U : Set (Fin 1 → EuclideanSpace ℂ (Fin 1)), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin 1,
        (∑ t : Fin 2, ‖multWeierstrassMap B f z t (ztilde i)‖ ^ 2) ≤
          (∑ t : Fin 2, ‖multWeierstrassMap B f z' t (ztilde i)‖ ^ 2) := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ z, fun ztilde _ z' _ i ↦ ?_⟩
    simp only [Fin.sum_univ_two, hW_eval, f, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    have hz0 : z 0 0 = 0 := by simp [z]
    rw [hz0, zero_sub, zero_add, norm_neg, norm_one, one_pow]
    set a : ℂ := z' 0 0
    have hid : ‖a - 1‖ ^ 2 + ‖a + 1‖ ^ 2 = 2 * Complex.normSq a + 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      ring
    linarith [Complex.normSq_nonneg a]
  have hf0 : f 0 (z 0) ≠ 0 := by simp [f, z]
  have hf1 : f 1 (z 0) ≠ 0 := by simp [f, z]
  refine ⟨B, f, z, Nat.one_lt_two, hB_ent, hf_ent, hreg_all z, hrank, hmin, hf0, hf1, ?_⟩
  exact multSimpStep_isFixedPt_of_localPointwiseMin (fun _ ↦ rfl) hB_ent hf_ent
    (hreg_all z) hrank hmin

end SimplifiedFixedPointTheorem

end Papers.arxiv_1401_5086
