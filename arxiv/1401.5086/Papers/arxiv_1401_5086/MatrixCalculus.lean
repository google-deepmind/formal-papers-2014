module

public import PaperLib.Analysis.Matrix.Wirtinger
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Rank

import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Pseudoinverse, Block Diagonal, Open Locus, and Wirtinger Calculus Helpers

This module provides the shared linear-algebraic and differential-calculus infrastructure used
across the univariate, multivariate, and Gauss-Newton sections of arXiv:1401.5086v1:

- Full-row-rank and full-column-rank Moore-Penrose pseudoinverse formulas, Gram inverse
  identities, spectral norm identities (`‖(Jᴴ * J)⁻¹‖ = ‖J.pinv‖ ^ 2`), and row-distinctness
  from full row rank.
- `Matrix.blockDiagonal'` identities for `mulVec`, `vecMul`, full row rank, `IsUnit`, inverse,
  and Moore-Penrose pseudoinverse.
- Entrywise characterizations of real/complex differentiability, `ContDiffAt`, and Wirtinger
  derivatives for `Matrix m n ℂ` (in the `ℓ²` operator norm) and `EuclideanSpace ℂ ι`.
- Openness of full-rank matrix loci via Gram determinants, differentiability/`ContDiffAt` of
  `A ↦ A.pinv` on full-rank loci, and Wirtinger rules for `conjTranspose`, matrix product,
  matrix inverse, and `mulVec`.

## Main declarations

- `Papers.«arxiv-1401.5086».pinv_eq_of_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».pinv_eq_of_rank_eq_card_cols`,
  `Papers.«arxiv-1401.5086».mul_pinv_eq_one_of_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».inv_self_mul_conjTranspose_eq`,
  `Papers.«arxiv-1401.5086».inv_conjTranspose_mul_self_eq`,
  `Papers.«arxiv-1401.5086».sum_norm_sq_pinv_mulVec`,
  `Papers.«arxiv-1401.5086».injective_of_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».l2_opNorm_inv_conjTranspose_mul_self`.
- `Papers.«arxiv-1401.5086».blockDiagonal'_mulVec`,
  `Papers.«arxiv-1401.5086».rank_blockDiagonal'_eq_card_iff`,
  `Papers.«arxiv-1401.5086».blockDiagonal'_pinv`,
  `Papers.«arxiv-1401.5086».isUnit_blockDiagonal'_iff`,
  `Papers.«arxiv-1401.5086».inv_blockDiagonal'`.
- `Papers.«arxiv-1401.5086».isOpen_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».isOpen_rank_eq_card_cols`,
  `Papers.«arxiv-1401.5086».differentiableAt_pinv_of_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».differentiableAt_pinv_of_rank_eq_card_cols`,
  `Papers.«arxiv-1401.5086».contDiffAt_pinv_of_rank_eq_card_rows`,
  `Papers.«arxiv-1401.5086».contDiffAt_pinv_of_rank_eq_card_cols`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_conjTranspose_apply`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_conjTranspose_apply`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_matrix_mul_apply`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_matrix_mul_apply`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_matrix_inv_apply`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_matrix_inv_apply`,
  `Papers.«arxiv-1401.5086».wirtingerDeriv_matrix_mulVec_apply`,
  `Papers.«arxiv-1401.5086».conjWirtingerDeriv_matrix_mulVec_apply`.
-/

public section

namespace Papers.arxiv_1401_5086

open Complex ComplexConjugate Matrix TauCeti
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Topology

/-! ### Full-rank Moore-Penrose pseudoinverse, Gram inverse, and spectral norm identities -/

section PinvAlgebra

/-- Under full row rank `A.rank = Fintype.card m`, `A.pinv = Aᴴ * (A * Aᴴ)⁻¹`. -/
theorem pinv_eq_of_rank_eq_card_rows {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) :
    A.pinv = Aᴴ * (A * Aᴴ)⁻¹ :=
  Matrix.pinv_eq_of_vecMul_injective ((Matrix.rank_eq_card_iff_vecMul_injective A).mp hA)

/-- Under full column rank `A.rank = Fintype.card n`, `A.pinv = (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem pinv_eq_of_rank_eq_card_cols {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card n) :
    A.pinv = (Aᴴ * A)⁻¹ * Aᴴ :=
  Matrix.pinv_eq_of_mulVec_injective ((Matrix.rank_eq_card_iff_mulVec_injective A).mp hA)

/-- Under full row rank `A.rank = Fintype.card m`, `A * A.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq_card_rows {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) :
    A * A.pinv = 1 :=
  PaperLib.Matrix.mul_pinv_eq_one_of_vecMul_injective
    ((Matrix.rank_eq_card_iff_vecMul_injective A).mp hA)

/-- Under full row rank `A.rank = Fintype.card m`, `(A * Aᴴ)⁻¹ = A.pinvᴴ * A.pinv`. -/
theorem inv_self_mul_conjTranspose_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) :
    (A * Aᴴ)⁻¹ = A.pinvᴴ * A.pinv := by
  have hu : IsUnit (A * Aᴴ) := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hA
  have hdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hherm : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := (Matrix.isHermitian_mul_conjTranspose_self A).inv.eq
  symm
  rw [pinv_eq_of_rank_eq_card_rows hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hherm, Matrix.mul_assoc ((A * Aᴴ)⁻¹), ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

/-- Under full column rank `A.rank = Fintype.card n`, `(Aᴴ * A)⁻¹ = A.pinv * A.pinvᴴ`. -/
theorem inv_conjTranspose_mul_self_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card n) :
    (Aᴴ * A)⁻¹ = A.pinv * A.pinvᴴ := by
  have hu : IsUnit (Aᴴ * A) := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hherm : ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := (Matrix.isHermitian_conjTranspose_mul_self A).inv.eq
  symm
  rw [pinv_eq_of_rank_eq_card_cols hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hherm, Matrix.mul_assoc ((Aᴴ * A)⁻¹), ← Matrix.mul_assoc Aᴴ, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

/-- Complex Gram quadratic form identity for `A.pinv *ᵥ b` under full row rank. -/
theorem sum_norm_sq_pinv_mulVec_complex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) (b : m → ℂ) :
    (∑ r : n, (‖(A.pinv *ᵥ b) r‖ ^ 2 : ℂ)) = star b ⬝ᵥ ((A * Aᴴ)⁻¹ *ᵥ b) := by
  have h1 : (∑ r : n, (‖(A.pinv *ᵥ b) r‖ ^ 2 : ℂ)) =
      star (A.pinv *ᵥ b) ⬝ᵥ (A.pinv *ᵥ b) := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm,
      Complex.mul_conj]
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← inv_self_mul_conjTranspose_eq hA]

/-- Real Gram quadratic form identity `∑ r, ‖(A.pinv *ᵥ b) r‖ ^ 2 = (b^* (A Aᴴ)⁻¹ b).re`. -/
theorem sum_norm_sq_pinv_mulVec {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) (b : m → ℂ) :
    (∑ r : n, ‖(A.pinv *ᵥ b) r‖ ^ 2) = (star b ⬝ᵥ ((A * Aᴴ)⁻¹ *ᵥ b)).re := by
  have h := congrArg Complex.re (sum_norm_sq_pinv_mulVec_complex hA b)
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- If a matrix `A : Matrix m n ℂ` has full row rank, then its rows are pairwise distinct. -/
theorem injective_of_rank_eq_card_rows {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) :
    Function.Injective A := by
  classical
  intro i j hij
  by_contra hne
  have hinj : Function.Injective A.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective A).mp hA
  let v : m → ℂ := Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ)
  have hv0 : v ≠ 0 := by
    intro h0
    have hvi : v i = 0 := congrFun h0 i
    simp [v, hne] at hvi
  have hvA : v ᵥ* A = 0 ᵥ* A := by
    ext c
    simp only [v, Pi.sub_apply, Pi.zero_apply, Matrix.vecMul, dotProduct]
    have hsi : ∑ x : m, ((Pi.single i (1 : ℂ) : m → ℂ) x) * A x c = A i c := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [hxi]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hsj : ∑ x : m, ((Pi.single j (1 : ℂ) : m → ℂ) x) * A x c = A j c := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        simp [hxj]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simp only [sub_mul, Finset.sum_sub_distrib, zero_mul, Finset.sum_const_zero]
    rw [hsi, hsj, hij, sub_self]
  exact hv0 (hinj hvA)

/-- Spectral norm equality `‖(Aᴴ * A)⁻¹‖ = ‖A.pinv‖ ^ 2` under full column rank. -/
theorem l2_opNorm_inv_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℂ} (hA : A.rank = Fintype.card n) :
    ‖(Aᴴ * A)⁻¹‖ = ‖A.pinv‖ ^ 2 := by
  rw [inv_conjTranspose_mul_self_eq hA]
  have hsq : ‖A.pinv * A.pinvᴴ‖ = ‖A.pinvᴴ‖ * ‖A.pinvᴴ‖ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.l2_opNorm_conjTranspose_mul_self A.pinvᴴ
  rw [hsq, Matrix.l2_opNorm_conjTranspose, sq]

/-- Spectral norm equality `‖(A * Aᴴ)⁻¹‖ = ‖A.pinv‖ ^ 2` under full row rank. -/
theorem l2_opNorm_inv_self_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : Matrix m n ℂ} (hA : A.rank = Fintype.card m) :
    ‖(A * Aᴴ)⁻¹‖ = ‖A.pinv‖ ^ 2 := by
  classical
  rw [inv_self_mul_conjTranspose_eq hA, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

end PinvAlgebra

/-! ### Block-diagonal matrix identities -/

section BlockDiagonal

/-- Action of `Matrix.blockDiagonal' M` on a Sigma-indexed column vector. -/
theorem blockDiagonal'_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o p : ι → Type*} [∀ t, Fintype (p t)]
    (M : ∀ t, Matrix (o t) (p t) ℂ) (v : (Σ t, p t) → ℂ) (t : ι) (i : o t) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨t, i⟩ = (M t *ᵥ (fun j ↦ v ⟨t, j⟩)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single t]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro s hst
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne M i j hst.symm, zero_mul]

/-- Action of `Matrix.blockDiagonal' M` on a Sigma-indexed row vector. -/
theorem vecMul_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o p : ι → Type*} [∀ t, Fintype (o t)]
    (M : ∀ t, Matrix (o t) (p t) ℂ) (v : (Σ t, o t) → ℂ) (t : ι) (j : p t) :
    (v ᵥ* Matrix.blockDiagonal' M) ⟨t, j⟩ = ((fun i ↦ v ⟨t, i⟩) ᵥ* M t) j := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single t]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro s hst
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne M i j hst, mul_zero]

private theorem vecMul_injective_iff {α β : Type*} [Fintype α] (A : Matrix α β ℂ) :
    Function.Injective A.vecMul ↔ ∀ v : α → ℂ, v ᵥ* A = 0 → v = 0 :=
  ⟨fun h v hv ↦ h (hv.trans (Matrix.zero_vecMul A).symm), fun h v₁ v₂ hv ↦ by
    dsimp only at hv
    exact sub_eq_zero.mp (h (v₁ - v₂) (by rw [Matrix.sub_vecMul, hv, sub_self]))⟩

/-- `vecMul` injectivity for `Matrix.blockDiagonal' M` is equivalent to blockwise `vecMul`
injectivity. -/
theorem vecMul_injective_blockDiagonal'_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o p : ι → Type*} [∀ t, Fintype (o t)]
    (M : ∀ t, Matrix (o t) (p t) ℂ) :
    Function.Injective (Matrix.blockDiagonal' M).vecMul ↔
      ∀ t, Function.Injective (M t).vecMul := by
  classical
  rw [vecMul_injective_iff]
  simp_rw [vecMul_injective_iff]
  constructor
  · intro h t w hw
    let v : (Σ s, o s) → ℂ := fun ⟨s, i⟩ ↦ if hst : s = t then w (hst ▸ i) else 0
    have hv : v ᵥ* Matrix.blockDiagonal' M = 0 := by
      ext ⟨s, j⟩
      rw [vecMul_blockDiagonal', Pi.zero_apply]
      by_cases hst : s = t
      · subst hst
        simpa [v] using congrFun hw j
      · have hzero : (fun i ↦ v ⟨s, i⟩) = 0 := by
          ext i
          simp [v, hst]
        rw [hzero, Matrix.zero_vecMul, Pi.zero_apply]
    have hv0 := h v hv
    ext i
    simpa [v] using congrFun hv0 ⟨t, i⟩
  · intro h v hv
    ext ⟨t, i⟩
    have hvt : (fun i ↦ v ⟨t, i⟩) ᵥ* M t = 0 := by
      ext j
      rw [← vecMul_blockDiagonal' M v t j]
      exact congrFun hv ⟨t, j⟩
    exact congrFun (h t _ hvt) i

/-- Full row rank for `Matrix.blockDiagonal' M` holds iff each block has full row rank. -/
theorem rank_blockDiagonal'_eq_card_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o p : ι → Type*} [∀ t, Fintype (o t)] [∀ t, Fintype (p t)]
    (M : ∀ t, Matrix (o t) (p t) ℂ) :
    (Matrix.blockDiagonal' M).rank = Fintype.card (Σ t, o t) ↔
      ∀ t, (M t).rank = Fintype.card (o t) := by
  simp only [Matrix.rank_eq_card_iff_vecMul_injective]
  exact vecMul_injective_blockDiagonal'_iff M

/-- The Moore-Penrose pseudoinverse of a block-diagonal matrix is block diagonal with
pseudoinverses on the diagonal. -/
theorem blockDiagonal'_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o p : ι → Type*} [∀ t, Fintype (o t)] [∀ t, Fintype (p t)]
    (M : ∀ t, Matrix (o t) (p t) ℂ) :
    (Matrix.blockDiagonal' M).pinv = Matrix.blockDiagonal' fun t ↦ (M t).pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [← Matrix.blockDiagonal'_mul, Matrix.mul_pinv_mul_self]
  · simp only [← Matrix.blockDiagonal'_mul, Matrix.pinv_mul_self_mul_pinv]
  · rw [← Matrix.blockDiagonal'_mul, Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
    congr 1
    exact funext fun t ↦ (Matrix.isHermitian_mul_pinv (M t)).eq
  · rw [← Matrix.blockDiagonal'_mul, Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
    congr 1
    exact funext fun t ↦ (Matrix.isHermitian_pinv_mul (M t)).eq

/-- Invertibility (`IsUnit`) of a square block-diagonal matrix holds iff each block is a unit. -/
theorem isUnit_blockDiagonal'_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o : ι → Type*} [∀ t, Fintype (o t)] [∀ t, DecidableEq (o t)]
    (M : ∀ t, Matrix (o t) (o t) ℂ) :
    IsUnit (Matrix.blockDiagonal' M) ↔ ∀ t, IsUnit (M t) := by
  constructor
  · intro hu t
    obtain ⟨u, hu⟩ := hu
    let B : Matrix (Σ s, o s) (Σ s, o s) ℂ := (u⁻¹ : _)
    have hMB : Matrix.blockDiagonal' M * B = 1 := by
      rw [← hu]
      exact Units.mul_inv u
    have hBM : B * Matrix.blockDiagonal' M = 1 := by
      rw [← hu]
      exact Units.inv_mul u
    refine ⟨⟨M t, Matrix.blockDiag' B t, ?_, ?_⟩, rfl⟩
    · ext i j
      have hij : (Matrix.blockDiagonal' M * B) ⟨t, i⟩ ⟨t, j⟩ =
          (1 : Matrix (Σ s, o s) (Σ s, o s) ℂ) ⟨t, i⟩ ⟨t, j⟩ := by
        rw [hMB]
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply, Sigma.mk.inj_iff] at hij
      rw [Fintype.sum_eq_single t] at hij
      · rw [Matrix.mul_apply, Matrix.one_apply]
        simpa [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply] using hij
      · intro s hst
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_ne M i r hst.symm, zero_mul]
    · ext i j
      have hij : (B * Matrix.blockDiagonal' M) ⟨t, i⟩ ⟨t, j⟩ =
          (1 : Matrix (Σ s, o s) (Σ s, o s) ℂ) ⟨t, i⟩ ⟨t, j⟩ := by
        rw [hBM]
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply, Sigma.mk.inj_iff] at hij
      rw [Fintype.sum_eq_single t] at hij
      · rw [Matrix.mul_apply, Matrix.one_apply]
        simpa [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply] using hij
      · intro s hst
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_ne M r j hst, mul_zero]
  · intro h
    exact (Matrix.blockDiagonal'RingHom o ℂ).isUnit_map (Pi.isUnit_iff.mpr h)

/-- Inverse of an invertible block-diagonal matrix is block diagonal of the block inverses. -/
theorem inv_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o : ι → Type*} [∀ t, Fintype (o t)] [∀ t, DecidableEq (o t)]
    {M : ∀ t, Matrix (o t) (o t) ℂ} (hM : ∀ t, IsUnit (M t)) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' fun t ↦ (M t)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  have hone : (fun t ↦ M t * (M t)⁻¹) = (1 : ∀ t, Matrix (o t) (o t) ℂ) := by
    ext t i j
    have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM t)
    simp [Matrix.mul_nonsing_inv (M t) hdet]
  rw [hone, Matrix.blockDiagonal'_one]

end BlockDiagonal

/-! ### Componentwise Fréchet, ContDiff, and Wirtinger maps for matrices and Euclidean space -/

section ComponentCalculus

/-- Continuous `ℂ`-linear entry projection `A ↦ A i j` on `Matrix m n ℂ` under the `ℓ²`
operator norm. -/
noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A i j

@[simp]
theorem matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) (A : Matrix m n ℂ) :
    matrixEntryCLM i j A = A i j := by
  rfl

/-- Continuous `ℂ`-linear equivalence `Matrix.of : (m → n → ℂ) →L[ℂ] Matrix m n ℂ`. -/
noncomputable def matrixOfCLM (m n : Type*) [Fintype m] [Fintype n] :
    (m → n → ℂ) →L[ℂ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem matrixOfCLM_apply {m n : Type*} [Fintype m] [Fintype n] (f : m → n → ℂ) :
    matrixOfCLM m n f = Matrix.of f := by
  rfl

/-- Entrywise `HasFDerivAt` implies matrix-valued `HasFDerivAt` under the `ℓ²` operator norm. -/
theorem hasFDerivAt_matrix_of_entries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n]
    {F : E → Matrix m n ℂ} {f' : m → n → E →L[ℝ] ℂ} {x : E}
    (hf : ∀ i j, HasFDerivAt (fun z ↦ F z i j) (f' i j) x) :
    HasFDerivAt F
      (((matrixOfCLM m n).restrictScalars ℝ).comp
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ f' i j)) x := by
  have hpi : HasFDerivAt (fun z i j ↦ F z i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ f' i j) x :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hf i j
  have hcomp := (((matrixOfCLM m n).restrictScalars ℝ).hasFDerivAt).comp x hpi
  have hfun : (fun z ↦ ((matrixOfCLM m n).restrictScalars ℝ) fun i j ↦ F z i j) = F := by
    ext z i j
    rfl
  simpa only [Function.comp_def, hfun] using hcomp

/-- Real differentiability of a matrix-valued map holds iff all entries are differentiable. -/
theorem differentiableAt_matrix_iff {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Finite n] {F : E → Matrix m n ℂ} {x : E} :
    DifferentiableAt ℝ F x ↔ ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun hF i j ↦ ((matrixEntryCLM i j).restrictScalars ℝ).differentiableAt.comp x hF,
    fun h ↦ ?_⟩
  exact (hasFDerivAt_matrix_of_entries fun i j ↦ (h i j).hasFDerivAt).differentiableAt

/-- Complex differentiability of a matrix-valued map holds iff all entries are complex
differentiable. -/
theorem differentiableAt_complex_matrix_iff {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Finite m] [Finite n] {F : E → Matrix m n ℂ} {x : E} :
    DifferentiableAt ℂ F x ↔ ∀ i j, DifferentiableAt ℂ (fun z ↦ F z i j) x := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun hF i j ↦ (matrixEntryCLM i j).differentiableAt.comp x hF, fun h ↦ ?_⟩
  have hpi : DifferentiableAt ℂ (fun z i j ↦ F z i j) x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ h i j
  exact (matrixOfCLM m n).differentiableAt.comp x hpi

/-- Entrywise `ContDiffAt` equivalence for matrix-valued maps. -/
theorem contDiffAt_matrix_iff {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [DecidableEq n] {r : WithTop ℕ∞}
    {F : E → Matrix m n ℂ} {x : E} :
    ContDiffAt ℝ r F x ↔ ∀ i j, ContDiffAt ℝ r (fun z ↦ F z i j) x := by
  refine ⟨fun hF i j ↦ ((matrixEntryCLM i j).restrictScalars ℝ).contDiff.contDiffAt.comp x hF,
    fun h ↦ ?_⟩
  have hpi : ContDiffAt ℝ r (fun z i j ↦ F z i j) x :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j
  exact (((matrixOfCLM m n).restrictScalars ℝ).contDiff.contDiffAt).comp x hpi

/-- Real differentiability into `EuclideanSpace ℂ ι` holds iff each coordinate is real
differentiable. -/
theorem differentiableAt_euclideanSpace_iff {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {f : E → EuclideanSpace ℂ ι} {x : E} :
    DifferentiableAt ℝ f x ↔ ∀ i, DifferentiableAt ℝ (fun z ↦ f z i) x := by
  have : Fintype ι := Fintype.ofFinite ι
  let equivCLM : EuclideanSpace ℂ ι →L[ℝ] (ι → ℂ) :=
    (EuclideanSpace.equiv ι ℂ : EuclideanSpace ℂ ι →L[ℂ] ι → ℂ).restrictScalars ℝ
  let symmCLM : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    ((EuclideanSpace.equiv ι ℂ).symm : (ι → ℂ) →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ
  refine ⟨fun hf i ↦ ?_, fun h ↦ ?_⟩
  · exact (differentiableAt_pi.mp (equivCLM.differentiableAt.comp x hf)) i
  · exact symmCLM.differentiableAt.comp x (differentiableAt_pi.mpr h)

/-- Complex differentiability into `EuclideanSpace ℂ ι` holds iff each coordinate is complex
differentiable. -/
theorem differentiableAt_complex_euclideanSpace_iff {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Finite ι] {f : E → EuclideanSpace ℂ ι} {x : E} :
    DifferentiableAt ℂ f x ↔ ∀ i, DifferentiableAt ℂ (fun z ↦ f z i) x := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ ?_, fun h ↦ ?_⟩
  · have hpi := (EuclideanSpace.equiv ι ℂ).differentiableAt.comp x hf
    exact (differentiableAt_pi.mp hpi) i
  · have hpi : DifferentiableAt ℂ (fun z ↦ (EuclideanSpace.equiv ι ℂ) (f z)) x :=
      differentiableAt_pi.mpr h
    exact (EuclideanSpace.equiv ι ℂ).symm.differentiableAt.comp x hpi

/-- Continuous `ℂ`-linear maps commute with `TauCeti.wirtingerDeriv`. -/
theorem wirtingerDeriv_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtingerDeriv (fun z ↦ L (f z)) x v = L (wirtingerDeriv f x v) := by
  have hcomp : HasFDerivAt (fun z ↦ L (f z)) ((L.restrictScalars ℝ).comp (fderiv ℝ f x)) x :=
    (L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  simp only [TauCeti.wirtingerDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, map_sub]

/-- Continuous `ℂ`-linear maps commute with `TauCeti.conjWirtingerDeriv`. -/
theorem conjWirtingerDeriv_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    conjWirtingerDeriv (fun z ↦ L (f z)) x v = L (conjWirtingerDeriv f x v) := by
  have hcomp : HasFDerivAt (fun z ↦ L (f z)) ((L.restrictScalars ℝ).comp (fderiv ℝ f x)) x :=
    (L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  simp only [TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, map_add]

/-- Entrywise Wirtinger derivative of a real-differentiable matrix-valued map. -/
theorem wirtingerDeriv_matrix_apply {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype m] [Fintype n] [DecidableEq n]
    {F : E → Matrix m n ℂ} {x : E} (hF : DifferentiableAt ℝ F x) (v : E) (i : m) (j : n) :
    wirtingerDeriv F x v i j = wirtingerDeriv (fun z ↦ F z i j) x v :=
  (wirtingerDeriv_comp_clm (matrixEntryCLM i j) hF v).symm

/-- Entrywise conjugate Wirtinger derivative of a real-differentiable matrix-valued map. -/
theorem conjWirtingerDeriv_matrix_apply {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype m] [Fintype n] [DecidableEq n]
    {F : E → Matrix m n ℂ} {x : E} (hF : DifferentiableAt ℝ F x) (v : E) (i : m) (j : n) :
    conjWirtingerDeriv F x v i j = conjWirtingerDeriv (fun z ↦ F z i j) x v :=
  (conjWirtingerDeriv_comp_clm (matrixEntryCLM i j) hF v).symm

/-- Coordinate Wirtinger derivative of a real-differentiable map into `EuclideanSpace ℂ ι`. -/
theorem wirtingerDeriv_euclideanSpace_apply {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype ι]
    {f : E → EuclideanSpace ℂ ι} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) (i : ι) :
    wirtingerDeriv f x v i = wirtingerDeriv (fun z ↦ f z i) x v := by
  let L : EuclideanSpace ℂ ι →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv ι ℂ : EuclideanSpace ℂ ι →L[ℂ] ι → ℂ)
  exact (wirtingerDeriv_comp_clm L hf v).symm

/-- Coordinate conjugate Wirtinger derivative of a real-differentiable map into
`EuclideanSpace ℂ ι`. -/
theorem conjWirtingerDeriv_euclideanSpace_apply {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype ι]
    {f : E → EuclideanSpace ℂ ι} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) (i : ι) :
    conjWirtingerDeriv f x v i = conjWirtingerDeriv (fun z ↦ f z i) x v := by
  let L : EuclideanSpace ℂ ι →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv ι ℂ : EuclideanSpace ℂ ι →L[ℂ] ι → ℂ)
  exact (conjWirtingerDeriv_comp_clm L hf v).symm

end ComponentCalculus

/-! ### Openness of full-rank loci and differentiation of `pinv` -/

section OpenLociAndPinvDeriv

/-- Continuity of matrix entries under the `ℓ²` operator norm. -/
theorem continuous_matrix_apply {m n : Type*} (i : m) (j : n) :
    Continuous (fun A : Matrix m n ℂ ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i)

/-- Continuity of `Matrix.det : Matrix n n ℂ → ℂ` under the `ℓ²` operator norm. -/
theorem continuous_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.det : Matrix n n ℂ → ℂ) := by
  have hdet : (Matrix.det : Matrix n n ℂ → ℂ) = fun A ↦
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℤ) • ∏ i : n, A (σ i) i := by
    ext A
    simpa [zsmul_eq_mul] using Matrix.det_apply' A
  rw [hdet]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
  exact continuous_finsetProd _ fun i _ ↦ continuous_matrix_apply (σ i) i

/-- Full row rank `A.rank = Fintype.card m` holds iff `(A * Aᴴ).det ≠ 0`. -/
theorem rank_eq_card_rows_iff_det_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℂ) :
    A.rank = Fintype.card m ↔ (A * Aᴴ).det ≠ 0 := by
  rw [← Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Full column rank `A.rank = Fintype.card n` holds iff `(Aᴴ * A).det ≠ 0`. -/
theorem rank_eq_card_cols_iff_det_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    A.rank = Fintype.card n ↔ (Aᴴ * A).det ≠ 0 := by
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- The set of full-row-rank complex `m × n` matrices is open. -/
theorem isOpen_rank_eq_card_rows {m n : Type*} [Fintype m] [Fintype n] :
    IsOpen {A : Matrix m n ℂ | A.rank = Fintype.card m} := by
  classical
  have heq : {A : Matrix m n ℂ | A.rank = Fintype.card m} =
      {A : Matrix m n ℂ | (A * Aᴴ).det ≠ 0} := by
    ext A
    exact rank_eq_card_rows_iff_det_ne_zero A
  rw [heq]
  have hcont : Continuous fun A : Matrix m n ℂ ↦ (A * Aᴴ).det := by
    refine continuous_matrix_det.comp ?_
    exact Matrix.isBoundedBilinearMap_matrix_mul.continuous.comp
      (continuous_id.prodMk (Matrix.conjTransposeCLM m n).continuous)
  exact isOpen_ne.preimage hcont

/-- The set of full-column-rank complex `m × n` matrices is open. -/
theorem isOpen_rank_eq_card_cols {m n : Type*} [Finite m] [Fintype n] :
    IsOpen {A : Matrix m n ℂ | A.rank = Fintype.card n} := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have heq : {A : Matrix m n ℂ | A.rank = Fintype.card n} =
      {A : Matrix m n ℂ | (Aᴴ * A).det ≠ 0} := by
    ext A
    exact rank_eq_card_cols_iff_det_ne_zero A
  rw [heq]
  have hcont : Continuous fun A : Matrix m n ℂ ↦ (Aᴴ * A).det := by
    refine continuous_matrix_det.comp ?_
    exact Matrix.isBoundedBilinearMap_matrix_mul.continuous.comp
      ((Matrix.conjTransposeCLM m n).continuous.prodMk continuous_id)
  exact isOpen_ne.preimage hcont

/-- Matrix-vector multiplication `(A, b) ↦ A *ᵥ b` as a bounded `ℝ`-bilinear map on
`Matrix m n ℂ × EuclideanSpace ℂ n`. -/
theorem isBoundedBilinearMap_toLp_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix m n ℂ × EuclideanSpace ℂ n ↦ WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)) :=
  { add_left := fun _ _ _ ↦ WithLp.ofLp_injective 2 (by simp [Matrix.add_mulVec])
    smul_left := fun _ _ _ ↦ WithLp.ofLp_injective 2 (by simp [Matrix.smul_mulVec])
    add_right := fun _ _ _ ↦ WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_add])
    smul_right := fun _ _ _ ↦ WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_smul])
    bound := ⟨1, zero_lt_one, fun A b ↦ by simpa using Matrix.l2_opNorm_mulVec A b⟩ }

/-- Left-multiplication by a fixed matrix on `EuclideanSpace ℂ` as a continuous `ℝ`-linear map. -/
noncomputable def mulVecLeftCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ m :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ WithLp.toLp 2 (A *ᵥ b.ofLp)
      map_add' := fun b₁ b₂ ↦ WithLp.ofLp_injective 2 (Matrix.mulVec_add A b₁.ofLp b₂.ofLp)
      map_smul' := fun r b ↦ WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_smul]) }
    ‖A‖
    fun b ↦ Matrix.l2_opNorm_mulVec A b

@[simp]
theorem mulVecLeftCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ n) :
    mulVecLeftCLM A b = WithLp.toLp 2 (A *ᵥ b.ofLp) := by
  rfl

/-- Right-application `A ↦ A *ᵥ b` on `Matrix m n ℂ` as a continuous `ℝ`-linear map. -/
noncomputable def mulVecRightCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : EuclideanSpace ℂ n) : Matrix m n ℂ →L[ℝ] EuclideanSpace ℂ m :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ WithLp.toLp 2 (A *ᵥ b.ofLp)
      map_add' := fun A₁ A₂ ↦ WithLp.ofLp_injective 2 (Matrix.add_mulVec A₁ A₂ b.ofLp)
      map_smul' := fun r A ↦ WithLp.ofLp_injective 2 (by simp [Matrix.smul_mulVec]) }
    ‖b‖
    fun A ↦ by simpa [mul_comm] using Matrix.l2_opNorm_mulVec A b

@[simp]
theorem mulVecRightCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : EuclideanSpace ℂ n) (A : Matrix m n ℂ) :
    mulVecRightCLM b A = WithLp.toLp 2 (A *ᵥ b.ofLp) := by
  rfl

/-- Product rule for `HasFDerivAt` of `z ↦ WithLp.toLp 2 (A z *ᵥ (b z).ofLp)`. -/
theorem hasFDerivAt_toLp_matrix_mulVec {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : E → Matrix m n ℂ} {b : E → EuclideanSpace ℂ n}
    {A' : E →L[ℝ] Matrix m n ℂ} {b' : E →L[ℝ] EuclideanSpace ℂ n} {x : E}
    (hA : HasFDerivAt A A' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun z ↦ WithLp.toLp 2 (A z *ᵥ (b z).ofLp))
      ((mulVecLeftCLM (A x)).comp b' + (mulVecRightCLM (b x)).comp A') x := by
  refine ((isBoundedBilinearMap_toLp_mulVec.hasFDerivAt (A x, b x)).comp x
    (hA.prodMk hb)).congr_fderiv ?_
  ext v i
  simp [IsBoundedBilinearMap.deriv_apply, add_comm]

private noncomputable def matToEndCLM (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix m m ℂ →L[ℝ] (EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ m) :=
  LinearMap.mkContinuous
    { toFun := mulVecLeftCLM
      map_add' := fun A B ↦ by
        ext v i
        simp [Matrix.add_mulVec]
      map_smul' := fun r A ↦ by
        ext v i
        simp [Matrix.smul_mulVec] }
    1
    fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (Matrix.l2_opNorm_mulVec A)

private noncomputable def endToMatCLM (m : Type*) [Fintype m] [DecidableEq m] :
    (EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ m) →L[ℝ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ Matrix.of fun i j ↦ (T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))).ofLp i
      map_add' := fun T₁ T₂ ↦ by
        ext i j
        simp
      map_smul' := fun r T ↦ by
        ext i j
        simp }

private theorem endToMatCLM_matToEndCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    endToMatCLM m (matToEndCLM m A) = A := by
  ext i j
  simp [endToMatCLM, matToEndCLM, Matrix.mulVec_single]

private theorem matToEndCLM_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    matToEndCLM m (A * B) = matToEndCLM m A * matToEndCLM m B := by
  ext v i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem matToEndCLM_one {m : Type*} [Fintype m] [DecidableEq m] :
    matToEndCLM m 1 = 1 := by
  ext v i
  change ((1 : Matrix m m ℂ) *ᵥ v.ofLp) i = v.ofLp i
  rw [Matrix.one_mulVec]

private theorem contDiffAt_matrix_inv_of_eventually_isUnit {E m : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [DecidableEq m] {r : WithTop ℕ∞}
    {G : E → Matrix m m ℂ} {x₀ : E}
    (hG : ContDiffAt ℝ r G x₀) (hunit_ev : ∀ᶠ x in 𝓝 x₀, IsUnit (G x)) :
    ContDiffAt ℝ r (fun x ↦ (G x)⁻¹) x₀ := by
  have hu₀ : IsUnit (G x₀) := hunit_ev.self_of_nhds
  let u₀ : (EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ m)ˣ :=
    { val := matToEndCLM m (G x₀)
      inv := matToEndCLM m (G x₀)⁻¹
      val_inv := by
        rw [← matToEndCLM_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₀),
          matToEndCLM_one]
      inv_val := by
        rw [← matToEndCLM_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₀),
          matToEndCLM_one] }
  have hinv_T : ContDiffAt ℝ r Ring.inverse (matToEndCLM m (G x₀)) :=
    contDiffAt_ringInverse ℝ u₀
  have hmatG : ContDiffAt ℝ r (fun x ↦ matToEndCLM m (G x)) x₀ :=
    (matToEndCLM m).contDiff.contDiffAt.comp x₀ hG
  have hinv_x : ContDiffAt ℝ r (fun x ↦ Ring.inverse (matToEndCLM m (G x))) x₀ := by
    simpa only [Function.comp_def] using hinv_T.comp x₀ hmatG
  have hinv_end : ContDiffAt ℝ r
      (fun x ↦ endToMatCLM m (Ring.inverse (matToEndCLM m (G x)))) x₀ := by
    simpa only [Function.comp_def] using (endToMatCLM m).contDiff.contDiffAt.comp x₀ hinv_x
  have hev : (fun x ↦ endToMatCLM m (Ring.inverse (matToEndCLM m (G x)))) =ᶠ[𝓝 x₀]
      fun x ↦ (G x)⁻¹ := by
    refine hunit_ev.mono fun x hx ↦ ?_
    have hdet : IsUnit (G x).det := (Matrix.isUnit_iff_isUnit_det _).mp hx
    let ux : (EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ m)ˣ :=
      { val := matToEndCLM m (G x)
        inv := matToEndCLM m (G x)⁻¹
        val_inv := by rw [← matToEndCLM_mul, Matrix.mul_nonsing_inv _ hdet, matToEndCLM_one]
        inv_val := by rw [← matToEndCLM_mul, Matrix.nonsing_inv_mul _ hdet, matToEndCLM_one] }
    change endToMatCLM m (Ring.inverse (ux : _)) = (G x)⁻¹
    rw [Ring.inverse_unit]
    exact endToMatCLM_matToEndCLM (G x)⁻¹
  exact hinv_end.congr_of_eventuallyEq hev.symm

/-- Real differentiability of `x ↦ (F x).pinv` at a full-row-rank point `x₀`. -/
theorem differentiableAt_pinv_of_rank_eq_card_rows {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n]
    {F : E → Matrix m n ℂ} {x₀ : E}
    (hF : DifferentiableAt ℝ F x₀) (hrank : (F x₀).rank = Fintype.card m) :
    DifferentiableAt ℝ (fun x ↦ (F x).pinv) x₀ := by
  classical
  have hopen : ∀ᶠ x in 𝓝 x₀, (F x).rank = Fintype.card m :=
    hF.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_rows hrank)
  have hev : (fun x ↦ (F x).pinv) =ᶠ[𝓝 x₀] fun x ↦ (F x)ᴴ * (F x * (F x)ᴴ)⁻¹ :=
    hopen.mono fun _ hx ↦ pinv_eq_of_rank_eq_card_rows hx
  have hunit : IsUnit (F x₀ * (F x₀)ᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr hrank
  have hG : DifferentiableAt ℝ (fun x ↦ (F x)ᴴ) x₀ := hF.hasFDerivAt.conjTranspose.differentiableAt
  have hGG : DifferentiableAt ℝ (fun x ↦ F x * (F x)ᴴ) x₀ :=
    (hF.hasFDerivAt.matrix_mul hF.hasFDerivAt.conjTranspose).differentiableAt
  have hinv : DifferentiableAt ℝ (fun x ↦ (F x * (F x)ᴴ)⁻¹) x₀ :=
    (hGG.hasFDerivAt.matrix_inv hunit).differentiableAt
  exact (hG.hasFDerivAt.matrix_mul hinv.hasFDerivAt).differentiableAt.congr_of_eventuallyEq hev

/-- Real differentiability of `x ↦ (F x).pinv` at a full-column-rank point `x₀`. -/
theorem differentiableAt_pinv_of_rank_eq_card_cols {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n]
    {F : E → Matrix m n ℂ} {x₀ : E}
    (hF : DifferentiableAt ℝ F x₀) (hrank : (F x₀).rank = Fintype.card n) :
    DifferentiableAt ℝ (fun x ↦ (F x).pinv) x₀ := by
  classical
  have hopen : ∀ᶠ x in 𝓝 x₀, (F x).rank = Fintype.card n :=
    hF.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_cols hrank)
  have hev : (fun x ↦ (F x).pinv) =ᶠ[𝓝 x₀] fun x ↦ ((F x)ᴴ * F x)⁻¹ * (F x)ᴴ :=
    hopen.mono fun _ hx ↦ pinv_eq_of_rank_eq_card_cols hx
  have hunit : IsUnit ((F x₀)ᴴ * F x₀) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr hrank
  have hG : DifferentiableAt ℝ (fun x ↦ (F x)ᴴ) x₀ := hF.hasFDerivAt.conjTranspose.differentiableAt
  have hGG : DifferentiableAt ℝ (fun x ↦ (F x)ᴴ * F x) x₀ :=
    (hG.hasFDerivAt.matrix_mul hF.hasFDerivAt).differentiableAt
  have hinv : DifferentiableAt ℝ (fun x ↦ ((F x)ᴴ * F x)⁻¹) x₀ :=
    (hGG.hasFDerivAt.matrix_inv hunit).differentiableAt
  exact (hinv.hasFDerivAt.matrix_mul hG.hasFDerivAt).differentiableAt.congr_of_eventuallyEq hev

/-- `ContDiffAt ℝ r` regularity of `x ↦ (F x).pinv` at a full-row-rank point `x₀`. -/
theorem contDiffAt_pinv_of_rank_eq_card_rows {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : WithTop ℕ∞} {F : E → Matrix m n ℂ} {x₀ : E}
    (hF : ContDiffAt ℝ r F x₀) (hrank : (F x₀).rank = Fintype.card m) :
    ContDiffAt ℝ r (fun x ↦ (F x).pinv) x₀ := by
  have hopen : ∀ᶠ x in 𝓝 x₀, (F x).rank = Fintype.card m :=
    hF.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_rows hrank)
  have hev : (fun x ↦ (F x).pinv) =ᶠ[𝓝 x₀] fun x ↦ (F x)ᴴ * (F x * (F x)ᴴ)⁻¹ :=
    hopen.mono fun _ hx ↦ pinv_eq_of_rank_eq_card_rows hx
  have hunit_ev : ∀ᶠ x in 𝓝 x₀, IsUnit (F x * (F x)ᴴ) :=
    hopen.mono fun _ hx ↦ (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr hx
  have hG : ContDiffAt ℝ r (fun x ↦ (F x)ᴴ) x₀ :=
    ((Matrix.conjTransposeCLM m n).contDiff.contDiffAt).comp x₀ hF
  have hGG : ContDiffAt ℝ r (fun x ↦ F x * (F x)ᴴ) x₀ :=
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt).comp x₀ (hF.prodMk hG)
  have hinv : ContDiffAt ℝ r (fun x ↦ (F x * (F x)ᴴ)⁻¹) x₀ :=
    contDiffAt_matrix_inv_of_eventually_isUnit hGG hunit_ev
  have hprod : ContDiffAt ℝ r (fun x ↦ (F x)ᴴ * (F x * (F x)ᴴ)⁻¹) x₀ :=
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt).comp x₀ (hG.prodMk hinv)
  exact hprod.congr_of_eventuallyEq hev

/-- `ContDiffAt ℝ r` regularity of `x ↦ (F x).pinv` at a full-column-rank point `x₀`. -/
theorem contDiffAt_pinv_of_rank_eq_card_cols {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : WithTop ℕ∞} {F : E → Matrix m n ℂ} {x₀ : E}
    (hF : ContDiffAt ℝ r F x₀) (hrank : (F x₀).rank = Fintype.card n) :
    ContDiffAt ℝ r (fun x ↦ (F x).pinv) x₀ := by
  have hopen : ∀ᶠ x in 𝓝 x₀, (F x).rank = Fintype.card n :=
    hF.continuousAt (IsOpen.mem_nhds isOpen_rank_eq_card_cols hrank)
  have hev : (fun x ↦ (F x).pinv) =ᶠ[𝓝 x₀] fun x ↦ ((F x)ᴴ * F x)⁻¹ * (F x)ᴴ :=
    hopen.mono fun _ hx ↦ pinv_eq_of_rank_eq_card_cols hx
  have hunit_ev : ∀ᶠ x in 𝓝 x₀, IsUnit ((F x)ᴴ * F x) :=
    hopen.mono fun _ hx ↦ (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr hx
  have hG : ContDiffAt ℝ r (fun x ↦ (F x)ᴴ) x₀ :=
    ((Matrix.conjTransposeCLM m n).contDiff.contDiffAt).comp x₀ hF
  have hGG : ContDiffAt ℝ r (fun x ↦ (F x)ᴴ * F x) x₀ :=
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt).comp x₀ (hG.prodMk hF)
  have hinv : ContDiffAt ℝ r (fun x ↦ ((F x)ᴴ * F x)⁻¹) x₀ :=
    contDiffAt_matrix_inv_of_eventually_isUnit hGG hunit_ev
  have hprod : ContDiffAt ℝ r (fun x ↦ ((F x)ᴴ * F x)⁻¹ * (F x)ᴴ) x₀ :=
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt).comp x₀ (hinv.prodMk hG)
  exact hprod.congr_of_eventuallyEq hev

end OpenLociAndPinvDeriv

/-! ### Wirtinger calculus for complex matrices and matrix-vector products -/

section MatrixWirtinger

/-- Wirtinger derivative of conjugate transposition: `∂(Aᴴ)(x) v = (\bar∂ A(x) v)ᴴ`. -/
theorem wirtingerDeriv_conjTranspose_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : E → Matrix m n ℂ} {x : E} (hA : DifferentiableAt ℝ A x) (v : E) :
    wirtingerDeriv (fun z ↦ (A z)ᴴ) x v = (conjWirtingerDeriv A x v)ᴴ := by
  have hc : HasFDerivAt (fun z ↦ (A z)ᴴ) ((Matrix.conjTransposeCLM m n).comp (fderiv ℝ A x)) x :=
    hA.hasFDerivAt.conjTranspose
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Matrix.conjTransposeCLM_apply]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    _root_.smul_eq_mul, Complex.star_def, map_add, map_mul, map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- Conjugate Wirtinger derivative of conjugate transposition: `\bar∂(Aᴴ)(x) v = (∂ A(x) v)ᴴ`. -/
theorem conjWirtingerDeriv_conjTranspose_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : E → Matrix m n ℂ} {x : E} (hA : DifferentiableAt ℝ A x) (v : E) :
    conjWirtingerDeriv (fun z ↦ (A z)ᴴ) x v = (wirtingerDeriv A x v)ᴴ := by
  have hc : HasFDerivAt (fun z ↦ (A z)ᴴ) ((Matrix.conjTransposeCLM m n).comp (fderiv ℝ A x)) x :=
    hA.hasFDerivAt.conjTranspose
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Matrix.conjTransposeCLM_apply]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    _root_.smul_eq_mul, Complex.star_def, map_sub, map_mul, map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- If `A` is complex-differentiable at `x`, then `∂(Aᴴ)(x) = 0`. -/
theorem wirtingerDeriv_conjTranspose_eq_zero {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [DecidableEq m]
    {A : E → Matrix m n ℂ} {x : E} (hA : DifferentiableAt ℂ A x) :
    wirtingerDeriv (fun z ↦ (A z)ᴴ) x = 0 := by
  classical
  ext v
  rw [wirtingerDeriv_conjTranspose_apply (hA.restrictScalars ℝ) v,
    hA.conjWirtingerDeriv_eq_zero]
  simp

/-- Product rule for the Wirtinger derivative of a matrix product. -/
theorem wirtingerDeriv_matrix_mul_apply {E m n k : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {A : E → Matrix m n ℂ} {B : E → Matrix n k ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (v : E) :
    wirtingerDeriv (fun z ↦ A z * B z) x v =
      wirtingerDeriv A x v * B x + A x * wirtingerDeriv B x v := by
  have hm := hA.hasFDerivAt.matrix_mul hB.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    hm.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- Product rule for the conjugate Wirtinger derivative of a matrix product. -/
theorem conjWirtingerDeriv_matrix_mul_apply {E m n k : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {A : E → Matrix m n ℂ} {B : E → Matrix n k ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (v : E) :
    conjWirtingerDeriv (fun z ↦ A z * B z) x v =
      conjWirtingerDeriv A x v * B x + A x * conjWirtingerDeriv B x v := by
  have hm := hA.hasFDerivAt.matrix_mul hB.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, hm.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- Inverse rule for the Wirtinger derivative of an invertible matrix-valued function. -/
theorem wirtingerDeriv_matrix_inv_apply {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℂ} {x : E} (hA : DifferentiableAt ℝ A x) (hU : IsUnit (A x)) (v : E) :
    wirtingerDeriv (fun z ↦ (A z)⁻¹) x v =
      -(A x)⁻¹ * wirtingerDeriv A x v * (A x)⁻¹ := by
  have hi := hA.hasFDerivAt.matrix_inv hU
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hi.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.neg_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Inverse rule for the conjugate Wirtinger derivative of an invertible matrix-valued function. -/
theorem conjWirtingerDeriv_matrix_inv_apply {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℂ} {x : E} (hA : DifferentiableAt ℝ A x) (hU : IsUnit (A x)) (v : E) :
    conjWirtingerDeriv (fun z ↦ (A z)⁻¹) x v =
      -(A x)⁻¹ * conjWirtingerDeriv A x v * (A x)⁻¹ := by
  have hi := hA.hasFDerivAt.matrix_inv hU
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hi.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.neg_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Wirtinger derivative of matrix-vector multiplication `A z *ᵥ b z` for `EuclideanSpace ℂ`. -/
theorem wirtingerDeriv_matrix_mulVec_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [DecidableEq n]
    {A : E → Matrix m n ℂ} {b : E → EuclideanSpace ℂ n} {x : E}
    (hA : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ b x) (v : E) :
    wirtingerDeriv (fun z ↦ WithLp.toLp 2 (A z *ᵥ (b z).ofLp)) x v =
      WithLp.toLp 2 (wirtingerDeriv A x v *ᵥ (b x).ofLp + A x *ᵥ (wirtingerDeriv b x v).ofLp) := by
  have hm := hasFDerivAt_toLp_matrix_mulVec hA.hasFDerivAt hb.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, hm.fderiv]
  apply WithLp.ofLp_injective 2
  ext i
  simp only [TauCeti.wirtingerDeriv_apply, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add,
    add_apply, ContinuousLinearMap.comp_apply, mulVecLeftCLM_apply, mulVecRightCLM_apply,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, _root_.smul_eq_mul,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul]
  ring

/-- Conjugate Wirtinger derivative of matrix-vector multiplication `A z *ᵥ b z` for
`EuclideanSpace ℂ`. -/
theorem conjWirtingerDeriv_matrix_mulVec_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype n] [DecidableEq n]
    {A : E → Matrix m n ℂ} {b : E → EuclideanSpace ℂ n} {x : E}
    (hA : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ b x) (v : E) :
    conjWirtingerDeriv (fun z ↦ WithLp.toLp 2 (A z *ᵥ (b z).ofLp)) x v =
      WithLp.toLp 2
        (conjWirtingerDeriv A x v *ᵥ (b x).ofLp + A x *ᵥ (conjWirtingerDeriv b x v).ofLp) := by
  have hm := hasFDerivAt_toLp_matrix_mulVec hA.hasFDerivAt hb.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, hm.fderiv]
  apply WithLp.ofLp_injective 2
  ext i
  simp only [TauCeti.conjWirtingerDeriv_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
    add_apply, ContinuousLinearMap.comp_apply, mulVecLeftCLM_apply, mulVecRightCLM_apply,
    Pi.smul_apply, Pi.add_apply, _root_.smul_eq_mul,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul]
  ring

end MatrixWirtinger

end Papers.arxiv_1401_5086
