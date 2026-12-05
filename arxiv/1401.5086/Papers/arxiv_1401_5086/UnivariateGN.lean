module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus
public import Papers.arxiv_1401_5086.Univariate
public import Papers.arxiv_1401_5086.GaussNewton
public import Papers.arxiv_1401_5086.GaussNewtonIteration
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Univariate Gauss–Newton Iteration and Connection to Simplified Iteration

This module formalizes Section 2.3 (Proposition 2.9, `Weierit2`) and the bridging remark at
`Submitted.tex:728–729` of `arXiv:1401.5086v1`:

1. **Univariate Gauss–Newton carriers**: coefficient vector `univWeierstrassCoeffVec`, Wirtinger
   Jacobian `univWeierstrassJacobian`, iteration map `univGaussNewtonStep`, and diagonal residual
   derivative matrix `univResidualDiag`.
2. **Specialization from multivariate Gauss–Newton (`Submitted.tex:631`)**: equivalence between
   `univGaussNewtonStep` and the `N = 2, n = 1` instance of `gaussNewtonMap`
   (`univGaussNewtonStep_eq_mult`), yielding **Proposition 2.9** (`univGaussNewtonStep_eq_weierit2`)
   on `univJointRegLocus I J k` under full column rank.
3. **Reduction to simplified iteration (`Submitted.tex:728–729`)**: replacing `M_I` and `M_J` by
   the identity matrix in `Weierit2` recovers `univSimpStep`
   (`univWeierit2_with_one_eq_univSimpStep`).
4. **Off-locus counterexample and joint non-vacuity witness**: refuting the missing
   `z ∈ univJointRegLocus I J k` / full-rank hypotheses in `Submitted.tex:613`, alongside an
   explicit non-vacuous regular full-rank instance (`exists_univGaussNewtonStep_nonvacuous`).

## Main declarations

- `Papers.«arxiv-1401.5086».univWeierstrassCoeffVec`,
  `Papers.«arxiv-1401.5086».norm_sq_univWeierstrassCoeffVec_eq`,
  `Papers.«arxiv-1401.5086».univWeierstrassJacobian`,
  `Papers.«arxiv-1401.5086».univGaussNewtonStep`,
  `Papers.«arxiv-1401.5086».univResidualDiag`.
- `Papers.«arxiv-1401.5086».univGaussNewtonStep_eq_mult`,
  `Papers.«arxiv-1401.5086».univGaussNewtonStep_eq_weierit2`,
  `Papers.«arxiv-1401.5086».univWeierit2_with_one_eq_univSimpStep`.
- `Papers.«arxiv-1401.5086».univGaussNewtonStep_prop29_off_locus_counterexample`,
  `Papers.«arxiv-1401.5086».exists_univGaussNewtonStep_nonvacuous`.

## Source correspondence

- `Submitted.tex` §2.3 (`GaussNewton`, L593–L608; Proposition 2.9 `Weierit2`, L611–L632).
- `Submitted.tex` §2.4 (gram-matrix simplification remark, L728–L729).

## Implementation notes

- At `Submitted.tex:611–628` (Proposition 2.9), the statement assumes only pairwise distinctness of
  `z` rather than the joint regular locus `z ∈ univJointRegLocus I J k` and full column rank of
  `univWeierstrassJacobian I J f g z`; off `univJointRegLocus I J k`, `univGram I z` can fail to
  be invertible even for distinct nodes (`univWeierstrassMap_off_locus_counterexample`).
-/

public section

namespace Papers.arxiv_1401_5086

open Complex Matrix Polynomial TauCeti
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### Univariate Gauss–Newton Carriers -/

section UnivGNCarriers

/-- Coefficient vector `W_{I,J}(z)` in `EuclideanSpace ℂ (I ⊕ J)` representing
`(F_I(z, ·), G_J(z, ·))` in the monomial bases `I` and `J`. -/
noncomputable def univWeierstrassCoeffVec {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) : EuclideanSpace ℂ (I ⊕ J) :=
  WithLp.toLp 2
    (Sum.elim
      ((univVandermonde I z).pinv *ᵥ fun i ↦ f.eval (z i))
      ((univVandermonde J z).pinv *ᵥ fun i ↦ g.eval (z i)))

/-- Definitional formula for `univWeierstrassCoeffVec`. -/
theorem univWeierstrassCoeffVec_def {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    univWeierstrassCoeffVec I J f g z =
      WithLp.toLp 2
        (Sum.elim
          ((univVandermonde I z).pinv *ᵥ fun i ↦ f.eval (z i))
          ((univVandermonde J z).pinv *ᵥ fun i ↦ g.eval (z i))) := by
  rfl

/-- Left-block coordinate evaluation of `univWeierstrassCoeffVec`. -/
@[simp, grind =]
theorem univWeierstrassCoeffVec_apply_inl {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) (r : I) :
    univWeierstrassCoeffVec I J f g z (Sum.inl r) =
      ((univVandermonde I z).pinv *ᵥ fun i ↦ f.eval (z i)) r := by
  rfl

/-- Right-block coordinate evaluation of `univWeierstrassCoeffVec`. -/
@[simp, grind =]
theorem univWeierstrassCoeffVec_apply_inr {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) (r : J) :
    univWeierstrassCoeffVec I J f g z (Sum.inr r) =
      ((univVandermonde J z).pinv *ᵥ fun i ↦ g.eval (z i)) r := by
  rfl

/-- Norm squared of `univWeierstrassCoeffVec` equals `‖F_I(z)‖^2 + ‖G_J(z)‖^2`. -/
theorem norm_sq_univWeierstrassCoeffVec_eq {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) :
    ‖univWeierstrassCoeffVec I J f g z‖ ^ 2 =
      polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hnorm : ∀ (K : Finset ℕ) (h : ℂ[X]),
      polyNormSq (univInterpPoly K z (fun i ↦ h.eval (z i))) =
        ∑ r : K, ‖((univVandermonde K z).pinv *ᵥ fun i ↦ h.eval (z i)) r‖ ^ 2 := by
    intro K h
    rw [polyNormSq_eq_sum_of_subset
      (mem_polySupportSubmodule_iff.mp (univInterpPoly_mem K z _)),
      ← Finset.sum_attach (s := K) (f := fun n ↦ ‖(univInterpPoly K z _).coeff n‖ ^ 2)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoeff : (univInterpPoly K z (fun i ↦ h.eval (z i))).coeff (r : ℕ) =
        ((univVandermonde K z).pinv *ᵥ fun i ↦ h.eval (z i)) r := by
      rw [univInterpPoly_def, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul, univLagrangePoly_def, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have h1 : ∀ i : Fin k,
          (∑ s : K, (univVandermonde K z).pinv s i * if (r : ℕ) = (s : ℕ) then 1 else 0) =
            (univVandermonde K z).pinv r i := fun i ↦ by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr
          have hne : (r : ℕ) ≠ (s : ℕ) := fun h' ↦ hsr (Subtype.ext h'.symm)
          simp [hne]
        · intro hr
          exact (hr (Finset.mem_univ r)).elim
      simp_rw [h1, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcoeff]
  rw [univWeierstrassMap_fst, univWeierstrassMap_snd, hnorm I f, hnorm J g]
  rfl

/-- Wirtinger Jacobian `J(z) = ∂W_{I,J}(z)` of size `(I ⊕ J) × Fin k`. -/
noncomputable def univWeierstrassJacobian {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) : Matrix (I ⊕ J) (Fin k) ℂ :=
  Matrix.of fun r j ↦
    wirtingerDeriv (fun w ↦ univWeierstrassCoeffVec I J f g w r) z (Pi.single j 1)

/-- Definitional formula for `univWeierstrassJacobian`. -/
theorem univWeierstrassJacobian_def {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) :
    univWeierstrassJacobian I J f g z =
      Matrix.of fun r j ↦
        wirtingerDeriv (fun w ↦ univWeierstrassCoeffVec I J f g w r) z (Pi.single j 1) := by
  rfl

/-- Entrywise evaluation of `univWeierstrassJacobian`. -/
@[simp, grind =]
theorem univWeierstrassJacobian_apply {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) (r : I ⊕ J) (j : Fin k) :
    univWeierstrassJacobian I J f g z r j =
      wirtingerDeriv (fun w ↦ univWeierstrassCoeffVec I J f g w r) z (Pi.single j 1) := by
  rfl

/-- Univariate Gauss–Newton iteration map `z^{new} = z - J(z)† W_{I,J}(z)` (`Submitted.tex:602`).
-/
noncomputable def univGaussNewtonStep {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) : Fin k → ℂ :=
  z - (univWeierstrassJacobian I J f g z).pinv *ᵥ (univWeierstrassCoeffVec I J f g z).ofLp

/-- Definitional formula for `univGaussNewtonStep`. -/
theorem univGaussNewtonStep_def {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    univGaussNewtonStep I J f g z =
      z - (univWeierstrassJacobian I J f g z).pinv *ᵥ (univWeierstrassCoeffVec I J f g z).ofLp := by
  rfl

/-- Coordinate evaluation of `univGaussNewtonStep`. -/
@[simp, grind =]
theorem univGaussNewtonStep_apply {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    (z : Fin k → ℂ) (i : Fin k) :
    univGaussNewtonStep I J f g z i =
      z i - ((univWeierstrassJacobian I J f g z).pinv *ᵥ
        (univWeierstrassCoeffVec I J f g z).ofLp) i := by
  rfl

/-- Diagonal residual derivative matrix `D_{f_z} = diag((f - F_I(z, ·))'(z_i))`
(`Submitted.tex:625–626`). -/
noncomputable def univResidualDiag {k : ℕ} (I : Finset ℕ) (f : ℂ[X]) (z : Fin k → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ (f - univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z i)

/-- Definitional formula for `univResidualDiag`. -/
theorem univResidualDiag_def {k : ℕ} (I : Finset ℕ) (f : ℂ[X]) (z : Fin k → ℂ) :
    univResidualDiag I f z =
      Matrix.diagonal fun i ↦
        (f - univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z i) := by
  rfl

/-- Entrywise evaluation of `univResidualDiag`. -/
@[simp, grind =]
theorem univResidualDiag_apply {k : ℕ} (I : Finset ℕ) (f : ℂ[X]) (z : Fin k → ℂ)
    (i j : Fin k) :
    univResidualDiag I f z i j =
      if i = j then
        (f - univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z i)
      else 0 :=
  Matrix.diagonal_apply _ i j

end UnivGNCarriers

/-! ### Specialization from Multivariate Gauss–Newton and Proposition 2.9 (`Weierit2`) -/

section Prop29

private theorem submatrix_mul_equiv_univ {α β γ α' β' γ' R : Type*} [Semiring R]
    [Fintype β] [Fintype β'] (X : Matrix α β R) (Y : Matrix β γ R)
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) :
    X.submatrix e₁ e₂ * Y.submatrix e₂ e₃ = (X * Y).submatrix e₁ e₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂ fun s ↦ X (e₁ i) s * Y s (e₃ j)

private theorem isHermitian_submatrix_equiv_univ {α α' R : Type*} [Star R]
    {X : Matrix α α R} (hX : X.IsHermitian) (e : α' ≃ α) :
    (X.submatrix e e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact congrArg (fun M : Matrix α α R ↦ M (e i) (e j)) hX.eq

private theorem pinv_submatrix_equiv_univ {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n ℂ) (eRow : m' ≃ m) (eCol : n' ≃ n) :
    (A.submatrix eRow eCol).pinv = A.pinv.submatrix eCol eRow := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv_univ A A.pinv eRow eCol eRow,
      submatrix_mul_equiv_univ (A * A.pinv) A eRow eRow eCol, Matrix.mul_pinv_mul_self]
  · rw [submatrix_mul_equiv_univ A.pinv A eCol eRow eCol,
      submatrix_mul_equiv_univ (A.pinv * A) A.pinv eCol eCol eRow, Matrix.pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv_univ A A.pinv eRow eCol eRow]
    exact isHermitian_submatrix_equiv_univ (Matrix.isHermitian_mul_pinv A) eRow
  · rw [submatrix_mul_equiv_univ A.pinv A eCol eRow eCol]
    exact isHermitian_submatrix_equiv_univ (Matrix.isHermitian_pinv_mul A) eCol

private theorem isEntireOn_poly_eval_coord (p : ℂ[X]) :
    IsEntireOn 1 (fun x : EuclideanSpace ℂ (Fin 1) ↦ p.eval (x 0)) := by
  classical
  rw [isEntireOn_iff]
  let coordCLM : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℂ : EuclideanSpace ℂ (Fin 1) →L[ℂ] Fin 1 → ℂ)
  have hcoord : AnalyticOnNhd ℂ (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) Set.univ :=
    coordCLM.analyticOnNhd Set.univ
  have hfun : (fun x : EuclideanSpace ℂ (Fin 1) ↦ p.eval (x 0)) =
      fun x ↦ ∑ i ∈ p.support, p.coeff i * (x 0) ^ i := by
    ext x
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [hfun]
  refine Finset.induction (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ ↦ (0 : ℂ)) Set.univ)
    (fun a s has ih ↦ ?_) p.support
  have hsum : (fun x : EuclideanSpace ℂ (Fin 1) ↦ ∑ i ∈ insert a s, p.coeff i * (x 0) ^ i) =
      fun x ↦ p.coeff a * (x 0) ^ a + ∑ i ∈ s, p.coeff i * (x 0) ^ i :=
    funext fun x ↦ Finset.sum_insert has
  rw [hsum]
  exact (analyticOnNhd_const.mul (hcoord.pow a)).add ih

private noncomputable def univarToEuclideanCLM (k : ℕ) :
    (Fin k → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun ij : Fin k × Fin 1 ↦ z ij.1
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 rfl
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 rfl }

private theorem univarToEuclideanCLM_apply {k : ℕ} (z : Fin k → ℂ) (ij : Fin k × Fin 1) :
    univarToEuclideanCLM k z ij = z ij.1 := by
  rfl

private theorem univarToEuclideanCLM_single {k : ℕ} (j : Fin k) :
    univarToEuclideanCLM k (Pi.single j 1) = EuclideanSpace.single (j, (0 : Fin 1)) 1 := by
  apply WithLp.ofLp_injective 2
  ext ⟨a, b⟩
  fin_cases b
  simp [univarToEuclideanCLM_apply, Pi.single_apply, Prod.mk.injEq]

private theorem fderiv_poly_eval_coord (p : ℂ[X]) (x : EuclideanSpace ℂ (Fin 1)) :
    fderiv ℂ (fun y : EuclideanSpace ℂ (Fin 1) ↦ p.eval (y 0)) x
        (EuclideanSpace.single (0 : Fin 1) 1) =
      p.derivative.eval (x 0) := by
  let coordCLM : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℂ : EuclideanSpace ℂ (Fin 1) →L[ℂ] Fin 1 → ℂ)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin 1) ↦ p.eval (y 0))
      ((p.derivative.eval (x 0)) • coordCLM) x := by
    have h1 := ((p.hasDerivAt (x 0)).hasFDerivAt).comp x coordCLM.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    simp [coordCLM, smul_eq_mul, mul_comm]
  rw [hfd.fderiv]
  simp [coordCLM]

private def sumTwoEquiv {I J : Finset ℕ} {m : Fin 2 → ℕ}
    (e₀ : Fin (m 0) ≃ I) (e₁ : Fin (m 1) ≃ J) :
    (Σ t : Fin 2, Fin (m t)) ≃ (I ⊕ J) where
  toFun
    | ⟨0, r⟩ => Sum.inl (e₀ r)
    | ⟨1, r⟩ => Sum.inr (e₁ r)
  invFun
    | Sum.inl r => ⟨0, e₀.symm r⟩
    | Sum.inr r => ⟨1, e₁.symm r⟩
  left_inv
    | ⟨0, _⟩ => by simp
    | ⟨1, _⟩ => by simp
  right_inv
    | Sum.inl _ => by simp
    | Sum.inr _ => by simp

private def finProdOneEquiv (k : ℕ) : (Fin k × Fin 1) ≃ Fin k where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases j; rfl
  right_inv _ := rfl

private theorem rank_submatrix_equiv {α β α' β' : Type*} [Finite α] [Fintype β]
    [Finite α'] [Fintype β'] (A : Matrix α β ℂ) (eRow : α' ≃ α) (eCol : β' ≃ β) :
    (A.submatrix eRow eCol).rank = A.rank := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype α' := Fintype.ofFinite α'
  let P : Matrix α' α ℂ := Matrix.of fun i j ↦ if eRow i = j then 1 else 0
  let Pinv : Matrix α α' ℂ := Matrix.of fun i j ↦ if i = eRow j then 1 else 0
  let Q : Matrix β β' ℂ := Matrix.of fun i j ↦ if i = eCol j then 1 else 0
  let Qinv : Matrix β' β ℂ := Matrix.of fun i j ↦ if eCol i = j then 1 else 0
  have h1 : A.submatrix eRow eCol = P * A * Q := by
    ext i j
    have hPA : ∀ c : β, (P * A) i c = A (eRow i) c := fun c ↦ by
      simp only [P, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (eRow i)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hb
        exact (hb (Finset.mem_univ _)).elim
    simp only [Matrix.mul_apply, hPA, Q, Matrix.of_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (eCol j)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  have hPP' : Pinv * P = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (eRow.symm i)]
    · simp [eRow.apply_symm_apply]
    · intro b _ hb
      have hne : i ≠ eRow b := fun h ↦ hb (eRow.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  have hQQ : Q * Qinv = 1 := by
    ext i j
    simp only [Q, Qinv, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (eCol.symm i)]
    · simp [eCol.apply_symm_apply]
    · intro b _ hb
      have hne : i ≠ eCol b := fun h ↦ hb (eCol.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  have hle₁ : (A.submatrix eRow eCol).rank ≤ A.rank := by
    rw [h1]
    exact (Matrix.rank_mul_le_left _ Q).trans (Matrix.rank_mul_le_right P A)
  have hle₂ : A.rank ≤ (A.submatrix eRow eCol).rank := by
    have hA : A = Pinv * (A.submatrix eRow eCol) * Qinv := by
      calc
        A = (1 : Matrix α α ℂ) * A * (1 : Matrix β β ℂ) := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Pinv * P) * A * (Q * Qinv) := by rw [hPP', hQQ]
        _ = Pinv * (P * A * Q) * Qinv := by simp only [Matrix.mul_assoc]
        _ = Pinv * (A.submatrix eRow eCol) * Qinv := by rw [← h1]
    conv_lhs => rw [hA]
    exact (Matrix.rank_mul_le_left _ Qinv).trans (Matrix.rank_mul_le_right Pinv _)
  exact le_antisymm hle₁ hle₂

/-- **Specialization from Multivariate Gauss–Newton (`Submitted.tex:631`)**:
`univGaussNewtonStep I J f g z` coincides with the `N = 2, n = 1` instance of
`gaussNewtonMap`. -/
theorem univGaussNewtonStep_eq_mult {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    let m : Fin 2 → ℕ := ![I.card, J.card]
    let eI : Fin (m 0) ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    let eJ : Fin (m 1) ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let Bsys : ∀ t : Fin 2, Fin (m t) → EuclideanSpace ℂ (Fin 1) → ℂ := fun t ↦
      match t with
      | 0 => fun r x ↦ (x 0) ^ (eI r : ℕ)
      | 1 => fun r x ↦ (x 0) ^ (eJ r : ℕ)
    let fsys : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun t x ↦
      match t with
      | 0 => f.eval (x 0)
      | 1 => g.eval (x 0)
    let z' : EuclideanSpace ℂ (Fin k × Fin 1) := WithLp.toLp 2 fun ij ↦ z ij.1
    (z ∈ univJointRegLocus I J k ↔ splitPoints z' ∈ multJointRegLocus Bsys k) ∧
      ((univWeierstrassJacobian I J f g z).rank = Fintype.card (Fin k) ↔
        (weierstrassJacobian Bsys fsys z').rank = Fintype.card (Fin k × Fin 1)) ∧
      (∀ i : Fin k,
        univGaussNewtonStep I J f g z i = splitPoints (gaussNewtonMap Bsys fsys z') i 0) := by
  intro m eI eJ Bsys fsys z'
  let eRow : (Σ t : Fin 2, Fin (m t)) ≃ (I ⊕ J) := sumTwoEquiv eI eJ
  let eCol : (Fin k × Fin 1) ≃ Fin k := finProdOneEquiv k
  have hB0 : ∀ r : Fin (m 0), Bsys 0 r = fun x ↦ (x 0) ^ (eI r : ℕ) := fun _ ↦ rfl
  have hB1 : ∀ r : Fin (m 1), Bsys 1 r = fun x ↦ (x 0) ^ (eJ r : ℕ) := fun _ ↦ rfl
  have hV0 : ∀ w : Fin k → ℂ,
      multVandermonde (Bsys 0) (splitPoints (univarToEuclideanCLM k w)) =
        (univVandermonde I w).submatrix (Equiv.refl _) eI := fun w ↦ by
    ext i r
    simp [multVandermonde_apply, splitPoints_apply, univarToEuclideanCLM_apply, hB0]
  have hV1 : ∀ w : Fin k → ℂ,
      multVandermonde (Bsys 1) (splitPoints (univarToEuclideanCLM k w)) =
        (univVandermonde J w).submatrix (Equiv.refl _) eJ := fun w ↦ by
    ext i r
    simp [multVandermonde_apply, splitPoints_apply, univarToEuclideanCLM_apply, hB1]
  have hreg : z ∈ univJointRegLocus I J k ↔ splitPoints z' ∈ multJointRegLocus Bsys k := by
    have hz' : univarToEuclideanCLM k z = z' := rfl
    rw [mem_univJointRegLocus_iff, mem_multJointRegLocus_iff, mem_univRegLocus_iff,
      mem_univRegLocus_iff, ← hz']
    constructor
    · intro ⟨hI, hJ⟩ t
      rw [mem_multRegLocus_iff]
      rcases (by fin_cases t <;> [left; right] <;> rfl : t = 0 ∨ t = 1) with rfl | rfl
      · rw [hV0 z, rank_submatrix_equiv]; exact hI
      · rw [hV1 z, rank_submatrix_equiv]; exact hJ
    · intro h
      have h0 := mem_multRegLocus_iff.mp (h 0)
      have h1 := mem_multRegLocus_iff.mp (h 1)
      rw [hV0 z, rank_submatrix_equiv] at h0
      rw [hV1 z, rank_submatrix_equiv] at h1
      exact ⟨h0, h1⟩
  have hW_all : ∀ w : Fin k → ℂ, ∀ r : Σ t : Fin 2, Fin (m t),
      weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r =
        univWeierstrassCoeffVec I J f g w (eRow r) := by
    intro w ⟨t, r⟩
    rcases (by fin_cases t <;> [left; right] <;> rfl : t = 0 ∨ t = 1) with rfl | rfl
    · rw [weierstrassCoeffVec_apply, hV0 w, pinv_submatrix_equiv_univ _ (Equiv.refl _) eI]
      change ((univVandermonde I w).pinv.submatrix eI (Equiv.refl (Fin k)) *ᵥ
        fun i ↦ fsys 0 (splitPoints (univarToEuclideanCLM k w) i)) r =
        univWeierstrassCoeffVec I J f g w (Sum.inl (eI r))
      rw [univWeierstrassCoeffVec_apply_inl]
      simp [Matrix.mulVec, dotProduct, fsys, splitPoints_apply, univarToEuclideanCLM_apply]
    · rw [weierstrassCoeffVec_apply, hV1 w, pinv_submatrix_equiv_univ _ (Equiv.refl _) eJ]
      change ((univVandermonde J w).pinv.submatrix eJ (Equiv.refl (Fin k)) *ᵥ
        fun i ↦ fsys 1 (splitPoints (univarToEuclideanCLM k w) i)) r =
        univWeierstrassCoeffVec I J f g w (Sum.inr (eJ r))
      rw [univWeierstrassCoeffVec_apply_inr]
      simp [Matrix.mulVec, dotProduct, fsys, splitPoints_apply, univarToEuclideanCLM_apply]
  have hW_comp : ∀ r : Σ t : Fin 2, Fin (m t),
      (fun w : Fin k → ℂ ↦ weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r) =
        fun w ↦ univWeierstrassCoeffVec I J f g w (eRow r) := fun r ↦ funext fun w ↦ hW_all w r
  have hJ_sub : weierstrassJacobian Bsys fsys z' =
      (univWeierstrassJacobian I J f g z).submatrix eRow eCol := by
    ext r ij
    rcases ij with ⟨j, j1⟩
    obtain rfl : j1 = (0 : Fin 1) := Subsingleton.elim _ _
    rw [weierstrassJacobian_apply, Matrix.submatrix_apply, univWeierstrassJacobian_apply,
      TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
    have hcomp_fd :
        fderiv ℝ (fun w ↦ univWeierstrassCoeffVec I J f g w (eRow r)) z =
          fderiv ℝ (fun w ↦ weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r) z := by
      simp_rw [← hW_comp r]
    have hfd :
        fderiv ℝ (fun w ↦ weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r) z =
          (fderiv ℝ (fun y ↦ weierstrassCoeffVec Bsys fsys y r) (univarToEuclideanCLM k z)).comp
            ((univarToEuclideanCLM k).restrictScalars ℝ) := by
      by_cases hd : DifferentiableAt ℝ (fun y ↦ weierstrassCoeffVec Bsys fsys y r)
          (univarToEuclideanCLM k z)
      · exact (hd.hasFDerivAt.comp z
          ((univarToEuclideanCLM k).restrictScalars ℝ).hasFDerivAt).fderiv
      · have hnd : ¬ DifferentiableAt ℝ
            (fun w ↦ weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r) z := by
          intro hdc
          apply hd
          have hinv : (fun y ↦ weierstrassCoeffVec Bsys fsys y r) =
              (fun w ↦ weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k w) r) ∘
                fun y : EuclideanSpace ℂ (Fin k × Fin 1) ↦ fun i ↦ y (i, 0) := by
            ext y
            exact congrArg (fun u ↦ weierstrassCoeffVec Bsys fsys u r)
              (WithLp.ofLp_injective 2 (by
                ext ⟨a, b⟩
                obtain rfl : b = 0 := Subsingleton.elim _ _
                rfl))
          let Lback : EuclideanSpace ℂ (Fin k × Fin 1) →L[ℝ] (Fin k → ℂ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun y i ↦ y (i, 0)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
          rw [hinv]
          exact hdc.comp (univarToEuclideanCLM k z) Lback.differentiableAt
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
          ContinuousLinearMap.zero_comp]
    rw [hcomp_fd, hfd, show univarToEuclideanCLM k z = z' from rfl]
    simp [univarToEuclideanCLM_single, eCol, finProdOneEquiv]
  have hrank : (univWeierstrassJacobian I J f g z).rank = Fintype.card (Fin k) ↔
      (weierstrassJacobian Bsys fsys z').rank = Fintype.card (Fin k × Fin 1) := by
    rw [hJ_sub, rank_submatrix_equiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_one]
  have hpinv : (weierstrassJacobian Bsys fsys z').pinv =
      (univWeierstrassJacobian I J f g z).pinv.submatrix eCol eRow := by
    rw [hJ_sub, pinv_submatrix_equiv_univ]
  refine ⟨hreg, hrank, fun i ↦ ?_⟩
  rw [univGaussNewtonStep_apply, splitPoints_apply, gaussNewtonMap_def]
  change z i - _ = z' (i, 0) - ((weierstrassJacobian Bsys fsys z').pinv *ᵥ
    (weierstrassCoeffVec Bsys fsys z').ofLp) (i, 0)
  rw [show z' (i, 0) = z i from rfl, hpinv]
  congr 1
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eRow.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, show eCol (i, 0) = i from rfl]
  rw [show weierstrassCoeffVec Bsys fsys z' =
      weierstrassCoeffVec Bsys fsys (univarToEuclideanCLM k z) from rfl,
    hW_all z (eRow.symm r), Equiv.apply_symm_apply]

/-- **Proposition 2.9 (`Weierit2`, `Submitted.tex:611–628`)**: on `univJointRegLocus I J k` and
when `univWeierstrassJacobian I J f g z` has full column rank `k`, `univGaussNewtonStep` equals
the Gram-inverse Gauss–Newton formula `z - (Dfᴴ M_I⁻¹ Df + Dgᴴ M_J⁻¹ Dg)⁻¹ (Dfᴴ M_I⁻¹ f +
Dgᴴ M_J⁻¹ g)`. -/
theorem univGaussNewtonStep_eq_weierit2 {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]} {z : Fin k → ℂ}
    (hz : z ∈ univJointRegLocus I J k)
    (hrank : (univWeierstrassJacobian I J f g z).rank = Fintype.card (Fin k)) :
    let Df := univResidualDiag I f z
    let Dg := univResidualDiag J g z
    let MI := univGram I z
    let MJ := univGram J z
    univGaussNewtonStep I J f g z =
      z - (Dfᴴ * MI⁻¹ * Df + Dgᴴ * MJ⁻¹ * Dg)⁻¹ *ᵥ
        (Dfᴴ *ᵥ (MI⁻¹ *ᵥ fun i ↦ f.eval (z i)) +
          Dgᴴ *ᵥ (MJ⁻¹ *ᵥ fun i ↦ g.eval (z i))) := by
  intro Df Dg MI MJ
  let m : Fin 2 → ℕ := ![I.card, J.card]
  let eI : Fin (m 0) ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let eJ : Fin (m 1) ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let Bsys : ∀ t : Fin 2, Fin (m t) → EuclideanSpace ℂ (Fin 1) → ℂ := fun t ↦
    match t with
    | 0 => fun r x ↦ (x 0) ^ (eI r : ℕ)
    | 1 => fun r x ↦ (x 0) ^ (eJ r : ℕ)
  let fsys : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun t x ↦
    match t with
    | 0 => f.eval (x 0)
    | 1 => g.eval (x 0)
  let z' : EuclideanSpace ℂ (Fin k × Fin 1) := WithLp.toLp 2 fun ij ↦ z ij.1
  have hbridge := univGaussNewtonStep_eq_mult I J f g z
  have hz'_reg : splitPoints z' ∈ multJointRegLocus Bsys k := hbridge.1.mp hz
  have hz'_rank : (weierstrassJacobian Bsys fsys z').rank = Fintype.card (Fin k × Fin 1) :=
    hbridge.2.1.mp hrank
  have hB_ent : ∀ t r, IsEntireOn 1 (Bsys t r) := fun t r ↦ by
    rcases (by fin_cases t <;> [left; right] <;> rfl : t = 0 ∨ t = 1) with rfl | rfl
    · simpa [Bsys] using isEntireOn_poly_eval_coord (Polynomial.X ^ (eI r : ℕ))
    · simpa [Bsys] using isEntireOn_poly_eval_coord (Polynomial.X ^ (eJ r : ℕ))
  have hf_ent : ∀ t, IsEntireOn 1 (fsys t) := fun t ↦ by
    rcases (by fin_cases t <;> [left; right] <;> rfl : t = 0 ∨ t = 1) with rfl | rfl
    · exact isEntireOn_poly_eval_coord f
    · exact isEntireOn_poly_eval_coord g
  have hmult := gaussNewtonMap_eq_sum_gramInv hB_ent hf_ent hz'_reg hz'_rank
  have hM0 : multGram (Bsys 0) (splitPoints z') = MI := by
    ext a b
    simp only [multGram_apply, Bsys, splitPoints_apply, z']
    refine (Equiv.sum_comp eI fun r : I ↦ z a ^ (r : ℕ) * star (z b ^ (r : ℕ))).trans ?_
    dsimp only [MI]
    rw [univGram_apply, ← Finset.sum_attach (s := I) (f := fun i ↦ (z a * star (z b)) ^ i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, star_pow]
  have hM1 : multGram (Bsys 1) (splitPoints z') = MJ := by
    ext a b
    simp only [multGram_apply, Bsys, splitPoints_apply, z']
    refine (Equiv.sum_comp eJ fun r : J ↦ z a ^ (r : ℕ) * star (z b ^ (r : ℕ))).trans ?_
    dsimp only [MJ]
    rw [univGram_apply, ← Finset.sum_attach (s := J) (f := fun i ↦ (z a * star (z b)) ^ i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, star_pow]
  let eCol : (Fin k × Fin 1) ≃ Fin k := finProdOneEquiv k
  have hinterp0 : ∀ x : EuclideanSpace ℂ (Fin 1),
      multWeierstrassMap Bsys fsys (splitPoints z') 0 x =
        (univInterpPoly I z (fun s ↦ f.eval (z s))).eval (x 0) := fun x ↦ by
    have hV0 : multVandermonde (Bsys 0) (splitPoints z') =
        (univVandermonde I z).submatrix (Equiv.refl _) eI := by
      ext s r; simp [multVandermonde_apply, Bsys, splitPoints_apply, z']
    rw [multWeierstrassMap_apply, multInterp_eq_basisLinearComb, basisLinearComb_apply,
      hV0, pinv_submatrix_equiv_univ _ (Equiv.refl _) eI]
    conv_rhs => rw [univInterpPoly_def]
    simp_rw [univLagrangePoly_def]
    rw [← Polynomial.coe_evalRingHom]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Finset.mul_sum]
    rw [Finset.sum_comm, ← Equiv.sum_comp eI]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply, fsys,
      splitPoints_apply, z', Bsys, Finset.sum_mul]
    congr 1
    ext s
    ring
  have hinterp1 : ∀ x : EuclideanSpace ℂ (Fin 1),
      multWeierstrassMap Bsys fsys (splitPoints z') 1 x =
        (univInterpPoly J z (fun s ↦ g.eval (z s))).eval (x 0) := fun x ↦ by
    have hV1 : multVandermonde (Bsys 1) (splitPoints z') =
        (univVandermonde J z).submatrix (Equiv.refl _) eJ := by
      ext s r; simp [multVandermonde_apply, Bsys, splitPoints_apply, z']
    rw [multWeierstrassMap_apply, multInterp_eq_basisLinearComb, basisLinearComb_apply,
      hV1, pinv_submatrix_equiv_univ _ (Equiv.refl _) eJ]
    conv_rhs => rw [univInterpPoly_def]
    simp_rw [univLagrangePoly_def]
    rw [← Polynomial.coe_evalRingHom]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Finset.mul_sum]
    rw [Finset.sum_comm, ← Equiv.sum_comp eJ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply, fsys,
      splitPoints_apply, z', Bsys, Finset.sum_mul]
    congr 1
    ext s
    ring
  have hD0 : multResidualBlockJac Bsys fsys (splitPoints z') 0 =
      Df.submatrix id eCol := by
    ext i ⟨j, j1⟩
    obtain rfl : j1 = (0 : Fin 1) := Subsingleton.elim _ _
    dsimp only [Df]
    rw [multResidualBlockJac_apply, Matrix.submatrix_apply, id_eq, show eCol (j, 0) = j from rfl,
      univResidualDiag_apply]
    by_cases hij : i = j
    · subst hij
      have hsub : (fun x ↦ fsys 0 x - multWeierstrassMap Bsys fsys (splitPoints z') 0 x) =
          fun x ↦ (f - univInterpPoly I z (fun s ↦ f.eval (z s))).eval (x 0) := by
        ext x; simp [fsys, hinterp0 x]
      split_ifs
      · rw [hsub, fderiv_poly_eval_coord]
        simp [splitPoints_apply, z']
      · exact absurd rfl ‹_›
    · simp [hij]
  have hD1 : multResidualBlockJac Bsys fsys (splitPoints z') 1 =
      Dg.submatrix id eCol := by
    ext i ⟨j, j1⟩
    obtain rfl : j1 = (0 : Fin 1) := Subsingleton.elim _ _
    dsimp only [Dg]
    rw [multResidualBlockJac_apply, Matrix.submatrix_apply, id_eq, show eCol (j, 0) = j from rfl,
      univResidualDiag_apply]
    by_cases hij : i = j
    · subst hij
      have hsub : (fun x ↦ fsys 1 x - multWeierstrassMap Bsys fsys (splitPoints z') 1 x) =
          fun x ↦ (g - univInterpPoly J z (fun s ↦ g.eval (z s))).eval (x 0) := by
        ext x; simp [fsys, hinterp1 x]
      split_ifs
      · rw [hsub, fderiv_poly_eval_coord]
        simp [splitPoints_apply, z']
      · exact absurd rfl ‹_›
    · simp [hij]
  let A_mult := ∑ t : Fin 2,
    (multResidualBlockJac Bsys fsys (splitPoints z') t)ᴴ *
      (multGram (Bsys t) (splitPoints z'))⁻¹ *
      multResidualBlockJac Bsys fsys (splitPoints z') t
  let A_univ := Dfᴴ * MI⁻¹ * Df + Dgᴴ * MJ⁻¹ * Dg
  have hA_eq : A_mult = A_univ.submatrix eCol eCol := by
    dsimp only [A_mult, A_univ]
    rw [Fin.sum_univ_two, hM0, hM1, hD0, hD1, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_submatrix]
    ext ⟨a, a1⟩ ⟨b, b1⟩
    obtain rfl : a1 = (0 : Fin 1) := Subsingleton.elim _ _
    obtain rfl : b1 = (0 : Fin 1) := Subsingleton.elim _ _
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      id_eq, eCol, finProdOneEquiv, Equiv.coe_fn_mk]
  have hA_unit_mult : IsUnit A_mult := by
    rw [show A_mult = (weierstrassJacobian Bsys fsys z')ᴴ * weierstrassJacobian Bsys fsys z' from
      (weierstrassJacobian_conjTranspose_mul_self hB_ent hf_ent hz'_reg).symm]
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr hz'_rank
  have hA_unit_univ : IsUnit A_univ := by
    obtain ⟨u, hu⟩ := hA_unit_mult
    let uinv : Matrix (Fin k × Fin 1) (Fin k × Fin 1) ℂ := ↑u⁻¹
    have hA_univ_eq : A_univ = A_mult.submatrix eCol.symm eCol.symm := by
      ext i j; simp [hA_eq]
    refine ⟨⟨A_univ, uinv.submatrix eCol.symm eCol.symm, ?_, ?_⟩, rfl⟩
    · rw [hA_univ_eq, submatrix_mul_equiv_univ]
      have hu1 : A_mult * uinv = 1 := by rw [← hu]; exact Units.mul_inv u
      rw [hu1]
      ext i j
      simp [Matrix.one_apply]
    · rw [hA_univ_eq, submatrix_mul_equiv_univ]
      have hu2 : uinv * A_mult = 1 := by rw [← hu]; exact Units.inv_mul u
      rw [hu2]
      ext i j
      simp [Matrix.one_apply]
  have hAinv_eq : A_mult⁻¹ = A_univ⁻¹.submatrix eCol eCol := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit A_univ.det := (Matrix.isUnit_iff_isUnit_det A_univ).mp hA_unit_univ
    rw [hA_eq, submatrix_mul_equiv_univ, Matrix.mul_nonsing_inv A_univ hdet]
    ext i j
    simp [Matrix.one_apply]
  let b_mult : Fin k × Fin 1 → ℂ := ∑ t : Fin 2,
    (multResidualBlockJac Bsys fsys (splitPoints z') t)ᴴ *ᵥ
      ((multGram (Bsys t) (splitPoints z'))⁻¹ *ᵥ fun i ↦ fsys t (splitPoints z' i))
  let b_univ : Fin k → ℂ :=
    Dfᴴ *ᵥ (MI⁻¹ *ᵥ fun i ↦ f.eval (z i)) + Dgᴴ *ᵥ (MJ⁻¹ *ᵥ fun i ↦ g.eval (z i))
  have hb_eq : b_mult = b_univ ∘ eCol := by
    ext ⟨a, a1⟩
    obtain rfl : a1 = (0 : Fin 1) := Subsingleton.elim _ _
    dsimp only [b_mult, b_univ, Function.comp_apply]
    rw [Fin.sum_univ_two, Pi.add_apply, Pi.add_apply, hM0, hM1, hD0, hD1,
      Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix]
    simp [Matrix.mulVec, dotProduct, fsys, splitPoints_apply, z', eCol, finProdOneEquiv]
  ext i
  have hi := hbridge.2.2 i
  rw [hi, hmult, splitPoints_apply, PiLp.sub_apply, WithLp.ofLp_toLp]
  change z' (i, 0) - (A_mult⁻¹ *ᵥ b_mult) (i, 0) = z i - (A_univ⁻¹ *ᵥ b_univ) i
  rw [show z' (i, 0) = z i from rfl, hAinv_eq, hb_eq]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp eCol fun p : Fin k ↦ A_univ⁻¹ i p * b_univ p

/-- **Gram-matrix simplification remark (`Submitted.tex:728–729`)**: replacing `M_I` and `M_J` by
the identity matrix in Proposition 2.9 (`Weierit2`) yields `univSimpStep I J f g z` whenever the
residual derivatives `f_z'(z_i)` and `g_z'(z_i)` do not simultaneously vanish. -/
theorem univWeierit2_with_one_eq_univSimpStep {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]}
    {z : Fin k → ℂ}
    (hderiv : ∀ i : Fin k,
      (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) ≠ 0 ∨
        (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i) ≠ 0) :
    let Df := univResidualDiag I f z
    let Dg := univResidualDiag J g z
    z - (Dfᴴ * (1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ * Df +
        Dgᴴ * (1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ * Dg)⁻¹ *ᵥ
      (Dfᴴ *ᵥ ((1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ *ᵥ fun i ↦ f.eval (z i)) +
        Dgᴴ *ᵥ ((1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ *ᵥ fun i ↦ g.eval (z i))) =
      univSimpStep I J f g z := by
  intro Df Dg
  let df : Fin k → ℂ := fun i ↦
    (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)
  let dg : Fin k → ℂ := fun i ↦
    (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)
  let d : Fin k → ℂ := fun i ↦
    ((‖df i‖ ^ 2 + ‖dg i‖ ^ 2 : ℝ) : ℂ)
  have hd_ne : ∀ i : Fin k, d i ≠ 0 := fun i ↦ univSimpStep_denom_ne_zero (hderiv i)
  have hDf_eq : Df = Matrix.diagonal df := rfl
  have hDg_eq : Dg = Matrix.diagonal dg := rfl
  have hDf : Dfᴴ = Matrix.diagonal (star df) := by
    rw [hDf_eq]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hDg : Dgᴴ = Matrix.diagonal (star dg) := by
    rw [hDg_eq]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hsum_diag : Dfᴴ * (1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ * Df +
      Dgᴴ * (1 : Matrix (Fin k) (Fin k) ℂ)⁻¹ * Dg = Matrix.diagonal d := by
    rw [inv_one, Matrix.mul_one, Matrix.mul_one, hDf, hDg, hDf_eq, hDg_eq,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hsq : ∀ w : ℂ, starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
        rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
      rw [Pi.star_apply, Pi.star_apply, Complex.star_def, hsq, hsq]
      simp [d]
    · simp
  have hdiag_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (hd_ne i)
    · rfl
  rw [hsum_diag, hdiag_inv, inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
  ext i
  rw [Pi.sub_apply, univSimpStep_apply]
  congr 1
  rw [Matrix.mulVec_diagonal, Pi.add_apply]
  have hDf_vec : (Dfᴴ *ᵥ fun s ↦ f.eval (z s)) i = star (df i) * f.eval (z i) := by
    rw [hDf, Matrix.mulVec_diagonal, Pi.star_apply]
  have hDg_vec : (Dgᴴ *ᵥ fun s ↦ g.eval (z s)) i = star (dg i) * g.eval (z i) := by
    rw [hDg, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [hDf_vec, hDg_vec, div_eq_inv_mul]

/-- Off-locus refutation for Proposition 2.9 (`Submitted.tex:611–628`): pairwise distinctness of
`z` without `z ∈ univJointRegLocus I J k` does not ensure invertibility of `univGram I z` or
`univGram J z`, even with `2 ≤ I.card, J.card`. -/
theorem univGaussNewtonStep_prop29_off_locus_counterexample :
    let I : Finset ℕ := {0, 2}
    let z : Fin 2 → ℂ := ![1, -1]
    2 ≤ I.card ∧ Function.Injective z ∧ z ∉ univJointRegLocus I I 2 ∧
      ¬ IsUnit (univGram I z) := by
  intro I z
  have hcard : 2 ≤ I.card := by decide
  have hct := univWeierstrassMap_off_locus_counterexample
  exact ⟨hcard, hct.1, hct.2.1, hct.2.2.2.2⟩

/-- Joint non-vacuity witness for Proposition 2.9 (`univGaussNewtonStep_eq_weierit2`): for
`k = 1`, `I = J = {0}`, `f = X ^ 2 - 1`, `g = X - 1`, and `z = ![2]`, `z ∈ univJointRegLocus`,
`univWeierstrassJacobian` has full column rank `1`, the normal matrix is invertible, and
`univGaussNewtonStep` matches `Weierit2`. -/
theorem exists_univGaussNewtonStep_nonvacuous :
    ∃ (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin 1 → ℂ),
      1 ≤ I.card ∧ 1 ≤ J.card ∧ f ≠ 0 ∧ g ≠ 0 ∧
      z ∈ univJointRegLocus I J 1 ∧
      (univWeierstrassJacobian I J f g z).rank = Fintype.card (Fin 1) ∧
      IsUnit ((univResidualDiag I f z)ᴴ * (univGram I z)⁻¹ * univResidualDiag I f z +
        (univResidualDiag J g z)ᴴ * (univGram J z)⁻¹ * univResidualDiag J g z) ∧
      univGaussNewtonStep I J f g z =
        z - ((univResidualDiag I f z)ᴴ * (univGram I z)⁻¹ * univResidualDiag I f z +
            (univResidualDiag J g z)ᴴ * (univGram J z)⁻¹ * univResidualDiag J g z)⁻¹ *ᵥ
          ((univResidualDiag I f z)ᴴ *ᵥ ((univGram I z)⁻¹ *ᵥ fun i ↦ f.eval (z i)) +
            (univResidualDiag J g z)ᴴ *ᵥ ((univGram J z)⁻¹ *ᵥ fun i ↦ g.eval (z i))) := by
  let I : Finset ℕ := {0}
  let f : ℂ[X] := Polynomial.X ^ 2 - 1
  let g : ℂ[X] := Polynomial.X - 1
  let z : Fin 1 → ℂ := ![2]
  let eI0 : ↥I ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
      left_inv := fun r ↦ Subtype.ext (Finset.mem_singleton.mp r.2).symm
      right_inv := fun j ↦ Subsingleton.elim _ j }
  have hf0 : f ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) h
    simp [f, Polynomial.coeff_one] at h2
  have hg0 : g ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h
    simp [g, Polynomial.coeff_one] at h1
  have hV_eq : ∀ w : Fin 1 → ℂ,
      univVandermonde I w =
        (1 : Matrix (Fin 1) (Fin 1) ℂ).submatrix (Equiv.refl _) eI0 := fun w ↦ by
    ext i r
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hr : (r : ℕ) = 0 := Finset.mem_singleton.mp r.2
    simp [eI0, hr, Matrix.one_apply]
  have hV_pinv : ∀ w : Fin 1 → ℂ,
      (univVandermonde I w).pinv =
        (1 : Matrix (Fin 1) (Fin 1) ℂ).submatrix eI0 (Equiv.refl _) := fun w ↦ by
    rw [hV_eq w, pinv_submatrix_equiv_univ,
      Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr Matrix.isMoorePenroseInverse_one]
  have hreg : z ∈ univJointRegLocus I I 1 := by
    rw [mem_univJointRegLocus_iff, mem_univRegLocus_iff, hV_eq z, rank_submatrix_equiv,
      Matrix.rank_one]
    simp
  have hM_eq : univGram I z = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [I]
  have hW_eq : ∀ (w : Fin 1 → ℂ) (r : I ⊕ I),
      univWeierstrassCoeffVec I I f g w r =
        match r with
        | Sum.inl _ => (w 0) ^ 2 - 1
        | Sum.inr _ => w 0 - 1 := fun w r ↦ by
    rcases r with r | r <;>
      [rw [univWeierstrassCoeffVec_apply_inl]; rw [univWeierstrassCoeffVec_apply_inr]] <;>
      simp [hV_pinv w, Matrix.mulVec, dotProduct, f, g, eI0, Matrix.one_apply]
  have hJ_rank : (univWeierstrassJacobian I I f g z).rank = Fintype.card (Fin 1) := by
    have hJ : univWeierstrassJacobian I I f g z =
        Matrix.of fun (r : I ⊕ I) (_ : Fin 1) ↦
          match r with
          | Sum.inl _ => (4 : ℂ)
          | Sum.inr _ => 1 := by
      ext r j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [univWeierstrassJacobian_apply]
      have h0 := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1) :
        (Fin 1 → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := z)
      rcases r with r | r
      · have hfun : (fun w : Fin 1 → ℂ ↦ univWeierstrassCoeffVec I I f g w (Sum.inl r)) =
            fun w ↦ (w 0) ^ 2 - 1 := funext fun w ↦ hW_eq w (Sum.inl r)
        have hderiv1 : HasFDerivAt (fun w : Fin 1 → ℂ ↦ (w 0) ^ 2 - 1)
            ((((2 : ℕ) : ℂ) * z 0 ^ 1) •
              (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ)) z := by
          simpa using (h0.pow 2).sub_const 1
        rw [hfun, hderiv1.differentiableAt.wirtingerDeriv_eq_fderiv, hderiv1.fderiv]
        simp [z]
        norm_num
      · have hfun : (fun w : Fin 1 → ℂ ↦ univWeierstrassCoeffVec I I f g w (Sum.inr r)) =
            fun w ↦ w 0 - 1 := funext fun w ↦ hW_eq w (Sum.inr r)
        have hderiv2 : HasFDerivAt (fun w : Fin 1 → ℂ ↦ w 0 - 1)
            (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ) z :=
          h0.sub_const 1
        rw [hfun, hderiv2.differentiableAt.wirtingerDeriv_eq_fderiv, hderiv2.fderiv]
        simp
    rw [hJ, ← Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have hdet : ((Matrix.of fun (r : I ⊕ I) (_ : Fin 1) ↦
        match r with | Sum.inl _ => (4 : ℂ) | Sum.inr _ => 1)ᴴ *
        Matrix.of fun (r : I ⊕ I) (_ : Fin 1) ↦
          match r with | Sum.inl _ => (4 : ℂ) | Sum.inr _ => 1).det = 17 := by
      simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.conjTranspose_apply, Matrix.of_apply]
      norm_num [I]
    rw [hdet]
    norm_num
  have hunit_norm : IsUnit ((univResidualDiag I f z)ᴴ * (univGram I z)⁻¹ * univResidualDiag I f z +
      (univResidualDiag I g z)ᴴ * (univGram I z)⁻¹ * univResidualDiag I g z) := by
    have hinterp_const : ∀ p : ℂ[X],
        univInterpPoly I z (fun s ↦ p.eval (z s)) = Polynomial.C (p.eval (z 0)) := fun p ↦ by
      rw [univInterpPoly_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        univLagrangePoly_def, Finset.univ_unique, Finset.sum_singleton]
      have hr0 : ((default : I) : ℕ) = 0 := Finset.mem_singleton.mp (default : I).2
      simp [hV_pinv z, hr0, eI0, Matrix.one_apply]
    have hDf : univResidualDiag I f z = Matrix.of fun _ _ ↦ (4 : ℂ) := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [univResidualDiag_apply, ite_true, hinterp_const f, Polynomial.derivative_sub,
        Polynomial.derivative_C, sub_zero]
      simp [f, z]; norm_num
    have hDg : univResidualDiag I g z = Matrix.of fun _ _ ↦ (1 : ℂ) := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [univResidualDiag_apply, ite_true, hinterp_const g, Polynomial.derivative_sub,
        Polynomial.derivative_C, sub_zero]
      simp [g]
    rw [hDf, hDg, hM_eq, inv_one, Matrix.mul_one, Matrix.mul_one]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have hdet : ((Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℂ))ᴴ *
          (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℂ)) +
        (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℂ))ᴴ *
          (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℂ))).det = 17 := by
      simp [Matrix.det_unique, Matrix.mul_apply]
      norm_num
    rw [hdet]
    norm_num
  refine ⟨I, I, f, g, z, by simp [I], by simp [I], hf0, hg0, hreg, hJ_rank, hunit_norm, ?_⟩
  exact univGaussNewtonStep_eq_weierit2 hreg hJ_rank

end Prop29

end Papers.arxiv_1401_5086
