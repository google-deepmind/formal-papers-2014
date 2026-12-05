module

public import PaperLib.Optimization.FirstOrder.ConjugateDirection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus
public import Papers.arxiv_1401_5086.GaussNewton

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Quadratic Iteration and Conjugate Gradient Method

This module formalizes Sections 4.3 and 4.4 of `arXiv:1401.5086v1`:

1. **Real gradient and critical points of `‖W(z)‖^2`**: bridging from Corollary 4.3(iii)
   (`wirtingerDeriv_normSq_weierstrassCoeffVec` in `GaussNewton.lean`) to the conjugate
   Wirtinger derivative, real Fréchet derivative, and critical-point condition
   `J(z)ᴴ *ᵥ W(z) = 0`.
2. **Second-order Taylor quadratic model (`quadTaylorModel`) and Wirtinger `(2 × 2)`-block
   linear system**: derivative, critical-point equation, global minimization when the Hessian
   is positive semidefinite, unbounded decrease along negative-curvature directions (clarifying
   the source sign error in `Submitted.tex:1339`), and equivalence with the Wirtinger block
   system `G(z₀) + H(z₀) [z - z₀; star (z - z₀)] = 0`.
3. **Conjugate gradient quadratic decoupling and finite-step minimization**: translation of
   general quadratics `quadFun`, decoupling of `quadObj` along `M`-conjugate directions over
   a commutative ring when `M.IsSymm`, a `2 × 2` real counterexample showing necessity of
   symmetry under the one-sided `j < i` conjugacy condition, and finite-step minimization in
   `n` conjugate steps coinciding with `Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n`.

## Main declarations

- `Papers.«arxiv-1401.5086».conjWirtingerDeriv_normSq_weierstrassCoeffVec`,
  `Papers.«arxiv-1401.5086».fderiv_normSq_weierstrassCoeffVec_apply`,
  `Papers.«arxiv-1401.5086».fderiv_normSq_eq_zero_iff_adjoint_mulVec_eq_zero`,
  `Papers.«arxiv-1401.5086».contDiffAt_normSq_weierstrassCoeffVec`.
- `Papers.«arxiv-1401.5086».quadTaylorModel`,
  `Papers.«arxiv-1401.5086».hasFDerivAt_quadTaylorModel`,
  `Papers.«arxiv-1401.5086».fderiv_quadTaylorModel_eq_zero_iff`,
  `Papers.«arxiv-1401.5086».quadTaylorModel_isMin_of_critical_of_hessian_nonneg`,
  `Papers.«arxiv-1401.5086».quadTaylorModel_decreasing_along_neg_direction`,
  `Papers.«arxiv-1401.5086».wirtingerGradVec`,
  `Papers.«arxiv-1401.5086».wirtingerHessMat`,
  `Papers.«arxiv-1401.5086».wirtingerCritEq_iff_fderiv_quadTaylorModel_eq_zero`,
  `Papers.«arxiv-1401.5086».normSq_weierstrassCoeffVec_wirtingerCritEq_iff`.
- `Papers.«arxiv-1401.5086».quadFun`, `Papers.«arxiv-1401.5086».quadObj`,
  `Papers.«arxiv-1401.5086».translated_quadFun_eq`,
  `Papers.«arxiv-1401.5086».quadObj_sum_smul_eq_sum_of_conjugate`,
  `Papers.«arxiv-1401.5086».quadObj_nonsym_counterexample`,
  `Papers.«arxiv-1401.5086».quadObj_min_of_isConjugateDirections`,
  `Papers.«arxiv-1401.5086».quadObj_cdIterate_fin_min`,
  `Papers.«arxiv-1401.5086».quadFun_cdIterate_fin_min`.

## Source correspondence

- `Submitted.tex` §4.3 (`QuadraticInterpolationFormula`, L1323–L1340).
- `Submitted.tex` §4.4 (Conjugate Gradient method, L1341–L1377).

## Implementation notes

- At `Submitted.tex:1339`, the text states that `H` is adjusted by "removing positive
  eigenvalues to ensure movement towards a desired minimum". For minimization of the second-order
  model, negative (or nonpositive) eigenvalues cause unbounded decrease
  (`quadTaylorModel_decreasing_along_neg_direction`), whereas a positive semidefinite Hessian
  makes every critical point a global minimum
  (`quadTaylorModel_isMin_of_critical_of_hessian_nonneg`); thus one drops negative/nonpositive
  eigenvalues rather than positive ones.
- At `Submitted.tex:1358`, the conjugacy condition `g_i^T M g_j = 0` for `j < i` implies full
  cross-term cancellation (`quadObj_sum_smul_eq_sum_of_conjugate`) only when `M` is symmetric
  (`M.IsSymm`), as shown by `quadObj_nonsym_counterexample`.
-/

public section

namespace Matrix
abbrev IsConjugateDirections {ι κ : Type*} [Fintype ι]
    (A : _root_.Matrix ι ι ℝ) (p : κ → ι → ℝ) : Prop :=
  PaperLib.Matrix.IsConjugateDirections A p
end Matrix

namespace Papers.arxiv_1401_5086

open Complex ComplexConjugate Matrix PaperLib TauCeti
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Real Gradient and Critical Points of `‖W(z)‖^2` (§4.3) -/

section NormSqCriticalPoints

/-- Conjugate Wirtinger derivative of `‖W(z)‖^2` on the joint regular locus:
`\bar∂(‖W‖^2)(z) v = ⟪∂W(z) v, W(z)⟫_ℂ`. -/
theorem conjWirtingerDeriv_normSq_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    conjWirtingerDeriv (fun w ↦ (‖weierstrassCoeffVec B f w‖ ^ 2 : ℂ)) z v =
      ⟪wirtingerDeriv (weierstrassCoeffVec B f) z v, weierstrassCoeffVec B f z⟫_ℂ := by
  have hfun : (fun w : EuclideanSpace ℂ (Fin k × Fin n) ↦
        (‖weierstrassCoeffVec B f w‖ ^ 2 : ℂ)) =
      fun w ↦ ((‖weierstrassCoeffVec B f w‖ ^ 2 : ℝ) : ℂ) := by
    ext w
    simp
  rw [hfun, TauCeti.conjWirtingerDeriv_ofReal_comp_apply, ← hfun,
    wirtingerDeriv_normSq_weierstrassCoeffVec hB hf hz v, inner_conj_symm]

/-- Real Fréchet derivative of `w ↦ ‖W(w)‖^2` on the joint regular locus, expressed via the
Wirtinger Jacobian `J(z)`. -/
theorem fderiv_normSq_weierstrassCoeffVec_apply {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k)
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    fderiv ℝ (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z v =
      2 * (⟪weierstrassCoeffVec B f z,
        WithLp.toLp 2 (weierstrassJacobian B f z *ᵥ v.ofLp)⟫_ℂ).re := by
  have hW : DifferentiableAt ℝ (weierstrassCoeffVec B f) z :=
    differentiableAt_weierstrassCoeffVec hB hf hz
  have hfun : (fun w : EuclideanSpace ℂ (Fin k × Fin n) ↦
        ((‖weierstrassCoeffVec B f w‖ ^ 2 : ℝ) : ℂ)) =
      fun w ↦ (‖weierstrassCoeffVec B f w‖ ^ 2 : ℂ) := by
    ext w
    simp
  have hsum : (fderiv ℝ (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z v : ℂ) =
      ⟪weierstrassCoeffVec B f z, wirtingerDeriv (weierstrassCoeffVec B f) z v⟫_ℂ +
        ⟪wirtingerDeriv (weierstrassCoeffVec B f) z v, weierstrassCoeffVec B f z⟫_ℂ := by
    rw [← TauCeti.fderiv_ofReal_comp_apply, hfun, ← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv,
      wirtingerDeriv_normSq_weierstrassCoeffVec hB hf hz v,
      conjWirtingerDeriv_normSq_weierstrassCoeffVec hB hf hz v]
  have hconj : (⟪wirtingerDeriv (weierstrassCoeffVec B f) z v,
        weierstrassCoeffVec B f z⟫_ℂ).re =
      (⟪weierstrassCoeffVec B f z,
        wirtingerDeriv (weierstrassCoeffVec B f) z v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hre := congrArg Complex.re hsum
  rw [Complex.ofReal_re, Complex.add_re, hconj,
    ← weierstrassJacobian_mulVec_eq_wirtingerDeriv hW v] at hre
  linarith

/-- Critical points of `‖W(z)‖^2` on the joint regular locus coincide with solutions of
`J(z)ᴴ *ᵥ W(z) = 0`. -/
theorem fderiv_normSq_eq_zero_iff_adjoint_mulVec_eq_zero {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    fderiv ℝ (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z = 0 ↔
      (weierstrassJacobian B f z)ᴴ *ᵥ (weierstrassCoeffVec B f z).ofLp = 0 := by
  let J := weierstrassJacobian B f z
  let w := (weierstrassCoeffVec B f z).ofLp
  have hinner : ∀ v : EuclideanSpace ℂ (Fin k × Fin n),
      ⟪weierstrassCoeffVec B f z, WithLp.toLp 2 (J *ᵥ v.ofLp)⟫_ℂ =
        ⟪WithLp.toLp 2 (Jᴴ *ᵥ w), v⟫_ℂ := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  constructor
  · intro hcrit
    have hv := congrArg (fun L : EuclideanSpace ℂ (Fin k × Fin n) →L[ℝ] ℝ ↦
      L (WithLp.toLp 2 (Jᴴ *ᵥ w))) hcrit
    have hre : (⟪WithLp.toLp 2 (Jᴴ *ᵥ w), WithLp.toLp 2 (Jᴴ *ᵥ w)⟫_ℂ).re =
        ‖WithLp.toLp 2 (Jᴴ *ᵥ w)‖ ^ 2 := by
      simpa only [RCLike.re_eq_complex_re] using
        inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 (Jᴴ *ᵥ w))
    rw [zero_apply, fderiv_normSq_weierstrassCoeffVec_apply hB hf hz, hinner, hre] at hv
    have hnorm : ‖WithLp.toLp 2 (Jᴴ *ᵥ w)‖ ^ 2 = 0 := by linarith
    have hzero : WithLp.toLp 2 (Jᴴ *ᵥ w) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact congrArg WithLp.ofLp hzero
  · intro hadj
    ext v
    rw [zero_apply, fderiv_normSq_weierstrassCoeffVec_apply hB hf hz, hinner]
    change 2 * (⟪WithLp.toLp 2 (Jᴴ *ᵥ w), v⟫_ℂ).re = 0
    rw [hadj]
    have hz_lp : WithLp.toLp 2 (0 : Fin k × Fin n → ℂ) = 0 := rfl
    rw [hz_lp, inner_zero_left, Complex.zero_re, mul_zero]

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `w ↦ ‖W(w)‖^2` on the joint regular locus. -/
theorem contDiffAt_normSq_weierstrassCoeffVec {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz : splitPoints z ∈ multJointRegLocus B k) :
    ContDiffAt ℝ ⊤ (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z :=
  (contDiffAt_weierstrassCoeffVec hB hf hz).norm_sq (𝕜 := ℂ)

end NormSqCriticalPoints

/-! ### 2. Second-Order Taylor Model and Wirtinger Block Linear System (§4.3) -/

section QuadTaylorAndWirtinger

/-- Second-order real Taylor quadratic model of `φ : E → ℝ` around `z₀`:
`Q(z) = φ(z₀) + Dφ(z₀)(z - z₀) + (1 / 2) D²φ(z₀)(z - z₀, z - z₀)`. -/
noncomputable def quadTaylorModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z₀ z : E) : ℝ :=
  φ z₀ + fderiv ℝ φ z₀ (z - z₀) +
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) z₀ (z - z₀) (z - z₀)

/-- Definitional expansion of `quadTaylorModel`. -/
theorem quadTaylorModel_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z₀ : E) :
    quadTaylorModel φ z₀ = fun z ↦
      φ z₀ + fderiv ℝ φ z₀ (z - z₀) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) z₀ (z - z₀) (z - z₀) := by
  rfl

/-- Pointwise evaluation of `quadTaylorModel`. -/
@[simp, grind =]
theorem quadTaylorModel_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z₀ z : E) :
    quadTaylorModel φ z₀ z =
      φ z₀ + fderiv ℝ φ z₀ (z - z₀) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) z₀ (z - z₀) (z - z₀) := by
  rfl

/-- Fréchet derivative of the second-order Taylor quadratic model at any `z : E` when `φ` is `C²`
at `z₀`. -/
theorem hasFDerivAt_quadTaylorModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z₀ : E} (hφ : ContDiffAt ℝ 2 φ z₀) (z : E) :
    HasFDerivAt (quadTaylorModel φ z₀)
      (fderiv ℝ φ z₀ + fderiv ℝ (fderiv ℝ φ) z₀ (z - z₀)) z := by
  let g := fderiv ℝ φ z₀
  let B := fderiv ℝ (fderiv ℝ φ) z₀
  have hsymm : IsSymmSndFDerivAt ℝ φ z₀ := hφ.isSymmSndFDerivAt (by simp)
  have hsub : HasFDerivAt (fun w : E ↦ w - z₀) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hlin : HasFDerivAt (fun w : E ↦ φ z₀ + g (w - z₀)) g z := by
    refine ((hasFDerivAt_const (φ z₀) z).add (g.hasFDerivAt.comp z hsub)).congr_fderiv ?_
    ext h
    simp [g]
  have hB1 : HasFDerivAt (fun w : E ↦ B (w - z₀)) B z :=
    (B.hasFDerivAt.comp z hsub).congr_fderiv (by ext h v; simp)
  have hquad : HasFDerivAt (fun w : E ↦ B (w - z₀) (w - z₀)) ((2 : ℝ) • B (z - z₀)) z := by
    refine (hB1.clm_apply hsub).congr_fderiv ?_
    ext h
    have hsymm' : B h (z - z₀) = B (z - z₀) h := hsymm.eq h (z - z₀)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, hsymm']
    ring
  have hhalf : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * B (w - z₀) (w - z₀)) (B (z - z₀)) z := by
    refine (hquad.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul]
    ring
  exact (hlin.add hhalf).congr_fderiv rfl

/-- Critical-point characterization for `quadTaylorModel`:
`D(quadTaylorModel φ z₀)(z) = 0 ↔ Dφ(z₀) + D²φ(z₀)(z - z₀) = 0`. -/
theorem fderiv_quadTaylorModel_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z₀ : E} (hφ : ContDiffAt ℝ 2 φ z₀) (z : E) :
    fderiv ℝ (quadTaylorModel φ z₀) z = 0 ↔
      fderiv ℝ φ z₀ + fderiv ℝ (fderiv ℝ φ) z₀ (z - z₀) = 0 := by
  rw [(hasFDerivAt_quadTaylorModel hφ z).fderiv]

/-- If `z` is a critical point of `quadTaylorModel φ z₀` and the Hessian `D²φ(z₀)` is positive
semidefinite, then `z` is a global minimizer of `quadTaylorModel φ z₀`. -/
theorem quadTaylorModel_isMin_of_critical_of_hessian_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {z₀ z : E} (hφ : ContDiffAt ℝ 2 φ z₀)
    (hcrit : fderiv ℝ (quadTaylorModel φ z₀) z = 0)
    (hhess : ∀ u : E, 0 ≤ fderiv ℝ (fderiv ℝ φ) z₀ u u) (w : E) :
    quadTaylorModel φ z₀ z ≤ quadTaylorModel φ z₀ w := by
  let g := fderiv ℝ φ z₀
  let B := fderiv ℝ (fderiv ℝ φ) z₀
  let d := w - z
  have hsymm : IsSymmSndFDerivAt ℝ φ z₀ := hφ.isSymmSndFDerivAt (by simp)
  have hlin : g + B (z - z₀) = 0 := (fderiv_quadTaylorModel_eq_zero_iff hφ z).mp hcrit
  have hw_eq : w - z₀ = (z - z₀) + d := by simp [d]
  have hcrit_d : g d + B (z - z₀) d = 0 := by
    have := congrArg (fun L : E →L[ℝ] ℝ ↦ L d) hlin
    simpa [g, B] using this
  have hdiff : quadTaylorModel φ z₀ w - quadTaylorModel φ z₀ z = (1 / 2 : ℝ) * B d d := by
    simp only [quadTaylorModel_apply, hw_eq, map_add, add_apply, hsymm.eq d (z - z₀)]
    change φ z₀ + (g (z - z₀) + g d) +
        (1 / 2 : ℝ) * ((B (z - z₀) (z - z₀) + B (z - z₀) d) + (B (z - z₀) d + B d d)) -
        (φ z₀ + g (z - z₀) + (1 / 2 : ℝ) * B (z - z₀) (z - z₀)) =
      (1 / 2 : ℝ) * B d d
    linarith [hcrit_d]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * B d d := mul_nonneg (by norm_num) (hhess d)
  linarith

/-- If the Hessian `D²φ(z₀)` is strictly negative along a direction `d`, then `quadTaylorModel`
decreases without bound along `t ↦ z + t • d` (confirming that for minimization one drops
negative eigenvalues rather than positive ones, correcting `Submitted.tex:1339`). -/
theorem quadTaylorModel_decreasing_along_neg_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E → ℝ) (z₀ z d : E)
    (hd : fderiv ℝ (fderiv ℝ φ) z₀ d d < 0) (M : ℝ) :
    ∃ t : ℝ, quadTaylorModel φ z₀ (z + t • d) < M := by
  let v := z - z₀
  let g := fderiv ℝ φ z₀
  let B := fderiv ℝ (fderiv ℝ φ) z₀
  let c₀ := quadTaylorModel φ z₀ z
  let c₁ := g d + (1 / 2 : ℝ) * (B v d + B d v)
  let A := -((1 / 2 : ℝ) * B d d)
  have hA : 0 < A := by dsimp [A, B]; linarith
  let t := max 1 ((|c₁| + |c₀ - M| + 1) / A)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (|c₁| + |c₀ - M| + 1) / A ≤ t := le_max_right _ _
  have hAt : |c₁| + |c₀ - M| + 1 ≤ A * t := (div_le_iff₀' hA).mp ht2
  have ht_nonneg : 0 ≤ t := by linarith
  have hAt2 : (|c₁| + |c₀ - M| + 1) * t ≤ A * t ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hAt ht_nonneg
  have hc1_le : c₁ * t ≤ |c₁| * t := mul_le_mul_of_nonneg_right (le_abs_self c₁) ht_nonneg
  have hc0_le : c₀ - M ≤ |c₀ - M| * t := by
    calc c₀ - M ≤ |c₀ - M| := le_abs_self _
      _ = |c₀ - M| * 1 := (mul_one _).symm
      _ ≤ |c₀ - M| * t := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
  have hquad_eval : quadTaylorModel φ z₀ (z + t • d) = c₀ + c₁ * t - A * t ^ 2 := by
    have hsplit : z + t • d - z₀ = v + t • d := by simp only [v]; abel
    simp only [quadTaylorModel_apply, hsplit, map_add, map_smul, smul_eq_mul, add_apply,
      smul_apply]
    dsimp only [c₀, c₁, A, v, g, B]
    rw [quadTaylorModel_apply]
    ring
  refine ⟨t, ?_⟩
  rw [hquad_eval]
  nlinarith

/-- Wirtinger `(2n)`-component gradient vector `G(z₀)` of `φ : EuclideanSpace ℂ ι → ℝ` with
upper block `∂φ(z₀)(e_i)` and lower block `\bar∂φ(z₀)(e_i)`. -/
noncomputable def wirtingerGradVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) : ι ⊕ ι → ℂ :=
  Sum.elim
    (fun i ↦ wirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1))
    (fun i ↦ conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1))

/-- Definitional formula for `wirtingerGradVec`. -/
theorem wirtingerGradVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) :
    wirtingerGradVec φ z₀ = Sum.elim
      (fun i ↦ wirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1))
      (fun i ↦ conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1)) := by
  rfl

/-- Upper block evaluation of `wirtingerGradVec`. -/
@[simp, grind =]
theorem wirtingerGradVec_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i : ι) :
    wirtingerGradVec φ z₀ (Sum.inl i) =
      wirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1) := by
  rfl

/-- Lower block evaluation of `wirtingerGradVec`. -/
@[simp, grind =]
theorem wirtingerGradVec_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i : ι) :
    wirtingerGradVec φ z₀ (Sum.inr i) =
      conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) z₀ (EuclideanSpace.single i 1) := by
  rfl

/-- Wirtinger `(2 × 2)`-block Hessian matrix `H(z₀)` of `φ : EuclideanSpace ℂ ι → ℝ`, whose
rows correspond to `∂φ(·)(e_i)` and `\bar∂φ(·)(e_i)` and columns to `∂/∂z_j` and
`∂/∂(\bar z_j)`. -/
noncomputable def wirtingerHessMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let dw (i : ι) := fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1)
  let dcw (i : ι) :=
    fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1)
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ wirtingerDeriv (dw i) z₀ (EuclideanSpace.single j 1))
    (Matrix.of fun i j ↦ conjWirtingerDeriv (dw i) z₀ (EuclideanSpace.single j 1))
    (Matrix.of fun i j ↦ wirtingerDeriv (dcw i) z₀ (EuclideanSpace.single j 1))
    (Matrix.of fun i j ↦ conjWirtingerDeriv (dcw i) z₀ (EuclideanSpace.single j 1))

/-- Definitional formula for `wirtingerHessMat`. -/
theorem wirtingerHessMat_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) :
    wirtingerHessMat φ z₀ =
      let dw (i : ι) := fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1)
      let dcw (i : ι) :=
        fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1)
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ wirtingerDeriv (dw i) z₀ (EuclideanSpace.single j 1))
        (Matrix.of fun i j ↦ conjWirtingerDeriv (dw i) z₀ (EuclideanSpace.single j 1))
        (Matrix.of fun i j ↦ wirtingerDeriv (dcw i) z₀ (EuclideanSpace.single j 1))
        (Matrix.of fun i j ↦ conjWirtingerDeriv (dcw i) z₀ (EuclideanSpace.single j 1)) := by
  rfl

/-- Top-left block entry of `wirtingerHessMat`. -/
@[simp, grind =]
theorem wirtingerHessMat_apply_inl_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i j : ι) :
    wirtingerHessMat φ z₀ (Sum.inl i) (Sum.inl j) =
      wirtingerDeriv
        (fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1))
        z₀ (EuclideanSpace.single j 1) := by
  rfl

/-- Top-right block entry of `wirtingerHessMat`. -/
@[simp, grind =]
theorem wirtingerHessMat_apply_inl_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i j : ι) :
    wirtingerHessMat φ z₀ (Sum.inl i) (Sum.inr j) =
      conjWirtingerDeriv
        (fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1))
        z₀ (EuclideanSpace.single j 1) := by
  rfl

/-- Bottom-left block entry of `wirtingerHessMat`. -/
@[simp, grind =]
theorem wirtingerHessMat_apply_inr_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i j : ι) :
    wirtingerHessMat φ z₀ (Sum.inr i) (Sum.inl j) =
      wirtingerDeriv
        (fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1))
        z₀ (EuclideanSpace.single j 1) := by
  rfl

/-- Bottom-right block entry of `wirtingerHessMat`. -/
@[simp, grind =]
theorem wirtingerHessMat_apply_inr_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι → ℝ) (z₀ : EuclideanSpace ℂ ι) (i j : ι) :
    wirtingerHessMat φ z₀ (Sum.inr i) (Sum.inr j) =
      conjWirtingerDeriv
        (fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w (EuclideanSpace.single i 1))
        z₀ (EuclideanSpace.single j 1) := by
  rfl

private theorem euclideanSpace_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    v = ∑ j : ι, v j • EuclideanSpace.single j (1 : ℂ) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]

private theorem euclideanSpace_real_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    v = ∑ j : ι, ((v j).re • EuclideanSpace.single j (1 : ℂ) +
      (v j).im • (I • EuclideanSpace.single j (1 : ℂ))) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]

private theorem fderiv_euclideanSpace_eq_sum_wirtinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℂ ι → ℂ) (z₀ Δ : EuclideanSpace ℂ ι) :
    fderiv ℝ F z₀ Δ =
      (∑ j : ι, wirtingerDeriv F z₀ (EuclideanSpace.single j 1) * Δ.ofLp j) +
        (∑ j : ι, conjWirtingerDeriv F z₀ (EuclideanSpace.single j 1) * star (Δ.ofLp j)) := by
  rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv F z₀ Δ]
  conv_lhs => rw [euclideanSpace_sum_basis Δ]
  rw [map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(wirtingerDeriv F z₀).map_smul, smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(conjWirtingerDeriv F z₀).map_smulₛₗ, ← Complex.star_def, smul_eq_mul, mul_comm]

private theorem hasFDerivAt_wirtingerDeriv_ofReal_comp_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : E → ℝ} {z₀ : E}
    (hφ : ContDiffAt ℝ 2 φ z₀) (u : E) :
    HasFDerivAt (fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w u)
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ φ) z₀).flip u) -
        I • Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ φ) z₀).flip (I • u)))) z₀ := by
  have h₁ := hφ.hasFDerivAt_fderiv_ofReal_comp_apply u
  have h₂ := hφ.hasFDerivAt_fderiv_ofReal_comp_apply (I • u)
  refine ((h₁.sub (h₂.const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [TauCeti.wirtingerDeriv_apply]
  rfl

private theorem hasFDerivAt_conjWirtingerDeriv_ofReal_comp_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : E → ℝ} {z₀ : E}
    (hφ : ContDiffAt ℝ 2 φ z₀) (u : E) :
    HasFDerivAt (fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w u)
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ φ) z₀).flip u) +
        I • Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ φ) z₀).flip (I • u)))) z₀ := by
  have h₁ := hφ.hasFDerivAt_fderiv_ofReal_comp_apply u
  have h₂ := hφ.hasFDerivAt_fderiv_ofReal_comp_apply (I • u)
  refine ((h₁.add (h₂.const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [TauCeti.conjWirtingerDeriv_apply]
  rfl

/-- Equivalence between the `(2 × 2)`-block Wirtinger linear system (`Submitted.tex:1327`)
and the criticality of the real second-order Taylor model `quadTaylorModel φ z₀`. -/
theorem wirtingerCritEq_iff_fderiv_quadTaylorModel_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℂ ι → ℝ} {z₀ : EuclideanSpace ℂ ι}
    (hφ : ContDiffAt ℝ 2 φ z₀) (z : EuclideanSpace ℂ ι) :
    wirtingerGradVec φ z₀ +
        wirtingerHessMat φ z₀ *ᵥ Sum.elim (z - z₀).ofLp (star (z - z₀).ofLp) = 0 ↔
      fderiv ℝ (quadTaylorModel φ z₀) z = 0 := by
  let Δ := z - z₀
  let L : EuclideanSpace ℂ ι →L[ℝ] ℝ := fderiv ℝ φ z₀ + fderiv ℝ (fderiv ℝ φ) z₀ Δ
  let e : ι → EuclideanSpace ℂ ι := fun i ↦ EuclideanSpace.single i 1
  have hL_eq : fderiv ℝ (quadTaylorModel φ z₀) z = L :=
    (hasFDerivAt_quadTaylorModel hφ z).fderiv
  have hinl : ∀ i : ι,
      (wirtingerGradVec φ z₀ +
        wirtingerHessMat φ z₀ *ᵥ Sum.elim Δ.ofLp (star Δ.ofLp)) (Sum.inl i) =
      (2 : ℂ)⁻¹ * ((L (e i) : ℂ) - I * (L (I • e i) : ℂ)) := fun i ↦ by
    let F : EuclideanSpace ℂ ι → ℂ := fun w ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) w (e i)
    have hF : fderiv ℝ F z₀ Δ =
        (2 : ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ φ) z₀ Δ (e i) : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) z₀ Δ (I • e i) : ℂ)) := by
      rw [(hasFDerivAt_wirtingerDeriv_ofReal_comp_apply hφ (e i)).fderiv]
      simp
    have hmul : (wirtingerHessMat φ z₀ *ᵥ Sum.elim Δ.ofLp (star Δ.ofLp)) (Sum.inl i) =
        fderiv ℝ F z₀ Δ := by
      rw [wirtingerHessMat_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        fderiv_euclideanSpace_eq_sum_wirtinger F z₀ Δ]
      simp only [Matrix.of_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, F, e]
    rw [Pi.add_apply, wirtingerGradVec_apply_inl, hmul, hF, TauCeti.wirtingerDeriv_apply,
      TauCeti.fderiv_ofReal_comp_apply, TauCeti.fderiv_ofReal_comp_apply]
    simp only [L, add_apply, Complex.ofReal_add, smul_eq_mul]
    ring
  have hinr : ∀ i : ι,
      (wirtingerGradVec φ z₀ +
        wirtingerHessMat φ z₀ *ᵥ Sum.elim Δ.ofLp (star Δ.ofLp)) (Sum.inr i) =
      (2 : ℂ)⁻¹ * ((L (e i) : ℂ) + I * (L (I • e i) : ℂ)) := fun i ↦ by
    let G : EuclideanSpace ℂ ι → ℂ := fun w ↦ conjWirtingerDeriv (fun y ↦ (φ y : ℂ)) w (e i)
    have hG : fderiv ℝ G z₀ Δ =
        (2 : ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ φ) z₀ Δ (e i) : ℂ) +
          I * (fderiv ℝ (fderiv ℝ φ) z₀ Δ (I • e i) : ℂ)) := by
      rw [(hasFDerivAt_conjWirtingerDeriv_ofReal_comp_apply hφ (e i)).fderiv]
      simp [smul_eq_mul]
      ring
    have hmul : (wirtingerHessMat φ z₀ *ᵥ Sum.elim Δ.ofLp (star Δ.ofLp)) (Sum.inr i) =
        fderiv ℝ G z₀ Δ := by
      rw [wirtingerHessMat_def, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        fderiv_euclideanSpace_eq_sum_wirtinger G z₀ Δ]
      simp only [Matrix.of_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, G, e]
    rw [Pi.add_apply, wirtingerGradVec_apply_inr, hmul, hG, TauCeti.conjWirtingerDeriv_apply,
      TauCeti.fderiv_ofReal_comp_apply, TauCeti.fderiv_ofReal_comp_apply]
    simp only [L, add_apply, Complex.ofReal_add, smul_eq_mul]
    ring
  rw [hL_eq]
  constructor
  · intro hzero
    ext v
    rw [zero_apply]
    have hbasis : ∀ i : ι, L (e i) = 0 ∧ L (I • e i) = 0 := fun i ↦ by
      have h1 := congrFun hzero (Sum.inl i)
      have h2 := congrFun hzero (Sum.inr i)
      rw [Pi.zero_apply, hinl i] at h1
      rw [Pi.zero_apply, hinr i] at h2
      have hsum : (L (e i) : ℂ) = 0 := by linear_combination h1 + h2
      have hdiff : I * (L (I • e i) : ℂ) = 0 := by linear_combination h2 - h1
      have hre : (L (I • e i) : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
      exact ⟨Complex.ofReal_eq_zero.mp hsum, Complex.ofReal_eq_zero.mp hre⟩
    conv_lhs => rw [euclideanSpace_real_sum_basis v]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul, (hbasis i).1, (hbasis i).2, smul_zero, smul_zero,
      add_zero]
  · intro hL
    ext idx
    rcases idx with i | i
    · rw [Pi.zero_apply, hinl i, hL]; simp
    · rw [Pi.zero_apply, hinr i, hL]; simp

/-- Specialization of `wirtingerCritEq_iff_fderiv_quadTaylorModel_eq_zero` to
`φ w := ‖weierstrassCoeffVec B f w‖ ^ 2` on the joint regular locus. -/
theorem normSq_weierstrassCoeffVec_wirtingerCritEq_iff {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t r, IsEntireOn n (B t r)) (hf : ∀ t, IsEntireOn n (f t))
    {z₀ : EuclideanSpace ℂ (Fin k × Fin n)}
    (hz₀ : splitPoints z₀ ∈ multJointRegLocus B k)
    (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    wirtingerGradVec (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z₀ +
        wirtingerHessMat (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z₀ *ᵥ
          Sum.elim (z - z₀).ofLp (star (z - z₀).ofLp) = 0 ↔
      fderiv ℝ (quadTaylorModel (fun w ↦ ‖weierstrassCoeffVec B f w‖ ^ 2) z₀) z = 0 :=
  wirtingerCritEq_iff_fderiv_quadTaylorModel_eq_zero
    ((contDiffAt_normSq_weierstrassCoeffVec hB hf hz₀).of_le (by simp)) z

end QuadTaylorAndWirtinger

/-! ### 3. Conjugate Gradient Quadratic Decoupling and Finite Termination (§4.4) -/

section ConjugateGradientMethod

/-- General quadratic function `Q(z) = K + z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z)` over a commutative ring. -/
def quadFun {R : Type*} {n : ℕ} [CommRing R] (K : R) (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (z : Fin n → R) : R :=
  K + z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z)

/-- Definitional formula for `quadFun`. -/
theorem quadFun_def {R : Type*} {n : ℕ} [CommRing R] (K : R) (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) :
    quadFun K L M = fun z ↦ K + z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z) := by
  rfl

/-- Pointwise evaluation of `quadFun`. -/
@[simp, grind =]
theorem quadFun_apply {R : Type*} {n : ℕ} [CommRing R] (K : R) (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    quadFun K L M z = K + z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z) := by
  rfl

/-- Translated quadratic objective `Q(z) = z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z)` vanishing at `0`. -/
def quadObj {R : Type*} {n : ℕ} [CommRing R] (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (z : Fin n → R) : R :=
  z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z)

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def {R : Type*} {n : ℕ} [CommRing R] (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) :
    quadObj L M = fun z ↦ z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z) := by
  rfl

/-- Pointwise evaluation of `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply {R : Type*} {n : ℕ} [CommRing R] (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    quadObj L M z = z ⬝ᵥ L + z ⬝ᵥ (M *ᵥ z) := by
  rfl

/-- Vanishing of `quadObj` at the origin. -/
theorem quadObj_zero {R : Type*} {n : ℕ} [CommRing R] (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) :
    quadObj L M 0 = 0 := by simp

/-- Translation formula (`Submitted.tex:1351–1354`):
`quadFun K L M (z + z₀) - quadFun K L M z₀ = quadObj (L + (M + Mᵀ) *ᵥ z₀) M z`. -/
theorem translated_quadFun_eq {R : Type*} {n : ℕ} [CommRing R] (K : R) (L : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (z z₀ : Fin n → R) :
    quadFun K L M (z + z₀) - quadFun K L M z₀ = quadObj (L + (M + Mᵀ) *ᵥ z₀) M z := by
  have htr : z₀ ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (Mᵀ *ᵥ z₀) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm (z₀ ᵥ* M) z, Matrix.mulVec_transpose]
  simp only [quadFun_apply, quadObj_apply, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
    Matrix.add_mulVec, htr]
  ring

/-- Quadratic decoupling along `M`-conjugate directions (`Submitted.tex:1357–1369`):
when `M` is symmetric and `g i ⬝ᵥ (M *ᵥ g j) = 0` for `j < i`,
`quadObj L M (∑ j, a j • g j) = ∑ j, quadObj L M (a j • g j)`. -/
theorem quadObj_sum_smul_eq_sum_of_conjugate {R : Type*} {n : ℕ} [CommRing R]
    (L : Fin n → R) {M : Matrix (Fin n) (Fin n) R} (hM : M.IsSymm)
    {g : Fin n → Fin n → R} (hconj : ∀ i j : Fin n, j < i → g i ⬝ᵥ (M *ᵥ g j) = 0)
    (a : Fin n → R) :
    quadObj L M (∑ j : Fin n, a j • g j) = ∑ j : Fin n, quadObj L M (a j • g j) := by
  have horth : ∀ i j : Fin n, i ≠ j → g i ⬝ᵥ (M *ᵥ g j) = 0 := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [Matrix.dotProduct_mulVec, dotProduct_comm (g i ᵥ* M) (g j),
        ← Matrix.mulVec_transpose, hM.eq]
      exact hconj j i hlt
    · exact absurd rfl hij
    · exact hconj i j hgt
  have hquad : (∑ i : Fin n, a i • g i) ⬝ᵥ (M *ᵥ ∑ j : Fin n, a j • g j) =
      ∑ j : Fin n, (a j • g j) ⬝ᵥ (M *ᵥ (a j • g j)) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_sum, dotProduct_sum, Finset.sum_eq_single i]
    · intro j _ hji
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, horth i j hji.symm, smul_zero,
        smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [quadObj_apply, hquad, sum_dotProduct, Finset.sum_add_distrib]

/-- Sharpness counterexample (`Submitted.tex:1358`): without symmetry `M.IsSymm`, a strictly
positive-definite quadratic form `z ⬝ᵥ (M *ᵥ z) > 0` (`z ≠ 0`) and the one-sided conjugacy
condition `∀ i j, j < i → g i ⬝ᵥ (M *ᵥ g j) = 0` do not imply quadratic decoupling. -/
theorem quadObj_nonsym_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let g : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let L : Fin 2 → ℝ := 0
    let a : Fin 2 → ℝ := ![1, 1]
    (¬ M.IsSymm) ∧
      (∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z)) ∧
      (∀ i j : Fin 2, j < i → g i ⬝ᵥ (M *ᵥ g j) = 0) ∧
      quadObj L M (∑ j : Fin 2, a j • g j) ≠ ∑ j : Fin 2, quadObj L M (a j • g j) := by
  intro M g L a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    norm_num [M] at h01
  · intro z hz
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      ext i
      fin_cases i <;> simp [h]
    have hq : z ⬝ᵥ (M *ᵥ z) = ((z 0 + z 1 / 2) ^ 2 + 3 / 4 * z 1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    rcases hne with h0 | h1
    · by_cases hz1 : z 1 = 0
      · simp [hz1, sq_pos_of_ne_zero h0]
      · positivity
    · positivity
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · norm_num [M, g, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · exact absurd hij (by decide)
  · norm_num [quadObj_apply, M, g, L, a, Fin.sum_univ_two, dotProduct, Matrix.mulVec]

private lemma posDef_two_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ((2 : ℝ) • M).PosDef :=
  hM.smul (by norm_num : (0 : ℝ) < 2)

private lemma isConjugateDirections_two_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → Fin n → ℝ} (hg : M.IsConjugateDirections g) :
    ((2 : ℝ) • M).IsConjugateDirections g :=
  PaperLib.Matrix.isConjugateDirections_iff.mpr
    ⟨PaperLib.Matrix.IsConjugateDirections.ne_zero hg, fun i j hij ↦ by
      dsimp only
      rw [Matrix.smul_mulVec, dotProduct_smul,
        PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_eq_zero hg hij, smul_zero]⟩

private lemma quadObj_eq_half_cdEnergy {n : ℕ} (L : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quadObj L M y = (1 / 2 : ℝ) * (y ⬝ᵥ (((2 : ℝ) • M) *ᵥ y)) - (-L) ⬝ᵥ y := by
  simp only [quadObj_apply, Matrix.smul_mulVec, dotProduct_smul, neg_dotProduct, smul_eq_mul,
    dotProduct_comm y L]
  ring

/-- Global 1D slice minimization and global full-space minimization of `quadObj L M` along an
`M`-conjugate family `g` when `M.PosDef` (`Submitted.tex:1369–1371`). -/
theorem quadObj_min_of_isConjugateDirections {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {g : Fin n → Fin n → ℝ} (hg : M.IsConjugateDirections g)
    (L : Fin n → ℝ) :
    let aStar : Fin n → ℝ := fun j ↦ -(g j ⬝ᵥ L) / (2 * (g j ⬝ᵥ (M *ᵥ g j)))
    let zStar : Fin n → ℝ := ∑ j : Fin n, aStar j • g j
    (∀ (j : Fin n) (t : ℝ), quadObj L M (aStar j • g j) ≤ quadObj L M (t • g j)) ∧
      (∀ z : Fin n → ℝ, quadObj L M zStar ≤ quadObj L M z) := by
  intro aStar zStar
  have h2M : ((2 : ℝ) • M).PosDef := posDef_two_smul hM
  have h1d : ∀ (j : Fin n) (t : ℝ), quadObj L M (aStar j • g j) ≤ quadObj L M (t • g j) := by
    intro j t
    have hstep : Optimization.cdStep ((2 : ℝ) • M) (-L) 0 (g j) = aStar j • g j := by
      rw [Optimization.cdStep_def, Optimization.cdStepSize_def, Matrix.mulVec_zero, zero_sub,
        neg_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm L (g j),
        zero_add]
    have hle := Optimization.cdStep_quadratic_le h2M (-L) 0
      (PaperLib.Matrix.IsConjugateDirections.ne_zero hg j) t
    rw [hstep, zero_add] at hle
    simpa only [← quadObj_eq_half_cdEnergy] using hle
  refine ⟨h1d, fun z ↦ ?_⟩
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ :=
    PaperLib.Matrix.IsConjugateDirections.span_eq_top hg rfl hM
  have hz_mem : z ∈ Submodule.span ℝ (Set.range g) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem
  obtain ⟨a, ha⟩ := hz_mem
  have hM_symm : M.IsSymm := hM.isHermitian
  have hconj : ∀ i j : Fin n, j < i → g i ⬝ᵥ (M *ᵥ g j) = 0 := fun i j hij ↦
    PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_eq_zero hg hij.ne'
  rw [← ha, quadObj_sum_smul_eq_sum_of_conjugate L hM_symm hconj aStar,
    quadObj_sum_smul_eq_sum_of_conjugate L hM_symm hconj a]
  exact Finset.sum_le_sum fun j _ ↦ h1d j (a j)

/-- Exact closed form `-(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L)` and coincidence of the conjugate-direction
minimizer `zStar` with `Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n`. -/
theorem quadObj_cdIterate_fin_min {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {g : Fin n → Fin n → ℝ} (hg : M.IsConjugateDirections g)
    (L : Fin n → ℝ) :
    let aStar : Fin n → ℝ := fun j ↦ -(g j ⬝ᵥ L) / (2 * (g j ⬝ᵥ (M *ᵥ g j)))
    let zStar : Fin n → ℝ := ∑ j : Fin n, aStar j • g j
    zStar = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) ∧
      zStar = Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n ∧
      Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) ∧
      (∀ z : Fin n → ℝ,
        quadObj L M (Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n) ≤ quadObj L M z) := by
  intro aStar zStar
  have h2M : ((2 : ℝ) • M).PosDef := posDef_two_smul hM
  have hg2 : ((2 : ℝ) • M).IsConjugateDirections g := isConjugateDirections_two_smul hg
  have hcd : Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n = ((2 : ℝ) • M)⁻¹ *ᵥ (-L) :=
    Optimization.cdIterate_fin_eq_inv_mulVec h2M (-L) hg2 0
  have hinv : ((2 : ℝ) • M)⁻¹ = (2 : ℝ)⁻¹ • M⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
      Matrix.mul_nonsing_inv M hdet]
  have hcd_eq : Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) := by
    rw [hcd, hinv, Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg, neg_smul]
  have hz_sol : ((2 : ℝ) • M) *ᵥ zStar = -L := by
    have horth : ∀ i : Fin n, (((2 : ℝ) • M) *ᵥ zStar + L) ⬝ᵥ g i = 0 := by
      intro i
      rw [add_dotProduct, Matrix.smul_mulVec, Matrix.mulVec_sum, Finset.smul_sum, sum_dotProduct]
      have hsingle : (∑ j : Fin n, ((2 : ℝ) • (M *ᵥ (aStar j • g j))) ⬝ᵥ g i) =
          2 * aStar i * (g i ⬝ᵥ (M *ᵥ g i)) := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            dotProduct_comm (M *ᵥ g i) (g i)]
          ring
        · intro j _ hji
          rw [Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            dotProduct_comm (M *ᵥ g j) (g i),
            PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_eq_zero hg hji.symm,
            mul_zero, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hpos : 0 < g i ⬝ᵥ (M *ᵥ g i) :=
        PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_self_pos hg hM i
      rw [hsingle, dotProduct_comm L (g i)]
      dsimp only [aStar]
      field_simp [hpos.ne']
      ring
    have hspan : Submodule.span ℝ (Set.range g) = ⊤ :=
      PaperLib.Matrix.IsConjugateDirections.span_eq_top hg rfl hM
    have hzero : (((2 : ℝ) • M) *ᵥ zStar + L) ⬝ᵥ (((2 : ℝ) • M) *ᵥ zStar + L) = 0 := by
      have hmem : ((2 : ℝ) • M) *ᵥ zStar + L ∈ Submodule.span ℝ (Set.range g) :=
        hspan ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun u _ ↦ (((2 : ℝ) • M) *ᵥ zStar + L) ⬝ᵥ u = 0)
        ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩
        exact horth i
      · simp
      · intro u w _ _ hu hw
        rw [dotProduct_add, hu, hw, add_zero]
      · intro c u _ hu
        rw [dotProduct_smul, smul_eq_mul, hu, mul_zero]
    exact eq_neg_iff_add_eq_zero.mpr (dotProduct_self_eq_zero.mp hzero)
  have hz_cd : zStar = Optimization.cdIterate ((2 : ℝ) • M) (-L) g 0 n := by
    have hdet : IsUnit ((2 : ℝ) • M).det := (Matrix.isUnit_iff_isUnit_det _).mp h2M.isUnit
    rw [hcd, ← hz_sol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hz_closed : zStar = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) := hz_cd.trans hcd_eq
  have hmin := (quadObj_min_of_isConjugateDirections hM hg L).2
  refine ⟨hz_closed, hz_cd, hcd_eq, fun z ↦ ?_⟩
  rw [← hz_cd]
  exact hmin z

/-- Global minimization of a translated general quadratic `quadFun K L M` from any starting point
`z₀` via `n` conjugate-direction steps on `quadObj (L + (M + Mᵀ) *ᵥ z₀) M`. -/
theorem quadFun_cdIterate_fin_min {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {g : Fin n → Fin n → ℝ} (hg : M.IsConjugateDirections g)
    (K : ℝ) (L z₀ : Fin n → ℝ) :
    let L' := L + (M + Mᵀ) *ᵥ z₀
    let zStep := Optimization.cdIterate ((2 : ℝ) • M) (-L') g 0 n
    z₀ + zStep = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) ∧
      ∀ w : Fin n → ℝ, quadFun K L M (z₀ + zStep) ≤ quadFun K L M w := by
  intro L' zStep
  have hobj := quadObj_cdIterate_fin_min hM hg L'
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hM_symm : Mᵀ = M := hM.isHermitian
  have hpt : z₀ + zStep = -(2 : ℝ)⁻¹ • (M⁻¹ *ᵥ L) := by
    dsimp only [zStep]
    rw [hobj.2.2.1]
    dsimp only [L']
    rw [hM_symm, ← two_smul ℝ M, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hpt, fun w ↦ ?_⟩
  have h1 := hobj.2.2.2 (w - z₀)
  have hz1 : z₀ + zStep = zStep + z₀ := add_comm z₀ zStep
  have hz2 : w = (w - z₀) + z₀ := by abel
  rw [hz1, ← sub_le_sub_iff_right (quadFun K L M z₀), translated_quadFun_eq]
  calc
    quadObj L' M zStep ≤ quadObj L' M (w - z₀) := h1
    _ = quadFun K L M w - quadFun K L M z₀ := by
      conv_rhs => rw [hz2, translated_quadFun_eq]

end ConjugateGradientMethod

end Papers.arxiv_1401_5086
