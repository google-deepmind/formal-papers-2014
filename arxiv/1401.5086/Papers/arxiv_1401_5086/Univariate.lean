module

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Univariate Generalized Lagrange Interpolation, Weierstrass Map, and Simplified Iteration

Formalizes Section 2 of `arXiv:1401.5086v1` (excluding Proposition 2.9, treated in
`UnivariateGN.lean`): regular loci, generalized Lagrange interpolation, generalized
Karmarkar–Lakshman duality, the generalized Weierstrass map with an off-locus counterexample, and
the simplified Gauss–Newton iteration.

## Main declarations

- `Papers.«arxiv-1401.5086».univRegLocus_injective`,
  `Papers.«arxiv-1401.5086».isOpen_univRegLocus`,
  `Papers.«arxiv-1401.5086».isOpen_univJointRegLocus`,
  `Papers.«arxiv-1401.5086».card_le_of_mem_univRegLocus`,
  `Papers.«arxiv-1401.5086».univRegLocus_eq_injective_of_range`: regular locus properties.
- `Papers.«arxiv-1401.5086».univLagrangePoly_eval_node`,
  `Papers.«arxiv-1401.5086».univInterpPoly_eval_node`,
  `Papers.«arxiv-1401.5086».univInterpPoly_polyNormSq`,
  `Papers.«arxiv-1401.5086».univInterpPoly_isMinNorm`,
  `Papers.«arxiv-1401.5086».univInterpPoly_isMinNorm_eq_iff`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap_mem_omegaUniv`,
  `Papers.«arxiv-1401.5086».genKaLa_min`: generalized Lagrange optimality and duality.
- `Papers.«arxiv-1401.5086».univWeierstrassMap_eq_zero_iff`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap_normSq_eq`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap_sInf_eq`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap_isLeast_iff`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap_off_locus_counterexample`: generalized Weierstrass
  map characterizations and off-locus counterexample.
- `Papers.«arxiv-1401.5086».univInterpPoly_deriv_eq`,
  `Papers.«arxiv-1401.5086».univInterpPoly_hasFDerivAt_complex`,
  `Papers.«arxiv-1401.5086».univSimpStep`,
  `Papers.«arxiv-1401.5086».univSimpStep_denom_ne_zero`,
  `Papers.«arxiv-1401.5086».univSimpStep_numerator_eq_zero_of_localPointwiseMin`,
  `Papers.«arxiv-1401.5086».univSimpStep_isFixedPt_of_localPointwiseMin`,
  `Papers.«arxiv-1401.5086».univSimpStep_isFixedPt_of_common_roots`,
  `Papers.«arxiv-1401.5086».exists_univSimpStep_nonvacuous_fixedPt`: simplified iteration.

## Source correspondence

- `Submitted.tex` §2.1 (Proposition 2.3 `prop1`, Proposition 2.4 `prop2`, Theorem 2.5 `GenKaLa`,
  L341–L496).
- `Submitted.tex` §2.2 (Definition 2.6 `Weierstrassmap`, Theorem 2.7 `WmapProp`, L502–L591).
- `Submitted.tex` §2.4 (Lemma 2.10 `derivative`, Definition 2.11 `DefWeieriteration`, Theorem 2.12
  `UniSimpTheorem`, L635–L772).
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Implementation notes

- At `Submitted.tex:532` (Definition 2.6, `Wmap`) and `Submitted.tex:549-558` (Theorem 2.7,
  `WmapProp` (i)–(ii)), the domain of `W_{I, J}` is written `ℂ^k` rather than the joint regular
  locus `R_{I, J}`; off `R_{I, J}`, `W_{I, J}(z)` can vanish even for distinct nodes where
  `f(z_i) ≠ 0` (`univWeierstrassMap_off_locus_counterexample`).
- At `Submitted.tex:734-744` (Theorem 2.12, `UniSimpTheorem`), the fixed-point theorem retains the
  standing assumptions `|I| = |J| = k`, `z ∈ R_{I, J}`, and nonvanishing residual derivatives from
  Definition 2.11 (`DefWeieriteration`).
-/

public section

namespace Papers.arxiv_1401_5086

open Complex Matrix Polynomial
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Topology

/-! ### Regular locus properties -/

section RegularLocus

/-- Every `k`-tuple in `univRegLocus I k` has pairwise distinct entries. -/
theorem univRegLocus_injective {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    (hz : z ∈ univRegLocus I k) : Function.Injective z := by
  have hinj : Function.Injective (univVandermonde I z) :=
    injective_of_rank_eq_card_rows (by simpa [mem_univRegLocus_iff] using hz)
  intro s t hst
  exact hinj (by ext r; simp [univVandermonde_apply, hst])

/-- The univariate regular locus `univRegLocus I k` is open in `Fin k → ℂ`. -/
theorem isOpen_univRegLocus (I : Finset ℕ) (k : ℕ) : IsOpen (univRegLocus I k) := by
  have heq : univRegLocus I k = (fun z : Fin k → ℂ ↦ univVandermonde I z) ⁻¹'
      {A : Matrix (Fin k) I ℂ | A.rank = Fintype.card (Fin k)} := by
    ext z; simp [mem_univRegLocus_iff]
  have hmap : (fun z : Fin k → ℂ ↦ univVandermonde I z) =
      fun z ↦ matrixOfCLM (Fin k) I (fun s (r : I) ↦ z s ^ (r : ℕ)) := by
    ext z s r; simp [matrixOfCLM_apply, univVandermonde_apply]
  have hcont : Continuous (fun z : Fin k → ℂ ↦ univVandermonde I z) := by
    rw [hmap]
    exact (matrixOfCLM (Fin k) I).continuous.comp
      (continuous_pi fun s ↦ continuous_pi fun r ↦ (continuous_apply s).pow (r : ℕ))
  rw [heq]
  exact isOpen_rank_eq_card_rows.preimage hcont

/-- The joint univariate regular locus `univJointRegLocus I J k` is open in `Fin k → ℂ`. -/
theorem isOpen_univJointRegLocus (I J : Finset ℕ) (k : ℕ) :
    IsOpen (univJointRegLocus I J k) := by
  have heq : univJointRegLocus I J k = univRegLocus I k ∩ univRegLocus J k := by
    ext z; simp [mem_univJointRegLocus_iff]
  rw [heq]
  exact (isOpen_univRegLocus I k).inter (isOpen_univRegLocus J k)

/-- Full row rank of `univVandermonde I z` implies `k ≤ I.card`. -/
theorem card_le_of_mem_univRegLocus {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    (hz : z ∈ univRegLocus I k) : k ≤ I.card := by
  have hle : (univVandermonde I z).rank ≤ Fintype.card I :=
    Matrix.rank_le_card_width (univVandermonde I z)
  rwa [mem_univRegLocus_iff.mp hz, Fintype.card_coe] at hle

/-- For `I = Finset.range k`, `univRegLocus I k` consists precisely of injective `k`-tuples. -/
theorem univRegLocus_eq_injective_of_range (k : ℕ) :
    univRegLocus (Finset.range k) k = {z : Fin k → ℂ | Function.Injective z} := by
  ext z
  refine ⟨fun hz ↦ univRegLocus_injective hz, fun hinj ↦ ?_⟩
  rw [mem_univRegLocus_iff]
  have hunit : IsUnit (Matrix.vandermonde z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  have hvec : Function.Injective (univVandermonde (Finset.range k) z).vecMul := by
    intro v₁ v₂ hv
    have hv' : v₁ ᵥ* Matrix.vandermonde z = v₂ ᵥ* Matrix.vandermonde z := by
      ext j
      simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, univVandermonde_apply] using
        congrFun hv ⟨j.1, Finset.mem_range.mpr j.2⟩
    have hmul := congrArg (fun w ↦ w ᵥ* (Matrix.vandermonde z)⁻¹) hv'
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.vecMul_one, Matrix.vecMul_one] at hmul
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hvec

end RegularLocus

/-! ### Generalized Lagrange interpolation and Karmarkar–Lakshman theorem -/

section LagrangeAndInterpolation

private theorem eval_sum {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private theorem sum_monomial_mem_polySupportSubmodule (I : Finset ℕ) (c : I → ℂ) :
    (∑ r : I, Polynomial.C (c r) * Polynomial.X ^ (r : ℕ)) ∈ polySupportSubmodule I := by
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ (c r) (mem_polySupportSubmodule_iff.mpr fun m hm ↦ ?_)
  rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hm
  split_ifs at hm with h
  · subst h; exact r.2
  · exact absurd rfl hm

private theorem coeff_sum_monomial_of_mem {I : Finset ℕ} (c : I → ℂ) (r : I) :
    (∑ s : I, Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).coeff (r : ℕ) = c r := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    simp [show (r : ℕ) ≠ (s : ℕ) from fun h ↦ hsr (Subtype.ext h.symm)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem coeff_sum_monomial_of_notMem {I : Finset ℕ} (c : I → ℂ) {n : ℕ}
    (hn : n ∉ I) :
    (∑ s : I, Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).coeff n = 0 :=
  Polynomial.notMem_support_iff.mp fun hsup ↦
    hn (mem_polySupportSubmodule_iff.mp (sum_monomial_mem_polySupportSubmodule I c) hsup)

private theorem eq_sum_monomial_of_mem_polySupportSubmodule {I : Finset ℕ} {p : ℂ[X]}
    (hp : p ∈ polySupportSubmodule I) :
    p = ∑ r : I, Polynomial.C (p.coeff (r : ℕ)) * Polynomial.X ^ (r : ℕ) := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  rw [Finset.sum_subset (mem_polySupportSubmodule_iff.mp hp)]
  · rw [← Finset.sum_attach (s := I) (f := fun n ↦ Polynomial.C (p.coeff n) * Polynomial.X ^ n)]
    rfl
  · intro n _ hn; simp [Polynomial.notMem_support_iff.mp hn]

private theorem polyNormSq_eq_sum_coe {I : Finset ℕ} {p : ℂ[X]}
    (hp : p ∈ polySupportSubmodule I) :
    polyNormSq p = ∑ r : I, ‖p.coeff (r : ℕ)‖ ^ 2 := by
  rw [polyNormSq_eq_sum_of_subset (mem_polySupportSubmodule_iff.mp hp),
    ← Finset.sum_attach (s := I) (f := fun n ↦ ‖p.coeff n‖ ^ 2)]
  rfl

private theorem univInterpPoly_eq_sum_pinv_mulVec {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ)
    (vals : Fin k → ℂ) :
    univInterpPoly I z vals =
      ∑ r : I, Polynomial.C (((univVandermonde I z).pinv *ᵥ vals) r) *
        Polynomial.X ^ (r : ℕ) := by
  rw [univInterpPoly_def]
  simp_rw [univLagrangePoly_def, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem eval_eq_vandermonde_mulVec {k : ℕ} {I : Finset ℕ} (z : Fin k → ℂ) {p : ℂ[X]}
    (hp : p ∈ polySupportSubmodule I) (j : Fin k) :
    p.eval (z j) = (univVandermonde I z *ᵥ (fun r : I ↦ p.coeff (r : ℕ))) j := by
  conv_lhs => rw [eq_sum_monomial_of_mem_polySupportSubmodule hp]
  rw [eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.mulVec, dotProduct, univVandermonde_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Each generalized Lagrange polynomial `univLagrangePoly I z i` lies in
`polySupportSubmodule I`. -/
theorem univLagrangePoly_mem {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (i : Fin k) :
    univLagrangePoly I z i ∈ polySupportSubmodule I := by
  rw [univLagrangePoly_def]; exact sum_monomial_mem_polySupportSubmodule I _

/-- Each generalized interpolating polynomial `univInterpPoly I z vals` lies in
`polySupportSubmodule I`. -/
theorem univInterpPoly_mem {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (vals : Fin k → ℂ) :
    univInterpPoly I z vals ∈ polySupportSubmodule I := by
  rw [univInterpPoly_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ (vals i) (univLagrangePoly_mem I z i)

/-- Kronecker-delta interpolation property of `univLagrangePoly I z i` on `univRegLocus I k`. -/
theorem univLagrangePoly_eval_node {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    (hz : z ∈ univRegLocus I k) (i j : Fin k) :
    (univLagrangePoly I z i).eval (z j) = if i = j then 1 else 0 := by
  rw [univLagrangePoly_eval]
  have hmul : univVandermonde I z * (univVandermonde I z).pinv = 1 :=
    mul_pinv_eq_one_of_rank_eq_card_rows (by simpa [mem_univRegLocus_iff] using hz)
  have hij := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M j i) hmul
  simp only [Matrix.mul_apply, univVandermonde_apply, Matrix.one_apply] at hij
  calc ∑ r : I, (univVandermonde I z).pinv r i * z j ^ (r : ℕ)
      = ∑ r : I, z j ^ (r : ℕ) * (univVandermonde I z).pinv r i :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ = (if j = i then 1 else 0) := hij
    _ = (if i = j then 1 else 0) := by simp only [eq_comm]

/-- On `univRegLocus I k`, `univInterpPoly I z vals` interpolates `vals` at every node `z j`. -/
theorem univInterpPoly_eval_node {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    (hz : z ∈ univRegLocus I k) (vals : Fin k → ℂ) (j : Fin k) :
    (univInterpPoly I z vals).eval (z j) = vals j := by
  rw [univInterpPoly_eval]
  simp [univLagrangePoly_eval_node hz]

/-- Squared coefficient norm formula for `univInterpPoly I z vals` on `univRegLocus I k` via
the inverse Gram matrix `(univGram I z)⁻¹`. -/
theorem univInterpPoly_polyNormSq {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    (hz : z ∈ univRegLocus I k) (vals : Fin k → ℂ) :
    polyNormSq (univInterpPoly I z vals) =
      (star vals ⬝ᵥ ((univGram I z)⁻¹ *ᵥ vals)).re := by
  have hnorm : polyNormSq (univInterpPoly I z vals) =
      ∑ r : I, ‖((univVandermonde I z).pinv *ᵥ vals) r‖ ^ 2 := by
    rw [polyNormSq_eq_sum_coe (univInterpPoly_mem I z vals)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [univInterpPoly_eq_sum_pinv_mulVec, coeff_sum_monomial_of_mem]
  rw [hnorm, sum_norm_sq_pinv_mulVec (by simpa [mem_univRegLocus_iff] using hz) vals,
    univGram_eq_mul_conjTranspose]

private theorem norm_sq_pinv_toEuclideanLin_univVandermonde {k : ℕ} (I : Finset ℕ)
    (z : Fin k → ℂ) (vals : Fin k → ℂ) :
    ‖(univVandermonde I z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ ^ 2 =
      polyNormSq (univInterpPoly I z vals) := by
  rw [EuclideanSpace.norm_sq_eq, polyNormSq_eq_sum_coe (univInterpPoly_mem I z vals)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [univInterpPoly_eq_sum_pinv_mulVec, coeff_sum_monomial_of_mem]
  simp [Matrix.toLpLin_apply]

private theorem isLeastSquaresSol_univVandermonde {k : ℕ} {I : Finset ℕ} {z : Fin k → ℂ}
    {vals : Fin k → ℂ} {p : ℂ[X]} (hp : p ∈ polySupportSubmodule I)
    (heval : ∀ j : Fin k, p.eval (z j) = vals j) :
    (univVandermonde I z).IsLeastSquaresSol (WithLp.toLp 2 vals)
      (WithLp.toLp 2 (fun r : I ↦ p.coeff (r : ℕ))) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  ext j
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [← eval_eq_vandermonde_mulVec z hp j, heval j]

/-- Minimal squared coefficient norm of `univInterpPoly I z vals` among all polynomials
`p ∈ polySupportSubmodule I` interpolating `vals` at `z`. -/
theorem univInterpPoly_isMinNorm {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (vals : Fin k → ℂ)
    {p : ℂ[X]} (hp : p ∈ polySupportSubmodule I) (heval : ∀ j : Fin k, p.eval (z j) = vals j) :
    polyNormSq (univInterpPoly I z vals) ≤ polyNormSq p := by
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (Matrix.norm_pinv_toEuclideanLin_le (isLeastSquaresSol_univVandermonde hp heval))
  have hR : ‖WithLp.toLp 2 (fun r : I ↦ p.coeff (r : ℕ))‖ ^ 2 = polyNormSq p := by
    rw [EuclideanSpace.norm_sq_eq, polyNormSq_eq_sum_coe hp]
  rwa [← norm_sq_pinv_toEuclideanLin_univVandermonde, ← hR]

/-- Uniqueness of the minimal-norm interpolating polynomial in `polySupportSubmodule I` at
nodes `z`. -/
theorem univInterpPoly_isMinNorm_eq_iff {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ)
    (vals : Fin k → ℂ) {p : ℂ[X]} (hp : p ∈ polySupportSubmodule I)
    (heval : ∀ j : Fin k, p.eval (z j) = vals j) :
    polyNormSq p = polyNormSq (univInterpPoly I z vals) ↔ p = univInterpPoly I z vals := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsol := isLeastSquaresSol_univVandermonde hp heval
  have hR : ‖WithLp.toLp 2 (fun r : I ↦ p.coeff (r : ℕ))‖ ^ 2 = polyNormSq p := by
    rw [EuclideanSpace.norm_sq_eq, polyNormSq_eq_sum_coe hp]
  have hnorm : ‖WithLp.toLp 2 (fun r : I ↦ p.coeff (r : ℕ))‖ =
      ‖(univVandermonde I z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hR, norm_sq_pinv_toEuclideanLin_univVandermonde, heq])
  have hxeq := (Matrix.norm_eq_norm_pinv_iff_eq hsol).mp hnorm
  ext n
  by_cases hn : n ∈ I
  · have hcoeff := congrArg (fun v : EuclideanSpace ℂ I ↦ v ⟨n, hn⟩) hxeq
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply] at hcoeff
    rw [univInterpPoly_eq_sum_pinv_mulVec, coeff_sum_monomial_of_mem _ ⟨n, hn⟩]
    exact hcoeff
  · rw [Polynomial.notMem_support_iff.mp fun hsup ↦ hn (mem_polySupportSubmodule_iff.mp hp hsup),
      univInterpPoly_eq_sum_pinv_mulVec, coeff_sum_monomial_of_notMem _ hn]

/-- Feasibility in `omegaUniv I J k f g`: for `z ∈ univJointRegLocus I J k`,
`(f - (W_{I,J} z).1, g - (W_{I,J} z).2) ∈ omegaUniv I J k f g`. -/
theorem univWeierstrassMap_mem_omegaUniv {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]}
    {z : Fin k → ℂ} (hz : z ∈ univJointRegLocus I J k) :
    (f - (univWeierstrassMap I J f g z).1, g - (univWeierstrassMap I J f g z).2) ∈
      omegaUniv I J k f g := by
  rw [mem_omegaUniv_iff]
  have hreg := mem_univJointRegLocus_iff.mp hz
  refine ⟨⟨z, hz, fun i ↦ ?_⟩, ?_, ?_⟩
  · simp [univWeierstrassMap_fst, univWeierstrassMap_snd,
      univInterpPoly_eval_node hreg.1, univInterpPoly_eval_node hreg.2]
  · simpa [univWeierstrassMap_fst] using univInterpPoly_mem I z (fun i ↦ f.eval (z i))
  · simpa [univWeierstrassMap_snd] using univInterpPoly_mem J z (fun i ↦ g.eval (z i))

private theorem polyNormSq_univWeierstrassMap_le_of_mem_omegaUniv {k : ℕ} {I J : Finset ℕ}
    {f g : ℂ[X]} {p : ℂ[X] × ℂ[X]} (hp : p ∈ omegaUniv I J k f g) :
    ∃ z ∈ univJointRegLocus I J k,
      polyNormSq (univWeierstrassMap I J f g z).1 +
          polyNormSq (univWeierstrassMap I J f g z).2 ≤
        polyNormSq (f - p.1) + polyNormSq (g - p.2) := by
  obtain ⟨⟨z, hz, hroots⟩, hp1, hp2⟩ := mem_omegaUniv_iff.mp hp
  refine ⟨z, hz, add_le_add ?_ ?_⟩
  · rw [univWeierstrassMap_fst]
    exact univInterpPoly_isMinNorm I z (fun i ↦ f.eval (z i)) hp1 fun j ↦ by simp [(hroots j).1]
  · rw [univWeierstrassMap_snd]
    exact univInterpPoly_isMinNorm J z (fun i ↦ g.eval (z i)) hp2 fun j ↦ by simp [(hroots j).2]

/-- Generalized Karmarkar–Lakshman duality: a minimizer `ζ ∈ univJointRegLocus I J k` of the
inverse-Gram quadratic form realizes the minimum distance on `omegaUniv I J k f g`. -/
theorem genKaLa_min {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]} {ζ : Fin k → ℂ}
    (hζ : ζ ∈ univJointRegLocus I J k)
    (hmin : ∀ z ∈ univJointRegLocus I J k,
      (star (fun i ↦ f.eval (ζ i)) ⬝ᵥ ((univGram I ζ)⁻¹ *ᵥ (fun i ↦ f.eval (ζ i))) +
        star (fun i ↦ g.eval (ζ i)) ⬝ᵥ ((univGram J ζ)⁻¹ *ᵥ (fun i ↦ g.eval (ζ i)))).re ≤
      (star (fun i ↦ f.eval (z i)) ⬝ᵥ ((univGram I z)⁻¹ *ᵥ (fun i ↦ f.eval (z i))) +
        star (fun i ↦ g.eval (z i)) ⬝ᵥ ((univGram J z)⁻¹ *ᵥ (fun i ↦ g.eval (z i)))).re) :
    IsLeast
      ((fun p : ℂ[X] × ℂ[X] ↦ polyNormSq (f - p.1) + polyNormSq (g - p.2)) ''
        omegaUniv I J k f g)
      (polyNormSq (univWeierstrassMap I J f g ζ).1 +
        polyNormSq (univWeierstrassMap I J f g ζ).2) := by
  refine ⟨⟨_, univWeierstrassMap_mem_omegaUniv hζ, by simp⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨z, hz, hle⟩ := polyNormSq_univWeierstrassMap_le_of_mem_omegaUniv hp
  have hregz := mem_univJointRegLocus_iff.mp hz
  have hregζ := mem_univJointRegLocus_iff.mp hζ
  dsimp only
  have hnz : polyNormSq (univWeierstrassMap I J f g z).1 +
      polyNormSq (univWeierstrassMap I J f g z).2 =
      (star (fun i ↦ f.eval (z i)) ⬝ᵥ ((univGram I z)⁻¹ *ᵥ fun i ↦ f.eval (z i)) +
        star (fun i ↦ g.eval (z i)) ⬝ᵥ ((univGram J z)⁻¹ *ᵥ fun i ↦ g.eval (z i))).re := by
    rw [univWeierstrassMap_fst, univWeierstrassMap_snd,
      univInterpPoly_polyNormSq hregz.1, univInterpPoly_polyNormSq hregz.2, Complex.add_re]
  have hnζ : polyNormSq (univWeierstrassMap I J f g ζ).1 +
      polyNormSq (univWeierstrassMap I J f g ζ).2 =
      (star (fun i ↦ f.eval (ζ i)) ⬝ᵥ ((univGram I ζ)⁻¹ *ᵥ fun i ↦ f.eval (ζ i)) +
        star (fun i ↦ g.eval (ζ i)) ⬝ᵥ ((univGram J ζ)⁻¹ *ᵥ fun i ↦ g.eval (ζ i))).re := by
    rw [univWeierstrassMap_fst, univWeierstrassMap_snd,
      univInterpPoly_polyNormSq hregζ.1, univInterpPoly_polyNormSq hregζ.2, Complex.add_re]
  linarith [hmin z hz, hle]

end LagrangeAndInterpolation

/-! ### Generalized Weierstrass map (§2.2) and off-locus erratum counterexample -/

section GeneralizedWeierstrassMap

/-- Zero characterization on `univJointRegLocus I J k`: `univWeierstrassMap I J f g z = 0` iff
every coordinate `z i` is a common root of `f` and `g`. -/
theorem univWeierstrassMap_eq_zero_iff {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]}
    {z : Fin k → ℂ} (hz : z ∈ univJointRegLocus I J k) :
    univWeierstrassMap I J f g z = 0 ↔ ∀ i : Fin k, f.eval (z i) = 0 ∧ g.eval (z i) = 0 := by
  have hreg := mem_univJointRegLocus_iff.mp hz
  refine ⟨fun h0 i ↦ ⟨?_, ?_⟩, fun hroots ↦ ?_⟩
  · simpa [univWeierstrassMap_fst, univInterpPoly_eval_node hreg.1] using
      congrArg (fun p : ℂ[X] × ℂ[X] ↦ p.1.eval (z i)) h0
  · simpa [univWeierstrassMap_snd, univInterpPoly_eval_node hreg.2] using
      congrArg (fun p : ℂ[X] × ℂ[X] ↦ p.2.eval (z i)) h0
  · ext1
    · simp [univWeierstrassMap_fst, univInterpPoly_def, fun i ↦ (hroots i).1]
    · simp [univWeierstrassMap_snd, univInterpPoly_def, fun i ↦ (hroots i).2]

/-- Squared norm identity on `univJointRegLocus I J k` expressing
`polyNormSq (W_{I,J} z).1 + polyNormSq (W_{I,J} z).2` via `(univGram I z)⁻¹` and
`(univGram J z)⁻¹`. -/
theorem univWeierstrassMap_normSq_eq {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]}
    {z : Fin k → ℂ} (hz : z ∈ univJointRegLocus I J k) :
    polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2 =
      (star (fun i ↦ f.eval (z i)) ⬝ᵥ ((univGram I z)⁻¹ *ᵥ (fun i ↦ f.eval (z i)))).re +
        (star (fun i ↦ g.eval (z i)) ⬝ᵥ ((univGram J z)⁻¹ *ᵥ (fun i ↦ g.eval (z i)))).re := by
  have hreg := mem_univJointRegLocus_iff.mp hz
  rw [univWeierstrassMap_fst, univWeierstrassMap_snd,
    univInterpPoly_polyNormSq hreg.1, univInterpPoly_polyNormSq hreg.2]

private theorem image_univWeierstrassMap_subset_omegaUniv {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) :
    ((fun z : Fin k → ℂ ↦
      polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2) '' univJointRegLocus I J k) ⊆
      ((fun p : ℂ[X] × ℂ[X] ↦
        polyNormSq (f - p.1) + polyNormSq (g - p.2)) '' omegaUniv I J k f g) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(f - (univWeierstrassMap I J f g z).1, g - (univWeierstrassMap I J f g z).2),
    univWeierstrassMap_mem_omegaUniv hz, by simp⟩

/-- Infimum identity equating the infimum of `‖W_{I,J}(z)‖²` over `univJointRegLocus I J k`
with that of `‖f - ftilde‖² + ‖g - gtilde‖²` over `omegaUniv I J k f g`. -/
theorem univWeierstrassMap_sInf_eq {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) :
    sInf ((fun z : Fin k → ℂ ↦
      polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2) '' univJointRegLocus I J k) =
      sInf ((fun p : ℂ[X] × ℂ[X] ↦
        polyNormSq (f - p.1) + polyNormSq (g - p.2)) '' omegaUniv I J k f g) := by
  set SW := (fun z : Fin k → ℂ ↦
    polyNormSq (univWeierstrassMap I J f g z).1 +
      polyNormSq (univWeierstrassMap I J f g z).2) '' univJointRegLocus I J k
  set SOm := (fun p : ℂ[X] × ℂ[X] ↦
    polyNormSq (f - p.1) + polyNormSq (g - p.2)) '' omegaUniv I J k f g
  have hsub : SW ⊆ SOm := image_univWeierstrassMap_subset_omegaUniv I J f g
  have hbdd : BddBelow SOm :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact add_nonneg (polyNormSq_nonneg _) (polyNormSq_nonneg _)⟩
  by_cases hne : (univJointRegLocus I J k).Nonempty
  · have hSW_ne : SW.Nonempty := hne.image _
    refine le_antisymm (le_csInf (hSW_ne.mono hsub) ?_) (csInf_le_csInf hbdd hSW_ne hsub)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hle⟩ := polyNormSq_univWeierstrassMap_le_of_mem_omegaUniv hp
    exact le_trans (csInf_le (hbdd.mono hsub) ⟨z, hz, rfl⟩) hle
  · have hR_empty : univJointRegLocus I J k = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hOm_empty : omegaUniv I J k f g = ∅ := by ext p; simp [mem_omegaUniv_iff, hR_empty]
    simp [SW, SOm, hR_empty, hOm_empty]

/-- Equivalence of attained minima: `m` is the least value of `‖W_{I,J}(z)‖²` on
`univJointRegLocus I J k` iff it is the least value of `‖f - ftilde‖² + ‖g - gtilde‖²` on
`omegaUniv I J k f g`. -/
theorem univWeierstrassMap_isLeast_iff {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (m : ℝ) :
    IsLeast ((fun z : Fin k → ℂ ↦
      polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2) '' univJointRegLocus I J k) m ↔
      IsLeast ((fun p : ℂ[X] × ℂ[X] ↦
        polyNormSq (f - p.1) + polyNormSq (g - p.2)) '' omegaUniv I J k f g) m := by
  set SW := (fun z : Fin k → ℂ ↦
    polyNormSq (univWeierstrassMap I J f g z).1 +
      polyNormSq (univWeierstrassMap I J f g z).2) '' univJointRegLocus I J k
  set SOm := (fun p : ℂ[X] × ℂ[X] ↦
    polyNormSq (f - p.1) + polyNormSq (g - p.2)) '' omegaUniv I J k f g
  have hsub : SW ⊆ SOm := image_univWeierstrassMap_subset_omegaUniv I J f g
  refine ⟨fun ⟨hm, hlow⟩ ↦ ⟨hsub hm, ?_⟩, fun ⟨⟨p, hp, hpm⟩, hlow⟩ ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hle⟩ := polyNormSq_univWeierstrassMap_le_of_mem_omegaUniv hp
    exact le_trans (hlow ⟨z, hz, rfl⟩) hle
  · obtain ⟨z, hz, hle⟩ := polyNormSq_univWeierstrassMap_le_of_mem_omegaUniv hp
    have hw_mem : polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2 ∈ SW := ⟨z, hz, rfl⟩
    have hw_eq : polyNormSq (univWeierstrassMap I J f g z).1 +
        polyNormSq (univWeierstrassMap I J f g z).2 = m :=
      le_antisymm (hle.trans_eq hpm) (hlow (hsub hw_mem))
    exact ⟨hw_eq ▸ hw_mem, fun _ hx ↦ hlow (hsub hx)⟩

/-- Off-locus counterexample showing that for `I = {0, 2}`, distinct nodes `z = ![1, -1]`, and
`f = g = X`, we have `z ∉ univJointRegLocus I I 2`, `univGram I z` is not a unit, and
`univWeierstrassMap I I X X z = 0` even though `X.eval (z 0) ≠ 0`. -/
theorem univWeierstrassMap_off_locus_counterexample :
    let I : Finset ℕ := {0, 2}
    let z : Fin 2 → ℂ := ![1, -1]
    Function.Injective z ∧ z ∉ univJointRegLocus I I 2 ∧
      univWeierstrassMap I I Polynomial.X Polynomial.X z = 0 ∧
      Polynomial.X.eval (z 0) ≠ 0 ∧ ¬ IsUnit (univGram I z) := by
  intro I z
  have hI_cases : ∀ r : I, (r : ℕ) = 0 ∨ (r : ℕ) = 2 := fun r ↦ by
    have hr := r.2; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hr; exact hr
  have hV_const : ∀ (s : Fin 2) (r : I), univVandermonde I z s r = 1 := fun s r ↦ by
    rw [univVandermonde_apply]; fin_cases s <;> rcases hI_cases r with hr | hr <;> simp [z, hr]
  have hinj : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢ <;> norm_num at hij
  have hnot_reg : z ∉ univRegLocus I 2 := fun hz ↦ by
    have hrank : (univVandermonde I z).rank = Fintype.card (Fin 2) := by
      rw [Fintype.card_fin]; exact mem_univRegLocus_iff.mp hz
    have hinjV := injective_of_rank_eq_card_rows hrank
    have hrow : univVandermonde I z 0 = univVandermonde I z 1 := by
      ext r; rw [hV_const 0 r, hV_const 1 r]
    exact absurd (hinjV hrow) (by decide)
  have hnot_joint : z ∉ univJointRegLocus I I 2 :=
    fun h ↦ hnot_reg (mem_univJointRegLocus_iff.mp h).1
  have hnot_unit : ¬ IsUnit (univGram I z) := by
    rw [univGram_eq_mul_conjTranspose, Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card]
    simpa [mem_univRegLocus_iff] using hnot_reg
  let P : Matrix I (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 / 4 : ℂ)
  have hIcard : Fintype.card I = 2 := by simp [I]
  have hVP : ∀ s t : Fin 2, (univVandermonde I z * P) s t = (1 / 2 : ℂ) := fun s t ↦ by
    simp only [Matrix.mul_apply, hV_const, P, Matrix.of_apply, one_mul, Finset.sum_const,
      Finset.card_univ, hIcard, nsmul_eq_mul]; norm_num
  have hPV : ∀ r₁ r₂ : I, (P * univVandermonde I z) r₁ r₂ = (1 / 2 : ℂ) := fun r₁ r₂ ↦ by
    simp only [Matrix.mul_apply, hV_const, P, Matrix.of_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hpinv : (univVandermonde I z).pinv = P := by
    suffices hmp : Matrix.IsMoorePenroseInverse (univVandermonde I z) P from
      Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hmp
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext s r; rw [Matrix.mul_apply]
      simp only [hVP, hV_const, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; norm_num
    · ext r t; rw [Matrix.mul_apply]
      simp only [hPV, P, Matrix.of_apply, Finset.sum_const, Finset.card_univ, hIcard,
        nsmul_eq_mul]; norm_num
    · ext s t; rw [Matrix.conjTranspose_apply, hVP, hVP]; norm_num
    · ext r₁ r₂; rw [Matrix.conjTranspose_apply, hPV, hPV]; norm_num
  have hW : univWeierstrassMap I I Polynomial.X Polynomial.X z = 0 := by
    have hinterp : univInterpPoly I z (fun j ↦ Polynomial.X.eval (z j)) = 0 := by
      rw [univInterpPoly_eq_sum_pinv_mulVec, hpinv]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hmul : (P *ᵥ fun j ↦ Polynomial.X.eval (z j)) r = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, Matrix.of_apply,
          Polynomial.eval_X, z, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      rw [hmul, Polynomial.C_0, zero_mul]
    rw [univWeierstrassMap_def, hinterp]; rfl
  exact ⟨hinj, hnot_joint, hW, by simp [z], hnot_unit⟩

end GeneralizedWeierstrassMap

/-! ### Simplified Gauss–Newton iteration (§2.4) -/

section SimplifiedIteration

private theorem isUnit_submatrix_univVandermonde {k : ℕ} {I : Finset ℕ}
    (e : I ≃ Fin k) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) :
    IsUnit ((univVandermonde I z).submatrix id e.symm) := by
  let A : Matrix (Fin k) (Fin k) ℂ := (univVandermonde I z).submatrix id e.symm
  have hvecV : Function.Injective (univVandermonde I z).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp (by simpa [mem_univRegLocus_iff] using hz)
  have hvecA : Function.Injective A.vecMul := fun v₁ v₂ hv ↦ hvecV (by
    ext r; simpa [A, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using congrFun hv (e r))
  have hgram : IsUnit (A * Aᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr
      ((Matrix.rank_eq_card_iff_vecMul_injective A).mpr hvecA)
  have hdet : IsUnit (A.det * Aᴴ.det) := by
    simpa [Matrix.det_mul] using (Matrix.isUnit_iff_isUnit_det (A * Aᴴ)).mp hgram
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet)

private theorem mem_univRegLocus_of_isUnit_submatrix {k : ℕ} {I : Finset ℕ} (e : I ≃ Fin k)
    {w : Fin k → ℂ} (hu : IsUnit ((univVandermonde I w).submatrix id e.symm)) :
    w ∈ univRegLocus I k := by
  rw [mem_univRegLocus_iff]; obtain ⟨u, hu'⟩ := hu
  have hvecA : Function.Injective ((univVandermonde I w).submatrix id e.symm).vecMul :=
    fun v₁ v₂ hv ↦ by
      have hmul := congrArg (fun a ↦ a ᵥ* (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ)) hv
      simpa [← hu', Matrix.vecMul_vecMul, Units.mul_inv] using hmul
  have hvecV : Function.Injective (univVandermonde I w).vecMul := fun v₁ v₂ hv ↦
    hvecA (by ext r; simpa [Matrix.vecMul, dotProduct] using congrFun hv (e.symm r))
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hvecV

private theorem pinv_univVandermonde_of_isUnit_submatrix {k : ℕ} {I : Finset ℕ} (e : I ≃ Fin k)
    {w : Fin k → ℂ} (hu : IsUnit ((univVandermonde I w).submatrix id e.symm)) :
    (univVandermonde I w).pinv = Matrix.of fun (r : I) (j : Fin k) ↦
      ((univVandermonde I w).submatrix id e.symm)⁻¹ (e r) j := by
  let A := (univVandermonde I w).submatrix id e.symm
  let P : Matrix I (Fin k) ℂ := Matrix.of fun r j ↦ A⁻¹ (e r) j
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hVP : univVandermonde I w * P = 1 := by
    ext s t
    have hmul : (A * A⁻¹) s t = (1 : Matrix (Fin k) (Fin k) ℂ) s t := by
      rw [Matrix.mul_nonsing_inv A hdet]
    rw [Matrix.mul_apply, ← hmul, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [A, P]
  have hPV : P * univVandermonde I w = 1 := by
    ext r₁ r₂
    have hmul : (A⁻¹ * A) (e r₁) (e r₂) = (1 : Matrix (Fin k) (Fin k) ℂ) (e r₁) (e r₂) := by
      rw [Matrix.nonsing_inv_mul A hdet]
    simpa [A, P, Matrix.mul_apply, Matrix.one_apply] using hmul
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr
    ⟨by rw [hVP, Matrix.one_mul], by rw [hPV, Matrix.one_mul],
      by rw [hVP]; exact Matrix.isHermitian_one, by rw [hPV]; exact Matrix.isHermitian_one⟩

private theorem eventually_isUnit_submatrix_univVandermonde {k : ℕ} {I : Finset ℕ}
    (e : I ≃ Fin k) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) :
    ∀ᶠ w in 𝓝 z, IsUnit ((univVandermonde I w).submatrix id e.symm) := by
  let A : (Fin k → ℂ) → Matrix (Fin k) (Fin k) ℂ :=
    fun w ↦ (univVandermonde I w).submatrix id e.symm
  have hcontA : Continuous A := by
    have hmap : A = fun w ↦
        matrixOfCLM (Fin k) (Fin k) (fun s r ↦ w s ^ ((e.symm r : I) : ℕ)) := by
      ext w s r; simp [A, matrixOfCLM_apply, univVandermonde_apply]
    rw [hmap]
    exact (matrixOfCLM (Fin k) (Fin k)).continuous.comp
      (continuous_pi fun s ↦ continuous_pi fun r ↦
        (continuous_apply s).pow ((e.symm r : I) : ℕ))
  have hopen : IsOpen {M : Matrix (Fin k) (Fin k) ℂ | M.det ≠ 0} :=
    isOpen_ne.preimage continuous_matrix_det
  have hz_det : (A z).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_univVandermonde e hz))
  have hev : ∀ᶠ w in 𝓝 z, (A w).det ≠ 0 :=
    hcontA.continuousAt.preimage_mem_nhds (hopen.mem_nhds hz_det)
  exact hev.mono fun w hw ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)

private theorem differentiableAt_complex_submatrix_univVandermonde_inv {k : ℕ} {I : Finset ℕ}
    (e : I ≃ Fin k) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) :
    DifferentiableAt ℂ (fun w : Fin k → ℂ ↦ ((univVandermonde I w).submatrix id e.symm)⁻¹) z := by
  let A : (Fin k → ℂ) → Matrix (Fin k) (Fin k) ℂ :=
    fun w ↦ (univVandermonde I w).submatrix id e.symm
  have hA : DifferentiableAt ℂ A z := by
    rw [differentiableAt_complex_matrix_iff]
    intro s r
    have hpow := ((hasDerivAt_pow (𝕜 := ℂ) ((e.symm r : I) : ℕ) (z s)).differentiableAt).comp z
      (ContinuousLinearMap.proj s : (Fin k → ℂ) →L[ℂ] ℂ).differentiableAt
    simpa [A, univVandermonde_apply, Function.comp_def] using hpow
  obtain ⟨u, hu⟩ := isUnit_submatrix_univVandermonde e hz
  have hinv_ring : DifferentiableAt ℂ (Ring.inverse : Matrix (Fin k) (Fin k) ℂ → _) (A z) := by
    have hAz : A z = (u : Matrix (Fin k) (Fin k) ℂ) := hu.symm
    rw [hAz]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
  have hfun : (fun w ↦ (A w)⁻¹) = fun w ↦ Ring.inverse (A w) := by
    ext w; rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun]; exact hinv_ring.comp z hA

private theorem differentiableAt_submatrix_coeff {k : ℕ} {I : Finset ℕ} (e : I ≃ Fin k)
    (f : ℂ[X]) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) (r : I) :
    DifferentiableAt ℂ
      (fun w ↦ (((univVandermonde I w).submatrix id e.symm)⁻¹ *ᵥ
        (fun j ↦ f.eval (w j))) (e r)) z := by
  have hAinv := differentiableAt_complex_submatrix_univVandermonde_inv e hz
  have hsum : (fun w ↦ (((univVandermonde I w).submatrix id e.symm)⁻¹ *ᵥ
      (fun j ↦ f.eval (w j))) (e r)) =
      fun w ↦ ∑ j : Fin k, ((univVandermonde I w).submatrix id e.symm)⁻¹ (e r) j *
        f.eval (w j) := rfl
  rw [hsum]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hentry : DifferentiableAt ℂ
      (fun w ↦ ((univVandermonde I w).submatrix id e.symm)⁻¹ (e r) j) z := by
    simpa only [Function.comp_def, matrixEntryCLM_apply] using
      (matrixEntryCLM (e r) j).differentiableAt.comp z hAinv
  have hfj : DifferentiableAt ℂ (fun w ↦ f.eval (w j)) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((f.hasDerivAt (z j)).differentiableAt).comp z
        (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ).differentiableAt
  exact hentry.mul hfj

private theorem univInterpPoly_eval_eq_of_isUnit_submatrix {k : ℕ} {I : Finset ℕ}
    (e : I ≃ Fin k) (f : ℂ[X]) {w : Fin k → ℂ}
    (hw : IsUnit ((univVandermonde I w).submatrix id e.symm)) (y : ℂ) :
    (univInterpPoly I w (fun j ↦ f.eval (w j))).eval y =
      ∑ r : I, (((univVandermonde I w).submatrix id e.symm)⁻¹ *ᵥ
        (fun j ↦ f.eval (w j))) (e r) * y ^ (r : ℕ) := by
  rw [univInterpPoly_eq_sum_pinv_mulVec, eval_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pinv_univVandermonde_of_isUnit_submatrix e hw]; rfl

private theorem univInterpPoly_differentiableAt_complex {k : ℕ} {I : Finset ℕ}
    (hcard : I.card = k) (f : ℂ[X]) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k)
    (x : ℂ) :
    DifferentiableAt ℂ (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) z := by
  let e : I ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hcard)
  let c : (Fin k → ℂ) → I → ℂ :=
    fun w r ↦ (((univVandermonde I w).submatrix id e.symm)⁻¹ *ᵥ (fun j ↦ f.eval (w j))) (e r)
  have hev_eq : (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : I, c w r * x ^ (r : ℕ) :=
    (eventually_isUnit_submatrix_univVandermonde e hz).mono fun w hw ↦
      univInterpPoly_eval_eq_of_isUnit_submatrix e f hw x
  exact (DifferentiableAt.fun_sum fun r _ ↦
    (differentiableAt_submatrix_coeff e f hz r).mul_const _).congr_of_eventuallyEq hev_eq

/-- Complex differentiability and `i`-th partial derivative of
`w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x` at `z ∈ univRegLocus I k` when
`I.card = k`. -/
theorem univInterpPoly_deriv_eq {k : ℕ} {I : Finset ℕ} (hcard : I.card = k) (f : ℂ[X])
    {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) (i : Fin k) (x : ℂ) :
    DifferentiableAt ℂ (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) z ∧
      fderiv ℂ (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) z (Pi.single i 1) =
        (f.derivative.eval (z i) -
            (univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
          (univLagrangePoly I z i).eval x := by
  refine ⟨univInterpPoly_differentiableAt_complex hcard f hz x, ?_⟩
  let e : I ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hcard)
  let c : (Fin k → ℂ) → I → ℂ :=
    fun w r ↦ (((univVandermonde I w).submatrix id e.symm)⁻¹ *ᵥ (fun j ↦ f.eval (w j))) (e r)
  have hc_diff : ∀ r : I, DifferentiableAt ℂ (fun w ↦ c w r) z :=
    fun r ↦ differentiableAt_submatrix_coeff e f hz r
  have hev_unit := eventually_isUnit_submatrix_univVandermonde e hz
  have hev_eq : (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : I, c w r * x ^ (r : ℕ) :=
    hev_unit.mono fun w hw ↦ univInterpPoly_eval_eq_of_isUnit_submatrix e f hw x
  let v : Fin k → ℂ := Pi.single i 1
  let D : ℂ[X] := ∑ r : I, Polynomial.C (fderiv ℂ (fun w ↦ c w r) z v) * Polynomial.X ^ (r : ℕ)
  let R : ℂ[X] := Polynomial.C (f.derivative.eval (z i) -
      (univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
    univLagrangePoly I z i
  have hD_mem : D ∈ polySupportSubmodule I := sum_monomial_mem_polySupportSubmodule I _
  have hR_mem : R ∈ polySupportSubmodule I := by
    dsimp only [R]; rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (univLagrangePoly_mem I z i)
  have hD_eval : ∀ y : ℂ, D.eval y = ∑ r : I, fderiv ℂ (fun w ↦ c w r) z v * y ^ (r : ℕ) :=
    fun y ↦ by rw [eval_sum]; simp
  have hfderiv_eq_D : fderiv ℂ (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x) z v =
      D.eval x := by
    rw [hev_eq.fderiv_eq]
    have hfsum : HasFDerivAt (fun w ↦ ∑ r : I, c w r * x ^ (r : ℕ))
        (∑ r : I, x ^ (r : ℕ) • fderiv ℂ (fun w ↦ c w r) z) z :=
      HasFDerivAt.fun_sum fun r _ ↦ by
        simpa only [mul_comm (c _ r) (x ^ (r : ℕ))] using (hc_diff r).hasFDerivAt.const_mul _
    rw [hfsum.fderiv, hD_eval]; simp [mul_comm]
  have hc_eval_eq : ∀ j : Fin k, D.eval (z j) = R.eval (z j) := by
    intro j
    have hev_j : (fun w ↦ ∑ r : I, c w r * (w j) ^ (r : ℕ)) =ᶠ[𝓝 z] fun w ↦ f.eval (w j) :=
      hev_unit.mono fun w hw ↦ by
        dsimp only
        rw [← univInterpPoly_eval_eq_of_isUnit_submatrix e f hw (w j),
          univInterpPoly_eval_node (mem_univRegLocus_of_isUnit_submatrix e hw)]
    have hL_deriv : HasFDerivAt (fun w ↦ ∑ r : I, c w r * (w j) ^ (r : ℕ))
        (∑ r : I, ((z j) ^ (r : ℕ) • fderiv ℂ (fun w ↦ c w r) z +
          c z r • (((r : ℕ) : ℂ) * z j ^ ((r : ℕ) - 1)) •
            (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ))) z := by
      refine HasFDerivAt.fun_sum fun r _ ↦ ?_
      have hpow : HasFDerivAt (fun w : Fin k → ℂ ↦ w j ^ (r : ℕ))
          ((((r : ℕ) : ℂ) * z j ^ ((r : ℕ) - 1)) •
            (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ)) z := by
        refine (((hasDerivAt_pow (𝕜 := ℂ) (r : ℕ) (z j)).hasFDerivAt).comp z
          (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ).hasFDerivAt).congr_fderiv ?_
        ext u; simp [mul_comm]
      refine ((hc_diff r).hasFDerivAt.mul hpow).congr_fderiv ?_
      ext u; simp [mul_comm, add_comm, mul_assoc]
    have hR_deriv : HasFDerivAt (fun w : Fin k → ℂ ↦ f.eval (w j))
        (f.derivative.eval (z j) • (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ)) z := by
      refine (((f.hasDerivAt (z j)).hasFDerivAt).comp z
        (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ).hasFDerivAt).congr_fderiv ?_
      ext u; simp [mul_comm]
    have hfeq := congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L v)
      (hL_deriv.fderiv.symm.trans (hev_j.fderiv_eq.trans hR_deriv.fderiv))
    have hF_eval_eq : univInterpPoly I z (fun s ↦ f.eval (z s)) =
        ∑ r : I, Polynomial.C (c z r) * Polynomial.X ^ (r : ℕ) := by
      rw [univInterpPoly_eq_sum_pinv_mulVec]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2; simp only [c, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [pinv_univVandermonde_of_isUnit_submatrix e (isUnit_submatrix_univVandermonde e hz)]
        rfl
    have hF_deriv_sum : (univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z j) =
        ∑ r : I, c z r * (((r : ℕ) : ℂ) * z j ^ ((r : ℕ) - 1)) := by
      rw [hF_eval_eq, Polynomial.derivative_sum, eval_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Polynomial.derivative_X_pow]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      _root_.smul_eq_mul, Finset.sum_add_distrib] at hfeq
    have hsum1 : ∑ r : I, (z j) ^ (r : ℕ) * fderiv ℂ (fun w ↦ c w r) z v = D.eval (z j) := by
      rw [hD_eval]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hsum2 : ∑ r : I, c z r * (((r : ℕ) : ℂ) * z j ^ ((r : ℕ) - 1) * v j) =
        (univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z j) * v j := by
      rw [hF_deriv_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm
    rw [hsum1, hsum2] at hfeq
    have hR_eval : R.eval (z j) = (f.derivative.eval (z i) -
        (univInterpPoly I z (fun s ↦ f.eval (z s))).derivative.eval (z i)) *
        (if i = j then 1 else 0) := by simp [R, univLagrangePoly_eval_node hz i j]
    rw [hR_eval]
    by_cases hij : j = i
    · subst hij; have hv : v j = 1 := by simp [v]
      rw [hv, mul_one] at hfeq; simp [eq_sub_of_add_eq hfeq]
    · have hv : v j = 0 := by simp [v, hij]
      rw [hv, mul_zero, mul_zero, add_zero] at hfeq; simp [hfeq, Ne.symm hij]
  have hDR : D = R := by
    let Q := D - R
    have hQ_mem : Q ∈ polySupportSubmodule I := Submodule.sub_mem _ hD_mem hR_mem
    have hQ_mul : ((univVandermonde I z).submatrix id e.symm) *ᵥ
        (fun s : Fin k ↦ Q.coeff ((e.symm s : I) : ℕ)) = 0 := by
      ext j
      have hj := eval_eq_vandermonde_mulVec z hQ_mem j
      rw [show Q.eval (z j) = 0 from by simp [Q, hc_eval_eq j]] at hj
      have hsum := Equiv.sum_comp e.symm (fun r : I ↦ z j ^ (r : ℕ) * Q.coeff (r : ℕ))
      simpa [Matrix.mulVec, dotProduct, hsum] using hj.symm
    have hcoeff0 : ∀ s : Fin k, Q.coeff ((e.symm s : I) : ℕ) = 0 := by
      obtain ⟨u, hu⟩ := isUnit_submatrix_univVandermonde e hz
      have hmul := congrArg (fun y ↦ (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) *ᵥ y) hQ_mul
      simp only [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact congrFun hmul
    apply sub_eq_zero.mp; change Q = 0
    rw [eq_sum_monomial_of_mem_polySupportSubmodule hQ_mem]
    exact Finset.sum_eq_zero fun r _ ↦ by
      have hr0 := hcoeff0 (e r); simp only [Equiv.symm_apply_apply] at hr0; simp [hr0]
  rw [hfderiv_eq_D, hDR]; simp [R]

/-- Explicit complex Fréchet derivative `HasFDerivAt` of
`w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x` at `z ∈ univRegLocus I k` when
`I.card = k`. -/
theorem univInterpPoly_hasFDerivAt_complex {k : ℕ} {I : Finset ℕ} (hcard : I.card = k)
    (f : ℂ[X]) {z : Fin k → ℂ} (hz : z ∈ univRegLocus I k) (x : ℂ) :
    HasFDerivAt
      (fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval x)
      (∑ i : Fin k,
        ((f.derivative.eval (z i) -
            (univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
          (univLagrangePoly I z i).eval x) •
          (ContinuousLinearMap.proj i : (Fin k → ℂ) →L[ℂ] ℂ))
      z := by
  refine (univInterpPoly_differentiableAt_complex hcard f hz x).hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; simp_rw [map_smul, (univInterpPoly_deriv_eq hcard f hz _ x).2]
  simp [_root_.smul_eq_mul, mul_comm]

/-- One step of the simplified Gauss–Newton iteration with supports `I`, `J`, updating `z i` by
`-(star(f_z'(z_i)) f(z_i) + star(g_z'(z_i)) g(z_i)) / (‖f_z'(z_i)‖² + ‖g_z'(z_i)‖²)` where
`f_z = f - F_I(z, ·)` and `g_z = g - G_J(z, ·)`. -/
noncomputable def univSimpStep {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    Fin k → ℂ :=
  fun i ↦ z i -
    (star ((f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
        f.eval (z i) +
      star ((g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)) *
        g.eval (z i)) /
      ((‖(f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)‖ ^ 2 +
        ‖(g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `univSimpStep`. -/
theorem univSimpStep_def {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    univSimpStep I J f g z = fun i ↦ z i -
      (star ((f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
          f.eval (z i) +
        star ((g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)) *
          g.eval (z i)) /
        ((‖(f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)‖ ^ 2 +
          ‖(g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)‖ ^ 2 : ℝ) :
          ℂ) := by rfl

/-- Coordinate evaluation of `univSimpStep`. -/
@[simp, grind =]
theorem univSimpStep_apply {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) (i : Fin k) :
    univSimpStep I J f g z i = z i -
      (star ((f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
          f.eval (z i) +
        star ((g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)) *
          g.eval (z i)) /
        ((‖(f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)‖ ^ 2 +
          ‖(g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)‖ ^ 2 : ℝ) :
          ℂ) := by rfl

/-- Nonvanishing of the denominator in `univSimpStep` when `(f - F_I z)'(z i) ≠ 0` or
`(g - G_J z)'(z i) ≠ 0`. -/
theorem univSimpStep_denom_ne_zero {k : ℕ} {I J : Finset ℕ} {f g : ℂ[X]} {z : Fin k → ℂ}
    {i : Fin k}
    (hderiv : (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) ≠ 0 ∨
      (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i) ≠ 0) :
    ((‖(f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)‖ ^ 2 +
        ‖(g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)‖ ^ 2 : ℝ) : ℂ) ≠
      0 := by
  rw [Complex.ofReal_ne_zero]; refine ne_of_gt ?_
  rcases hderiv with hf | hg
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hf)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hg))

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

/-- Vanishing of the numerator of `univSimpStep` at `z ∈ univJointRegLocus I J k` under
`I.card = k`, `J.card = k`, and the local pointwise-minimum condition. -/
theorem univSimpStep_numerator_eq_zero_of_localPointwiseMin {k : ℕ} {I J : Finset ℕ}
    {f g : ℂ[X]} {z : Fin k → ℂ} (hI : I.card = k) (hJ : J.card = k)
    (hz : z ∈ univJointRegLocus I J k)
    (hmin : ∃ U : Set (Fin k → ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin k,
        ‖(univInterpPoly I z (fun j ↦ f.eval (z j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly J z (fun j ↦ g.eval (z j))).eval (ztilde i)‖ ^ 2 ≤
        ‖(univInterpPoly I z' (fun j ↦ f.eval (z' j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly J z' (fun j ↦ g.eval (z' j))).eval (ztilde i)‖ ^ 2)
    (i : Fin k) :
    star ((f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)) *
        f.eval (z i) +
      star ((g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)) *
        g.eval (z i) = 0 := by
  obtain ⟨U, hU_open, hzU, hU_min⟩ := hmin
  have hreg := mem_univJointRegLocus_iff.mp hz
  let F₁ : (Fin k → ℂ) → ℂ := fun w ↦ (univInterpPoly I w (fun j ↦ f.eval (w j))).eval (z i)
  let G₁ : (Fin k → ℂ) → ℂ := fun w ↦ (univInterpPoly J w (fun j ↦ g.eval (w j))).eval (z i)
  let φ : (Fin k → ℂ) → ℝ := fun w ↦ ‖F₁ w‖ ^ 2 + ‖G₁ w‖ ^ 2
  have hfderiv0 : fderiv ℝ φ z = 0 :=
    (IsMinOn.isLocalMin (fun w hw ↦ hU_min z hzU w hw i) (hU_open.mem_nhds hzU)).fderiv_eq_zero
  have hF₁ := univInterpPoly_hasFDerivAt_complex hI f hreg.1 (z i)
  have hG₁ := univInterpPoly_hasFDerivAt_complex hJ g hreg.2 (z i)
  have hφ := (hasFDerivAt_norm_sq_complex_of_hasFDerivAt
      (hF₁.differentiableAt.hasFDerivAt : HasFDerivAt F₁ (fderiv ℂ F₁ z) z)).add
    (hasFDerivAt_norm_sq_complex_of_hasFDerivAt
      (hG₁.differentiableAt.hasFDerivAt : HasFDerivAt G₁ (fderiv ℂ G₁ z) z))
  have hre_zero : ∀ v : Fin k → ℂ,
      (star (F₁ z) * fderiv ℂ F₁ z v + star (G₁ z) * fderiv ℂ G₁ z v).re = 0 := fun v ↦ by
    have h0 := congrArg (fun L : (Fin k → ℂ) →L[ℝ] ℝ ↦ L v) (hφ.fderiv.symm.trans hfderiv0)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, ContinuousLinearMap.id_apply,
      zero_apply, smul_eq_mul] at h0
    linarith [Complex.add_re (star (F₁ z) * fderiv ℂ F₁ z v) (star (G₁ z) * fderiv ℂ G₁ z v)]
  let v : Fin k → ℂ := Pi.single i 1
  have h2' : (star (F₁ z) * fderiv ℂ F₁ z v + star (G₁ z) * fderiv ℂ G₁ z v).im = 0 := by
    have hI : (star (F₁ z) * fderiv ℂ F₁ z (Complex.I • v) +
        star (G₁ z) * fderiv ℂ G₁ z (Complex.I • v)).re =
        -(star (F₁ z) * fderiv ℂ F₁ z v + star (G₁ z) * fderiv ℂ G₁ z v).im := by
      simp only [map_smul, _root_.smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.star_def]; ring
    linarith [hre_zero (Complex.I • v)]
  have hprod0 : star (F₁ z) * fderiv ℂ F₁ z v + star (G₁ z) * fderiv ℂ G₁ z v = 0 :=
    Complex.ext ((hre_zero v).trans Complex.zero_re.symm) (h2'.trans Complex.zero_im.symm)
  have hFz : F₁ z = f.eval (z i) := univInterpPoly_eval_node hreg.1 _ i
  have hGz : G₁ z = g.eval (z i) := univInterpPoly_eval_node hreg.2 _ i
  have hFd : fderiv ℂ F₁ z v =
      (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) := by
    rw [(univInterpPoly_deriv_eq hI f hreg.1 i (z i)).2, univLagrangePoly_eval_node hreg.1 i i]
    simp
  have hGd : fderiv ℂ G₁ z v =
      (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i) := by
    rw [(univInterpPoly_deriv_eq hJ g hreg.2 i (z i)).2, univLagrangePoly_eval_node hreg.2 i i]
    simp
  rw [hFz, hGz, hFd, hGd] at hprod0
  simpa [mul_comm] using congrArg star hprod0

/-- Fixed-point criterion for `univSimpStep`: `z ∈ univJointRegLocus I J k` is a fixed point
when `I.card = k`, `J.card = k`, the residual derivatives do not simultaneously vanish at any
`z i`, and `z` satisfies the local pointwise-minimum condition. -/
theorem univSimpStep_isFixedPt_of_localPointwiseMin {k : ℕ} {I J : Finset ℕ}
    {f g : ℂ[X]} {z : Fin k → ℂ} (hI : I.card = k) (hJ : J.card = k)
    (hz : z ∈ univJointRegLocus I J k)
    (hderiv : ∀ i : Fin k,
      (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) ≠ 0 ∨
        (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i) ≠ 0)
    (hmin : ∃ U : Set (Fin k → ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin k,
        ‖(univInterpPoly I z (fun j ↦ f.eval (z j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly J z (fun j ↦ g.eval (z j))).eval (ztilde i)‖ ^ 2 ≤
        ‖(univInterpPoly I z' (fun j ↦ f.eval (z' j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly J z' (fun j ↦ g.eval (z' j))).eval (ztilde i)‖ ^ 2) :
    univSimpStep I J f g z = z := by
  ext i
  have hnum := univSimpStep_numerator_eq_zero_of_localPointwiseMin hI hJ hz hmin i
  have hden := univSimpStep_denom_ne_zero (hderiv i)
  have hmul : (univSimpStep I J f g z i - z i) *
      ((‖(f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i)‖ ^ 2 +
        ‖(g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i)‖ ^ 2 : ℝ) :
        ℂ) = 0 := by
    rw [univSimpStep_apply, sub_sub_cancel_left, neg_mul, div_mul_cancel₀ _ hden, hnum, neg_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden)

/-- Common roots of `f` and `g` satisfy the local pointwise-minimum condition globally. -/
theorem localPointwiseMin_of_common_roots {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    {z : Fin k → ℂ} (hroots : ∀ i : Fin k, f.eval (z i) = 0 ∧ g.eval (z i) = 0) :
    ∀ ztilde z' : Fin k → ℂ, ∀ i : Fin k,
      ‖(univInterpPoly I z (fun j ↦ f.eval (z j))).eval (ztilde i)‖ ^ 2 +
        ‖(univInterpPoly J z (fun j ↦ g.eval (z j))).eval (ztilde i)‖ ^ 2 ≤
      ‖(univInterpPoly I z' (fun j ↦ f.eval (z' j))).eval (ztilde i)‖ ^ 2 +
        ‖(univInterpPoly J z' (fun j ↦ g.eval (z' j))).eval (ztilde i)‖ ^ 2 := by
  intro ztilde z' i
  have hf0 : univInterpPoly I z (fun j ↦ f.eval (z j)) = 0 := by
    simp [univInterpPoly_def, fun j ↦ (hroots j).1]
  have hg0 : univInterpPoly J z (fun j ↦ g.eval (z j)) = 0 := by
    simp [univInterpPoly_def, fun j ↦ (hroots j).2]
  rw [hf0, hg0]
  simp only [Polynomial.eval_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  positivity

/-- Any tuple of common roots of `f` and `g` is a fixed point of `univSimpStep`. -/
theorem univSimpStep_isFixedPt_of_common_roots {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X])
    {z : Fin k → ℂ} (hroots : ∀ i : Fin k, f.eval (z i) = 0 ∧ g.eval (z i) = 0) :
    univSimpStep I J f g z = z := by
  ext i; simp [univSimpStep_apply, (hroots i).1, (hroots i).2]

/-- Joint non-vacuity witness for `univSimpStep_isFixedPt_of_localPointwiseMin` with `k = 2`,
`I = J = Finset.range 2`, distinct nodes `z = ![1, -1]`, nonvanishing residual derivatives, and
nonzero polynomials `f = X ^ 2 - 1` and `g = X ^ 3 - X`. -/
theorem exists_univSimpStep_nonvacuous_fixedPt :
    ∃ (k : ℕ) (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ),
      0 < k ∧ f ≠ 0 ∧ g ≠ 0 ∧ I.card = k ∧ J.card = k ∧ z ∈ univJointRegLocus I J k ∧
        (∀ i : Fin k,
          (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) ≠ 0 ∧
            (g - univInterpPoly J z (fun j ↦ g.eval (z j))).derivative.eval (z i) ≠ 0) ∧
        (∃ U : Set (Fin k → ℂ), IsOpen U ∧ z ∈ U ∧
          ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin k,
            ‖(univInterpPoly I z (fun j ↦ f.eval (z j))).eval (ztilde i)‖ ^ 2 +
              ‖(univInterpPoly J z (fun j ↦ g.eval (z j))).eval (ztilde i)‖ ^ 2 ≤
            ‖(univInterpPoly I z' (fun j ↦ f.eval (z' j))).eval (ztilde i)‖ ^ 2 +
              ‖(univInterpPoly J z' (fun j ↦ g.eval (z' j))).eval (ztilde i)‖ ^ 2) ∧
        univSimpStep I J f g z = z := by
  let I : Finset ℕ := Finset.range 2
  let f : ℂ[X] := Polynomial.X ^ 2 - 1
  let g : ℂ[X] := Polynomial.X ^ 3 - Polynomial.X
  let z : Fin 2 → ℂ := ![1, -1]
  have hf0 : f ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) h; simp [f, Polynomial.coeff_one] at h2
  have hg0 : g ≠ 0 := fun h ↦ by
    have h3 := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h; simp [g, Polynomial.coeff_X] at h3
  have hinj : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [z] at hab ⊢ <;> norm_num at hab
  have hreg : z ∈ univJointRegLocus I I 2 := by
    rw [mem_univJointRegLocus_iff, univRegLocus_eq_injective_of_range]; exact ⟨hinj, hinj⟩
  have hroots : ∀ i : Fin 2, f.eval (z i) = 0 ∧ g.eval (z i) = 0 := fun i ↦ by
    fin_cases i <;> simp [f, g, z]; norm_num
  have hFz0 : univInterpPoly I z (fun j ↦ f.eval (z j)) = 0 := by
    simp [univInterpPoly_def, fun j ↦ (hroots j).1]
  have hGz0 : univInterpPoly I z (fun j ↦ g.eval (z j)) = 0 := by
    simp [univInterpPoly_def, fun j ↦ (hroots j).2]
  have hderiv : ∀ i : Fin 2,
      (f - univInterpPoly I z (fun j ↦ f.eval (z j))).derivative.eval (z i) ≠ 0 ∧
        (g - univInterpPoly I z (fun j ↦ g.eval (z j))).derivative.eval (z i) ≠ 0 := fun i ↦ by
    rw [hFz0, hGz0, sub_zero, sub_zero]; fin_cases i <;> simp [f, g, z]
  have hmin : ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ ztilde ∈ U, ∀ z' ∈ U, ∀ i : Fin 2,
        ‖(univInterpPoly I z (fun j ↦ f.eval (z j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly I z (fun j ↦ g.eval (z j))).eval (ztilde i)‖ ^ 2 ≤
        ‖(univInterpPoly I z' (fun j ↦ f.eval (z' j))).eval (ztilde i)‖ ^ 2 +
          ‖(univInterpPoly I z' (fun j ↦ g.eval (z' j))).eval (ztilde i)‖ ^ 2 :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ z, fun ztilde _ z' _ i ↦
      localPointwiseMin_of_common_roots I I f g hroots ztilde z' i⟩
  refine ⟨2, I, I, f, g, z, by omega, hf0, hg0, by simp [I], by simp [I], hreg, hderiv, hmin, ?_⟩
  exact univSimpStep_isFixedPt_of_localPointwiseMin (by simp [I]) (by simp [I]) hreg
    (fun i ↦ Or.inl (hderiv i).1) hmin

end SimplifiedIteration

end Papers.arxiv_1401_5086
