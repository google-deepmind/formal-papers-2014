module

public import Papers.arxiv_1401_5086.Defs
public import Papers.arxiv_1401_5086.MatrixCalculus

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.Instances.Matrix

/-!
# Multivariate Regular Loci, Generalized Lagrange Interpolation, and Karmarkar–Lakshman Theorem

This module formalizes Section 3 of `arXiv:1401.5086v1`:

1. **Regular loci**: pairwise distinctness of nodes on `multRegLocus` (`multRegLocus_injective`),
   the dimension bound `k ≤ m` (`card_le_of_mem_multRegLocus`), and openness of
   `multRegLocus` and `multJointRegLocus` for continuous basis functions.
2. **Generalized multivariate Lagrange interpolation (Proposition 3.6)**: membership in
   `basisSpan B`, explicit coefficient representation, Kronecker-delta nodal evaluation,
   interpolatory property, Gram quadratic-form norm formula, Pythagorean decomposition, and
   unique minimum-norm characterization via `Matrix.IsLeastSquaresSol` from
   `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`.
3. **Multivariate Karmarkar–Lakshman theorem and Weierstrass map (Theorem 3.7, Definition 3.8,
   Proposition 3.9)**: admissibility in `omegaMult`, vanishing characterization of
   `multWeierstrassMap`, Gram norm identity, minimization equivalence (`IsMinOn`, `IsLeast`,
   and `sInf`), and concrete joint non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-1401.5086».multRegLocus_injective`,
  `Papers.«arxiv-1401.5086».multJointRegLocus_injective`,
  `Papers.«arxiv-1401.5086».card_le_of_mem_multRegLocus`,
  `Papers.«arxiv-1401.5086».isOpen_multRegLocus`,
  `Papers.«arxiv-1401.5086».isOpen_multJointRegLocus`.
- `Papers.«arxiv-1401.5086».multLagrange_eq_basisLinearComb`,
  `Papers.«arxiv-1401.5086».multLagrange_mem_basisSpan`,
  `Papers.«arxiv-1401.5086».multInterp_eq_basisLinearComb`,
  `Papers.«arxiv-1401.5086».multInterp_mem_basisSpan`,
  `Papers.«arxiv-1401.5086».multLagrange_eval_node`,
  `Papers.«arxiv-1401.5086».multInterp_eval_node`,
  `Papers.«arxiv-1401.5086».multInterp_coeffNormSq`,
  `Papers.«arxiv-1401.5086».multInterp_pythagorean`,
  `Papers.«arxiv-1401.5086».multInterp_isMinNorm`,
  `Papers.«arxiv-1401.5086».multInterp_isMinNorm_eq_iff`.
- `Papers.«arxiv-1401.5086».multWeierstrassMap_mem_basisSpan`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_sub_mem_omegaMult`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_eq_zero_iff`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_normSq_eq`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_min_eq`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_isLeast_iff`,
  `Papers.«arxiv-1401.5086».multWeierstrassMap_sInf_eq`.
- `Papers.«arxiv-1401.5086».multivariate_nonvacuity_fin_two`,
  `Papers.«arxiv-1401.5086».multivariate_min_nonvacuity_fin_three`.

## Source correspondence

- `Submitted.tex` §3 (Definition 3.1 `firstanal`, L790–L799; Definition 3.2 `VB`, L816–L839;
  Definition 3.4 `MLagrange`, L844–L852; Proposition 3.6 `MKLProp`, L863–L887; Theorem 3.7
  `MLagTheorem`, L894–L942; Definition 3.8 `multWeiermap`, L945–L963; Proposition 3.9,
  L967–L981).
-/

public section

namespace Papers.arxiv_1401_5086

open Matrix
open scoped ComplexOrder

/-! ### Regular loci, node distinctness, and openness -/

section RegularLoci

/-- Every tuple `z ∈ multRegLocus B k` consists of pairwise distinct points in `ℂ^n`. -/
theorem multRegLocus_injective {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) :
    Function.Injective z := by
  have hrank : (multVandermonde B z).rank = Fintype.card (Fin k) := by
    simpa [mem_multRegLocus_iff] using hz
  have hinj := injective_of_rank_eq_card_rows hrank
  intro i j hij
  refine hinj ?_
  ext r
  simp [multVandermonde_apply, hij]

/-- If `0 < N`, every tuple `z ∈ multJointRegLocus B k` consists of pairwise distinct points. -/
theorem multJointRegLocus_injective {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hN : 0 < N) {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multJointRegLocus B k) :
    Function.Injective z :=
  multRegLocus_injective (mem_multJointRegLocus_iff.mp hz ⟨0, hN⟩)

/-- Full row rank at `z ∈ multRegLocus B k` implies `k ≤ m`. -/
theorem card_le_of_mem_multRegLocus {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) :
    k ≤ m := by
  rw [mem_multRegLocus_iff] at hz
  calc
    k = (multVandermonde B z).rank := hz.symm
    _ ≤ m := Matrix.rank_le_width (multVandermonde B z)

open scoped Matrix.Norms.L2Operator in
/-- When all basis functions `B r` are continuous, `multRegLocus B k` is open in `(ℂ^n)^k`. -/
theorem isOpen_multRegLocus {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ r : Fin m, Continuous (B r)) :
    IsOpen (multRegLocus B k) := by
  have hset : multRegLocus B k =
      (fun z ↦ multVandermonde B z) ⁻¹'
        {A : Matrix (Fin k) (Fin m) ℂ | A.rank = Fintype.card (Fin k)} := by
    ext z
    simp [mem_multRegLocus_iff]
  have hcont_entries :
      Continuous (fun z : Fin k → EuclideanSpace ℂ (Fin n) ↦ fun i j ↦ B j (z i)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hB j).comp (continuous_apply i)
  have hcont : Continuous (fun z : Fin k → EuclideanSpace ℂ (Fin n) ↦ multVandermonde B z) := by
    have hfun : (fun z : Fin k → EuclideanSpace ℂ (Fin n) ↦ multVandermonde B z) =
        fun z ↦ matrixOfCLM (Fin k) (Fin m) (fun i j ↦ B j (z i)) := by
      ext z i j
      simp [multVandermonde_apply, matrixOfCLM_apply]
    rw [hfun]
    exact (matrixOfCLM (Fin k) (Fin m)).continuous.comp hcont_entries
  rw [hset]
  exact isOpen_rank_eq_card_rows.preimage hcont

/-- When all basis functions `B t r` are continuous, `multJointRegLocus B k` is open. -/
theorem isOpen_multJointRegLocus {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, ∀ r : Fin (m t), Continuous (B t r)) :
    IsOpen (multJointRegLocus B k) := by
  have hset : multJointRegLocus B k = ⋂ t : Fin N, multRegLocus (B t) k := by
    ext z
    simp [mem_multJointRegLocus_iff]
  rw [hset]
  exact isOpen_iInter_of_finite fun t ↦ isOpen_multRegLocus (hB t)

end RegularLoci

/-! ### Generalized multivariate Lagrange functions and minimal-norm interpolation -/

section MultivariateLagrange

/-- Explicit `basisLinearComb` representation of `multLagrange B z i`. -/
theorem multLagrange_eq_basisLinearComb {n k m : ℕ}
    (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ) (z : Fin k → EuclideanSpace ℂ (Fin n))
    (i : Fin k) :
    multLagrange B z i = basisLinearComb B (fun r ↦ (multVandermonde B z).pinv r i) := by
  ext x
  simp [multLagrange_apply, basisLinearComb_apply]

/-- Every generalized multivariate Lagrange function lies in `basisSpan B`. -/
theorem multLagrange_mem_basisSpan {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) :
    multLagrange B z i ∈ basisSpan B :=
  mem_basisSpan_iff.mpr ⟨_, multLagrange_eq_basisLinearComb B z i⟩

/-- Explicit `basisLinearComb` representation of `multInterp B z vals` with coefficient vector
`V_B(z)† *ᵥ vals`. -/
theorem multInterp_eq_basisLinearComb {n k m : ℕ}
    (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ) (z : Fin k → EuclideanSpace ℂ (Fin n))
    (vals : Fin k → ℂ) :
    multInterp B z vals = basisLinearComb B ((multVandermonde B z).pinv *ᵥ vals) := by
  ext x
  simp only [multInterp_apply, multLagrange_apply, basisLinearComb_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every generalized multivariate interpolant `multInterp B z vals` lies in `basisSpan B`. -/
theorem multInterp_mem_basisSpan {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (vals : Fin k → ℂ) :
    multInterp B z vals ∈ basisSpan B :=
  mem_basisSpan_iff.mpr ⟨_, multInterp_eq_basisLinearComb B z vals⟩

/-- Kronecker-delta property `L_{B, i}(z, z_j) = δ_{i, j}` on `multRegLocus B k`. -/
theorem multLagrange_eval_node {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k) (i j : Fin k) :
    multLagrange B z i (z j) = if i = j then 1 else 0 := by
  have hrank : (multVandermonde B z).rank = Fintype.card (Fin k) := by
    simpa [mem_multRegLocus_iff] using hz
  have hmul : multVandermonde B z * (multVandermonde B z).pinv = 1 :=
    mul_pinv_eq_one_of_rank_eq_card_rows hrank
  have hij : (multVandermonde B z * (multVandermonde B z).pinv) j i =
      (1 : Matrix (Fin k) (Fin k) ℂ) j i := by
    rw [hmul]
  simp only [Matrix.mul_apply, multVandermonde_apply, Matrix.one_apply] at hij
  rw [multLagrange_apply]
  calc
    ∑ r : Fin m, (multVandermonde B z).pinv r i * B r (z j)
        = ∑ r : Fin m, B r (z j) * (multVandermonde B z).pinv r i :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ = if j = i then 1 else 0 := hij
    _ = if i = j then 1 else 0 := by simp [eq_comm]

/-- Interpolatory condition `multInterp B z vals (z j) = vals j` on `multRegLocus B k`. -/
theorem multInterp_eval_node {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multRegLocus B k)
    (vals : Fin k → ℂ) (j : Fin k) :
    multInterp B z vals (z j) = vals j := by
  rw [multInterp_apply]
  calc
    ∑ i : Fin k, vals i * multLagrange B z i (z j)
        = ∑ i : Fin k, vals i * (if i = j then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [multLagrange_eval_node hz i j]
    _ = vals j := by simp

/-- Gram quadratic-form identity `‖p‖_B^2 = (vals^* M_B(z)⁻¹ vals).re` for the generalized
multivariate interpolant on `multRegLocus B k`. -/
theorem multInterp_coeffNormSq {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : LinearIndependent ℂ B) {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ multRegLocus B k) (vals : Fin k → ℂ) :
    basisCoeffNormSq B (multInterp B z vals) =
      (star vals ⬝ᵥ ((multGram B z)⁻¹ *ᵥ vals)).re := by
  rw [basisCoeffNormSq_eq_of_linearIndependent hB (multInterp_eq_basisLinearComb B z vals)]
  have hrank : (multVandermonde B z).rank = Fintype.card (Fin k) := by
    simpa [mem_multRegLocus_iff] using hz
  rw [sum_norm_sq_pinv_mulVec hrank vals, multGram_eq_mul_conjTranspose]

private theorem toEuclideanLin_multVandermonde_eq {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} {z : Fin k → EuclideanSpace ℂ (Fin n)}
    {c : Fin m → ℂ} {p : EuclideanSpace ℂ (Fin n) → ℂ} {vals : Fin k → ℂ}
    (hp : p = basisLinearComb B c) (hvals : ∀ j : Fin k, p (z j) = vals j) :
    (multVandermonde B z).toEuclideanLin (WithLp.toLp 2 c) = WithLp.toLp 2 vals := by
  apply WithLp.ofLp_injective 2
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, multVandermonde_apply]
  calc
    ∑ r : Fin m, B r (z j) * c r
        = ∑ r : Fin m, c r * B r (z j) := Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ = basisLinearComb B c (z j) := (basisLinearComb_apply B c (z j)).symm
    _ = p (z j) := by rw [← hp]
    _ = vals j := hvals j

private theorem norm_sq_toLp_pinv_eq_coeffNormSq {n k m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (hB : LinearIndependent ℂ B)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (vals : Fin k → ℂ) :
    ‖(multVandermonde B z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ ^ 2 =
      basisCoeffNormSq B (multInterp B z vals) := by
  rw [EuclideanSpace.norm_sq_eq,
    basisCoeffNormSq_eq_of_linearIndependent hB (multInterp_eq_basisLinearComb B z vals)]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Pythagorean decomposition of `basisCoeffNormSq B p` about the minimum-norm interpolant
`multInterp B z vals` for any `p ∈ basisSpan B` matching `vals` at the nodes `z`. -/
theorem multInterp_pythagorean {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : LinearIndependent ℂ B) {z : Fin k → EuclideanSpace ℂ (Fin n)}
    {vals : Fin k → ℂ} {p : EuclideanSpace ℂ (Fin n) → ℂ}
    (hp : p ∈ basisSpan B) (hvals : ∀ j : Fin k, p (z j) = vals j) :
    basisCoeffNormSq B p =
      basisCoeffNormSq B (multInterp B z vals) +
        basisCoeffNormSq B (p - multInterp B z vals) := by
  obtain ⟨c, hc⟩ := mem_basisSpan_iff.mp hp
  have hAx := toEuclideanLin_multVandermonde_eq hc hvals
  have hls : (multVandermonde B z).IsLeastSquaresSol (WithLp.toLp 2 vals) (WithLp.toLp 2 c) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hAx
  have hpyth := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hls
  have hx_sq : ‖WithLp.toLp 2 c‖ ^ 2 = basisCoeffNormSq B p := by
    rw [EuclideanSpace.norm_sq_eq, basisCoeffNormSq_eq_of_linearIndependent hB hc]
  have hdiff_eq : p - multInterp B z vals =
      basisLinearComb B (c - (multVandermonde B z).pinv *ᵥ vals) := by
    ext x
    rw [Pi.sub_apply, hc, multInterp_eq_basisLinearComb]
    simp only [basisLinearComb_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hdiff_sq :
      ‖WithLp.toLp 2 c - (multVandermonde B z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ ^ 2 =
        basisCoeffNormSq B (p - multInterp B z vals) := by
    rw [EuclideanSpace.norm_sq_eq, basisCoeffNormSq_eq_of_linearIndependent hB hdiff_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hx_sq, ← norm_sq_toLp_pinv_eq_coeffNormSq hB z vals, ← hdiff_sq]
  exact hpyth

/-- Minimal-norm property of generalized multivariate Lagrange interpolation: among all
`p ∈ basisSpan B` matching `vals` on `z`, `multInterp B z vals` minimizes
`basisCoeffNormSq B`. -/
theorem multInterp_isMinNorm {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : LinearIndependent ℂ B) {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (_hz : z ∈ multRegLocus B k) {vals : Fin k → ℂ} {p : EuclideanSpace ℂ (Fin n) → ℂ}
    (hp : p ∈ basisSpan B) (hvals : ∀ j : Fin k, p (z j) = vals j) :
    basisCoeffNormSq B (multInterp B z vals) ≤ basisCoeffNormSq B p := by
  obtain ⟨c, hc⟩ := mem_basisSpan_iff.mp hp
  have hAx := toEuclideanLin_multVandermonde_eq hc hvals
  have hls : (multVandermonde B z).IsLeastSquaresSol (WithLp.toLp 2 vals) (WithLp.toLp 2 c) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hAx
  have hle := Matrix.norm_pinv_toEuclideanLin_le hls
  have hsq : ‖(multVandermonde B z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ ^ 2 ≤
      ‖WithLp.toLp 2 c‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hx_sq : ‖WithLp.toLp 2 c‖ ^ 2 = basisCoeffNormSq B p := by
    rw [EuclideanSpace.norm_sq_eq, basisCoeffNormSq_eq_of_linearIndependent hB hc]
  rw [norm_sq_toLp_pinv_eq_coeffNormSq hB z vals, hx_sq] at hsq
  exact hsq

/-- Uniqueness of the minimum-norm interpolant: equality holds in `multInterp_isMinNorm` if and
only if `p = multInterp B z vals`. -/
theorem multInterp_isMinNorm_eq_iff {n k m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : LinearIndependent ℂ B) {z : Fin k → EuclideanSpace ℂ (Fin n)}
    (_hz : z ∈ multRegLocus B k) {vals : Fin k → ℂ} {p : EuclideanSpace ℂ (Fin n) → ℂ}
    (hp : p ∈ basisSpan B) (hvals : ∀ j : Fin k, p (z j) = vals j) :
    basisCoeffNormSq B p = basisCoeffNormSq B (multInterp B z vals) ↔
      p = multInterp B z vals := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨c, hc⟩ := mem_basisSpan_iff.mp hp
  have hAx := toEuclideanLin_multVandermonde_eq hc hvals
  have hls : (multVandermonde B z).IsLeastSquaresSol (WithLp.toLp 2 vals) (WithLp.toLp 2 c) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hAx
  have hx_sq : ‖WithLp.toLp 2 c‖ ^ 2 = basisCoeffNormSq B p := by
    rw [EuclideanSpace.norm_sq_eq, basisCoeffNormSq_eq_of_linearIndependent hB hc]
  have hnorm_sq :
      ‖WithLp.toLp 2 c‖ ^ 2 =
        ‖(multVandermonde B z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ ^ 2 := by
    rw [hx_sq, norm_sq_toLp_pinv_eq_coeffNormSq hB z vals, heq]
  have hnorm_eq :
      ‖WithLp.toLp 2 c‖ =
        ‖(multVandermonde B z).pinv.toEuclideanLin (WithLp.toLp 2 vals)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  have hx_eq := (Matrix.norm_eq_norm_pinv_iff_eq hls).mp hnorm_eq
  have hc_eq : c = (multVandermonde B z).pinv *ᵥ vals := by
    have hof := congrArg WithLp.ofLp hx_eq
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hof
  rw [hc, hc_eq, multInterp_eq_basisLinearComb]

end MultivariateLagrange

/-! ### Multivariate Karmarkar–Lakshman Theorem and Generalized Weierstrass Map -/

section MultivariateWeierstrass

/-- Each component `multWeierstrassMap B f z t` lies in `basisSpan (B t)`. -/
theorem multWeierstrassMap_mem_basisSpan {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (t : Fin N) :
    multWeierstrassMap B f z t ∈ basisSpan (B t) := by
  rw [multWeierstrassMap_apply]
  exact multInterp_mem_basisSpan (B t) z (fun i ↦ f t (z i))

/-- For `z ∈ multJointRegLocus B k`, the shifted system `f - W_B(z)` belongs to
`omegaMult B k f`. -/
theorem multWeierstrassMap_sub_mem_omegaMult {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multJointRegLocus B k) :
    (fun t x ↦ f t x - multWeierstrassMap B f z t x) ∈ omegaMult B k f := by
  rw [mem_omegaMult_iff]
  refine ⟨fun t ↦ ?_, z, hz, fun t i ↦ ?_⟩
  · have hsub : f t - (fun x ↦ f t x - multWeierstrassMap B f z t x) =
        multWeierstrassMap B f z t := by
      ext x
      simp
    rw [hsub]
    exact multWeierstrassMap_mem_basisSpan B f z t
  · rw [multWeierstrassMap_apply, multInterp_eval_node (mem_multJointRegLocus_iff.mp hz t),
      sub_self]

/-- On `multJointRegLocus B k`, `multWeierstrassMap B f z = 0` if and only if `z` is a tuple
of common roots of `f`. -/
theorem multWeierstrassMap_eq_zero_iff {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    {f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multJointRegLocus B k) :
    multWeierstrassMap B f z = 0 ↔ ∀ t : Fin N, ∀ i : Fin k, f t (z i) = 0 := by
  constructor
  · intro h t i
    have ht : multWeierstrassMap B f z t (z i) = 0 := by
      have h0 := congrFun h t
      exact congrFun h0 (z i)
    rw [multWeierstrassMap_apply, multInterp_eval_node (mem_multJointRegLocus_iff.mp hz t)] at ht
    exact ht
  · intro h
    ext t x
    rw [Pi.zero_apply, Pi.zero_apply, multWeierstrassMap_apply, multInterp_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h t i, zero_mul]

/-- Explicit Gram-inverse norm formula for `multWeierstrassMap B f z` on
`multJointRegLocus B k`. -/
theorem multWeierstrassMap_normSq_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    {z : Fin k → EuclideanSpace ℂ (Fin n)} (hz : z ∈ multJointRegLocus B k) :
    multPerturbNormSq B (multWeierstrassMap B f z) =
      ∑ t : Fin N,
        (star (fun i ↦ f t (z i)) ⬝ᵥ ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re := by
  rw [multPerturbNormSq_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [multWeierstrassMap_apply]
  exact multInterp_coeffNormSq (hB t) (mem_multJointRegLocus_iff.mp hz t) (fun i ↦ f t (z i))

private theorem multPerturbNormSq_le_of_mem_omegaMult {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    {f ftilde : Fin N → EuclideanSpace ℂ (Fin n) → ℂ}
    (hft : ftilde ∈ omegaMult B k f) :
    ∃ z ∈ multJointRegLocus B k,
      multPerturbNormSq B (multWeierstrassMap B f z) ≤
        multPerturbNormSq B (fun t x ↦ f t x - ftilde t x) := by
  rcases (mem_omegaMult_iff.mp hft) with ⟨hspan, z, hz, hzero⟩
  refine ⟨z, hz, ?_⟩
  rw [multPerturbNormSq_def, multPerturbNormSq_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [multWeierstrassMap_apply]
  exact multInterp_isMinNorm (hB t) (mem_multJointRegLocus_iff.mp hz t) (hspan t)
    fun j ↦ by simp [hzero t j]

/-- Multivariate Karmarkar–Lakshman theorem: if `ζ ∈ multJointRegLocus B k` minimizes the Gram
quadratic-form sum over `multJointRegLocus B k`, then `f - W_B(ζ)` belongs to `omegaMult B k f`
and minimizes the perturbation norm squared over `omegaMult B k f`, attaining the same minimal
value. -/
theorem multWeierstrassMap_min_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ)
    {ζ : Fin k → EuclideanSpace ℂ (Fin n)} (hζ_mem : ζ ∈ multJointRegLocus B k)
    (hζ_min : IsMinOn
      (fun z ↦ ∑ t : Fin N,
        (star (fun i ↦ f t (z i)) ⬝ᵥ
          ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re)
      (multJointRegLocus B k) ζ) :
    (fun t x ↦ f t x - multWeierstrassMap B f ζ t x) ∈ omegaMult B k f ∧
      IsMinOn (fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x))
        (omegaMult B k f) (fun t x ↦ f t x - multWeierstrassMap B f ζ t x) ∧
      multPerturbNormSq B (multWeierstrassMap B f ζ) =
        ∑ t : Fin N,
          (star (fun i ↦ f t (ζ i)) ⬝ᵥ
            ((multGram (B t) ζ)⁻¹ *ᵥ (fun i ↦ f t (ζ i)))).re := by
  have hmem := multWeierstrassMap_sub_mem_omegaMult f hζ_mem
  have hval := multWeierstrassMap_normSq_eq hB f hζ_mem
  refine ⟨hmem, fun ftilde hft ↦ ?_, hval⟩
  obtain ⟨z, hz, hz_le⟩ := multPerturbNormSq_le_of_mem_omegaMult hB hft
  have hsub : (fun t x ↦ f t x - (f t x - multWeierstrassMap B f ζ t x)) =
      multWeierstrassMap B f ζ := by
    ext t x
    simp
  dsimp only
  rw [hsub, hval]
  calc
    ∑ t : Fin N,
        (star (fun i ↦ f t (ζ i)) ⬝ᵥ ((multGram (B t) ζ)⁻¹ *ᵥ (fun i ↦ f t (ζ i)))).re
        ≤ ∑ t : Fin N,
            (star (fun i ↦ f t (z i)) ⬝ᵥ ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re :=
      hζ_min hz
    _ = multPerturbNormSq B (multWeierstrassMap B f z) :=
      (multWeierstrassMap_normSq_eq hB f hz).symm
    _ ≤ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x) := hz_le

private theorem multWeierstrassMap_image_subset_omegaMult_image {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    (fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) '' multJointRegLocus B k ⊆
      (fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) '' omegaMult B k f := by
  rintro r ⟨z, hz, rfl⟩
  refine ⟨fun t x ↦ f t x - multWeierstrassMap B f z t x,
    multWeierstrassMap_sub_mem_omegaMult f hz, ?_⟩
  have hsub : (fun t x ↦ f t x - (f t x - multWeierstrassMap B f z t x)) =
      multWeierstrassMap B f z := by
    ext t x
    simp
  dsimp only
  rw [hsub]

private theorem bddBelow_multWeierstrassMap_image {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    BddBelow ((fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) ''
      multJointRegLocus B k) := by
  refine ⟨0, ?_⟩
  rintro r ⟨z, _, rfl⟩
  dsimp only
  rw [multPerturbNormSq_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [multWeierstrassMap_apply,
    basisCoeffNormSq_eq_of_linearIndependent (hB t) (multInterp_eq_basisLinearComb (B t) z _)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem bddBelow_omegaMult_image {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    BddBelow ((fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) ''
      omegaMult B k f) := by
  refine ⟨0, ?_⟩
  rintro r ⟨ftilde, hft, rfl⟩
  dsimp only
  rw [multPerturbNormSq_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  obtain ⟨c, hc⟩ := mem_basisSpan_iff.mp ((mem_omegaMult_iff.mp hft).1 t)
  have hc' : (fun x ↦ f t x - ftilde t x) = basisLinearComb (B t) c := hc
  rw [basisCoeffNormSq_eq_of_linearIndependent (hB t) hc']
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equivalence of `IsLeast` between minimizing `‖W_B(z)‖^2` on `multJointRegLocus B k` and
minimizing the perturbation norm squared on `omegaMult B k f`. -/
theorem multWeierstrassMap_isLeast_iff {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (r : ℝ) :
    IsLeast ((fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) ''
        multJointRegLocus B k) r ↔
      IsLeast ((fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) ''
        omegaMult B k f) r := by
  have hsub := multWeierstrassMap_image_subset_omegaMult_image (k := k) B f
  constructor
  · rintro ⟨hr, hlb⟩
    refine ⟨hsub hr, ?_⟩
    rintro s ⟨ftilde, hft, rfl⟩
    obtain ⟨z, hz, hz_le⟩ := multPerturbNormSq_le_of_mem_omegaMult hB hft
    exact (hlb ⟨z, hz, rfl⟩).trans hz_le
  · rintro ⟨⟨ftilde, hft, rfl⟩, hlb⟩
    obtain ⟨z, hz, hz_le⟩ := multPerturbNormSq_le_of_mem_omegaMult hB hft
    have hz_mem : multPerturbNormSq B (multWeierstrassMap B f z) ∈
        (fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) '' multJointRegLocus B k :=
      ⟨z, hz, rfl⟩
    have hle_z : multPerturbNormSq B (fun t x ↦ f t x - ftilde t x) ≤
        multPerturbNormSq B (multWeierstrassMap B f z) :=
      hlb (hsub hz_mem)
    have heq : multPerturbNormSq B (multWeierstrassMap B f z) =
        multPerturbNormSq B (fun t x ↦ f t x - ftilde t x) :=
      le_antisymm hz_le hle_z
    refine ⟨⟨z, hz, heq⟩, fun s hs ↦ hlb (hsub hs)⟩

/-- Equality of infima `inf_{z ∈ R_B} ‖W_B(z)‖^2 = inf_{f̃ ∈ Ω_{B,k}(f)} ‖f - f̃‖^2`. -/
theorem multWeierstrassMap_sInf_eq {N n k : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ}
    (hB : ∀ t : Fin N, LinearIndependent ℂ (B t))
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    sInf ((fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) ''
        multJointRegLocus B k) =
      sInf ((fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) ''
        omegaMult B k f) := by
  by_cases hne : (multJointRegLocus B k).Nonempty
  · have hne₁ : ((fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) ''
        multJointRegLocus B k).Nonempty := hne.image _
    have hne₂ : ((fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) ''
        omegaMult B k f).Nonempty :=
      hne₁.mono (multWeierstrassMap_image_subset_omegaMult_image (k := k) B f)
    refine le_antisymm ?_ ?_
    · refine le_csInf hne₂ ?_
      rintro s ⟨ftilde, hft, rfl⟩
      obtain ⟨z, hz, hz_le⟩ := multPerturbNormSq_le_of_mem_omegaMult hB hft
      exact (csInf_le (bddBelow_multWeierstrassMap_image hB f) ⟨z, hz, rfl⟩).trans hz_le
    · exact csInf_le_csInf (bddBelow_omegaMult_image hB f) hne₁
        (multWeierstrassMap_image_subset_omegaMult_image (k := k) B f)
  · have hempty₁ : (fun z ↦ multPerturbNormSq B (multWeierstrassMap B f z)) ''
        multJointRegLocus B k = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz _
      exact hne ⟨z, hz⟩
    have hempty₂ : (fun ftilde ↦ multPerturbNormSq B (fun t x ↦ f t x - ftilde t x)) ''
        omegaMult B k f = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ftilde hft _
      obtain ⟨_, z, hz, _⟩ := mem_omegaMult_iff.mp hft
      exact hne ⟨z, hz⟩
    rw [hempty₁, hempty₂]

end MultivariateWeierstrass

/-! ### Joint non-vacuity witnesses -/

section NonVacuity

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

private theorem isEntireOn_coord_sq (n : ℕ) (j : Fin n) :
    IsEntireOn n (fun x : EuclideanSpace ℂ (Fin n) ↦ (x j) ^ 2) := by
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
  let mulBilin : ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun a ↦
          { toFun := fun b ↦ a * b
            map_add' := fun _ _ ↦ mul_add _ _ _
            map_smul' := fun c b ↦ by simp [smul_eq_mul, mul_left_comm] }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ add_mul a₁ a₂ b
        map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by simp [smul_eq_mul, mul_assoc] }
      1
      fun a b ↦ by
        change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
        rw [one_mul, norm_mul]
  have hprod : AnalyticOnNhd ℂ (fun x : EuclideanSpace ℂ (Fin n) ↦ (L x, L x)) Set.univ :=
    (L.analyticOnNhd Set.univ).prod (L.analyticOnNhd Set.univ)
  have hmul : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ mulBilin p.1 p.2) Set.univ :=
    mulBilin.analyticOnNhd_bilinear Set.univ
  have hfun : (fun x : EuclideanSpace ℂ (Fin n) ↦ mulBilin (L x) (L x)) =
      fun x ↦ (x j) ^ 2 := by
    ext x
    change L x * L x = (x j) ^ 2
    rw [sq]
    rfl
  rw [← hfun]
  exact hmul.comp hprod (Set.mapsTo_univ _ _)

private theorem isEntireOn_add {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsEntireOn n f) (hg : IsEntireOn n g) :
    IsEntireOn n (fun x ↦ f x + g x) := by
  rw [isEntireOn_iff] at hf hg ⊢
  exact hf.add hg

private theorem isEntireOn_sub {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsEntireOn n f) (hg : IsEntireOn n g) :
    IsEntireOn n (fun x ↦ f x - g x) := by
  rw [isEntireOn_iff] at hf hg ⊢
  exact hf.sub hg

/-- Joint non-vacuity witness for `N = 2, n = 1, k = 2` (`N > n`): entire basis families
`B 0 = {1, x₀}`, `B 1 = {1, x₀^2}`, an entire inconsistent system `f`, and a node tuple
`z ∈ multJointRegLocus B 2` with `multWeierstrassMap B f z ≠ 0` and
`(omegaMult B 2 f).Nonempty`. -/
theorem multivariate_nonvacuity_fin_two :
    ∃ (B : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ)
      (f : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ)
      (z : Fin 2 → EuclideanSpace ℂ (Fin 1)),
      1 < 2 ∧
      (∀ t r, IsEntireOn 1 (B t r)) ∧
      (∀ t, IsEntireOn 1 (f t)) ∧
      (∀ t, LinearIndependent ℂ (B t)) ∧
      z ∈ multJointRegLocus B 2 ∧
      (omegaMult B 2 f).Nonempty ∧
      multWeierstrassMap B f z ≠ 0 := by
  let B : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun t r x ↦
    if r = 0 then 1 else if t = 0 then x 0 else (x 0) ^ 2
  let f : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun t x ↦
    if t = 0 then (x 0) ^ 2 else x 0 - 1
  let z0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℂ))
  let z1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let z : Fin 2 → EuclideanSpace ℂ (Fin 1) := ![z0, z1]
  have hz_mem : z ∈ multJointRegLocus B 2 := by
    refine mem_multJointRegLocus_iff.mpr fun t ↦ ?_
    rw [mem_multRegLocus_iff]
    refine Matrix.rank_of_det_ne_zero ?_
    rw [Matrix.det_fin_two]
    fin_cases t <;> simp [B, z, z0, z1, multVandermonde_apply]
  refine ⟨B, f, z, Nat.one_lt_two, ?_, ?_, ?_, hz_mem,
    ⟨_, multWeierstrassMap_sub_mem_omegaMult f hz_mem⟩, ?_⟩
  · intro t r
    fin_cases t <;> fin_cases r
    · exact isEntireOn_const 1 1
    · simpa [B] using isEntireOn_coord 1 0
    · exact isEntireOn_const 1 1
    · simpa [B] using isEntireOn_coord_sq 1 0
  · intro t
    fin_cases t
    · simpa [f] using isEntireOn_coord_sq 1 0
    · simpa [f] using isEntireOn_sub (isEntireOn_coord 1 0) (isEntireOn_const 1 1)
  · intro t
    refine Fintype.linearIndependent_iff.mpr fun c hc r ↦ ?_
    have h0 : c 0 = 0 := by
      have hz0 := congrFun hc z0
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hz0
      simpa [B, z0] using hz0
    have h1 : c 1 = 0 := by
      have hz1 := congrFun hc z1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hz1
      simpa [B, z1, h0] using hz1
    fin_cases r
    · exact h0
    · exact h1
  · intro hzero
    have hval := (multWeierstrassMap_eq_zero_iff hz_mem).mp hzero 1 0
    simp [f, z, z0] at hval

/-- Joint non-vacuity witness for `multWeierstrassMap_min_eq` on `N = 3, n = 2, k = 1`
(`N > n`): constant bases `B t 0 x = 1`, entire affine functions `f = (x₀, x₁, x₀ + x₁ - 1)`,
and global minimizer `ζ = ![(1/3, 1/3)]` attaining minimal perturbation norm squared `1 / 3`. -/
theorem multivariate_min_nonvacuity_fin_three :
    ∃ (B : ∀ _ : Fin 3, Fin 1 → EuclideanSpace ℂ (Fin 2) → ℂ)
      (f : Fin 3 → EuclideanSpace ℂ (Fin 2) → ℂ)
      (ζ : Fin 1 → EuclideanSpace ℂ (Fin 2)),
      2 < 3 ∧
      (∀ t r, IsEntireOn 2 (B t r)) ∧
      (∀ t, IsEntireOn 2 (f t)) ∧
      (∀ t, LinearIndependent ℂ (B t)) ∧
      ζ ∈ multJointRegLocus B 1 ∧
      IsMinOn
        (fun z ↦ ∑ t : Fin 3,
          (star (fun i ↦ f t (z i)) ⬝ᵥ
            ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re)
        (multJointRegLocus B 1) ζ ∧
      multPerturbNormSq B (multWeierstrassMap B f ζ) = 1 / 3 := by
  let B : ∀ _ : Fin 3, Fin 1 → EuclideanSpace ℂ (Fin 2) → ℂ := fun _ _ _ ↦ 1
  let f : Fin 3 → EuclideanSpace ℂ (Fin 2) → ℂ := fun t x ↦
    match t with
    | 0 => x 0
    | 1 => x 1
    | 2 => x 0 + x 1 - 1
  let ζ0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((1 : ℂ) / 3), ((1 : ℂ) / 3)]
  let ζ : Fin 1 → EuclideanSpace ℂ (Fin 2) := ![ζ0]
  have hB_ent : ∀ t r, IsEntireOn 2 (B t r) := fun _ _ ↦ isEntireOn_const 2 1
  have hf_ent : ∀ t, IsEntireOn 2 (f t) := fun t ↦ by
    fin_cases t
    · exact isEntireOn_coord 2 0
    · exact isEntireOn_coord 2 1
    · exact isEntireOn_sub (isEntireOn_add (isEntireOn_coord 2 0) (isEntireOn_coord 2 1))
        (isEntireOn_const 2 1)
  have hB_li : ∀ t, LinearIndependent ℂ (B t) := fun t ↦
    Fintype.linearIndependent_iff.mpr fun c hc r ↦ by
      fin_cases r
      have h0 := congrFun hc ζ0
      simpa [B] using h0
  have hreg : ∀ z : Fin 1 → EuclideanSpace ℂ (Fin 2), z ∈ multJointRegLocus B 1 := fun z ↦
    mem_multJointRegLocus_iff.mpr fun t ↦ by
      rw [mem_multRegLocus_iff]
      refine Matrix.rank_of_det_ne_zero ?_
      simp [B, multVandermonde_apply]
  have hgram : ∀ t (z : Fin 1 → EuclideanSpace ℂ (Fin 2)), multGram (B t) z = 1 := fun t z ↦ by
    ext i j
    fin_cases i
    fin_cases j
    simp [B, multGram_apply]
  have hobj : ∀ z : Fin 1 → EuclideanSpace ℂ (Fin 2),
      (∑ t : Fin 3,
        (star (fun i ↦ f t (z i)) ⬝ᵥ
          ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re) =
        Complex.normSq (z 0 0) + Complex.normSq (z 0 1) +
          Complex.normSq (z 0 0 + z 0 1 - 1) := fun z ↦ by
    simp only [hgram, inv_one, Matrix.one_mulVec, Fin.sum_univ_three, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.star_apply,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [f, Complex.normSq_apply]
    ring
  have hmin : IsMinOn
      (fun z ↦ ∑ t : Fin 3,
        (star (fun i ↦ f t (z i)) ⬝ᵥ
          ((multGram (B t) z)⁻¹ *ᵥ (fun i ↦ f t (z i)))).re)
      (multJointRegLocus B 1) ζ := by
    intro z _
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [hobj ζ, hobj z]
    have hζ0 : ζ 0 0 = (1 : ℂ) / 3 := by simp [ζ, ζ0]
    have hζ1 : ζ 0 1 = (1 : ℂ) / 3 := by simp [ζ, ζ0]
    rw [hζ0, hζ1]
    have hvalζ : Complex.normSq ((1 : ℂ) / 3) + Complex.normSq ((1 : ℂ) / 3) +
        Complex.normSq ((1 : ℂ) / 3 + (1 : ℂ) / 3 - 1) = (1 : ℝ) / 3 := by
      simp only [Complex.normSq_apply]
      norm_num
    rw [hvalζ]
    set a := z 0 0
    set b := z 0 1
    have hid : Complex.normSq a + Complex.normSq b + Complex.normSq (a + b - 1) - 1 / 3 =
        Complex.normSq (a - 1 / 3) + Complex.normSq (b - 1 / 3) +
          Complex.normSq (a + b - 2 / 3) := by
      simp [Complex.normSq_apply]
      ring
    linarith [Complex.normSq_nonneg (a - 1 / 3), Complex.normSq_nonneg (b - 1 / 3),
      Complex.normSq_nonneg (a + b - 2 / 3)]
  have hnorm : multPerturbNormSq B (multWeierstrassMap B f ζ) = 1 / 3 := by
    rw [multWeierstrassMap_normSq_eq hB_li f (hreg ζ), hobj ζ]
    have hζ0 : ζ 0 0 = (1 : ℂ) / 3 := by simp [ζ, ζ0]
    have hζ1 : ζ 0 1 = (1 : ℂ) / 3 := by simp [ζ, ζ0]
    rw [hζ0, hζ1]
    simp only [Complex.normSq_apply]
    norm_num
  exact ⟨B, f, ζ, by norm_num, hB_ent, hf_ent, hB_li, hreg ζ, hmin, hnorm⟩

end NonVacuity

end Papers.arxiv_1401_5086
