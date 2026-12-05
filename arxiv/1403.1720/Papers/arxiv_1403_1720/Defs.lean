module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murat Kirişci, "The sequence space bv and
   some applications", arXiv:1403.1720, https://arxiv.org/abs/1403.1720. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BoundedVariation
public import PaperLib.Analysis.SequenceSpace.MatrixClass

/-!
# Shared Definitions for `arxiv-1403.1720` (`bv`, `bv(C)`, `bv(G)`, `bv(R)`)

This module defines the paper-local predicates, dual spaces, and matrix domain carriers for Murat
Kirişci's *The Sequence Space `bv` and Some Applications* (`arXiv:1403.1720`), built directly on
canonical `PaperLib.Analysis.SequenceSpace` and `Mathlib` types (`lp`, `C₀(ℕ, 𝕜)`,
`ConvergentSeq`, `MatrixDomain`, `IsBKSpace`, `IsFrechetSequenceSpace`):

* Bounded series `MemBSSeq` ($bs$) and Köthe–Toeplitz duals `alphaDual` ($X^\alpha$) and
  `gammaDual` ($X^\gamma$) alongside `SequenceSpace.betaDual` ($X^\beta$).
* Generalized weighted mean matrix `weightedMeanMatrix` ($G(u, v)$), composite difference
  triangle `gammaMatrix` ($\Gamma = \Delta G(u, v)$), explicit inverse `gammaInvMatrix`
  ($\Gamma^{-1}$), and Banach BK-space `BvGSeq` ($bv(G)$).
* Riesz mean matrix `rieszMatrix` ($R^q$), $\Sigma = \Delta R^q$, $\Sigma^{-1}$, and `BvRSeq`
  ($bv(R)$) specialized from `BvGSeq`.
* Cesàro mean matrix `cesaroMatrix` ($C_1$), $\Phi = \Delta C_1$, $\Phi^{-1}$, and `BvCSeq`
  ($bv(C)$) specialized from `BvRSeq`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_1403_1720

open SequenceSpace

/-! ### Section 1: Bounded Series `bs`, Multipliers, and `α`/`γ`-Duals -/

section DualDefinitions

variable {𝕜 : Type*}

/-- Membership in `bs`: sequences whose partial sums are norm-bounded. -/
def MemBSSeq [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → 𝕜) : Prop :=
  BddAbove (Set.range fun n ↦ ‖∑ k ∈ Finset.range (n + 1), x k‖)

theorem memBSSeq_def [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → 𝕜) :
    MemBSSeq x ↔ BddAbove (Set.range fun n ↦ ‖∑ k ∈ Finset.range (n + 1), x k‖) :=
  Iff.rfl

/-- `x ∈ bs` if and only if its partial sums belong to `ℓ_∞`. -/
theorem memBSSeq_iff_memLInftySeq_sumTriangleMatrix [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    [Norm 𝕜] (x : ℕ → 𝕜) :
    MemBSSeq x ↔ MemLInftySeq (matrixTransform sumTriangleMatrix x) := by
  simp only [memBSSeq_def, memLInftySeq_def, matrixTransform_sumTriangleMatrix_apply]

/-- The `bs`-norm `‖x‖_{bs} = sup_n ‖∑_{k=0}^n x_k‖` (defaulting to `0` if unbounded). -/
noncomputable def bsNorm [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → 𝕜) : ℝ :=
  sSup (Set.range fun n ↦ ‖∑ k ∈ Finset.range (n + 1), x k‖)

theorem bsNorm_def [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → 𝕜) :
    bsNorm x = sSup (Set.range fun n ↦ ‖∑ k ∈ Finset.range (n + 1), x k‖) := (rfl)

theorem bsNorm_nonneg [SeminormedAddCommGroup 𝕜] (x : ℕ → 𝕜) : 0 ≤ bsNorm x :=
  Real.sSup_nonneg <| Set.forall_mem_range.2 fun n ↦ norm_nonneg (∑ k ∈ Finset.range (n + 1), x k)

theorem norm_partialSum_le_bsNorm [AddCommMonoid 𝕜] [Norm 𝕜] {x : ℕ → 𝕜} (hx : MemBSSeq x)
    (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), x k‖ ≤ bsNorm x :=
  le_csSup hx ⟨n, rfl⟩

/-- Every `cs` sequence belongs to `bs` (`cs ⊆ bs`). -/
theorem memBSSeq_of_memCSSeq [SeminormedAddCommGroup 𝕜] {x : ℕ → 𝕜} (hx : MemCSSeq x) :
    MemBSSeq x := by
  obtain ⟨_, hs⟩ := (memCSSeq_def x).1 hx
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hs)
  exact ⟨M, Set.forall_mem_range.2 fun n ↦ hM _ ⟨n, rfl⟩⟩

/-- Every `bs` sequence is bounded (`bs ⊆ ℓ_∞`). -/
theorem MemBSSeq.memLInftySeq [NormedAddCommGroup 𝕜] {x : ℕ → 𝕜} (hx : MemBSSeq x) :
    MemLInftySeq x := by
  obtain ⟨M, hM⟩ := (memBSSeq_def x).1 hx
  refine (memLInftySeq_def x).2 ⟨2 * M, Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  cases n with
  | zero =>
    have h0 : ‖x 0‖ ≤ M := by simpa using hM ⟨0, rfl⟩
    linarith
  | succ m =>
    have h1 := hM ⟨m + 1, rfl⟩
    have h2 := hM ⟨m, rfl⟩
    have hsub : x (m + 1) =
        (∑ k ∈ Finset.range (m + 2), x k) - ∑ k ∈ Finset.range (m + 1), x k := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)

/-- `bs` is closed under pointwise addition. -/
theorem MemBSSeq.add [SeminormedAddCommGroup 𝕜] {x y : ℕ → 𝕜}
    (hx : MemBSSeq x) (hy : MemBSSeq y) : MemBSSeq (x + y) := by
  obtain ⟨Mx, hMx⟩ := (memBSSeq_def x).1 hx
  obtain ⟨My, hMy⟩ := (memBSSeq_def y).1 hy
  refine (memBSSeq_def _).2 ⟨Mx + My, Set.forall_mem_range.2 fun n ↦ ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (hMx ⟨n, rfl⟩) (hMy ⟨n, rfl⟩))

/-- `bs` is closed under scalar multiplication. -/
theorem MemBSSeq.smul [NormedField 𝕜] (c : 𝕜) {x : ℕ → 𝕜} (hx : MemBSSeq x) :
    MemBSSeq (c • x) := by
  obtain ⟨M, hM⟩ := (memBSSeq_def x).1 hx
  refine (memBSSeq_def _).2 ⟨‖c‖ * M, Set.forall_mem_range.2 fun n ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (norm_nonneg c)

/-- The constant-one sequence `e` does not belong to `bs`. -/
theorem not_memBSSeq_constOneSeq [RCLike 𝕜] : ¬ MemBSSeq (constOneSeq : ℕ → 𝕜) := by
  intro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hle : ‖∑ k ∈ Finset.range (N + 1), (constOneSeq : ℕ → 𝕜) k‖ ≤ M := hM ⟨N, rfl⟩
  have hsum : ∑ k ∈ Finset.range (N + 1), (constOneSeq : ℕ → 𝕜) k = ((N + 1 : ℕ) : 𝕜) := by
    simp
  rw [hsum, norm_natCast] at hle
  push_cast at hle
  linarith

/-- The alternating sequence `n ↦ (-1)^n` belongs to `bs`. -/
theorem memBSSeq_altOne [NormedRing 𝕜] : MemBSSeq (fun n : ℕ ↦ (-1 : 𝕜) ^ n) := by
  refine (memBSSeq_def _).2 ⟨‖(1 : 𝕜)‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : 𝕜) ^ k = if Even n then 1 else 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : Even m
      · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        have hpow : (-1 : 𝕜) ^ (m + 1) = -1 := by rw [pow_succ, hm.neg_one_pow, one_mul]
        simp [hm, hodd, hpow]
      · have hev : Even (m + 1) := Nat.even_add_one.2 hm
        have hpow : (-1 : 𝕜) ^ (m + 1) = 1 := hev.neg_one_pow
        simp [hm, hev, hpow]
  rw [hsum]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg (1 : 𝕜)

/-- Coordinatewise quotient multiplier set `z⁻¹ * X = {a | a * z ∈ X}`. -/
def seqDivSet [Mul 𝕜] (z : ℕ → 𝕜) (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {a | (fun k ↦ a k * z k) ∈ X}

@[simp]
theorem mem_seqDivSet_iff [Mul 𝕜] {z : ℕ → 𝕜} {X : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ seqDivSet z X ↔ (fun k ↦ a k * z k) ∈ X := Iff.rfl

/-- General sequence multiplier `M(X, Y) = ⋂ x ∈ X, x⁻¹ * Y`. -/
def multiplierSet [Mul 𝕜] (X Y : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {a | ∀ x ∈ X, (fun k ↦ a k * x k) ∈ Y}

theorem multiplierSet_def [Mul 𝕜] (X Y : Set (ℕ → 𝕜)) :
    multiplierSet X Y = {a | ∀ x ∈ X, (fun k ↦ a k * x k) ∈ Y} := (rfl)

@[simp]
theorem mem_multiplierSet_iff [Mul 𝕜] {X Y : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ multiplierSet X Y ↔ ∀ x ∈ X, (fun k ↦ a k * x k) ∈ Y := Iff.rfl

theorem multiplierSet_eq_biInter [Mul 𝕜] (X Y : Set (ℕ → 𝕜)) :
    multiplierSet X Y = ⋂ x ∈ X, seqDivSet x Y := by
  ext a; simp

/-- The `α`-dual (Köthe–Toeplitz dual) `X^α = M(X, ℓ₁)`. -/
def alphaDual [Mul 𝕜] [Norm 𝕜] (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  multiplierSet X {y | MemL1Seq y}

theorem alphaDual_def [Mul 𝕜] [Norm 𝕜] (X : Set (ℕ → 𝕜)) :
    alphaDual X = {a | ∀ x ∈ X, MemL1Seq fun k ↦ a k * x k} := (rfl)

@[simp]
theorem mem_alphaDual_iff [Mul 𝕜] [Norm 𝕜] {X : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ alphaDual X ↔ ∀ x ∈ X, MemL1Seq fun k ↦ a k * x k := Iff.rfl

theorem alphaDual_antitone [Mul 𝕜] [Norm 𝕜] : Antitone (alphaDual (𝕜 := 𝕜)) :=
  fun _ _ h _ ha x hx ↦ ha x (h hx)

/-- `SequenceSpace.betaDual` coincides with `multiplierSet X {y | MemCSSeq y}`. -/
theorem betaDual_eq_multiplierSet [Semiring 𝕜] [TopologicalSpace 𝕜] (X : Set (ℕ → 𝕜)) :
    betaDual X = multiplierSet X {y | MemCSSeq y} := by
  ext a
  simp [mem_betaDual_iff]

/-- Every element of `X^α` belongs to `X^β` (`X^α ⊆ X^β`). -/
theorem alphaDual_subset_betaDual [NormedRing 𝕜] [CompleteSpace 𝕜] (X : Set (ℕ → 𝕜)) :
    alphaDual X ⊆ betaDual X :=
  fun _ ha ↦ mem_betaDual_iff.2 fun x hx ↦ (ha x hx).memCSSeq

/-- The `γ`-dual `X^γ = M(X, bs)`. -/
def gammaDual [AddCommMonoid 𝕜] [Mul 𝕜] [Norm 𝕜] (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  multiplierSet X {y | MemBSSeq y}

theorem gammaDual_def [AddCommMonoid 𝕜] [Mul 𝕜] [Norm 𝕜] (X : Set (ℕ → 𝕜)) :
    gammaDual X = {a | ∀ x ∈ X, MemBSSeq fun k ↦ a k * x k} := (rfl)

@[simp]
theorem mem_gammaDual_iff [AddCommMonoid 𝕜] [Mul 𝕜] [Norm 𝕜]
    {X : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ gammaDual X ↔ ∀ x ∈ X, MemBSSeq fun k ↦ a k * x k := Iff.rfl

theorem gammaDual_antitone [AddCommMonoid 𝕜] [Mul 𝕜] [Norm 𝕜] :
    Antitone (gammaDual (𝕜 := 𝕜)) :=
  fun _ _ h _ ha x hx ↦ ha x (h hx)

/-- Every element of `X^β` belongs to `X^γ` (`X^β ⊆ X^γ`). -/
theorem betaDual_subset_gammaDual [SeminormedRing 𝕜] (X : Set (ℕ → 𝕜)) :
    betaDual X ⊆ gammaDual X :=
  fun _ ha ↦ mem_gammaDual_iff.2 fun x hx ↦ memBSSeq_of_memCSSeq (mem_betaDual_iff.1 ha x hx)

end DualDefinitions

/-! ### Section 2: Generalized Weighted Mean `G(u, v)` and `bv(G)` -/

section WeightedMeanDefs

/-- The generalized weighted mean (factorable) triangle `G(u, v)` with `g_{nk} = u_n v_k` for
`k ≤ n` and `0` for `k > n`. -/
def weightedMeanMatrix {𝕜 : Type*} [Zero 𝕜] [Mul 𝕜] (u v : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if k ≤ n then u n * v k else 0

theorem weightedMeanMatrix_def {𝕜 : Type*} [Zero 𝕜] [Mul 𝕜] (u v : ℕ → 𝕜) :
    weightedMeanMatrix u v = fun n k ↦ if k ≤ n then u n * v k else 0 := (rfl)

@[simp]
theorem weightedMeanMatrix_apply {𝕜 : Type*} [Zero 𝕜] [Mul 𝕜]
    (u v : ℕ → 𝕜) (n k : ℕ) :
    weightedMeanMatrix u v n k = if k ≤ n then u n * v k else 0 := (rfl)

theorem isLowerTriangularMatrix_weightedMeanMatrix {𝕜 : Type*} [Zero 𝕜] [Mul 𝕜] (u v : ℕ → 𝕜) :
    IsLowerTriangularMatrix (weightedMeanMatrix u v) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ by simp [not_le.2 h]

theorem isTriangleMatrix_weightedMeanMatrix {𝕜 : Type*} [MulZeroClass 𝕜] [NoZeroDivisors 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    IsTriangleMatrix (weightedMeanMatrix u v) :=
  (isTriangleMatrix_def _).2
    ⟨isLowerTriangularMatrix_weightedMeanMatrix u v, fun n ↦ by
      simp [mul_ne_zero (hu n) (hv n)]⟩

theorem matrixTransform_weightedMeanMatrix_apply {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (u v x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (weightedMeanMatrix u v) x n =
      ∑ k ∈ Finset.range (n + 1), u n * v k * x k := by
  rw [(isLowerTriangularMatrix_weightedMeanMatrix u v).matrixTransform_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  simp [hkn]

/-- The composite backward-difference weighted-mean triangle `Γ = Δ G(u, v)`. -/
def gammaMatrix {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  triMatrixMul bvBackDiffMatrix (weightedMeanMatrix u v)

theorem gammaMatrix_def {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) :
    gammaMatrix u v = triMatrixMul bvBackDiffMatrix (weightedMeanMatrix u v) := (rfl)

theorem isLowerTriangularMatrix_gammaMatrix {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) :
    IsLowerTriangularMatrix (gammaMatrix u v) :=
  (isLowerTriangularMatrix_weightedMeanMatrix u v).triMatrixMul bvBackDiffMatrix

theorem isTriangleMatrix_gammaMatrix {𝕜 : Type*} [Ring 𝕜] [Nontrivial 𝕜] [NoZeroDivisors 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    IsTriangleMatrix (gammaMatrix u v) :=
  (isTriangleMatrix_bvBackDiffMatrix).triMatrixMul (isTriangleMatrix_weightedMeanMatrix hu hv)

@[simp]
theorem gammaMatrix_zero {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) (k : ℕ) :
    gammaMatrix u v 0 k = if k = 0 then u 0 * v 0 else 0 := by
  rw [gammaMatrix_def, triMatrixMul_apply, Finset.sum_range_one, bvBackDiffMatrix_diag,
    one_mul, weightedMeanMatrix_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · have hnot : ¬ k ≤ 0 := by omega
    simp [hk, hnot]

@[simp]
theorem gammaMatrix_succ_apply {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) (m k : ℕ) :
    gammaMatrix u v (m + 1) k =
      if k < m + 1 then (u (m + 1) - u m) * v k
      else if k = m + 1 then u (m + 1) * v (m + 1)
      else 0 := by
  rw [gammaMatrix_def, triMatrixMul_apply, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : ∑ j ∈ Finset.range m,
      (bvBackDiffMatrix : ℕ → ℕ → 𝕜) (m + 1) j * weightedMeanMatrix u v j k = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hlt : j + 1 < m + 1 := Nat.add_lt_add_right (Finset.mem_range.1 hj) 1
      rw [bvBackDiffMatrix_eq_zero_of_gt hlt, zero_mul]
  rw [h0, zero_add, bvBackDiffMatrix_subdiag, bvBackDiffMatrix_diag, neg_one_mul, one_mul,
    weightedMeanMatrix_apply, weightedMeanMatrix_apply]
  by_cases hlt : k < m + 1
  · have hkm : k ≤ m := Nat.lt_succ_iff.1 hlt
    have hkm1 : k ≤ m + 1 := Nat.le_succ_of_le hkm
    simp only [hlt, hkm, hkm1, ↓reduceIte]
    rw [sub_mul, neg_add_eq_sub]
  · by_cases heq : k = m + 1
    · subst heq
      have hnot : ¬ m + 1 ≤ m := by omega
      simp [hnot]
    · have h1 : ¬ k ≤ m := by omega
      have h2 : ¬ k ≤ m + 1 := by omega
      simp [hlt, heq, h1, h2]

theorem gammaMatrix_eq_zero_of_lt {𝕜 : Type*} [Ring 𝕜] (u v : ℕ → 𝕜) {n k : ℕ} (h : n < k) :
    gammaMatrix u v n k = 0 :=
  (isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_gammaMatrix u v) n k h

theorem matrixTransform_gammaMatrix_zero {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] (u v x : ℕ → 𝕜) :
    matrixTransform (gammaMatrix u v) x 0 = u 0 * v 0 * x 0 := by
  rw [(isLowerTriangularMatrix_gammaMatrix u v).matrixTransform_apply, Finset.sum_range_one,
    gammaMatrix_zero]
  simp

theorem matrixTransform_gammaMatrix_succ {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] (u v x : ℕ → 𝕜) (m : ℕ) :
    matrixTransform (gammaMatrix u v) x (m + 1) =
      ∑ k ∈ Finset.range (m + 1), (u (m + 1) - u m) * v k * x k +
        u (m + 1) * v (m + 1) * x (m + 1) := by
  rw [(isLowerTriangularMatrix_gammaMatrix u v).matrixTransform_apply, Finset.sum_range_succ,
    gammaMatrix_succ_apply]
  have hdiag : (if m + 1 < m + 1 then (u (m + 1) - u m) * v (m + 1)
      else if m + 1 = m + 1 then u (m + 1) * v (m + 1) else 0) * x (m + 1) =
      u (m + 1) * v (m + 1) * x (m + 1) := by simp
  rw [hdiag]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < m + 1 := Finset.mem_range.1 hk
  simp [hlt]

/-- Explicit triangular inverse `Γ⁻¹` of `Γ = Δ G(u, v)`. -/
def gammaInvMatrix {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦
    if n < k then 0
    else if k = n then (u n * v n)⁻¹
    else (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹)

theorem gammaInvMatrix_def {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) :
    gammaInvMatrix u v = fun n k ↦
      if n < k then 0
      else if k = n then (u n * v n)⁻¹
      else (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹) := (rfl)

@[simp]
theorem gammaInvMatrix_apply {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (n k : ℕ) :
    gammaInvMatrix u v n k =
      if n < k then 0
      else if k = n then (u n * v n)⁻¹
      else (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹) := (rfl)

theorem gammaInvMatrix_eq_zero_of_lt {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜)
    {n k : ℕ} (h : n < k) :
    gammaInvMatrix u v n k = 0 := by simp [h]

theorem gammaInvMatrix_diag {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (n : ℕ) :
    gammaInvMatrix u v n n = (u n * v n)⁻¹ := by simp

theorem gammaInvMatrix_of_gt {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜)
    {n k : ℕ} (h : k < n) :
    gammaInvMatrix u v n k = (v n)⁻¹ * ((u n)⁻¹ - (u (n - 1))⁻¹) := by
  have h1 : ¬ n < k := by omega
  have h2 : k ≠ n := h.ne
  simp [h1, h2]

theorem isLowerTriangularMatrix_gammaInvMatrix {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) :
    IsLowerTriangularMatrix (gammaInvMatrix u v) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ gammaInvMatrix_eq_zero_of_lt u v h

theorem isTriangleMatrix_gammaInvMatrix {𝕜 : Type*} [Field 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    IsTriangleMatrix (gammaInvMatrix u v) :=
  (isTriangleMatrix_def _).2
    ⟨isLowerTriangularMatrix_gammaInvMatrix u v, fun n ↦ by simp [hu n, hv n]⟩

private lemma telescope_inv_Ico {𝕜 : Type*} [AddCommGroup 𝕜] (f : ℕ → 𝕜) {k n : ℕ} (h : k ≤ n) :
    ∑ j ∈ Finset.Ico (k + 1) (n + 1), (f j - f (j - 1)) = f n - f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : k + 1 ≤ k + m + 1 := by omega
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, Finset.sum_Ico_succ_top hle, ih (by omega)]
    simp only [Nat.add_succ_sub_one, add_zero]
    abel

private lemma weightedMean_mul_gammaInv {𝕜 : Type*} [Field 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    triMatrixMul (weightedMeanMatrix u v) (gammaInvMatrix u v) = sumTriangleMatrix := by
  ext n k
  rw [triMatrixMul_apply, sumTriangleMatrix_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ (hlt.trans_le h)).elim)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hlt
    rw [gammaInvMatrix_eq_zero_of_lt u v hjk, mul_zero]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), Finset.sum_range_succ]
    have h0 : ∑ j ∈ Finset.range n, weightedMeanMatrix u v n j * gammaInvMatrix u v j n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [gammaInvMatrix_eq_zero_of_lt u v (Finset.mem_range.1 hj), mul_zero]
    rw [h0, zero_add, weightedMeanMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
      gammaInvMatrix_diag]
    have hun := hu n; have hvn := hv n
    field_simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt.le).elim)]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        weightedMeanMatrix u v n j * gammaInvMatrix u v j k =
        u n * (v k * (u k * v k)⁻¹ +
          ∑ j ∈ Finset.Ico (k + 1) (n + 1), v j * ((v j)⁻¹ * ((u j)⁻¹ - (u (j - 1))⁻¹))) := by
      have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt hgt)
      have h0 : ∑ j ∈ Finset.range k,
          weightedMeanMatrix u v n j * gammaInvMatrix u v j k = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [gammaInvMatrix_eq_zero_of_lt u v (Finset.mem_range.1 hj), mul_zero]
      rw [← Finset.sum_range_add_sum_Ico _ hk1, Finset.sum_range_succ, h0, zero_add,
        weightedMeanMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h hgt.le).elim),
        gammaInvMatrix_diag]
      have hico : ∑ j ∈ Finset.Ico (k + 1) (n + 1),
          weightedMeanMatrix u v n j * gammaInvMatrix u v j k =
          u n * ∑ j ∈ Finset.Ico (k + 1) (n + 1),
            v j * ((v j)⁻¹ * ((u j)⁻¹ - (u (j - 1))⁻¹)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.1 hj
        have hjn : j ≤ n := Nat.lt_succ_iff.1 hj'.2
        have hkj : k < j := hj'.1
        rw [weightedMeanMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h hjn).elim),
          gammaInvMatrix_of_gt u v hkj]
        ring
      rw [hico]
      ring
    rw [hsplit]
    have hterm : ∀ j ∈ Finset.Ico (k + 1) (n + 1),
        v j * ((v j)⁻¹ * ((u j)⁻¹ - (u (j - 1))⁻¹)) = (u j)⁻¹ - (u (j - 1))⁻¹ :=
      fun j _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ (hv j), one_mul]
    rw [Finset.sum_congr rfl hterm, telescope_inv_Ico (fun j ↦ (u j)⁻¹) hgt.le]
    have huk := hu k; have hvk := hv k; have hun := hu n
    field_simp
    ring

theorem triMatrixMul_gammaMatrix_gammaInvMatrix {𝕜 : Type*} [Field 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    triMatrixMul (gammaMatrix u v) (gammaInvMatrix u v) = idMatrix := by
  rw [gammaMatrix_def, triMatrixMul_assoc (isLowerTriangularMatrix_weightedMeanMatrix u v),
    weightedMean_mul_gammaInv hu hv, triMatrixMul_bvBackDiffMatrix_sumTriangleMatrix]

theorem triMatrixInv_gammaMatrix {𝕜 : Type*} [Field 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    triMatrixInv (gammaMatrix u v) = gammaInvMatrix u v := by
  have hΓ := isTriangleMatrix_gammaMatrix hu hv
  have hInvL := ((isTriangleMatrix_def _).1 hΓ.triMatrixInv_isTriangleMatrix).1
  calc triMatrixInv (gammaMatrix u v)
      = triMatrixMul (triMatrixInv (gammaMatrix u v)) idMatrix := hInvL.triMatrixMul_id_right.symm
    _ = triMatrixMul (triMatrixInv (gammaMatrix u v))
          (triMatrixMul (gammaMatrix u v) (gammaInvMatrix u v)) := by
        rw [triMatrixMul_gammaMatrix_gammaInvMatrix hu hv]
    _ = triMatrixMul (triMatrixMul (triMatrixInv (gammaMatrix u v)) (gammaMatrix u v))
          (gammaInvMatrix u v) :=
        (triMatrixMul_assoc (isLowerTriangularMatrix_gammaMatrix u v)).symm
    _ = triMatrixMul idMatrix (gammaInvMatrix u v) := by rw [hΓ.triMatrixMul_triMatrixInv_left]
    _ = gammaInvMatrix u v := triMatrixMul_id_left _

theorem triMatrixMul_gammaInvMatrix_gammaMatrix {𝕜 : Type*} [Field 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    triMatrixMul (gammaInvMatrix u v) (gammaMatrix u v) = idMatrix := by
  rw [← triMatrixInv_gammaMatrix hu hv]
  exact (isTriangleMatrix_gammaMatrix hu hv).triMatrixMul_triMatrixInv_left

@[simp]
theorem matrixTransform_gammaMatrix_gammaInvMatrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : ℕ → 𝕜) :
    matrixTransform (gammaMatrix u v) (matrixTransform (gammaInvMatrix u v) x) = x := by
  rw [(isLowerTriangularMatrix_gammaMatrix u v).matrixTransform_comp
    (isLowerTriangularMatrix_gammaInvMatrix u v), triMatrixMul_gammaMatrix_gammaInvMatrix hu hv,
    matrixTransform_idMatrix]

@[simp]
theorem matrixTransform_gammaInvMatrix_gammaMatrix {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : ℕ → 𝕜) :
    matrixTransform (gammaInvMatrix u v) (matrixTransform (gammaMatrix u v) x) = x := by
  rw [(isLowerTriangularMatrix_gammaInvMatrix u v).matrixTransform_comp
    (isLowerTriangularMatrix_gammaMatrix u v), triMatrixMul_gammaInvMatrix_gammaMatrix hu hv,
    matrixTransform_idMatrix]

/-- Membership in `bv(G) = (bv)_{G(u,v)}`. -/
def memBvGSeq {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜) (x : ℕ → 𝕜) : Prop :=
  x ∈ matrixDomain (weightedMeanMatrix u v) {y : ℕ → 𝕜 | MemBvSeq y}

theorem memBvGSeq_def {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜) (x : ℕ → 𝕜) :
    memBvGSeq u v x ↔ x ∈ matrixDomain (weightedMeanMatrix u v) {y : ℕ → 𝕜 | MemBvSeq y} :=
  Iff.rfl

/-- `bv(G) = (ℓ₁)_Γ` where `Γ = Δ G(u, v)`. -/
theorem memBvGSeq_iff_mem_matrixDomain_gamma {𝕜 : Type*} [RCLike 𝕜]
    (u v : ℕ → 𝕜) (x : ℕ → 𝕜) :
    memBvGSeq u v x ↔ x ∈ matrixDomain (gammaMatrix u v) {y : ℕ → 𝕜 | MemL1Seq y} := by
  have hdom : {y : ℕ → 𝕜 | MemBvSeq y} = matrixDomain bvBackDiffMatrix {y : ℕ → 𝕜 | MemL1Seq y} :=
    Set.ext memBvSeq_iff_mem_matrixDomain_l1
  rw [memBvGSeq_def, hdom,
    isLowerTriangularMatrix_bvBackDiffMatrix.matrixDomain_triMatrixMul
      (isLowerTriangularMatrix_weightedMeanMatrix u v),
    ← gammaMatrix_def]

/-- The Banach BK-space `bv(G) = (ℓ₁)_Γ`. -/
abbrev BvGSeq {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ → 𝕜)
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) : Type _ :=
  MatrixDomain (gammaMatrix u v) (isTriangleMatrix_gammaMatrix hu hv) (lpToSeqLM 𝕜 1)

/-- Canonical linear sequence embedding of `BvGSeq u v hu hv` into `ℕ → 𝕜`. -/
noncomputable def bvGToSeqLM {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) : BvGSeq u v hu hv →ₗ[𝕜] (ℕ → 𝕜) :=
  matrixDomainToSeqLM (gammaMatrix u v) (isTriangleMatrix_gammaMatrix hu hv) (lpToSeqLM 𝕜 1)

theorem bvGToSeqLM_def {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    bvGToSeqLM hu hv =
      matrixDomainToSeqLM (gammaMatrix u v) (isTriangleMatrix_gammaMatrix hu hv)
        (lpToSeqLM 𝕜 1) := (rfl)

theorem bvGToSeqLM_apply {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : BvGSeq u v hu hv) (n : ℕ) :
    bvGToSeqLM hu hv x n =
      ∑ k ∈ Finset.range (n + 1), gammaInvMatrix u v n k * x.toTarget k := by
  rw [bvGToSeqLM_def, matrixDomainToSeqLM_apply, triMatrixInv_gammaMatrix hu hv,
    (isLowerTriangularMatrix_gammaInvMatrix u v).matrixTransform_apply]
  simp only [lpToSeqLM_apply]

@[simp]
theorem matrixTransform_gammaMatrix_bvGToSeqLM {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : BvGSeq u v hu hv) :
    matrixTransform (gammaMatrix u v) (bvGToSeqLM hu hv x) = lpToSeqLM 𝕜 1 x.toTarget :=
  matrixTransform_matrixDomainToSeqLM (gammaMatrix u v) (isTriangleMatrix_gammaMatrix hu hv)
    (lpToSeqLM 𝕜 1) x

theorem bvGToSeqLM_injective {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    Function.Injective (bvGToSeqLM hu hv) :=
  matrixDomainToSeqLM_injective (isTriangleMatrix_gammaMatrix hu hv) (lpToSeqLM_injective 𝕜 1)

theorem range_bvGToSeqLM {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    Set.range (bvGToSeqLM hu hv) = {x : ℕ → 𝕜 | memBvGSeq u v x} := by
  rw [bvGToSeqLM_def, range_matrixDomainToSeqLM, range_lpToSeqLM_one 𝕜]
  ext x
  exact (memBvGSeq_iff_mem_matrixDomain_gamma u v x).symm

theorem isBKSpace_bvGSeq {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    IsBKSpace (bvGToSeqLM hu hv) :=
  isBKSpace_matrixDomain (isTriangleMatrix_gammaMatrix hu hv) (isBKSpace_lp_one 𝕜)

/-- Linear isometric equivalence `Γ : bv(G) ≃ₗᵢ[𝕜] ℓ¹`. -/
noncomputable def bvGLinearIsometryEquiv {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) :
    BvGSeq u v hu hv ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  matrixDomainLinearIsometryEquiv (gammaMatrix u v) (isTriangleMatrix_gammaMatrix hu hv)
    (lpToSeqLM 𝕜 1)

@[simp]
theorem bvGLinearIsometryEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜}
    (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0) (x : BvGSeq u v hu hv) :
    bvGLinearIsometryEquiv hu hv x = x.toTarget := by
  rw [bvGLinearIsometryEquiv, matrixDomainLinearIsometryEquiv_apply]

end WeightedMeanDefs

/-! ### Section 3: Riesz Mean `R^q` and Cesàro Mean `C₁` Specializations -/

section RieszAndCesaroDefs

/-- Cumulative Riesz weights `Q_n = ∑_{k=0}^n q_k`. -/
def rieszWeights (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), q k

theorem rieszWeights_def (q : ℕ → ℝ) (n : ℕ) :
    rieszWeights q n = ∑ k ∈ Finset.range (n + 1), q k := (rfl)

@[simp]
theorem rieszWeights_zero (q : ℕ → ℝ) : rieszWeights q 0 = q 0 := by
  simp [rieszWeights]

@[simp]
theorem rieszWeights_succ (q : ℕ → ℝ) (n : ℕ) :
    rieszWeights q (n + 1) = rieszWeights q n + q (n + 1) := by
  simp [rieszWeights, Finset.sum_range_succ]

theorem rieszWeights_pos {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (n : ℕ) : 0 < rieszWeights q n :=
  Finset.sum_pos (fun k _ ↦ hq k) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩

/-- Weight factor `u_n = 1 / Q_n` embedding `bv(R)` into `bv(G)`. -/
noncomputable def rieszU (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (n : ℕ) : 𝕜 :=
  ((1 / rieszWeights q n : ℝ) : 𝕜)

/-- Weight factor `v_k = q_k` embedding `bv(R)` into `bv(G)`. -/
def rieszV (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (k : ℕ) : 𝕜 :=
  ((q k : ℝ) : 𝕜)

theorem rieszU_ne_zero {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (n : ℕ) :
    rieszU 𝕜 q n ≠ 0 := by
  simp [rieszU, (rieszWeights_pos hq n).ne']

theorem rieszV_ne_zero {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (k : ℕ) :
    rieszV 𝕜 q k ≠ 0 := by
  simp [rieszV, (hq k).ne']

/-- The Riesz mean triangle `R^q = G(1/Q, q)`. -/
noncomputable def rieszMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) : ℕ → ℕ → 𝕜 :=
  weightedMeanMatrix (rieszU 𝕜 q) (rieszV 𝕜 q)

theorem rieszMatrix_def (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) :
    rieszMatrix 𝕜 q = weightedMeanMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) := (rfl)

@[simp]
theorem rieszMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (n k : ℕ) :
    rieszMatrix 𝕜 q n k = if k ≤ n then ((q k / rieszWeights q n : ℝ) : 𝕜) else 0 := by
  simp only [rieszMatrix, weightedMeanMatrix_apply, rieszU, rieszV, ← RCLike.ofReal_mul]
  split_ifs
  · congr 1; ring
  · rfl

/-- The Riesz backward-difference matrix `Σ = Δ R^q`. -/
noncomputable def rieszSigmaMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) : ℕ → ℕ → 𝕜 :=
  gammaMatrix (rieszU 𝕜 q) (rieszV 𝕜 q)

theorem rieszSigmaMatrix_def (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) :
    rieszSigmaMatrix 𝕜 q = gammaMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) := (rfl)

theorem isTriangleMatrix_rieszSigmaMatrix {𝕜 : Type*} [RCLike 𝕜]
    {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) :
    IsTriangleMatrix (rieszSigmaMatrix 𝕜 q) :=
  isTriangleMatrix_gammaMatrix (rieszU_ne_zero hq) (rieszV_ne_zero hq)

@[simp]
theorem rieszSigmaMatrix_zero {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (k : ℕ) :
    rieszSigmaMatrix 𝕜 q 0 k = if k = 0 then 1 else 0 := by
  rw [rieszSigmaMatrix_def, gammaMatrix_zero]
  by_cases hk : k = 0
  · subst hk
    simp [rieszU, rieszV, (hq 0).ne']
  · simp [hk]

@[simp]
theorem rieszSigmaMatrix_succ_apply {𝕜 : Type*} [RCLike 𝕜] (q : ℕ → ℝ) (m k : ℕ) :
    rieszSigmaMatrix 𝕜 q (m + 1) k =
      if k < m + 1 then (((1 / rieszWeights q (m + 1) - 1 / rieszWeights q m) * q k : ℝ) : 𝕜)
      else if k = m + 1 then ((q (m + 1) / rieszWeights q (m + 1) : ℝ) : 𝕜)
      else 0 := by
  rw [rieszSigmaMatrix_def, gammaMatrix_succ_apply]
  simp only [rieszU, rieszV, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul]
  split_ifs
  · rfl
  · congr 1; ring
  · rfl

/-- The explicit triangular inverse `Σ⁻¹` of `Σ = Δ R^q`. -/
noncomputable def rieszSigmaInvMatrix (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) : ℕ → ℕ → 𝕜 :=
  gammaInvMatrix (rieszU 𝕜 q) (rieszV 𝕜 q)

theorem rieszSigmaInvMatrix_def (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) :
    rieszSigmaInvMatrix 𝕜 q = gammaInvMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) := (rfl)

@[simp]
theorem rieszSigmaInvMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) (n k : ℕ) :
    rieszSigmaInvMatrix 𝕜 q n k =
      if n < k then 0
      else if k = n then ((rieszWeights q n / q n : ℝ) : 𝕜)
      else 1 := by
  rw [rieszSigmaInvMatrix_def, gammaInvMatrix_apply]
  by_cases hnk : n < k
  · simp [hnk]
  · by_cases hkn : k = n
    · simp only [hkn, ↓reduceIte, rieszU, rieszV, ← RCLike.ofReal_mul, ← RCLike.ofReal_inv]
      congr 1; field_simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hnk' : ¬ m.succ < k := hnk
      simp only [hnk', hkn, ↓reduceIte, Nat.succ_sub_one, rieszU, rieszV,
        ← RCLike.ofReal_inv, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul, one_div, inv_inv,
        rieszWeights_succ, add_sub_cancel_left]
      rw [inv_mul_cancel₀ (hq (m + 1)).ne', RCLike.ofReal_one]

/-- Membership in `bv(R)`. -/
def memBvRSeq (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (x : ℕ → 𝕜) : Prop :=
  memBvGSeq (rieszU 𝕜 q) (rieszV 𝕜 q) x

theorem memBvRSeq_def (𝕜 : Type*) [RCLike 𝕜] (q : ℕ → ℝ) (x : ℕ → 𝕜) :
    memBvRSeq 𝕜 q x ↔ x ∈ matrixDomain (rieszMatrix 𝕜 q) {y : ℕ → 𝕜 | MemBvSeq y} := Iff.rfl

/-- The Banach BK-space `bv(R) = (ℓ₁)_Σ`. -/
abbrev BvRSeq (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) : Type _ :=
  BvGSeq (rieszU 𝕜 q) (rieszV 𝕜 q) (rieszU_ne_zero hq) (rieszV_ne_zero hq)

/-- Canonical linear sequence embedding of `bv(R)` into `ℕ → 𝕜`. -/
noncomputable def bvRToSeqLM (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) :
    BvRSeq 𝕜 hq →ₗ[𝕜] (ℕ → 𝕜) :=
  bvGToSeqLM (rieszU_ne_zero hq) (rieszV_ne_zero hq)

theorem bvRToSeqLM_apply (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k)
    (x : BvRSeq 𝕜 hq) (n : ℕ) :
    bvRToSeqLM 𝕜 hq x n =
      ∑ k ∈ Finset.range n, x.toTarget k +
        ((rieszWeights q n / q n : ℝ) : 𝕜) * x.toTarget n := by
  rw [bvRToSeqLM, bvGToSeqLM_apply, Finset.sum_range_succ]
  have hdiag : gammaInvMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) n n * x.toTarget n =
      ((rieszWeights q n / q n : ℝ) : 𝕜) * x.toTarget n := by
    rw [← rieszSigmaInvMatrix_def, rieszSigmaInvMatrix_apply hq n n]
    simp
  have hlt : ∑ k ∈ Finset.range n,
      gammaInvMatrix (rieszU 𝕜 q) (rieszV 𝕜 q) n k * x.toTarget k =
      ∑ k ∈ Finset.range n, x.toTarget k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.1 hk
    rw [← rieszSigmaInvMatrix_def, rieszSigmaInvMatrix_apply hq n k]
    have h1 : ¬ n < k := by omega
    have h2 : k ≠ n := hkn.ne
    simp [h1, h2]
  rw [hdiag, hlt]

theorem range_bvRToSeqLM (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) :
    Set.range (bvRToSeqLM 𝕜 hq) = {x : ℕ → 𝕜 | memBvRSeq 𝕜 q x} :=
  range_bvGToSeqLM (rieszU_ne_zero hq) (rieszV_ne_zero hq)

theorem isBKSpace_bvRSeq (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) :
    IsBKSpace (bvRToSeqLM 𝕜 hq) :=
  isBKSpace_bvGSeq (rieszU_ne_zero hq) (rieszV_ne_zero hq)

/-- Linear isometric equivalence `Σ : bv(R) ≃ₗᵢ[𝕜] ℓ¹`. -/
noncomputable def bvRLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] {q : ℕ → ℝ}
    (hq : ∀ k, 0 < q k) :
    BvRSeq 𝕜 hq ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  bvGLinearIsometryEquiv (rieszU_ne_zero hq) (rieszV_ne_zero hq)

/-- The constant-one Riesz weight `q ≡ 1` is strictly positive. -/
theorem cesaroWeights_pos : ∀ k : ℕ, (0 : ℝ) < (fun _ : ℕ ↦ (1 : ℝ)) k := fun _ ↦ zero_lt_one

@[simp]
theorem rieszWeights_const_one (n : ℕ) : rieszWeights (fun _ : ℕ ↦ (1 : ℝ)) n = n + 1 := by
  simp [rieszWeights]

/-- The Cesàro mean matrix `C₁` of order one, as `rieszMatrix 𝕜 (fun _ ↦ 1)`. -/
noncomputable def cesaroMatrix (𝕜 : Type*) [RCLike 𝕜] : ℕ → ℕ → 𝕜 :=
  rieszMatrix 𝕜 (fun _ ↦ 1)

theorem cesaroMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    cesaroMatrix 𝕜 = rieszMatrix 𝕜 (fun _ ↦ 1) := (rfl)

@[simp]
theorem cesaroMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) :
    cesaroMatrix 𝕜 n k = if k ≤ n then (n + 1 : 𝕜)⁻¹ else 0 := by
  rw [cesaroMatrix_def, rieszMatrix_apply, rieszWeights_const_one]
  split_ifs
  · push_cast; simp
  · rfl

/-- The Cesàro backward-difference triangle `Φ = Δ C₁`. -/
noncomputable def cesaroPhiMatrix (𝕜 : Type*) [RCLike 𝕜] : ℕ → ℕ → 𝕜 :=
  rieszSigmaMatrix 𝕜 (fun _ ↦ 1)

theorem cesaroPhiMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    cesaroPhiMatrix 𝕜 = rieszSigmaMatrix 𝕜 (fun _ ↦ 1) := (rfl)

theorem isTriangleMatrix_cesaroPhiMatrix (𝕜 : Type*) [RCLike 𝕜] :
    IsTriangleMatrix (cesaroPhiMatrix 𝕜) :=
  isTriangleMatrix_rieszSigmaMatrix cesaroWeights_pos

@[simp]
theorem cesaroPhiMatrix_zero (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    cesaroPhiMatrix 𝕜 0 k = if k = 0 then 1 else 0 :=
  rieszSigmaMatrix_zero cesaroWeights_pos k

@[simp]
theorem cesaroPhiMatrix_succ_apply (𝕜 : Type*) [RCLike 𝕜] (m k : ℕ) :
    cesaroPhiMatrix 𝕜 (m + 1) k =
      if k < m + 1 then -((m + 1 : 𝕜) * (m + 2 : 𝕜))⁻¹
      else if k = m + 1 then (m + 2 : 𝕜)⁻¹
      else 0 := by
  rw [cesaroPhiMatrix_def, rieszSigmaMatrix_succ_apply, rieszWeights_const_one,
    rieszWeights_const_one]
  split_ifs
  · have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hcalc : (1 / (((m + 1 : ℕ) : ℝ) + 1) - 1 / ((m : ℝ) + 1)) * 1 =
        -(((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ := by
      push_cast; field_simp; ring
    rw [hcalc]
    push_cast
    simp
  · push_cast; simp [add_assoc]; norm_num
  · rfl

/-- The inverse triangle `Φ⁻¹` of `Φ = Δ C₁`. -/
noncomputable def cesaroPhiInvMatrix (𝕜 : Type*) [RCLike 𝕜] : ℕ → ℕ → 𝕜 :=
  rieszSigmaInvMatrix 𝕜 (fun _ ↦ 1)

theorem cesaroPhiInvMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    cesaroPhiInvMatrix 𝕜 = rieszSigmaInvMatrix 𝕜 (fun _ ↦ 1) := (rfl)

@[simp]
theorem cesaroPhiInvMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) :
    cesaroPhiInvMatrix 𝕜 n k =
      if n < k then 0
      else if k = n then (n + 1 : 𝕜)
      else 1 := by
  rw [cesaroPhiInvMatrix_def, rieszSigmaInvMatrix_apply cesaroWeights_pos, rieszWeights_const_one]
  split_ifs
  · rfl
  · push_cast; simp
  · rfl

/-- Membership in `bv(C)`. -/
def memBvCSeq (𝕜 : Type*) [RCLike 𝕜] (x : ℕ → 𝕜) : Prop :=
  memBvRSeq 𝕜 (fun _ ↦ 1) x

theorem memBvCSeq_def (𝕜 : Type*) [RCLike 𝕜] (x : ℕ → 𝕜) :
    memBvCSeq 𝕜 x ↔ x ∈ matrixDomain (cesaroMatrix 𝕜) {y : ℕ → 𝕜 | MemBvSeq y} := Iff.rfl

/-- The Banach BK-space `bv(C) = (ℓ₁)_Φ`. -/
abbrev BvCSeq (𝕜 : Type*) [RCLike 𝕜] : Type _ :=
  BvRSeq 𝕜 cesaroWeights_pos

/-- Canonical linear sequence embedding of `bv(C)` into `ℕ → 𝕜`. -/
noncomputable def bvCToSeqLM (𝕜 : Type*) [RCLike 𝕜] : BvCSeq 𝕜 →ₗ[𝕜] (ℕ → 𝕜) :=
  bvRToSeqLM 𝕜 cesaroWeights_pos

theorem bvCToSeqLM_apply (𝕜 : Type*) [RCLike 𝕜] (x : BvCSeq 𝕜) (n : ℕ) :
    bvCToSeqLM 𝕜 x n = ∑ k ∈ Finset.range n, x.toTarget k + (n + 1 : 𝕜) * x.toTarget n := by
  rw [bvCToSeqLM, bvRToSeqLM_apply, rieszWeights_const_one]
  push_cast
  simp

theorem range_bvCToSeqLM (𝕜 : Type*) [RCLike 𝕜] :
    Set.range (bvCToSeqLM 𝕜) = {x : ℕ → 𝕜 | memBvCSeq 𝕜 x} :=
  range_bvRToSeqLM 𝕜 cesaroWeights_pos

theorem isBKSpace_bvCSeq (𝕜 : Type*) [RCLike 𝕜] : IsBKSpace (bvCToSeqLM 𝕜) :=
  isBKSpace_bvRSeq 𝕜 cesaroWeights_pos

/-- Linear isometric equivalence `Φ : bv(C) ≃ₗᵢ[𝕜] ℓ¹`. -/
noncomputable def bvCLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] :
    BvCSeq 𝕜 ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  bvRLinearIsometryEquiv 𝕜 cesaroWeights_pos

end RieszAndCesaroDefs

end Papers.arxiv_1403_1720
