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

public import Papers.arxiv_1403_1720.Defs
public import PaperLib.Analysis.SequenceSpace.FrechetShift

import PaperLib.Analysis.LocallyConvex.Completion
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# FK-Space Matrix Domains, Bennett's Inclusion Theorems, and Co-null FK-Spaces

This module formalizes the FK-space results of Section 2 (`arXiv:1403.1720`, `main.tex`
lines 201–239), built on canonical `SequenceSpace.IsFrechetSequenceSpace`, `WithSeminorms`,
`Bornology.IsVonNBounded`, `ConvergentSeq`, `lp`, `bv0Submodule`, `bv0ForwardDiffEquiv`, and
`Seminorm.LocalCompletion`:

* **Zeller's FK-Domain Theorem**: `FKMatrixDomain 𝕜 E A`, `withSeminorms_zellerSeminorms`,
  `FKMatrixDomain.instIsFrechetSequenceSpace`, and `isVonNBounded_fkMatrixDomain_iff`.
* **Bennett's `ℓ₁ ⊆ X` and `A ∈ (ℓ₁ : X)` Theorems**: `memL1Seq_subset_range_seqCoordLM_iff`
  and `memMatrixClass_l1_iff_exists_columns_bounded`.
* **Bennett's `bv₀ ⊆ X`, `bv ⊆ X`, and `A ∈ (bv₀ : X)` Theorems**:
  `memBv0Seq_subset_range_seqCoordLM_iff`, `memBvSeq_subset_range_seqCoordLM_iff`, and
  `memMatrixClass_bv0_iff_exists_column_partialSums_bounded`.
* **Snyder's Co-null FK-Spaces and Bennett's Co-null Corollary**: `IsConullFKSpace`,
  `memBvSeq_subset_range_seqCoordLM_of_isConullFKSpace`, and the non-vacuity witness
  `isConullFKSpace_pi`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology UniformSpace
open scoped ENNReal Uniformity

namespace Papers.arxiv_1403_1720

open SequenceSpace

/-! ### Section 1: Coordinate Embedding and Fréchet Helpers -/

section CoordEmbedding

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

/-- The canonical `𝕜`-linear coordinate embedding `E →ₗ[𝕜] (ℕ → 𝕜)` of an FK-space over `ℕ`. -/
def seqCoordLM : E →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x j := seqCoord 𝕜 ℕ j x
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

theorem seqCoordLM_def :
    seqCoordLM 𝕜 E =
      { toFun := fun x j ↦ seqCoord 𝕜 ℕ j x
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun c x ↦ by ext j; simp } := (rfl)

@[simp]
theorem seqCoordLM_apply (x : E) (j : ℕ) : seqCoordLM 𝕜 E x j = seqCoord 𝕜 ℕ j x := (rfl)

theorem seqCoordLM_injective : Function.Injective (seqCoordLM 𝕜 E) :=
  IsFrechetSequenceSpace.coord_injective (𝕜 := 𝕜) (J := ℕ) (E := E)

end CoordEmbedding

section FrechetHelpers

private lemma uniformSpace_comap_seminorm {𝕜 M N : Type*} [NormedField 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    (q : Seminorm 𝕜 N) (f : M →ₗ[𝕜] N) :
    UniformSpace.comap f q.toSeminormedAddCommGroup.toUniformSpace =
      (q.comp f).toSeminormedAddCommGroup.toUniformSpace := by
  let _ : SeminormedAddCommGroup N := q.toSeminormedAddCommGroup
  let _ : SeminormedAddCommGroup M := (q.comp f).toSeminormedAddCommGroup
  refine UniformSpace.ext ?_
  change Filter.comap (Prod.map f f) (𝓤 N) = 𝓤 M
  have h1 : (Filter.comap (Prod.map f f) (𝓤 N)).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {p : M × M | q (f p.1 - f p.2) < r}) :=
    ((Metric.uniformity_basis_dist (α := N)).comap (Prod.map f f)).congr
      (fun _ ↦ Iff.rfl) fun r _ ↦ by
        ext ⟨x, y⟩; change dist (f x) (f y) < r ↔ _; rw [dist_eq_norm]; rfl
  have h2 : (𝓤 M).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {p : M × M | q (f p.1 - f p.2) < r}) :=
    (Metric.uniformity_basis_dist (α := M)).congr (fun _ ↦ Iff.rfl) fun r _ ↦ by
      ext ⟨x, y⟩; change dist x y < r ↔ _; rw [dist_eq_norm]; change q (f (x - y)) < r ↔ _
      rw [map_sub]; rfl
  exact h1.eq_of_same_basis h2

private lemma uniformSpace_eq_normSeminorm {𝕜 F : Type*} [NormedField 𝕜]
    [inst : SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    inst.toUniformSpace =
      (normSeminorm 𝕜 F).toSeminormedAddCommGroup.toUniformSpace := by
  refine UniformSpace.ext ?_
  let u2 : SeminormedAddCommGroup F := (normSeminorm 𝕜 F).toSeminormedAddCommGroup
  have h1 : (@uniformity F inst.toUniformSpace).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {p : F × F | @Norm.norm F inst.toNorm (p.1 - p.2) < r}) :=
    (@Metric.uniformity_basis_dist F inst.toPseudoMetricSpace).congr
      (fun _ ↦ Iff.rfl) fun r _ ↦ by
        ext ⟨x, y⟩
        change @dist F inst.toPseudoMetricSpace.toDist x y < r ↔ _
        rw [@dist_eq_norm F inst]
        rfl
  have h2 : (@uniformity F u2.toUniformSpace).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {p : F × F | @Norm.norm F inst.toNorm (p.1 - p.2) < r}) :=
    (@Metric.uniformity_basis_dist F u2.toPseudoMetricSpace).congr
      (fun _ ↦ Iff.rfl) fun r _ ↦ by
        ext ⟨x, y⟩
        change @dist F u2.toPseudoMetricSpace.toDist x y < r ↔ _
        rw [@dist_eq_norm F u2]
        rfl
  exact h1.eq_of_same_basis h2

private lemma seminorm_sum_le {𝕜 E ι : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma cauchySeq_of_withSeminorms {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) {s : ℕ → E}
    (hs : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → p i (s n - s m) < ε) :
    CauchySeq s := by
  rw [cauchySeq_iff]
  intro U hU
  rw [uniformity_eq_comap_nhds_zero E] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  obtain ⟨⟨I, r⟩, hr, hIr⟩ := hp.hasBasis_zero_ball.mem_iff.mp hV
  choose N hN using fun i ↦ hs i r hr
  refine ⟨I.sup N, fun m hm n hn ↦ hVU (hIr ?_)⟩
  change s n - s m ∈ (I.sup p).ball 0 r
  rw [Seminorm.mem_ball_zero]
  refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
  have hle : N i ≤ I.sup N := Finset.le_sup hi
  exact hN i m n (hle.trans hm) (hle.trans hn)

private lemma exists_tendsto_sum_smul_of_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    {v : ℕ → E} (hv : Bornology.IsVonNBounded 𝕜 (Set.range v))
    {a : ℕ → 𝕜} (ha : Summable fun j ↦ ‖a j‖) :
    ∃ y : E, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, a j • v j) atTop (𝓝 y) := by
  have := hE.isUniformAddGroup
  have := hE.completeSpace
  obtain ⟨p, _, hp⟩ := hE.exists_monotone_nat
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_withSeminorms hp fun m ε hε ↦ ?_)
  obtain ⟨M, hMpos, hM⟩ := (hp.isVonNBounded_iff_seminorm_bounded.mp hv) m
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.hasSum.tendsto_sum_nat.cauchySeq
    (ε / M) (div_pos hε hMpos)
  refine ⟨N, fun k l hk hl ↦ ?_⟩
  have hbound : ∀ k' l' : ℕ, N ≤ k' → k' ≤ l' →
      p m ((∑ j ∈ Finset.range l', a j • v j) - ∑ j ∈ Finset.range k', a j • v j) < ε := by
    intro k' l' hk' hkl'
    have hdiff : (∑ j ∈ Finset.range l', a j • v j) - ∑ j ∈ Finset.range k', a j • v j =
        ∑ j ∈ Finset.Ico k' l', a j • v j := by
      rw [← Finset.sum_range_add_sum_Ico _ hkl', add_sub_cancel_left]
    rw [hdiff]
    have h1 : p m (∑ j ∈ Finset.Ico k' l', a j • v j) ≤
        M * ∑ j ∈ Finset.Ico k' l', ‖a j‖ := by
      refine (seminorm_sum_le (p m) _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (v j) ⟨j, rfl⟩).le (norm_nonneg (a j))
    have h2 : ∑ j ∈ Finset.Ico k' l', ‖a j‖ =
        dist (∑ j ∈ Finset.range l', ‖a j‖) (∑ j ∈ Finset.range k', ‖a j‖) := by
      have hd : (∑ j ∈ Finset.range l', ‖a j‖) - ∑ j ∈ Finset.range k', ‖a j‖ =
          ∑ j ∈ Finset.Ico k' l', ‖a j‖ := by
        rw [← Finset.sum_range_add_sum_Ico _ hkl', add_sub_cancel_left]
      rw [Real.dist_eq, hd, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg (a j))]
    calc p m (∑ j ∈ Finset.Ico k' l', a j • v j)
        ≤ M * ∑ j ∈ Finset.Ico k' l', ‖a j‖ := h1
      _ < M * (ε / M) := by
        rw [h2]
        exact mul_lt_mul_of_pos_left (hN l' (hk'.trans hkl') k' hk') hMpos
      _ = ε := mul_div_cancel₀ ε hMpos.ne'
  rcases le_total k l with hkl | hlk
  · exact hbound k l hk hkl
  · rw [map_sub_rev]; exact hbound l k hl hlk

private lemma partialUnitSeq_apply {𝕜 : Type*} [Semiring 𝕜] (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) k = if k ≤ n then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hkn]
    · intro j _ hjk; exact unitSeq_ne (Ne.symm hjk)
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))).elim
  · rw [Finset.sum_eq_zero, ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact unitSeq_ne (by omega)

private lemma matrixTransform_partialUnitSeq {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] (A : ℕ → ℕ → 𝕜) (n i : ℕ) :
    matrixTransform A (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) i =
      ∑ j ∈ Finset.range (n + 1), A i j := by
  rw [matrixTransform_apply]
  have hterm : ∀ k : ℕ, A i k * (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) k =
      if k ≤ n then A i k else 0 := fun k ↦ by rw [partialUnitSeq_apply]; split_ifs <;> simp
  simp_rw [hterm]
  rw [seriesLim_of_eventually_zero (N := n) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).elim

private lemma memMatrixClass_iff_subset_matrixDomain {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] (A : ℕ → ℕ → 𝕜) (X Y : Set (ℕ → 𝕜)) :
    MemMatrixClass A X Y ↔ X ⊆ matrixDomain A Y := by
  simp only [memMatrixClass_iff, mem_betaDual_iff, Set.subset_def, mem_matrixDomain_iff]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ ⟨fun n ↦ h1 n x hx, h2 x hx⟩,
    fun h ↦ ⟨fun n x hx ↦ (h x hx).1 n, fun x hx ↦ (h x hx).2⟩⟩

end FrechetHelpers

/-! ### Section 2: Zeller's FK-Domain Theorem -/

section ZellerFKDomain

/-- The matrix domain `X_A = {x : ℕ → 𝕜 | ∀ i, (A i j * x j)_j ∈ cs ∧ A x ∈ X}` of an FK-space
`E` under an infinite matrix `A : ℕ → ℕ → 𝕜`. -/
structure FKMatrixDomain (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsFrechetSequenceSpace 𝕜 ℕ E] (A : ℕ → ℕ → 𝕜) where
  /-- The underlying scalar sequence. -/
  toSeq : ℕ → 𝕜
  /-- Membership in the matrix domain `A⁻¹(X)`. -/
  mem : toSeq ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E))

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

@[ext]
theorem FKMatrixDomain.ext {A : ℕ → ℕ → 𝕜} {x y : FKMatrixDomain 𝕜 E A}
    (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; congr

private lemma mem_matrixDomain_zero (A : ℕ → ℕ → 𝕜) :
    (0 : ℕ → 𝕜) ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := by
  rw [mem_matrixDomain_iff]
  refine ⟨fun i ↦ ?_, 0, ?_⟩
  · have h0 : (fun k ↦ A i k * (0 : ℕ → 𝕜) k) = 0 := by ext k; simp
    rw [h0]; exact memCSSeq_of_eventually_zero (N := 0) fun _ _ ↦ rfl
  · ext i; rw [map_zero, matrixTransform_apply]
    have h0 : (fun k ↦ A i k * (0 : ℕ → 𝕜) k) = 0 := by ext k; simp
    rw [h0, seriesLim_of_eventually_zero (x := (0 : ℕ → 𝕜)) (N := 0) fun _ _ ↦ rfl]; simp

private lemma mem_matrixDomain_add {A : ℕ → ℕ → 𝕜} {x y : ℕ → 𝕜}
    (hx : x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)))
    (hy : y ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E))) :
    x + y ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := by
  rw [mem_matrixDomain_iff] at hx hy ⊢
  obtain ⟨ux, hux⟩ := hx.2; obtain ⟨uy, huy⟩ := hy.2
  refine ⟨fun i ↦ ?_, ux + uy, ?_⟩
  · have hadd : (fun k ↦ A i k * (x + y) k) =
        (fun k ↦ A i k * x k) + (fun k ↦ A i k * y k) := by ext k; simp [mul_add]
    rw [hadd]; exact (hx.1 i).add (hy.1 i)
  · rw [map_add, hux, huy, matrixTransform_add A hx.1 hy.1]

private lemma mem_matrixDomain_smul {A : ℕ → ℕ → 𝕜} (c : 𝕜) {x : ℕ → 𝕜}
    (hx : x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E))) :
    c • x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := by
  rw [mem_matrixDomain_iff] at hx ⊢
  obtain ⟨ux, hux⟩ := hx.2
  refine ⟨fun i ↦ ?_, c • ux, ?_⟩
  · have hsm : (fun k ↦ A i k * (c • x) k) = c • (fun k ↦ A i k * x k) := by
      ext k; simp [mul_left_comm]
    rw [hsm]; exact (hx.1 i).smul c
  · rw [map_smul, hux, matrixTransform_smul A c hx.1]

private lemma mem_matrixDomain_neg {A : ℕ → ℕ → 𝕜} {x : ℕ → 𝕜}
    (hx : x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E))) :
    -x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := by
  have h : -x = (-1 : 𝕜) • x := by ext k; simp
  rw [h]; exact mem_matrixDomain_smul (-1 : 𝕜) hx

instance FKMatrixDomain.instAddCommGroup (A : ℕ → ℕ → 𝕜) :
    AddCommGroup (FKMatrixDomain 𝕜 E A) where
  zero := ⟨0, by exact mem_matrixDomain_zero A⟩
  add x y := ⟨x.toSeq + y.toSeq, by exact mem_matrixDomain_add x.mem y.mem⟩
  neg x := ⟨-x.toSeq, by exact mem_matrixDomain_neg x.mem⟩
  sub x y := ⟨x.toSeq - y.toSeq, by
    rw [sub_eq_add_neg]; exact mem_matrixDomain_add x.mem (mem_matrixDomain_neg y.mem)⟩
  nsmul n x := ⟨n • x.toSeq, by
    have h : n • x.toSeq = (n : 𝕜) • x.toSeq := by ext k; simp
    rw [h]; exact mem_matrixDomain_smul (n : 𝕜) x.mem⟩
  zsmul n x := ⟨n • x.toSeq, by
    have h : n • x.toSeq = (n : 𝕜) • x.toSeq := by ext k; simp
    rw [h]; exact mem_matrixDomain_smul (n : 𝕜) x.mem⟩
  add_assoc _ _ _ := FKMatrixDomain.ext (add_assoc _ _ _)
  zero_add _ := FKMatrixDomain.ext (zero_add _)
  add_zero _ := FKMatrixDomain.ext (add_zero _)
  neg_add_cancel _ := FKMatrixDomain.ext (neg_add_cancel _)
  add_comm _ _ := FKMatrixDomain.ext (add_comm _ _)
  sub_eq_add_neg _ _ := FKMatrixDomain.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FKMatrixDomain.ext (zero_nsmul _)
  nsmul_succ _ _ := FKMatrixDomain.ext (succ_nsmul _ _)
  zsmul_zero' _ := FKMatrixDomain.ext (zero_zsmul _)
  zsmul_succ' n x := FKMatrixDomain.ext (by
    change ((n.succ : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := FKMatrixDomain.ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq)
    rw [negSucc_zsmul, Nat.cast_succ, ← natCast_zsmul]
    push_cast; rfl)

instance FKMatrixDomain.instModule (A : ℕ → ℕ → 𝕜) :
    Module 𝕜 (FKMatrixDomain 𝕜 E A) where
  smul c x := ⟨c • x.toSeq, by exact mem_matrixDomain_smul c x.mem⟩
  one_smul _ := FKMatrixDomain.ext (one_smul _ _)
  mul_smul _ _ _ := FKMatrixDomain.ext (mul_smul _ _ _)
  smul_zero _ := FKMatrixDomain.ext (smul_zero _)
  smul_add _ _ _ := FKMatrixDomain.ext (smul_add _ _ _)
  add_smul _ _ _ := FKMatrixDomain.ext (add_smul _ _ _)
  zero_smul _ := FKMatrixDomain.ext (zero_smul _ _)

@[simp]
theorem FKMatrixDomain.toSeq_zero (A : ℕ → ℕ → 𝕜) :
    (0 : FKMatrixDomain 𝕜 E A).toSeq = 0 := (rfl)

@[simp]
theorem FKMatrixDomain.toSeq_add {A : ℕ → ℕ → 𝕜} (x y : FKMatrixDomain 𝕜 E A) :
    (x + y).toSeq = x.toSeq + y.toSeq := (rfl)

@[simp]
theorem FKMatrixDomain.toSeq_neg {A : ℕ → ℕ → 𝕜} (x : FKMatrixDomain 𝕜 E A) :
    (-x).toSeq = -x.toSeq := (rfl)

@[simp]
theorem FKMatrixDomain.toSeq_sub {A : ℕ → ℕ → 𝕜} (x y : FKMatrixDomain 𝕜 E A) :
    (x - y).toSeq = x.toSeq - y.toSeq := (rfl)

@[simp]
theorem FKMatrixDomain.toSeq_smul {A : ℕ → ℕ → 𝕜} (c : 𝕜) (x : FKMatrixDomain 𝕜 E A) :
    (c • x).toSeq = c • x.toSeq := (rfl)

/-- The unique target vector `A x ∈ E` associated to `x ∈ FKMatrixDomain 𝕜 E A`. -/
noncomputable def fkMatrixDomainToTarget {A : ℕ → ℕ → 𝕜} (x : FKMatrixDomain 𝕜 E A) : E :=
  Classical.choose ((mem_matrixDomain_iff.mp x.mem).2)

@[simp]
theorem seqCoordLM_fkMatrixDomainToTarget {A : ℕ → ℕ → 𝕜} (x : FKMatrixDomain 𝕜 E A) :
    seqCoordLM 𝕜 E (fkMatrixDomainToTarget x) = matrixTransform A x.toSeq :=
  Classical.choose_spec ((mem_matrixDomain_iff.mp x.mem).2)

/-- The `𝕜`-linear target map `x ↦ A x` from `FKMatrixDomain 𝕜 E A` to `E`. -/
noncomputable def fkMatrixDomainToTargetLM (A : ℕ → ℕ → 𝕜) :
    FKMatrixDomain 𝕜 E A →ₗ[𝕜] E where
  toFun := fkMatrixDomainToTarget
  map_add' x y := seqCoordLM_injective 𝕜 E <| by
    rw [map_add, seqCoordLM_fkMatrixDomainToTarget, seqCoordLM_fkMatrixDomainToTarget,
      seqCoordLM_fkMatrixDomainToTarget, FKMatrixDomain.toSeq_add,
      matrixTransform_add A (mem_matrixDomain_iff.mp x.mem).1 (mem_matrixDomain_iff.mp y.mem).1]
  map_smul' c x := seqCoordLM_injective 𝕜 E <| by
    rw [RingHom.id_apply, map_smul, seqCoordLM_fkMatrixDomainToTarget,
      seqCoordLM_fkMatrixDomainToTarget, FKMatrixDomain.toSeq_smul,
      matrixTransform_smul A c (mem_matrixDomain_iff.mp x.mem).1]

@[simp]
theorem fkMatrixDomainToTargetLM_apply {A : ℕ → ℕ → 𝕜} (x : FKMatrixDomain 𝕜 E A) :
    fkMatrixDomainToTargetLM A x = fkMatrixDomainToTarget x := (rfl)

/-- The `i`-th row partial-sum sequence `n ↦ ∑_{j=0}^n A_{ij} x_j` in `ConvergentSeq 𝕜`. -/
noncomputable def fkMatrixDomainPartialSum (A : ℕ → ℕ → 𝕜) (i : ℕ) :
    FKMatrixDomain 𝕜 E A →ₗ[𝕜] ConvergentSeq 𝕜 where
  toFun x :=
    let hconv : MemConvergentSeq (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j) :=
      (memConvergentSeq_def _).mpr ((memCSSeq_def _).mp ((mem_matrixDomain_iff.mp x.mem).1 i))
    ⟨⟨fun n ↦ ∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j,
      memℓp_infty_iff.mpr ((memLInftySeq_def _).mp hconv.memLInftySeq)⟩,
      (mem_convergentSeq_iff 𝕜 _).mpr hconv⟩
  map_add' x y := by
    apply Subtype.ext; ext n
    simp only [FKMatrixDomain.toSeq_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    apply Subtype.ext; ext n
    change ∑ j ∈ Finset.range (n + 1), A i j * (c * x.toSeq j) =
      c * ∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm (A i j) c (x.toSeq j)

@[simp]
theorem fkMatrixDomainPartialSum_apply (A : ℕ → ℕ → 𝕜) (i : ℕ) (x : FKMatrixDomain 𝕜 E A)
    (n : ℕ) :
    (fkMatrixDomainPartialSum A i x).1 n = ∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j := (rfl)

theorem cLimCLM_fkMatrixDomainPartialSum (A : ℕ → ℕ → 𝕜) (i : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    cLimCLM 𝕜 (fkMatrixDomainPartialSum A i x) = seqCoord 𝕜 ℕ i (fkMatrixDomainToTarget x) := by
  have h1 := tendsto_cLimCLM 𝕜 (fkMatrixDomainPartialSum A i x)
  have h2 : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j) atTop
      (𝓝 (matrixTransform A x.toSeq i)) := by
    rw [matrixTransform_apply]
    exact ((mem_matrixDomain_iff.mp x.mem).1 i).tendsto_sum_seriesLim
  rw [tendsto_nhds_unique h1 h2, ← seqCoordLM_apply, seqCoordLM_fkMatrixDomainToTarget]

theorem bddAbove_partialSum_norm (A : ℕ → ℕ → 𝕜) (i : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    BddAbove (Set.range fun n : ℕ ↦ ‖∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j‖) :=
  (memBSSeq_def _).mp (memBSSeq_of_memCSSeq ((mem_matrixDomain_iff.mp x.mem).1 i))

theorem norm_fkMatrixDomainPartialSum (A : ℕ → ℕ → 𝕜) (i : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    ‖fkMatrixDomainPartialSum A i x‖ =
      ⨆ n : ℕ, ‖∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j‖ := by
  change ‖(fkMatrixDomainPartialSum A i x : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ = _
  rw [lp.norm_eq_ciSup]; rfl

/-- Canonical linear embedding of `FKMatrixDomain 𝕜 E A` into the Fréchet product space
`(ℕ → 𝕜) × (ℕ → ConvergentSeq 𝕜) × E`. -/
noncomputable def fkMatrixDomainEmbed (A : ℕ → ℕ → 𝕜) :
    FKMatrixDomain 𝕜 E A →ₗ[𝕜] (ℕ → 𝕜) × (ℕ → ConvergentSeq 𝕜) × E where
  toFun x := (x.toSeq, fun i ↦ fkMatrixDomainPartialSum A i x, fkMatrixDomainToTarget x)
  map_add' x y := Prod.ext (FKMatrixDomain.toSeq_add x y) <|
    Prod.ext (funext fun i ↦ map_add (fkMatrixDomainPartialSum A i) x y)
      (map_add (fkMatrixDomainToTargetLM A) x y)
  map_smul' c x := Prod.ext (FKMatrixDomain.toSeq_smul c x) <|
    Prod.ext (funext fun i ↦ map_smul (fkMatrixDomainPartialSum A i) c x)
      (map_smul (fkMatrixDomainToTargetLM A) c x)

theorem fkMatrixDomainEmbed_injective (A : ℕ → ℕ → 𝕜) :
    Function.Injective (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A) := fun _ _ h ↦
  FKMatrixDomain.ext (congrArg Prod.fst h)

private lemma isClosed_range_fkMatrixDomainEmbed (A : ℕ → ℕ → 𝕜) :
    IsClosed (Set.range (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A)) := by
  let W := (ℕ → 𝕜) × (ℕ → ConvergentSeq 𝕜) × E
  have hchar : Set.range (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A) =
      (⋂ i : ℕ, ⋂ n : ℕ,
        {w : W | (w.2.1 i).1 n = ∑ j ∈ Finset.range (n + 1), A i j * w.1 j}) ∩
      (⋂ i : ℕ, {w : W | cLimCLM 𝕜 (w.2.1 i) = seqCoord 𝕜 ℕ i w.2.2}) := by
    ext ⟨x, s, y⟩
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨z, hz⟩
      have h1 : z.toSeq = x := congrArg Prod.fst hz
      have h2 : (fun i ↦ fkMatrixDomainPartialSum A i z) = s := congrArg (Prod.fst ∘ Prod.snd) hz
      have h3 : fkMatrixDomainToTarget z = y := congrArg (Prod.snd ∘ Prod.snd) hz
      subst h1; subst h2; subst h3
      exact ⟨fun i n ↦ rfl, fun i ↦ cLimCLM_fkMatrixDomainPartialSum A i z⟩
    · rintro ⟨hpart, hlim⟩
      have hpart' : ∀ i n : ℕ, (s i).1 n = ∑ j ∈ Finset.range (n + 1), A i j * x j := hpart
      have hlim' : ∀ i : ℕ, cLimCLM 𝕜 (s i) = seqCoord 𝕜 ℕ i y := hlim
      have htend : ∀ i : ℕ,
          Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), A i j * x j) atTop
            (𝓝 (cLimCLM 𝕜 (s i))) := fun i ↦ by
        have hc := tendsto_cLimCLM 𝕜 (s i)
        simpa only [← funext (hpart' i)] using hc
      have hcs : ∀ i : ℕ, MemCSSeq fun j ↦ A i j * x j := fun i ↦
        (memCSSeq_def _).mpr ⟨cLimCLM 𝕜 (s i), htend i⟩
      have hAx : matrixTransform A x = seqCoordLM 𝕜 E y := by
        ext i; rw [matrixTransform_apply, seqCoordLM_apply, ← hlim' i]
        exact seriesLim_eq_of_tendsto (htend i)
      have hmem : x ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) :=
        mem_matrixDomain_iff.mpr ⟨hcs, Set.mem_range.mpr ⟨y, hAx.symm⟩⟩
      refine ⟨⟨x, hmem⟩, ?_⟩
      refine Prod.ext rfl (Prod.ext (funext fun i ↦ Subtype.ext ?_) (seqCoordLM_injective 𝕜 E ?_))
      · ext n; exact (hpart' i n).symm
      · change seqCoordLM 𝕜 E (fkMatrixDomainToTarget ⟨x, hmem⟩) = seqCoordLM 𝕜 E y
        rw [seqCoordLM_fkMatrixDomainToTarget, hAx]
  rw [hchar]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun n ↦ ?_)
    (isClosed_iInter fun i ↦ ?_)
  · have heval : Continuous fun u : ConvergentSeq 𝕜 ↦ u.1 n := by
      have hfn : (fun u : ConvergentSeq 𝕜 ↦ u.1 n) =
          (fun v : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ lpToSeqLM 𝕜 ∞ v n) ∘ Subtype.val := by
        ext u; rw [Function.comp_apply, lpToSeqLM_apply]
      rw [hfn]
      exact ((isBKSpace_lp_infty 𝕜).continuous_coord n).comp continuous_subtype_val
    have hsum_cont : Continuous fun w : W ↦ ∑ j ∈ Finset.range (n + 1), A i j * w.1 j := by
      change Continuous fun w : (ℕ → 𝕜) × (ℕ → ConvergentSeq 𝕜) × E ↦
        ∑ j ∈ Finset.range (n + 1), A i j * w.1 j
      fun_prop
    exact isClosed_eq
      (heval.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
      hsum_cont
  · exact isClosed_eq
      ((cLimCLM 𝕜).continuous.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
      ((seqCoord 𝕜 ℕ i).continuous.comp (continuous_snd.comp continuous_snd))

/-- The canonical Zeller uniformity on `FKMatrixDomain 𝕜 E A`. -/
noncomputable instance FKMatrixDomain.instUniformSpace (A : ℕ → ℕ → 𝕜) :
    UniformSpace (FKMatrixDomain 𝕜 E A) :=
  UniformSpace.comap (fkMatrixDomainEmbed A) inferInstance

theorem isUniformInducing_fkMatrixDomainEmbed (A : ℕ → ℕ → 𝕜) :
    IsUniformInducing (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A) :=
  ⟨rfl⟩

instance FKMatrixDomain.instIsUniformAddGroup (A : ℕ → ℕ → 𝕜) :
    IsUniformAddGroup (FKMatrixDomain 𝕜 E A) := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := E)
  exact IsUniformAddGroup.comap (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A).toAddMonoidHom

instance FKMatrixDomain.instT2Space (A : ℕ → ℕ → 𝕜) :
    T2Space (FKMatrixDomain 𝕜 E A) := by
  have := IsFrechetSpace.t2Space (𝕜 := 𝕜) (E := E)
  have hemb : Topology.IsEmbedding (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A) :=
    ⟨(isUniformInducing_fkMatrixDomainEmbed A).isInducing, fkMatrixDomainEmbed_injective A⟩
  exact hemb.t2Space

instance FKMatrixDomain.instCompleteSpace (A : ℕ → ℕ → 𝕜) :
    CompleteSpace (FKMatrixDomain 𝕜 E A) := by
  have := IsFrechetSpace.completeSpace (𝕜 := 𝕜) (E := E)
  let R := Set.range (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A)
  have : CompleteSpace R := (isClosed_range_fkMatrixDomainEmbed A).completeSpace_coe
  let f : FKMatrixDomain 𝕜 E A → R := fun x ↦ ⟨fkMatrixDomainEmbed A x, ⟨x, rfl⟩⟩
  have hind : IsUniformInducing f := by
    rw [isUniformInducing_iff_uniformSpace]
    change UniformSpace.comap f (UniformSpace.comap Subtype.val _) =
      UniformSpace.comap (fkMatrixDomainEmbed A) _
    rw [← UniformSpace.comap_comap]; rfl
  exact (hind.completeSpace_congr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩).mpr inferInstance

/-- Coordinate evaluation linear map `x ↦ x_j` on `FKMatrixDomain 𝕜 E A`. -/
def fkMatrixDomainCoordLM (A : ℕ → ℕ → 𝕜) (j : ℕ) : FKMatrixDomain 𝕜 E A →ₗ[𝕜] 𝕜 where
  toFun x := x.toSeq j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem fkMatrixDomainCoordLM_apply (A : ℕ → ℕ → 𝕜) (j : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    fkMatrixDomainCoordLM A j x = x.toSeq j := (rfl)

/-- Coordinate seminorm `x ↦ ‖x_j‖` on `FKMatrixDomain 𝕜 E A`. -/
noncomputable def zellerCoordSeminorm (A : ℕ → ℕ → 𝕜) (j : ℕ) :
    Seminorm 𝕜 (FKMatrixDomain 𝕜 E A) :=
  (normSeminorm 𝕜 𝕜).comp (fkMatrixDomainCoordLM A j)

theorem zellerCoordSeminorm_def (A : ℕ → ℕ → 𝕜) (j : ℕ) :
    zellerCoordSeminorm (𝕜 := 𝕜) (E := E) A j =
      (normSeminorm 𝕜 𝕜).comp (fkMatrixDomainCoordLM A j) := (rfl)

@[simp]
theorem zellerCoordSeminorm_apply (A : ℕ → ℕ → 𝕜) (j : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    zellerCoordSeminorm A j x = ‖x.toSeq j‖ := (rfl)

/-- Row partial-sum seminorm `x ↦ ⨆ n, ‖∑_{j=0}^n A_{ij} x_j‖` on `FKMatrixDomain 𝕜 E A`. -/
noncomputable def zellerPartialSumSeminorm (A : ℕ → ℕ → 𝕜) (i : ℕ) :
    Seminorm 𝕜 (FKMatrixDomain 𝕜 E A) :=
  (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)).comp
    ((ConvergentSeq 𝕜).subtype.comp (fkMatrixDomainPartialSum A i))

theorem zellerPartialSumSeminorm_def (A : ℕ → ℕ → 𝕜) (i : ℕ) :
    zellerPartialSumSeminorm (𝕜 := 𝕜) (E := E) A i =
      (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)).comp
        ((ConvergentSeq 𝕜).subtype.comp (fkMatrixDomainPartialSum A i)) := (rfl)

@[simp]
theorem zellerPartialSumSeminorm_apply (A : ℕ → ℕ → 𝕜) (i : ℕ) (x : FKMatrixDomain 𝕜 E A) :
    zellerPartialSumSeminorm A i x =
      ⨆ n : ℕ, ‖∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j‖ :=
  norm_fkMatrixDomainPartialSum A i x

/-- Pullback target seminorm `x ↦ q (A x)` on `FKMatrixDomain 𝕜 E A`. -/
noncomputable def zellerTargetSeminorm (A : ℕ → ℕ → 𝕜) (q : Seminorm 𝕜 E) :
    Seminorm 𝕜 (FKMatrixDomain 𝕜 E A) :=
  q.comp (fkMatrixDomainToTargetLM A)

theorem zellerTargetSeminorm_def (A : ℕ → ℕ → 𝕜) (q : Seminorm 𝕜 E) :
    zellerTargetSeminorm A q = q.comp (fkMatrixDomainToTargetLM A) := (rfl)

@[simp]
theorem zellerTargetSeminorm_apply (A : ℕ → ℕ → 𝕜) (q : Seminorm 𝕜 E)
    (x : FKMatrixDomain 𝕜 E A) :
    zellerTargetSeminorm A q x = q (fkMatrixDomainToTarget x) := (rfl)

/-- The combined Zeller seminorm family on `FKMatrixDomain 𝕜 E A` associated to a seminorm family
`q` on `E`, indexed by `ℕ ⊕ ℕ ⊕ ι`. -/
noncomputable def zellerSeminorms {ι : Type*} (q : ι → Seminorm 𝕜 E) (A : ℕ → ℕ → 𝕜) :
    SeminormFamily 𝕜 (FKMatrixDomain 𝕜 E A) (ℕ ⊕ ℕ ⊕ ι) :=
  Sum.elim (zellerCoordSeminorm A)
    (Sum.elim (zellerPartialSumSeminorm A) (fun m ↦ zellerTargetSeminorm A (q m)))

@[simp]
theorem zellerSeminorms_inl {ι : Type*} (q : ι → Seminorm 𝕜 E) (A : ℕ → ℕ → 𝕜) (j : ℕ) :
    zellerSeminorms q A (Sum.inl j) = zellerCoordSeminorm A j := (rfl)

@[simp]
theorem zellerSeminorms_inr_inl {ι : Type*} (q : ι → Seminorm 𝕜 E) (A : ℕ → ℕ → 𝕜) (i : ℕ) :
    zellerSeminorms q A (Sum.inr (Sum.inl i)) = zellerPartialSumSeminorm A i := (rfl)

@[simp]
theorem zellerSeminorms_inr_inr {ι : Type*} (q : ι → Seminorm 𝕜 E) (A : ℕ → ℕ → 𝕜) (m : ι) :
    zellerSeminorms q A (Sum.inr (Sum.inr m)) = zellerTargetSeminorm A (q m) := (rfl)

/-- **Zeller's Seminorm Generation Theorem**: if `q` generates the topology of the FK-space `E`,
then `zellerSeminorms q A` generates the topology of `FKMatrixDomain 𝕜 E A`. -/
theorem withSeminorms_zellerSeminorms {ι : Type*} {q : ι → Seminorm 𝕜 E}
    (hq : WithSeminorms q) (A : ℕ → ℕ → 𝕜) :
    WithSeminorms (zellerSeminorms q A) := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := E)
  rw [SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf]
  have hE : (inferInstance : UniformSpace E) =
      ⨅ m : ι, (q m).toSeminormedAddCommGroup.toUniformSpace :=
    (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf q).mp hq
  have h1 : UniformSpace.comap (fun x : FKMatrixDomain 𝕜 E A ↦ x.toSeq)
      (inferInstance : UniformSpace (ℕ → 𝕜)) =
      ⨅ j : ℕ, (zellerCoordSeminorm A j).toSeminormedAddCommGroup.toUniformSpace := by
    rw [Pi.uniformSpace_eq, UniformSpace.comap_iInf]
    refine iInf_congr fun j ↦ ?_
    rw [← UniformSpace.comap_comap, uniformSpace_eq_normSeminorm (𝕜 := 𝕜) (F := 𝕜),
      zellerCoordSeminorm_def]
    exact uniformSpace_comap_seminorm (normSeminorm 𝕜 𝕜) (fkMatrixDomainCoordLM A j)
  have h2 : UniformSpace.comap (fun x : FKMatrixDomain 𝕜 E A ↦ fun i ↦
        fkMatrixDomainPartialSum A i x)
      (inferInstance : UniformSpace (ℕ → ConvergentSeq 𝕜)) =
      ⨅ i : ℕ, (zellerPartialSumSeminorm A i).toSeminormedAddCommGroup.toUniformSpace := by
    rw [Pi.uniformSpace_eq, UniformSpace.comap_iInf]
    refine iInf_congr fun i ↦ ?_
    rw [← UniformSpace.comap_comap]
    change UniformSpace.comap (fkMatrixDomainPartialSum A i)
        (UniformSpace.comap Subtype.val (inferInstance : UniformSpace (lp (fun _ : ℕ ↦ 𝕜) ∞))) = _
    rw [← UniformSpace.comap_comap,
      uniformSpace_eq_normSeminorm (𝕜 := 𝕜) (F := lp (fun _ : ℕ ↦ 𝕜) ∞),
      zellerPartialSumSeminorm_def]
    exact uniformSpace_comap_seminorm (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
      ((ConvergentSeq 𝕜).subtype.comp (fkMatrixDomainPartialSum A i))
  have h3 : UniformSpace.comap (fkMatrixDomainToTargetLM A) (inferInstance : UniformSpace E) =
      ⨅ m : ι, (zellerTargetSeminorm A (q m)).toSeminormedAddCommGroup.toUniformSpace := by
    rw [hE, UniformSpace.comap_iInf]
    refine iInf_congr fun m ↦ ?_
    rw [zellerTargetSeminorm_def]
    exact uniformSpace_comap_seminorm (q m) (fkMatrixDomainToTargetLM A)
  have hprod : (FKMatrixDomain.instUniformSpace (𝕜 := 𝕜) (E := E) A) =
      UniformSpace.comap (fun x : FKMatrixDomain 𝕜 E A ↦ x.toSeq) inferInstance ⊓
      (UniformSpace.comap (fun x : FKMatrixDomain 𝕜 E A ↦ fun i ↦
          fkMatrixDomainPartialSum A i x) inferInstance ⊓
        UniformSpace.comap (fkMatrixDomainToTargetLM A) inferInstance) := by
    change UniformSpace.comap (fkMatrixDomainEmbed A)
        (UniformSpace.comap Prod.fst inferInstance ⊓
          UniformSpace.comap Prod.snd
            (UniformSpace.comap Prod.fst inferInstance ⊓
              UniformSpace.comap Prod.snd inferInstance)) = _
    simp only [UniformSpace.comap_inf, ← UniformSpace.comap_comap]
    rfl
  rw [hprod, h1, h2, h3]
  simp_rw [iInf_sum]
  refine congrArg₂ (· ⊓ ·) (iInf_congr fun j ↦ ?_) (congrArg₂ (· ⊓ ·)
    (iInf_congr fun i ↦ ?_) (iInf_congr fun m ↦ ?_))
  · rw [zellerSeminorms_inl]
  · rw [zellerSeminorms_inr_inl]
  · rw [zellerSeminorms_inr_inr]

instance FKMatrixDomain.instIsFrechetSpace (A : ℕ → ℕ → 𝕜) :
    IsFrechetSpace 𝕜 (FKMatrixDomain 𝕜 E A) := by
  obtain ⟨q, _, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_zellerSeminorms hq A)

/-- **Zeller's FK-Domain Theorem**: `FKMatrixDomain 𝕜 E A` is an FK-space
(`IsFrechetSequenceSpace 𝕜 ℕ`). -/
noncomputable instance FKMatrixDomain.instIsFrechetSequenceSpace (A : ℕ → ℕ → 𝕜) :
    IsFrechetSequenceSpace 𝕜 ℕ (FKMatrixDomain 𝕜 E A) where
  coord j :=
    { toLinearMap := fkMatrixDomainCoordLM A j
      cont := by
        have hcont : Continuous (fkMatrixDomainEmbed (𝕜 := 𝕜) (E := E) A) :=
          (isUniformInducing_fkMatrixDomainEmbed A).isInducing.continuous
        exact (continuous_apply j).comp (continuous_fst.comp hcont) }
  coord_injective := fun x y h ↦ FKMatrixDomain.ext <| funext fun j ↦ by
    simpa only [ContinuousLinearMap.coe_mk', fkMatrixDomainCoordLM_apply] using congrFun h j

theorem seqCoordLM_fkMatrixDomain_apply (A : ℕ → ℕ → 𝕜) (x : FKMatrixDomain 𝕜 E A) (j : ℕ) :
    seqCoordLM 𝕜 (FKMatrixDomain 𝕜 E A) x j = x.toSeq j := (rfl)

theorem seqCoordLM_fkMatrixDomain_eq_toSeq (A : ℕ → ℕ → 𝕜) (x : FKMatrixDomain 𝕜 E A) :
    seqCoordLM 𝕜 (FKMatrixDomain 𝕜 E A) x = x.toSeq := (rfl)

theorem range_seqCoordLM_fkMatrixDomain (A : ℕ → ℕ → 𝕜) :
    Set.range (seqCoordLM 𝕜 (FKMatrixDomain 𝕜 E A)) =
      matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := by
  ext x
  simp only [Set.mem_range, seqCoordLM_fkMatrixDomain_eq_toSeq]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.mem, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Von Neumann boundedness characterization in Zeller's matrix domain `FKMatrixDomain 𝕜 E A`. -/
theorem isVonNBounded_fkMatrixDomain_iff (A : ℕ → ℕ → 𝕜) (S : Set (FKMatrixDomain 𝕜 E A)) :
    Bornology.IsVonNBounded 𝕜 S ↔
      (∀ j : ℕ, BddAbove ((fun x : FKMatrixDomain 𝕜 E A ↦ ‖x.toSeq j‖) '' S)) ∧
      (∀ i : ℕ, BddAbove
        ((fun x : FKMatrixDomain 𝕜 E A ↦
          ⨆ n : ℕ, ‖∑ j ∈ Finset.range (n + 1), A i j * x.toSeq j‖) '' S)) ∧
      Bornology.IsVonNBounded 𝕜 (fkMatrixDomainToTarget '' S) := by
  obtain ⟨q, _, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  have hz := withSeminorms_zellerSeminorms hq A
  rw [hz.isVonNBounded_iff_seminorm_bddAbove, hq.isVonNBounded_iff_seminorm_bddAbove]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun m ↦ ?_⟩
    · simpa only [zellerSeminorms_inl, zellerCoordSeminorm_apply] using h (Sum.inl j)
    · simpa only [zellerSeminorms_inr_inl, zellerPartialSumSeminorm_apply] using
        h (Sum.inr (Sum.inl i))
    · simpa only [zellerSeminorms_inr_inr, zellerTargetSeminorm_apply, Set.image_image] using
        h (Sum.inr (Sum.inr m))
  · rintro ⟨hcoord, hpart, htarget⟩ (j | i | m)
    · simpa only [zellerSeminorms_inl, zellerCoordSeminorm_apply] using hcoord j
    · simpa only [zellerSeminorms_inr_inl, zellerPartialSumSeminorm_apply] using hpart i
    · simpa only [zellerSeminorms_inr_inr, zellerTargetSeminorm_apply, Set.image_image] using
        htarget m

end ZellerFKDomain

/-! ### Section 3: Bennett's `ℓ₁ ⊆ X` and `A ∈ (ℓ₁ : X)` Theorems -/

section BennettL1

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

/-- **Bennett's `ℓ₁ ⊆ X` Theorem**: an FK-space `E` contains `ℓ₁` if and only if the unit
coordinate vectors `e^{(j)}` belong to `E` and form a von Neumann bounded subset of `E`. -/
theorem memL1Seq_subset_range_seqCoordLM_iff :
    {x : ℕ → 𝕜 | MemL1Seq x} ⊆ Set.range (seqCoordLM 𝕜 E) ↔
      ∃ u : ℕ → E, (∀ j : ℕ, seqCoordLM 𝕜 E (u j) = unitSeq j) ∧
        Bornology.IsVonNBounded 𝕜 (Set.range u) := by
  constructor
  · intro hsub
    have hex : ∀ x : lp (fun _ : ℕ ↦ 𝕜) 1, ∃ y : E, seqCoordLM 𝕜 E y = lpToSeqLM 𝕜 1 x :=
      fun x ↦ hsub (by rw [← range_lpToSeqLM_one 𝕜]; exact ⟨x, rfl⟩)
    choose T hT using hex
    let TLM : lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] E :=
      { toFun := T
        map_add' := fun x y ↦ seqCoordLM_injective 𝕜 E <| by rw [map_add, hT, hT, hT, map_add]
        map_smul' := fun c x ↦ seqCoordLM_injective 𝕜 E <| by
          rw [RingHom.id_apply, map_smul, hT, hT, map_smul] }
    have : IsFrechetSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := IsFrechetSpace.of_normed
    have hcont : Continuous TLM :=
      IsFrechetSequenceSpace.continuous_of_coord_continuous (𝕜 := 𝕜) (J := ℕ) TLM fun j ↦ by
        have heq : (fun x : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ seqCoord 𝕜 ℕ j (TLM x)) =
            fun x ↦ lpToSeqLM 𝕜 1 x j := by
          ext x; change seqCoordLM 𝕜 E (T x) j = _; rw [hT x]
        rw [heq]; exact (isBKSpace_lp_one 𝕜).continuous_coord j
    let TCLM : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E := ⟨TLM, hcont⟩
    refine ⟨fun j ↦ TCLM (lp.single 1 j (1 : 𝕜)), fun j ↦ ?_, ?_⟩
    · change seqCoordLM 𝕜 E (T (lp.single 1 j (1 : 𝕜))) = unitSeq j
      rw [hT]; ext k
      rw [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]
    · have hS : Bornology.IsVonNBounded 𝕜 (Set.range fun j : ℕ ↦ lp.single 1 j (1 : 𝕜)) := by
        rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, Set.range_subset_iff.mpr fun j ↦ ?_⟩
        simp [lp.norm_single]
      simpa only [← Set.range_comp, Function.comp_def] using hS.image TCLM
  · rintro ⟨u, hu, hbdd⟩ x hx
    obtain ⟨y, hy⟩ := exists_tendsto_sum_smul_of_isVonNBounded hbdd ((memL1Seq_def x).mp hx)
    refine ⟨y, ?_⟩
    ext k; rw [seqCoordLM_apply]
    have h1 : Tendsto (fun n : ℕ ↦ seqCoord 𝕜 ℕ k (∑ j ∈ Finset.range n, x j • u j))
        atTop (𝓝 (seqCoord 𝕜 ℕ k y)) := ((seqCoord 𝕜 ℕ k).continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n : ℕ ↦ seqCoord 𝕜 ℕ k (∑ j ∈ Finset.range n, x j • u j))
        atTop (𝓝 (x k)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [map_sum]; symm
      rw [Finset.sum_eq_single k]
      · rw [map_smul, smul_eq_mul, ← seqCoordLM_apply, hu k, unitSeq_self, mul_one]
      · intro j _ hjk
        rw [map_smul, smul_eq_mul, ← seqCoordLM_apply, hu j, unitSeq_ne (Ne.symm hjk), mul_zero]
      · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_of_succ_le hn))).elim
    exact tendsto_nhds_unique h1 h2

/-- **Bennett's `A ∈ (ℓ₁ : X)` Theorem**: an infinite matrix `A` maps `ℓ₁` into an FK-space `E`
if and only if the columns of `A` belong to `E` and form a von Neumann bounded subset of `E`. -/
theorem memMatrixClass_l1_iff_exists_columns_bounded (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemL1Seq x} (Set.range (seqCoordLM 𝕜 E)) ↔
      ∃ c : ℕ → E, (∀ j : ℕ, seqCoordLM 𝕜 E (c j) = fun i ↦ A i j) ∧
        Bornology.IsVonNBounded 𝕜 (Set.range c) := by
  rw [memMatrixClass_iff_subset_matrixDomain, ← range_seqCoordLM_fkMatrixDomain A,
    memL1Seq_subset_range_seqCoordLM_iff]
  constructor
  · rintro ⟨u, hu, hbdd⟩
    refine ⟨fun j ↦ fkMatrixDomainToTarget (u j), fun j ↦ ?_, ?_⟩
    · rw [seqCoordLM_fkMatrixDomainToTarget, ← seqCoordLM_fkMatrixDomain_eq_toSeq, hu j,
        matrixTransform_unitSeq]
    · have htarget := ((isVonNBounded_fkMatrixDomain_iff A (Set.range u)).mp hbdd).2.2
      simpa only [← Set.range_comp, Function.comp_def] using htarget
  · rintro ⟨c, hc, hbdd⟩
    have humem : ∀ j : ℕ, (unitSeq j : ℕ → 𝕜) ∈ matrixDomain A (Set.range (seqCoordLM 𝕜 E)) :=
      fun j ↦ mem_matrixDomain_iff.mpr
        ⟨fun i ↦ memCSSeq_of_eventually_zero (N := j) fun k hk ↦ by
            simp [unitSeq_ne (Nat.ne_of_gt hk)],
         c j, by rw [hc j, matrixTransform_unitSeq]⟩
    let u : ℕ → FKMatrixDomain 𝕜 E A := fun j ↦ ⟨unitSeq j, humem j⟩
    have htarget_u : ∀ j : ℕ, fkMatrixDomainToTarget (u j) = c j := fun j ↦
      seqCoordLM_injective 𝕜 E <| by
        rw [seqCoordLM_fkMatrixDomainToTarget, hc j]; exact matrixTransform_unitSeq A j
    refine ⟨u, fun j ↦ seqCoordLM_fkMatrixDomain_eq_toSeq A (u j),
      (isVonNBounded_fkMatrixDomain_iff A (Set.range u)).mpr ⟨?_, ?_, ?_⟩⟩
    · intro k; refine ⟨1, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change ‖(unitSeq j : ℕ → 𝕜) k‖ ≤ 1
      rw [unitSeq_apply]; split_ifs <;> simp
    · intro i
      have hb_i : Bornology.IsVonNBounded 𝕜 (Set.range fun j ↦ seqCoord 𝕜 ℕ i (c j)) := by
        simpa only [← Set.range_comp, Function.comp_def] using hbdd.image (seqCoord 𝕜 ℕ i)
      rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0] at hb_i
      obtain ⟨M, hM⟩ := hb_i
      have hM0 : 0 ≤ M := by
        have h0 := hM ⟨0, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at h0
        exact (norm_nonneg _).trans h0
      refine ⟨M, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ciSup_le fun n ↦ ?_
      have hsum : ∑ k ∈ Finset.range (n + 1), A i k * (unitSeq j : ℕ → 𝕜) k =
          if j ≤ n then A i j else 0 := by
        by_cases hjn : j ≤ n
        · rw [Finset.sum_eq_single j]
          · simp [hjn]
          · intro k _ hkj; simp [unitSeq_ne hkj]
          · intro hj; exact (hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).elim
        · rw [Finset.sum_eq_zero, ite_eq_right_iff.mpr fun h ↦ (hjn h).elim]
          intro k hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [unitSeq_ne (by omega : k ≠ j)]
      rw [show (u j).toSeq = unitSeq j from rfl, hsum]
      split_ifs
      · have hle := hM ⟨j, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right, ← seqCoordLM_apply, hc j] using hle
      · rw [norm_zero]; exact hM0
    · have himg : fkMatrixDomainToTarget '' Set.range u = Set.range c := by
        ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, htarget_u]
      rw [himg]; exact hbdd

end BennettL1

/-! ### Section 4: Bennett's `bv₀ ⊆ X`, `bv ⊆ X`, and `A ∈ (bv₀ : X)` Theorems -/

section BennettBV

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

private lemma bv0ToSeqLM_symm_single (n : ℕ) :
    bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜))) =
      ∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜) := by
  ext k
  rw [bv0ToSeqLM_bv0ForwardDiffEquiv_symm, partialUnitSeq_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim, tsum_eq_single (n - k)]
    · have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
      simp [lp.single_apply, hadd]
    · intro j hj; have hne : k + j ≠ n := by omega
      simp [lp.single_apply, hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    have hzero : ∀ j : ℕ, (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)) (k + j) = 0 := fun j ↦ by
      have hne : k + j ≠ n := by omega
      simp [lp.single_apply, hne]
    simp_rw [hzero, tsum_zero]

private lemma telescope_sub_Ico (x : ℕ → 𝕜) {k N : ℕ} (hkN : k ≤ N) :
    ∑ j ∈ Finset.Ico k N, (x j - x (j + 1)) = x k - x N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : k ≤ k + m := Nat.le_add_right k m
    rw [show k + (m + 1) = (k + m) + 1 by omega, Finset.sum_Ico_succ_top hle, ih hle]
    abel

/-- **Bennett's `bv₀ ⊆ X` Theorem**: an FK-space `E` contains `bv₀` if and only if the partial
sums `∑_{j=0}^n e^{(j)}` belong to `E` and form a von Neumann bounded subset of `E`. -/
theorem memBv0Seq_subset_range_seqCoordLM_iff :
    {x : ℕ → 𝕜 | MemBv0Seq x} ⊆ Set.range (seqCoordLM 𝕜 E) ↔
      ∃ w : ℕ → E,
        (∀ n : ℕ, seqCoordLM 𝕜 E (w n) = ∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) ∧
        Bornology.IsVonNBounded 𝕜 (Set.range w) := by
  constructor
  · intro hsub
    have hex : ∀ x : bv0Submodule 𝕜, ∃ y : E, seqCoordLM 𝕜 E y = bv0ToSeqLM 𝕜 x :=
      fun x ↦ hsub (by rw [← range_bv0ToSeqLM 𝕜]; exact ⟨x, rfl⟩)
    choose T hT using hex
    let TLM : bv0Submodule 𝕜 →ₗ[𝕜] E :=
      { toFun := T
        map_add' := fun x y ↦ seqCoordLM_injective 𝕜 E <| by rw [map_add, hT, hT, hT, map_add]
        map_smul' := fun c x ↦ seqCoordLM_injective 𝕜 E <| by
          rw [RingHom.id_apply, map_smul, hT, hT, map_smul] }
    have : IsFrechetSpace 𝕜 (BVSeq 𝕜 1) := IsFrechetSpace.of_normed
    have : IsFrechetSpace 𝕜 (bv0Submodule 𝕜) :=
      IsFrechetSpace.submodule_of_isClosed (isClosed_bv0Submodule 𝕜)
    have hcont : Continuous TLM :=
      IsFrechetSequenceSpace.continuous_of_coord_continuous (𝕜 := 𝕜) (J := ℕ) TLM fun j ↦ by
        have heq : (fun x : bv0Submodule 𝕜 ↦ seqCoord 𝕜 ℕ j (TLM x)) =
            fun x ↦ bv0ToSeqLM 𝕜 x j := by
          ext x; change seqCoordLM 𝕜 E (T x) j = _; rw [hT x]
        rw [heq]; exact (isBKSpace_bv0Submodule 𝕜).continuous_coord j
    let TCLM : bv0Submodule 𝕜 →L[𝕜] E := ⟨TLM, hcont⟩
    let Φ : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E :=
      TCLM.comp (bv0ForwardDiffEquiv 𝕜).symm.toContinuousLinearMap
    refine ⟨fun n ↦ Φ (lp.single 1 n (1 : 𝕜)), fun n ↦ ?_, ?_⟩
    · change seqCoordLM 𝕜 E (T ((bv0ForwardDiffEquiv 𝕜).symm (lp.single 1 n (1 : 𝕜)))) = _
      rw [hT, bv0ToSeqLM_symm_single]
    · have hS : Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ lp.single 1 n (1 : 𝕜)) := by
        rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, Set.range_subset_iff.mpr fun n ↦ ?_⟩
        simp [lp.norm_single]
      simpa only [← Set.range_comp, Function.comp_def] using hS.image Φ
  · rintro ⟨w, hw, hbdd⟩ x hx
    obtain ⟨hbv, hc0⟩ := (memBv0Seq_def x).mp hx
    have hsumm : Summable fun j : ℕ ↦ ‖x j - x (j + 1)‖ := by
      simpa only [norm_sub_rev] using (memBvSeq_def x).mp hbv
    obtain ⟨y, hy⟩ := exists_tendsto_sum_smul_of_isVonNBounded hbdd hsumm
    refine ⟨y, ?_⟩
    ext k; rw [seqCoordLM_apply]
    have h1 : Tendsto
        (fun N : ℕ ↦ seqCoord 𝕜 ℕ k (∑ j ∈ Finset.range N, (x j - x (j + 1)) • w j))
        atTop (𝓝 (seqCoord 𝕜 ℕ k y)) := ((seqCoord 𝕜 ℕ k).continuous.tendsto y).comp hy
    have h2 : Tendsto
        (fun N : ℕ ↦ seqCoord 𝕜 ℕ k (∑ j ∈ Finset.range N, (x j - x (j + 1)) • w j))
        atTop (𝓝 (x k)) := by
      have hsub_tend : Tendsto (fun N : ℕ ↦ x k - x N) atTop (𝓝 (x k)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub ((memC0Seq_def x).mp hc0)
      refine hsub_tend.congr' ?_
      filter_upwards [eventually_ge_atTop k] with N hNk
      rw [map_sum]
      have hterm : ∀ j : ℕ, seqCoord 𝕜 ℕ k ((x j - x (j + 1)) • w j) =
          if k ≤ j then x j - x (j + 1) else 0 := fun j ↦ by
        rw [map_smul, smul_eq_mul, ← seqCoordLM_apply, hw j, partialUnitSeq_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_range_add_sum_Ico _ hNk]
      have h0 : ∑ j ∈ Finset.range k, (if k ≤ j then x j - x (j + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hj; omega
      have hico : ∑ j ∈ Finset.Ico k N, (if k ≤ j then x j - x (j + 1) else 0) =
          ∑ j ∈ Finset.Ico k N, (x j - x (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Ico.mp hj).1).elim
      rw [h0, zero_add, hico, telescope_sub_Ico x hNk]
    exact tendsto_nhds_unique h1 h2

/-- **Bennett's `bv ⊆ X` Theorem**: an FK-space `E` contains `bv` if and only if `e ∈ E` and
the partial sums `∑_{j=0}^n e^{(j)}` belong to `E` and form a von Neumann bounded subset of
`E`. -/
theorem memBvSeq_subset_range_seqCoordLM_iff :
    {x : ℕ → 𝕜 | MemBvSeq x} ⊆ Set.range (seqCoordLM 𝕜 E) ↔
      (constOneSeq : ℕ → 𝕜) ∈ Set.range (seqCoordLM 𝕜 E) ∧
        ∃ w : ℕ → E,
          (∀ n : ℕ, seqCoordLM 𝕜 E (w n) = ∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) ∧
          Bornology.IsVonNBounded 𝕜 (Set.range w) := by
  rw [← memBv0Seq_subset_range_seqCoordLM_iff]
  constructor
  · intro hsub
    exact ⟨hsub memBvSeq_constOneSeq, bv0_ssubset_bv.subset.trans hsub⟩
  · rintro ⟨⟨eVec, heVec⟩, hbv0⟩ x hx
    obtain ⟨l, hl⟩ := (memConvergentSeq_def x).mp hx.memConvergentSeq
    let z : ℕ → 𝕜 := x - l • (constOneSeq : ℕ → 𝕜)
    have hz_bv0 : MemBv0Seq z := by
      refine (memBv0Seq_def z).mpr ⟨(memBvSeq_def z).mpr ?_, (memC0Seq_def z).mpr ?_⟩
      · have hdiff : (fun k : ℕ ↦ ‖z (k + 1) - z k‖) = fun k ↦ ‖x (k + 1) - x k‖ := by
          ext k; simp [z]
        rw [hdiff]; exact (memBvSeq_def x).mp hx
      · have hsub_lim : Tendsto (fun n ↦ x n - l) atTop (𝓝 0) := by
          simpa only [sub_self] using hl.sub (tendsto_const_nhds (x := l))
        have hzeq : z = fun n ↦ x n - l := by ext n; simp [z]
        rw [hzeq]
        exact hsub_lim
    obtain ⟨uz, huz⟩ := hbv0 hz_bv0
    refine ⟨uz + l • eVec, ?_⟩
    rw [map_add, map_smul, huz, heVec]; simp [z]

/-- **Bennett's `A ∈ (bv₀ : X)` Theorem**: an infinite matrix `A` maps `bv₀` into an FK-space `E`
if and only if the columns of `A` belong to `E` and their partial sums `∑_{j=0}^n A_{·, j}` form
a von Neumann bounded subset of `E`. -/
theorem memMatrixClass_bv0_iff_exists_column_partialSums_bounded (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x : ℕ → 𝕜 | MemBv0Seq x} (Set.range (seqCoordLM 𝕜 E)) ↔
      ∃ c : ℕ → E, (∀ j : ℕ, seqCoordLM 𝕜 E (c j) = fun i ↦ A i j) ∧
        Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), c j) := by
  rw [memMatrixClass_iff_subset_matrixDomain, ← range_seqCoordLM_fkMatrixDomain A,
    memBv0Seq_subset_range_seqCoordLM_iff]
  constructor
  · rintro ⟨w, hw, hbdd⟩
    have htarget_sum : ∀ n : ℕ,
        seqCoordLM 𝕜 E (fkMatrixDomainToTarget (w n)) =
          fun i ↦ ∑ j ∈ Finset.range (n + 1), A i j := fun n ↦ by
      rw [seqCoordLM_fkMatrixDomainToTarget, ← seqCoordLM_fkMatrixDomain_eq_toSeq, hw n]
      ext i; exact matrixTransform_partialUnitSeq A n i
    let c : ℕ → E := fun j ↦
      match j with
      | 0 => fkMatrixDomainToTarget (w 0)
      | j + 1 => fkMatrixDomainToTarget (w (j + 1)) - fkMatrixDomainToTarget (w j)
    have hcsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), c j = fkMatrixDomainToTarget (w n) := by
      intro n; induction n with
      | zero => simp [c]
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp [c]
    refine ⟨c, fun j ↦ ?_, ?_⟩
    · cases j with
      | zero => simpa [c] using htarget_sum 0
      | succ j => simp only [c, map_sub, htarget_sum]; ext i; simp [Finset.sum_range_succ]
    · have htarget := ((isVonNBounded_fkMatrixDomain_iff A (Set.range w)).mp hbdd).2.2
      have heq : (Set.range fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), c j) =
          fkMatrixDomainToTarget '' Set.range w := by
        ext y; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, hcsum]
      rw [heq]; exact htarget
  · rintro ⟨c, hc, hbdd⟩
    have hwmem : ∀ n : ℕ,
        (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) ∈
          matrixDomain A (Set.range (seqCoordLM 𝕜 E)) := fun n ↦
      mem_matrixDomain_iff.mpr
        ⟨fun i ↦ memCSSeq_of_eventually_zero (N := n) fun k hk ↦ by
            rw [partialUnitSeq_apply, ite_eq_right_iff.mpr (by omega), mul_zero],
         ∑ j ∈ Finset.range (n + 1), c j, by
            ext i; rw [map_sum, Finset.sum_apply, matrixTransform_partialUnitSeq]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hc k]⟩
    let w : ℕ → FKMatrixDomain 𝕜 E A :=
      fun n ↦ ⟨∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜), hwmem n⟩
    have htarget_w : ∀ n : ℕ, fkMatrixDomainToTarget (w n) = ∑ j ∈ Finset.range (n + 1), c j :=
      fun n ↦ seqCoordLM_injective 𝕜 E <| by
        rw [seqCoordLM_fkMatrixDomainToTarget, map_sum]
        ext i; rw [Finset.sum_apply]
        change matrixTransform A (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) i = _
        rw [matrixTransform_partialUnitSeq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    refine ⟨w, fun n ↦ seqCoordLM_fkMatrixDomain_eq_toSeq A (w n),
      (isVonNBounded_fkMatrixDomain_iff A (Set.range w)).mpr ⟨?_, ?_, ?_⟩⟩
    · intro k; refine ⟨1, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      change ‖(∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) k‖ ≤ 1
      rw [partialUnitSeq_apply]; split_ifs <;> simp
    · intro i
      have hb_i : Bornology.IsVonNBounded 𝕜
          (Set.range fun r : ℕ ↦ seqCoord 𝕜 ℕ i (∑ j ∈ Finset.range (r + 1), c j)) := by
        simpa only [← Set.range_comp, Function.comp_def] using hbdd.image (seqCoord 𝕜 ℕ i)
      rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0] at hb_i
      obtain ⟨M, hM⟩ := hb_i
      refine ⟨M, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ciSup_le fun m ↦ ?_
      have hsum : ∑ k ∈ Finset.range (m + 1), A i k * (w n).toSeq k =
          seqCoord 𝕜 ℕ i (∑ j ∈ Finset.range (min m n + 1), c j) := by
        have hterm : ∀ k : ℕ, A i k * (w n).toSeq k = if k ≤ n then A i k else 0 := fun k ↦ by
          change A i k * (∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜)) k = _
          rw [partialUnitSeq_apply]; split_ifs <;> simp
        simp_rw [hterm, map_sum, ← seqCoordLM_apply, hc]
        have hsub : Finset.range (min m n + 1) ⊆ Finset.range (m + 1) :=
          Finset.range_mono (Nat.add_le_add_right (min_le_left m n) 1)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right m n)
          exact ite_eq_left_iff.mpr fun h ↦ (h hkn).elim
        · intro k hkm hknot
          have hgt : ¬ k ≤ n := by simp only [Finset.mem_range] at hkm hknot; omega
          exact ite_eq_right_iff.mpr fun h ↦ (hgt h).elim
      rw [hsum]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM ⟨min m n, rfl⟩
    · have himg : fkMatrixDomainToTarget '' Set.range w =
          Set.range fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), c j := by
        ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, htarget_w]
      rw [himg]; exact hbdd

end BennettBV

/-! ### Section 5: Snyder's Co-null FK-Spaces and Bennett's Co-null Corollary -/

section ConullFKSpace

/-- **Snyder's co-null FK-space**: an FK-space `E` containing `φ ∪ {e}` such that
`∑_{j=0}^n e^{(j)} → e` weakly in `E`, i.e., `f (∑_{j=0}^n e^{(j)}) → f e` for every continuous
linear functional `f : StrongDual 𝕜 E`. -/
def IsConullFKSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 ℕ E] : Prop :=
  ∃ (u : ℕ → E) (eVec : E),
    (∀ j : ℕ, seqCoordLM 𝕜 E (u j) = unitSeq j) ∧
    seqCoordLM 𝕜 E eVec = constOneSeq ∧
    ∀ f : StrongDual 𝕜 E,
      Tendsto (fun n : ℕ ↦ f (∑ j ∈ Finset.range (n + 1), u j)) atTop (𝓝 (f eVec))

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

theorem isConullFKSpace_def :
    IsConullFKSpace 𝕜 E ↔
      ∃ (u : ℕ → E) (eVec : E),
        (∀ j : ℕ, seqCoordLM 𝕜 E (u j) = unitSeq j) ∧
        seqCoordLM 𝕜 E eVec = constOneSeq ∧
        ∀ f : StrongDual 𝕜 E,
          Tendsto (fun n : ℕ ↦ f (∑ j ∈ Finset.range (n + 1), u j)) atTop (𝓝 (f eVec)) :=
  Iff.rfl

/-- Every co-null FK-space contains `φ` (all finitely supported sequences) and `e`. -/
theorem IsConullFKSpace.memFinSeq_subset_and_constOneSeq (h : IsConullFKSpace 𝕜 E) :
    {x : ℕ → 𝕜 | MemFinSeq x} ⊆ Set.range (seqCoordLM 𝕜 E) ∧
      (constOneSeq : ℕ → 𝕜) ∈ Set.range (seqCoordLM 𝕜 E) := by
  obtain ⟨u, eVec, hu, heVec, _⟩ := h
  refine ⟨fun x hx ↦ ?_, ⟨eVec, heVec⟩⟩
  have hfin : (Function.support x).Finite := (memFinSeq_def x).mp hx
  refine ⟨∑ j ∈ hfin.toFinset, x j • u j, ?_⟩
  ext k; rw [map_sum, Finset.sum_apply]
  by_cases hkx : x k = 0
  · rw [hkx]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hu j]
    by_cases hjk : k = j
    · subst hjk; simp [hkx]
    · simp [unitSeq_ne hjk]
  · have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Function.mem_support.mpr hkx)
    rw [Finset.sum_eq_single k]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, hu k, unitSeq_self, mul_one]
    · intro j _ hjk
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hu j, unitSeq_ne (Ne.symm hjk), mul_zero]
    · intro hk; exact (hk hmem).elim

/-- **Bennett's Co-null Corollary**: every co-null FK-space contains `bv`. -/
theorem memBvSeq_subset_range_seqCoordLM_of_isConullFKSpace (h : IsConullFKSpace 𝕜 E) :
    {x : ℕ → 𝕜 | MemBvSeq x} ⊆ Set.range (seqCoordLM 𝕜 E) := by
  obtain ⟨u, eVec, hu, heVec, hweak⟩ := h
  let w : ℕ → E := fun n ↦ ∑ j ∈ Finset.range (n + 1), u j
  refine memBvSeq_subset_range_seqCoordLM_iff.mpr ⟨⟨eVec, heVec⟩, w, ?_, ?_⟩
  · intro n; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hu j
  · obtain ⟨q, _, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
    have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := E)
    rw [hq.isVonNBounded_iff_seminorm_bddAbove]
    intro m
    let π : E →L[𝕜] (q m).LocalCompletion :=
      ⟨(q m).toLocalCompletion, (q m).continuous_toLocalCompletion (hq.continuous_seminorm m)⟩
    let g : ℕ → StrongDual 𝕜 (q m).LocalCompletion →L[𝕜] 𝕜 :=
      fun n ↦ NormedSpace.inclusionInDoubleDual 𝕜 (q m).LocalCompletion (π (w n))
    have hpt : ∀ φ : StrongDual 𝕜 (q m).LocalCompletion, ∃ C : ℝ, ∀ n : ℕ, ‖g n φ‖ ≤ C := by
      intro φ
      have htend : Tendsto (fun n ↦ g n φ) atTop (𝓝 ((φ.comp π) eVec)) := by
        simpa only [g, NormedSpace.dual_def, ContinuousLinearMap.comp_apply] using
          hweak (φ.comp π)
      obtain ⟨C, hC⟩ :=
        isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ htend)
      exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus hpt
    refine ⟨C', ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hnorm : q m (w n) = ‖g n‖ := by
      calc q m (w n)
          = ‖(q m).toLocalCompletion (w n)‖ := ((q m).norm_toLocalCompletion (w n)).symm
        _ = ‖NormedSpace.inclusionInDoubleDualLi (E := (q m).LocalCompletion) 𝕜 (π (w n))‖ :=
            (NormedSpace.inclusionInDoubleDualLi
              (E := (q m).LocalCompletion) 𝕜).norm_map _ |>.symm
        _ = ‖g n‖ := rfl
    rw [hnorm]; exact hC' n

end ConullFKSpace

/-- Non-vacuity witness: the full sequence space `ω = ℕ → 𝕜` (with the product topology) is a
co-null FK-space. -/
theorem isConullFKSpace_pi (𝕜 : Type*) [RCLike 𝕜] :
    @IsConullFKSpace 𝕜 (ℕ → 𝕜) _ _ _ _
      { toIsFrechetSpace := IsFrechetSpace.pi (hE := fun _ ↦ IsFrechetSpace.of_normed)
        coord := fun j ↦
          { toFun := fun x ↦ x j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := continuous_apply j }
        coord_injective := fun _ _ h ↦ h } := by
  let _ : IsFrechetSequenceSpace 𝕜 ℕ (ℕ → 𝕜) :=
    { toIsFrechetSpace := IsFrechetSpace.pi (hE := fun _ ↦ IsFrechetSpace.of_normed)
      coord := fun j ↦
        { toFun := fun x ↦ x j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_apply j }
      coord_injective := fun _ _ h ↦ h }
  refine ⟨fun j ↦ (unitSeq j : ℕ → 𝕜), (constOneSeq : ℕ → 𝕜), fun j ↦ rfl, rfl, fun f ↦ ?_⟩
  have htend_seq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (unitSeq j : ℕ → 𝕜))
      atTop (𝓝 (constOneSeq : ℕ → 𝕜)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [partialUnitSeq_apply, ite_eq_left_iff.mpr fun h ↦ (h hn).elim, constOneSeq_apply]
  exact (f.continuous.tendsto _).comp htend_seq

end Papers.arxiv_1403_1720
