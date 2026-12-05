module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Riesz Bases

Self-contained Hilbert-space definitions and characterizations of Riesz sequences and Riesz bases
used in the formalization of Alp Arslan Kıraç, *On the Riesz Basisness of Systems Composed of Root
Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `Papers.«arxiv-1407.0216».SturmLiouville.IsRieszSequence`: two-sided $\ell^2$ synthesis bounds on
  finitely supported linear combinations.
* `Papers.«arxiv-1407.0216».SturmLiouville.IsRieszBasis`: a Riesz sequence with dense linear span.
* `Papers.«arxiv-1407.0216».SturmLiouville.isRieszBasis_comp_equiv_iff`: invariance of Riesz bases
  under index reparametrization.
* `Papers.«arxiv-1407.0216».SturmLiouville.IsRieszBasis.of_hilbertBasis_cle`,
  `Papers.«arxiv-1407.0216».SturmLiouville.isRieszBasis_iff_exists_hilbertBasis_cle`:
  characterization of Riesz bases in a complete Hilbert space as images of a `HilbertBasis` under
  a continuous linear automorphism.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

section RieszBasisDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is an `(A, B)`-Riesz sequence if `0 < A ≤ B` and every
finitely supported `c : ι →₀ 𝕜` satisfies the two-sided `ℓ²` synthesis bounds with `A, B`. -/
def IsRieszSequence (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
    A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
      ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2)

variable (𝕜) in
/-- Definitional equation for `IsRieszSequence`. -/
theorem isRieszSequence_def (v : ι → H) (A B : ℝ) : IsRieszSequence 𝕜 v A B =
    (0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
      A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2)) := by rfl

/-- Characterization of `IsRieszSequence`. -/
theorem isRieszSequence_iff {v : ι → H} {A B : ℝ} : IsRieszSequence 𝕜 v A B ↔
    0 < A ∧ A ≤ B ∧ ∀ c : ι →₀ 𝕜,
      A * (∑ i ∈ c.support, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ c.support, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ c.support, ‖c i‖ ^ 2) := by rfl

/-- Characterization of `(A, B)`-Riesz sequences via arbitrary `Finset` sums. -/
theorem isRieszSequence_iff_finset {v : ι → H} {A B : ℝ} :
    IsRieszSequence 𝕜 v A B ↔ 0 < A ∧ A ≤ B ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
      A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * (∑ i ∈ s, ‖c i‖ ^ 2) := by
  classical
  refine ⟨fun ⟨hA, hAB, hc⟩ ↦ ⟨hA, hAB, fun s c ↦ ?_⟩,
    fun ⟨hA, hAB, hs⟩ ↦ ⟨hA, hAB, fun c ↦ hs c.support c⟩⟩
  let c₀ : ι →₀ 𝕜 := Finsupp.onFinset s (fun i ↦ if i ∈ s then c i else 0)
    fun i hi ↦ by by_contra his; simp [his] at hi
  have hsub : c₀.support ⊆ s := Finsupp.support_onFinset_subset
  have hzero : ∀ i ∈ s, i ∉ c₀.support → c i = 0 := fun i hi hni ↦ by
    simpa [c₀, hi] using Finsupp.notMem_support_iff.mp hni
  have hsum_norm : ∑ i ∈ c₀.support, ‖c₀ i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
    (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
      (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
  have hsum_vec : ∑ i ∈ c₀.support, c₀ i • v i = ∑ i ∈ s, c i • v i :=
    (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
      (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
  simpa [hsum_norm, hsum_vec] using hc c₀

variable (𝕜) in
/-- An `(A, B)`-Riesz basis of `H` is an `(A, B)`-Riesz sequence with dense `𝕜`-linear span. -/
def IsRieszBasis (v : ι → H) (A B : ℝ) : Prop :=
  IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H)

variable (𝕜) in
/-- Definitional equation for `IsRieszBasis`. -/
theorem isRieszBasis_def (v : ι → H) (A B : ℝ) : IsRieszBasis 𝕜 v A B =
    (IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H)) := by rfl

/-- Characterization of `IsRieszBasis`. -/
theorem isRieszBasis_iff {v : ι → H} {A B : ℝ} : IsRieszBasis 𝕜 v A B ↔
    IsRieszSequence 𝕜 v A B ∧ Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by rfl

/-- Equivalence of `IsRieszSequence` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszSequence_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsRieszSequence 𝕜 (v ∘ σ) A B ↔ IsRieszSequence 𝕜 v A B := by
  classical
  simp only [isRieszSequence_iff_finset, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.symm.toEmbedding) (c ∘ σ),
      fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.toEmbedding) (c ∘ σ.symm)⟩

/-- Equivalence of `IsRieszBasis` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszBasis_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsRieszBasis 𝕜 (v ∘ σ) A B ↔ IsRieszBasis 𝕜 v A B := by
  rw [isRieszBasis_iff, isRieszBasis_iff, isRieszSequence_comp_equiv_iff, σ.surjective.range_comp]

end RieszBasisDefs

section RieszBasisCharacterization

variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

private lemma dense_span_range_map_cle {v : ι → H} (T : H ≃L[𝕜] H')
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) :
    Dense (Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) : Set H') := by
  have himg : T '' (Submodule.span 𝕜 (Set.range v) : Set H) =
      (Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) : Set H') := by
    have hmap : Submodule.map T.toLinearMap (Submodule.span 𝕜 (Set.range v)) =
        Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]; ext y; simp
  rw [← himg]
  exact T.surjective.denseRange.dense_image T.continuous hd

/-- Explicit Riesz basis bounds for the image of a `HilbertBasis` under a continuous linear
equivalence `T : H ≃L[𝕜] H'` on a nontrivial Hilbert space: `A = ‖T.symm‖⁻¹ ^ 2`, `B = ‖T‖ ^ 2`. -/
theorem IsRieszBasis.of_hilbertBasis_cle_bounds [Nontrivial H] (e : HilbertBasis ι 𝕜 H)
    (T : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ T (e i)) (‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2) (‖(T : H →L[𝕜] H')‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hTinv_pos : 0 < ‖(T.symm : H' →L[𝕜] H)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hx₀ (by
      have h0' : (T.symm : H' →L[𝕜] H) (T x₀) = 0 := by simp [h0]
      simpa using h0')
  have hAB : ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 ≤ ‖(T : H →L[𝕜] H')‖ ^ 2 := by
    have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have h1 : ‖x₀‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x₀‖) :=
      calc ‖x₀‖ = ‖(T.symm : H' →L[𝕜] H) ((T : H →L[𝕜] H') x₀)‖ := by simp
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H') x₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    have hprod : 1 ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H')‖ :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hx_pos
    exact pow_le_pow_left₀ (inv_nonneg.mpr hTinv_pos.le)
      ((inv_le_iff_one_le_mul₀' hTinv_pos).mpr hprod) 2
  refine isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
    ⟨sq_pos_of_pos (inv_pos.mpr hTinv_pos), hAB, fun s c ↦ ?_⟩,
    dense_span_range_map_cle T (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)⟩
  set x : H := ∑ i ∈ s, c i • e i
  have hTx : ∑ i ∈ s, c i • T (e i) = T x := by simp [x, map_sum, map_smul]
  have hx_sq : ‖x‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    simpa [x, LinearIsometry.toSpanSingleton_apply] using
      e.orthonormal.orthogonalFamily.norm_sum c s
  rw [hTx, ← hx_sq]
  refine ⟨?_, ?_⟩
  · have hinv : ‖x‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T x‖ := by
      simpa using (T.symm : H' →L[𝕜] H).le_opNorm (T x)
    calc ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ‖x‖ ^ 2
        = (‖(T.symm : H' →L[𝕜] H)‖⁻¹ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ‖T x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀ hTinv_pos).mpr hinv) 2
  · calc ‖T x‖ ^ 2 ≤ (‖(T : H →L[𝕜] H')‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T : H →L[𝕜] H').le_opNorm x) 2
      _ = ‖(T : H →L[𝕜] H')‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

/-- The image of a `HilbertBasis` under any continuous linear equivalence `T : H ≃L[𝕜] H'` is a
Riesz basis of `H'`. -/
theorem IsRieszBasis.of_hilbertBasis_cle (e : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H') :
    ∃ A B : ℝ, IsRieszBasis 𝕜 (fun i ↦ T (e i)) A B := by
  by_cases hH : Nontrivial H
  · exact ⟨‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2, ‖(T : H →L[𝕜] H')‖ ^ 2,
      IsRieszBasis.of_hilbertBasis_cle_bounds e T⟩
  · rw [not_nontrivial_iff_subsingleton] at hH
    have : Subsingleton H' := T.symm.injective.subsingleton
    refine ⟨1, 1, isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
      ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩, fun y ↦ ?_⟩⟩
    · have hempty : IsEmpty ι := ⟨fun i ↦ by
        have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
        rw [Subsingleton.elim (e i) 0, norm_zero] at h1
        exact zero_ne_one h1⟩
      simp [Finset.eq_empty_of_isEmpty s]
    · rw [Subsingleton.elim y 0]; exact subset_closure (Submodule.zero_mem _)

/-- **Characterization of Riesz bases**: in a complete Hilbert space `H`, a family `v : ι → H` is a
Riesz basis (for some bounds `0 < A ≤ B`) if and only if it is the image of some `HilbertBasis` of
`H` under a continuous linear automorphism `T : H ≃L[𝕜] H`. -/
theorem isRieszBasis_iff_exists_hilbertBasis_cle [CompleteSpace H] {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      ∃ (b : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H), ∀ i : ι, T (b i) = v i := by
  constructor
  · rintro ⟨A, B, hb⟩
    classical
    obtain ⟨hseq, hdense⟩ := isRieszBasis_iff.mp hb
    obtain ⟨hA, hAB, hfin⟩ := isRieszSequence_iff_finset.mp hseq
    have hB : 0 < B := hA.trans_le hAB
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, Summable (fun i ↦ c i • v i) := fun c ↦ by
      rw [summable_iff_vanishing_norm]
      intro ε hε
      have hc2 : Summable (fun i ↦ ‖c i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
      obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hc2 (ε ^ 2 / B) (by positivity)
      refine ⟨s, fun t ht ↦ ?_⟩
      have htsum : ∑ i ∈ t, ‖c i‖ ^ 2 < ε ^ 2 / B := by
        have hnn : 0 ≤ ∑ i ∈ t, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        simpa [Real.norm_of_nonneg hnn] using hs t ht
      have hsq : ‖∑ i ∈ t, c i • v i‖ ^ 2 < ε ^ 2 :=
        calc ‖∑ i ∈ t, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ t, ‖c i‖ ^ 2 := (hfin t c).2
          _ < B * (ε ^ 2 / B) := mul_lt_mul_of_pos_left htsum hB
          _ = ε ^ 2 := mul_div_cancel₀ _ hB.ne'
      nlinarith [norm_nonneg (∑ i ∈ t, c i • v i)]
    let S_lin : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H :=
      { toFun := fun c ↦ ∑' i, c i • v i
        map_add' := fun c₁ c₂ ↦ by
          have h := ((hsum c₁).hasSum.add (hsum c₂).hasSum).tsum_eq
          simpa [add_smul] using h
        map_smul' := fun a c ↦ by
          have h := ((hsum c).hasSum.const_smul a).tsum_eq
          simpa [smul_smul] using h }
    have hbounds : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
        A * ‖c‖ ^ 2 ≤ ‖S_lin c‖ ^ 2 ∧ ‖S_lin c‖ ^ 2 ≤ B * ‖c‖ ^ 2 := fun c ↦ by
      have ht_lhs : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, c i • v i‖ ^ 2) atTop
          (𝓝 (‖S_lin c‖ ^ 2)) :=
        ((hsum c).hasSum.norm).pow 2
      have h_rhs : HasSum (fun i : ι ↦ ‖c i‖ ^ 2) (‖c‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
      have ht_rhs : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖c i‖ ^ 2) atTop (𝓝 (‖c‖ ^ 2)) := h_rhs
      exact ⟨le_of_tendsto_of_tendsto (ht_rhs.const_mul A) ht_lhs
          (Eventually.of_forall fun s ↦ (hfin s c).1),
        le_of_tendsto_of_tendsto ht_lhs (ht_rhs.const_mul B)
          (Eventually.of_forall fun s ↦ (hfin s c).2)⟩
    have hupper : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ‖S_lin c‖ ≤ √B * ‖c‖ := fun c ↦ by
      have hsq : ‖S_lin c‖ ^ 2 ≤ (√B * ‖c‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB.le]
        exact (hbounds c).2
      nlinarith [norm_nonneg (S_lin c), mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg c)]
    have hlower : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, √A * ‖c‖ ≤ ‖S_lin c‖ := fun c ↦ by
      have hsq : (√A * ‖c‖) ^ 2 ≤ ‖S_lin c‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA.le]
        exact (hbounds c).1
      nlinarith [norm_nonneg (S_lin c), mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg c)]
    let S : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := S_lin.mkContinuous (√B) hupper
    have hS_single : ∀ i : ι, S (lp.single 2 i (1 : 𝕜)) = v i := fun i ↦ by
      change ∑' j, (lp.single 2 i (1 : 𝕜) : ι → 𝕜) j • v j = v i
      have hfun : (fun j ↦ (lp.single 2 i (1 : 𝕜) : ι → 𝕜) j • v j) =
          fun j ↦ if j = i then v i else 0 := by
        funext j
        rw [lp.single_apply, Pi.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      rw [hfun, tsum_ite_eq]
    have hS_inj : Function.Injective S := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hlow := hlower c
      change √A * ‖c‖ ≤ ‖S c‖ at hlow
      rw [hc, norm_zero] at hlow
      have hnorm0 : ‖c‖ = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hlow (Real.sqrt_pos.mpr hA)) (norm_nonneg c)
      exact norm_eq_zero.mp hnorm0
    have hS_closed : IsClosed (LinearMap.range (S : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) : Set H) := by
      have hanti : AntilipschitzWith ⟨(√A)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg A)⟩ S :=
        AntilipschitzWith.of_le_mul_dist fun c₁ c₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          have hlow := hlower (c₁ - c₂)
          change √A * ‖c₁ - c₂‖ ≤ ‖S (c₁ - c₂)‖ at hlow
          exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr hlow
      exact hanti.isClosed_range S.uniformContinuous
    have hS_range : LinearMap.range (S : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) = ⊤ := by
      have hle : Submodule.span 𝕜 (Set.range v) ≤
          LinearMap.range (S : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨lp.single 2 i (1 : 𝕜), hS_single i⟩
      have htop : (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤ :=
        Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
      exact top_unique (htop ▸ Submodule.topologicalClosure_minimal _ hle hS_closed)
    let eS : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H :=
      ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hS_inj) hS_range
    let Ttilde : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := (eS.symm : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
    let R : H →L[𝕜] H := Ttilde.modulus
    have hR_sq : R.comp R = Ttilde.adjoint.comp Ttilde := Ttilde.modulus_comp_modulus
    have hAdj_bij : Function.Bijective Ttilde.adjoint := by
      let U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := Ttilde.adjoint
      let V : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := (eS : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H).adjoint
      have hUV : U.comp V = ContinuousLinearMap.id 𝕜 H := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hcomp : ((eS : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H).comp Ttilde) =
            ContinuousLinearMap.id 𝕜 H := by ext x; exact eS.apply_symm_apply x
        rw [hcomp, ContinuousLinearMap.adjoint_id]
      have hVU : V.comp U = ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hcomp : Ttilde.comp (eS : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H) =
            ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
          apply ContinuousLinearMap.ext
          intro c
          exact eS.symm_apply_apply c
        rw [hcomp, ContinuousLinearMap.adjoint_id]
      exact ⟨Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hVU x),
        Function.RightInverse.surjective (fun y ↦ DFunLike.congr_fun hUV y)⟩
    have hR_bij : Function.Bijective R := by
      have hGram_bij : Function.Bijective (Ttilde.adjoint.comp Ttilde) :=
        hAdj_bij.comp eS.symm.bijective
      refine ⟨fun x y hxy ↦ hGram_bij.1 ?_, fun y ↦ ?_⟩
      · calc (Ttilde.adjoint.comp Ttilde) x = R (R x) := by rw [← hR_sq]; rfl
          _ = R (R y) := by rw [hxy]
          _ = (Ttilde.adjoint.comp Ttilde) y := by rw [← hR_sq]; rfl
      · obtain ⟨z, hz⟩ := hGram_bij.2 y
        exact ⟨R z, by simpa [← hR_sq] using hz⟩
    let eR : H ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective R
      (LinearMap.ker_eq_bot.mpr hR_bij.1) (LinearMap.range_eq_top.mpr hR_bij.2)
    let w : ι → H := fun i ↦ eR (v i)
    have hw_ortho : Orthonormal 𝕜 w := by
      rw [orthonormal_iff_ite]; intro i j
      have hTvi : Ttilde (v i) = lp.single 2 i (1 : 𝕜) := by
        change eS.symm (v i) = lp.single 2 i (1 : 𝕜)
        rw [← hS_single i]; exact eS.symm_apply_apply _
      have hTvj : Ttilde (v j) = lp.single 2 j (1 : 𝕜) := by
        change eS.symm (v j) = lp.single 2 j (1 : 𝕜)
        rw [← hS_single j]; exact eS.symm_apply_apply _
      calc ⟪w i, w j⟫_𝕜 = ⟪R (v i), R (v j)⟫_𝕜 := rfl
        _ = ⟪R (R (v i)), v j⟫_𝕜 :=
            (Ttilde.isSelfAdjoint_modulus.isSymmetric (R (v i)) (v j)).symm
        _ = ⟪(Ttilde.adjoint.comp Ttilde) (v i), v j⟫_𝕜 := by
            rw [← ContinuousLinearMap.comp_apply, hR_sq]
        _ = ⟪Ttilde (v i), Ttilde (v j)⟫_𝕜 := Ttilde.adjoint_inner_left (v j) (Ttilde (v i))
        _ = ⟪lp.single 2 i (1 : 𝕜), lp.single 2 j (1 : 𝕜)⟫_𝕜 := by rw [hTvi, hTvj]
        _ = if i = j then 1 else 0 := by
            rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
            split_ifs <;> simp
    have hw_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range w)).topologicalClosure :=
      (Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_range_map_cle eR hdense)).ge
    let b : HilbertBasis ι 𝕜 H := HilbertBasis.mk hw_ortho hw_dense
    refine ⟨b, eR.symm, fun i ↦ ?_⟩
    have hbi : b i = eR (v i) := by
      rw [show b i = w i from congrFun (HilbertBasis.coe_mk hw_ortho hw_dense) i]
    rw [hbi, eR.symm_apply_apply]
  · rintro ⟨b, T, hT⟩
    rw [show v = fun i ↦ T (b i) from funext fun i ↦ (hT i).symm]
    exact IsRieszBasis.of_hilbertBasis_cle b T

end RieszBasisCharacterization

end Papers.arxiv_1407_0216.SturmLiouville

end
