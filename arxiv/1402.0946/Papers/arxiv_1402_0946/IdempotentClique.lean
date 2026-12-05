module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_1402_0946.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Papers.arxiv_1402_0946.FiniteRankMatrix
import Papers.arxiv_1402_0946.IdempotentOrthogonality
import Papers.arxiv_1402_0946.RankOneSpectrum


/-!
# Bi-Orthogonality Clique Geometry of Rank-One Idempotents

This module establishes the bi-orthogonality double-commutant adjacency, maximal cliques, and
same-type clique relations on `rankOneIdempotents X` used in Lemma 3.6 of `arXiv:1402.0946v1`,
proved under standard Lean axioms.
-/

@[expose] public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Projectivization

namespace Papers.arxiv_1402_0946

/-! ### 3. Bi-orthogonality geometry of `rankOneIdempotents` and collineations -/

/-- Bi-orthogonality relation `P * Q = 0 ∧ Q * P = 0` on rank-one idempotents `ℐ₁(X)`. -/
def IdemOrtho {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P Q : rankOneIdempotents X) : Prop :=
  (P : X →L[ℂ] X) * Q = 0 ∧ (Q : X →L[ℂ] X) * P = 0

lemma idemOrtho_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P Q : rankOneIdempotents X) :
    IdemOrtho P Q ↔ (P : X →L[ℂ] X) * Q = 0 ∧ (Q : X →L[ℂ] X) * P = 0 :=
  Iff.rfl

/-- Bi-orthogonal complement `S⊥` of a subset `S ⊆ ℐ₁(X)` of rank-one idempotents. -/
def idemOrth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Set (rankOneIdempotents X)) : Set (rankOneIdempotents X) :=
  {R | ∀ P ∈ S, IdemOrtho P R}

lemma idemOrth_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Set (rankOneIdempotents X)) :
    idemOrth S = {R | ∀ P ∈ S, IdemOrtho P R} :=
  rfl

/-- Adjacency relation `P ~ P'` on `ℐ₁(X)` defined via double bi-orthogonal complements. -/
def IdemAdj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P P' : rankOneIdempotents X) : Prop :=
  P ≠ P' ∧ ∀ Q ∈ idemOrth (idemOrth {P, P'}), Q ≠ P → P' ∈ idemOrth (idemOrth {P, Q})

lemma idemAdj_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P P' : rankOneIdempotents X) :
    IdemAdj P P' ↔
      P ≠ P' ∧ ∀ Q ∈ idemOrth (idemOrth {P, P'}), Q ≠ P → P' ∈ idemOrth (idemOrth {P, Q}) :=
  Iff.rfl

/-- Maximal clique predicate on the adjacency graph `(ℐ₁(X), IdemAdj)`. -/
def IdemMaxClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Set (rankOneIdempotents X)) : Prop :=
  (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → IdemAdj P Q) ∧
    M.Nonempty ∧
    ∀ R : rankOneIdempotents X, (∀ P ∈ M, P ≠ R → IdemAdj P R) → R ∈ M

lemma idemMaxClique_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Set (rankOneIdempotents X)) :
    IdemMaxClique M ↔
      (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → IdemAdj P Q) ∧
        M.Nonempty ∧
        ∀ R : rankOneIdempotents X, (∀ P ∈ M, P ≠ R → IdemAdj P R) → R ∈ M :=
  Iff.rfl

/-- Same-type equivalence relation on maximal cliques of `ℐ₁(X)` (both range cliques or both
dual cliques). -/
def IdemSameType {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M₁ M₂ : Set (rankOneIdempotents X)) : Prop :=
  M₁ = M₂ ∨ (M₁ ∩ M₂ = ∅ ∧ ∃ M₃, IdemMaxClique M₃ ∧ (M₁ ∩ M₃).Nonempty ∧ (M₂ ∩ M₃).Nonempty)

lemma idemSameType_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M₁ M₂ : Set (rankOneIdempotents X)) :
    IdemSameType M₁ M₂ ↔
      M₁ = M₂ ∨
        (M₁ ∩ M₂ = ∅ ∧ ∃ M₃, IdemMaxClique M₃ ∧ (M₁ ∩ M₃).Nonempty ∧ (M₂ ∩ M₃).Nonempty) :=
  Iff.rfl

/-- Range-clique of rank-one idempotents whose range equals the projective line `p : ℙ(X)`. -/
def rangeClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : Projectivization ℂ X) : Set (rankOneIdempotents X) :=
  {P | LinearMap.range ((P : X →L[ℂ] X) : X →ₗ[ℂ] X) = p.submodule}

/-- Dual-clique of rank-one idempotents whose kernel equals the hyperplane `ker(q.rep)` for
`q : ℙ(X*)`. -/
def dualClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (q : Projectivization ℂ (StrongDual ℂ X)) : Set (rankOneIdempotents X) :=
  {P | LinearMap.ker ((P : X →L[ℂ] X) : X →ₗ[ℂ] X) = LinearMap.ker (q.rep : X →ₗ[ℂ] ℂ)}

lemma idemOrtho_iff_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x y : X} {f g : StrongDual ℂ X} (hx : f x = 1) (hy : g y = 1) :
    IdemOrtho ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hx⟩
      ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy⟩ ↔
      f y = 0 ∧ g x = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hf0 : f ≠ 0 := by rintro rfl; simp at hx
  have hg0 : g ≠ 0 := by rintro rfl; simp at hy
  simp only [IdemOrtho, rankOneOp_mul_rankOneOp, smul_eq_zero, rankOneOp_eq_zero_iff,
    hx0, hg0, hy0, hf0, or_self, or_false]

private lemma rankOneOp_eq_rankOneOp_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x y : X} {f g : StrongDual ℂ X} (hx : f x = 1) (hy : g y = 1) :
    rankOneOp x f = rankOneOp y g ↔
      ∃ c : ℂ, c ≠ 0 ∧ y = c • x ∧ g = c⁻¹ • f := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hf0 : f ≠ 0 := by rintro rfl; simp at hx
  constructor
  · intro h
    have hxy : f y • x = y := by
      simpa [rankOneOp_apply, hy] using DFunLike.congr_fun h y
    have hc0 : f y ≠ 0 := by
      rintro h0
      rw [h0, zero_smul] at hxy
      exact (by rintro rfl; simp at hy : y ≠ 0) hxy.symm
    refine ⟨f y, hc0, hxy.symm, ContinuousLinearMap.ext fun z ↦ ?_⟩
    have hz : f z • x = g z • y := by simpa [rankOneOp_apply] using DFunLike.congr_fun h z
    rw [← hxy, smul_smul] at hz
    have hcoeff := smul_left_injective ℂ hx0 hz
    simp only [smul_apply, smul_eq_mul]
    rw [hcoeff]
    field_simp [hc0]
  · rintro ⟨c, hc0, rfl, rfl⟩
    rw [rankOneOp_smul_left, rankOneOp_smul_right, smul_smul, mul_inv_cancel₀ hc0, one_smul]

lemma range_rankOneOp_eq_span {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : StrongDual ℂ X} (hf : f x = 1) :
    LinearMap.range ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) = Submodule.span ℂ {x} :=
  range_rankOneOp_of_ne_zero x (by rintro rfl; simp at hf)

lemma ker_rankOneOp_eq_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : StrongDual ℂ X} (hf : f x = 1) :
    LinearMap.ker ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) = LinearMap.ker (f : X →ₗ[ℂ] ℂ) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf
  ext z
  simp [LinearMap.mem_ker, rankOneOp_apply, smul_eq_zero, hx0]

lemma mem_rangeClique_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : Projectivization ℂ X) {x : X} {f : StrongDual ℂ X} (hf : f x = 1) :
    (⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ : rankOneIdempotents X) ∈
        rangeClique p ↔
      x ∈ p.submodule := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf
  rw [rangeClique, Set.mem_ofPred_eq, range_rankOneOp_eq_span hf]
  constructor
  · intro hsp
    rw [← hsp]
    exact Submodule.subset_span rfl
  · intro hx
    rw [Projectivization.submodule_eq p] at hx ⊢
    exact Submodule.span_singleton_eq_span_singleton.mpr (by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hx0 hc.symm
      exact ⟨(Units.mk0 c hc0)⁻¹, by
        change ((c⁻¹ : ℂ) • x) = p.rep
        rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)

lemma mem_dualClique_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (q : Projectivization ℂ (StrongDual ℂ X)) {x : X} {f : StrongDual ℂ X} (hf : f x = 1) :
    (⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ : rankOneIdempotents X) ∈
        dualClique q ↔
      f ∈ q.submodule := by
  rw [dualClique, Set.mem_ofPred_eq, ker_rankOneOp_eq_ker hf]
  constructor
  · intro hker
    have hex : ∃ x₀ : X, q.rep x₀ = 1 := by
      have hne : ∃ z : X, q.rep z ≠ 0 := by
        by_contra! hall
        exact q.rep_ne_zero (ContinuousLinearMap.ext hall)
      obtain ⟨z, hz⟩ := hne
      exact ⟨(q.rep z)⁻¹ • z, by simp [hz]⟩
    obtain ⟨x₀, hx₀⟩ := hex
    have heq : f = f x₀ • q.rep := by
      ext z
      have hzker : z - q.rep z • x₀ ∈ LinearMap.ker (q.rep : X →ₗ[ℂ] ℂ) := by
        simp [LinearMap.mem_ker, hx₀]
      rw [← hker] at hzker
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
        smul_eq_mul, sub_eq_zero] at hzker
      rw [hzker, smul_apply, smul_eq_mul, mul_comm]
    rw [Projectivization.submodule_eq q, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hmem
    rw [Projectivization.submodule_eq q, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    have hc : c ≠ 0 := by rintro rfl; simp at hf
    ext z
    simp [LinearMap.mem_ker, smul_eq_mul, hc]

private lemma mem_idemOrth_pair_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₁ x₂ y : X} {f₁ f₂ g : StrongDual ℂ X} (hx₁ : f₁ x₁ = 1) (hx₂ : f₂ x₂ = 1) (hy : g y = 1) :
    (⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy⟩ : rankOneIdempotents X) ∈
        idemOrth {⟨rankOneOp x₁ f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₁⟩,
          ⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₂⟩} ↔
      f₁ y = 0 ∧ f₂ y = 0 ∧ g x₁ = 0 ∧ g x₂ = 0 := by
  simp only [idemOrth, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, idemOrtho_iff_mul hx₁ hy, idemOrtho_iff_mul hx₂ hy]
  tauto

private lemma exists_ker_pair_notMem_span_singleton {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) {x : X} {f₁ f₂ : StrongDual ℂ X}
    (hf₁ : f₁ x = 1) :
    ∃ z : X, z ≠ 0 ∧ z ∉ Submodule.span ℂ {x} ∧ f₁ z = 0 ∧ f₂ z = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf₁
  have hnot1 : ∃ v₁ : X, v₁ ∉ Submodule.span ℂ {x} := by
    by_contra! hall
    have htop : Submodule.span ℂ ({x} : Set X) = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
    have hle : Module.rank ℂ X ≤ 1 := by
      rw [← rank_top, ← htop]
      exact (rank_span_le {x}).trans (by simp)
    exact absurd (hX.trans hle) (by norm_num)
  obtain ⟨u₁, hu₁⟩ := hnot1
  let v₁ : X := u₁ - f₁ u₁ • x
  have hv₁_1 : f₁ v₁ = 0 := by simp [v₁, hf₁]
  have hv₁_x : v₁ ∉ Submodule.span ℂ {x} := fun hm ↦ hu₁ <| by
    have hxS : f₁ u₁ • x ∈ Submodule.span ℂ ({x} : Set X) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    simpa [v₁] using Submodule.add_mem _ hm hxS
  obtain ⟨u₂, hu₂⟩ := exists_notMem_span_pair hX x v₁
  let v₂ : X := u₂ - f₁ u₂ • x
  have hv₂_1 : f₁ v₂ = 0 := by simp [v₂, hf₁]
  have hv₂_span : v₂ ∉ Submodule.span ℂ ({x, v₁} : Set X) := fun hm ↦ hu₂ <| by
    have hxS : f₁ u₂ • x ∈ Submodule.span ℂ ({x, v₁} : Set X) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    simpa [v₂] using Submodule.add_mem _ hm hxS
  have hli12 : LinearIndependent ℂ ![x, v₁] := by
    rw [LinearIndependent.pair_iff' hx0]
    intro c hc
    exact hv₁_x (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  have hli123 := linearIndependent_fin3_of_pair_notMem hli12 hv₂_span
  let z : X := f₂ v₂ • v₁ - f₂ v₁ • v₂
  have hz1 : f₁ z = 0 := by simp [z, hv₁_1, hv₂_1]
  have hz2 : f₂ z = 0 := by simp [z, mul_comm]
  by_cases hf₂_v₁ : f₂ v₁ = 0
  · exact ⟨v₁, hli123.ne_zero 1, hv₁_x, hv₁_1, hf₂_v₁⟩
  · have hz0 : z ≠ 0 := fun h0 ↦ by
      have hc : (0 : ℂ) • x + f₂ v₂ • v₁ + (-(f₂ v₁)) • v₂ = 0 := by
        simpa [z, sub_eq_add_neg, neg_smul] using h0
      have hcoef := Fintype.linearIndependent_iff.mp hli123 ![0, f₂ v₂, -(f₂ v₁)]
        (by simpa [Fin.sum_univ_three] using hc) 2
      exact hf₂_v₁ (neg_eq_zero.mp hcoef)
    have hzx : z ∉ Submodule.span ℂ {x} := fun hm ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have hc2 : c • x + (-(f₂ v₂)) • v₁ + f₂ v₁ • v₂ = 0 := by
        rw [hc]; simp only [z, neg_smul, sub_eq_add_neg]; abel
      have hcoef := Fintype.linearIndependent_iff.mp hli123 ![c, -(f₂ v₂), f₂ v₁]
        (by simpa [Fin.sum_univ_three] using hc2) 2
      exact hf₂_v₁ hcoef
    exact ⟨z, hz0, hzx, hz1, hz2⟩

lemma idemOrth_pair_same_range_char {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {x : X} {f₁ f₂ : StrongDual ℂ X}
    (hf₁ : f₁ x = 1) (hf₂ : f₂ x = 1) (hne : f₁ ≠ f₂) (Q : rankOneIdempotents X) :
    Q ∈ idemOrth (idemOrth {⟨rankOneOp x f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩,
        ⟨rankOneOp x f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩}) ↔
      ∃ s : ℂ, (Q : X →L[ℂ] X) = rankOneOp x ((1 - s) • f₁ + s • f₂) := by
  set P : rankOneIdempotents X := ⟨rankOneOp x f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
  set P' : rankOneIdempotents X := ⟨rankOneOp x f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf₁
  obtain ⟨y, g, hy, hQeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp Q.2
  have hQsub : Q = ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy⟩ :=
    Subtype.ext hQeq
  rw [hQsub]
  constructor
  · intro hbi
    have hy_span : y ∈ Submodule.span ℂ {x} := by
      by_contra hyx
      obtain ⟨z₀, _, hz₀_x, hz₀_1, hz₀_2⟩ :=
        exists_ker_pair_notMem_span_singleton hX hf₁ (f₂ := f₂)
      have hnot_x : y ∉ Submodule.span ℂ ({x, x} : Set X) := by simpa using hyx
      by_cases hy_pair : (f₁ y = 0 ∧ f₂ y = 0)
      · obtain ⟨k, hkx, _, hky⟩ := exists_dual_vanishing_span_pair_apply_eq_one x x hnot_x
        have hk_mem : (⟨rankOneOp y k, rankOneOp_mem_rankOneIdempotents_iff.mpr hky⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hky]
          exact ⟨hy_pair.1, hy_pair.2, hkx, hkx⟩
        have hgy := ((idemOrtho_iff_mul hky hy).mp (hbi _ hk_mem)).1
        rw [hky] at hgy
        exact one_ne_zero hgy
      · obtain ⟨k, hkx, _, hkz₀⟩ :=
          exists_dual_vanishing_span_pair_apply_eq_one x x (by simpa using hz₀_x)
        have hkz_mem : (⟨rankOneOp z₀ k, rankOneOp_mem_rankOneIdempotents_iff.mpr hkz₀⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkz₀]
          exact ⟨hz₀_1, hz₀_2, hkx, hkx⟩
        have hgy_zero_or : k y = 0 := ((idemOrtho_iff_mul hkz₀ hy).mp (hbi _ hkz_mem)).1
        by_cases hy_sp : y ∈ Submodule.span ℂ ({x, z₀} : Set X)
        · rw [Submodule.mem_span_pair] at hy_sp
          obtain ⟨a, b, rfl⟩ := hy_sp
          have hb : b ≠ 0 := by
            rintro rfl
            apply hyx
            rw [zero_smul, add_zero]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
          have hky' : k (a • x + b • z₀) = b := by simp [hkx, hkz₀]
          rw [hky'] at hgy_zero_or
          exact hb hgy_zero_or
        · have hli2 : LinearIndependent ℂ ![x, z₀] := by
            rw [LinearIndependent.pair_iff' hx0]
            intro c hc
            exact hz₀_x (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
          have hli3 : LinearIndependent ℂ ![x, z₀, y] :=
            linearIndependent_fin3_of_pair_notMem hli2 hy_sp
          obtain ⟨k', hk'⟩ := exists_strongDual_apply_eq_of_linearIndependent hli3 ![0, 1, 1]
          have hk'x : k' x = 0 := hk' 0
          have hk'z₀ : k' z₀ = 1 := hk' 1
          have hk'y : k' y = 1 := hk' 2
          have hk'_mem : (⟨rankOneOp z₀ k', rankOneOp_mem_rankOneIdempotents_iff.mpr hk'z₀⟩ :
              rankOneIdempotents X) ∈ idemOrth {P, P'} := by
            rw [mem_idemOrth_pair_iff hf₁ hf₂ hk'z₀]
            exact ⟨hz₀_1, hz₀_2, hk'x, hk'x⟩
          have hk'y0 : k' y = 0 := ((idemOrtho_iff_mul hk'z₀ hy).mp (hbi _ hk'_mem)).1
          exact one_ne_zero (hk'y.symm.trans hk'y0)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
    have hker_sub : ∀ z : X, f₁ z = 0 → f₂ z = 0 → g z = 0 := by
      intro z hz1 hz2
      by_contra hgz
      have hzx : z ∉ Submodule.span ℂ {x} := by
        intro hm
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hm
        have hd0 : d = 0 := by simpa [hf₁] using hz1
        rw [hd0, zero_smul, map_zero] at hgz
        exact hgz rfl
      obtain ⟨k, hkx, _, hkz⟩ :=
        exists_dual_vanishing_span_pair_apply_eq_one x x (by simpa using hzx)
      have hk_mem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hkz⟩ :
          rankOneIdempotents X) ∈ idemOrth {P, P'} := by
        rw [mem_idemOrth_pair_iff hf₁ hf₂ hkz]
        exact ⟨hz1, hz2, hkx, hkx⟩
      exact hgz ((idemOrtho_iff_mul hkz hy).mp (hbi _ hk_mem)).2
    have hli_f : LinearIndependent ℂ ![f₁, f₂] := by
      rw [LinearIndependent.pair_iff' (by rintro rfl; simp at hf₁)]
      intro d hd
      have hdx : d = 1 := by simpa [hf₁, hf₂] using congrArg (fun k : StrongDual ℂ X ↦ k x) hd
      subst hdx
      rw [one_smul] at hd
      exact hne hd
    obtain ⟨u₁, u₂, hu₁₁, hu₁₂, hu₂₁, hu₂₂⟩ :=
      exists_biorthogonal_vec_of_linearIndependent_dual hli_f
    have hg_eq : g = g u₁ • f₁ + g u₂ • f₂ := by
      ext z
      have hkerz := hker_sub (z - f₁ z • u₁ - f₂ z • u₂)
        (by simp [hu₁₁, hu₂₁]) (by simp [hu₁₂, hu₂₂])
      rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at hkerz
      simp [hkerz, mul_comm]
    have hsum1 : c * (g u₁ + g u₂) = 1 := by
      have h1 : g (c • x) = 1 := hy
      rw [hg_eq] at h1
      simpa [hf₁, hf₂, smul_apply] using h1
    have hcg : c • g = (1 - c * g u₂) • f₁ + (c * g u₂) • f₂ := by
      ext z
      have hcgu1 : c * g u₁ = 1 - c * g u₂ := by linear_combination hsum1
      have hgz : g z = g u₁ * f₁ z + g u₂ * f₂ z := by
        calc
          g z = (g u₁ • f₁ + g u₂ • f₂) z := by rw [← hg_eq]
          _ = g u₁ * f₁ z + g u₂ * f₂ z := by simp [add_apply, smul_apply, smul_eq_mul]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hgz]
      calc
        c * (g u₁ * f₁ z + g u₂ * f₂ z) = (c * g u₁) * f₁ z + (c * g u₂) * f₂ z := by ring
        _ = (1 - c * g u₂) * f₁ z + (c * g u₂) * f₂ z := by rw [hcgu1]
    refine ⟨c * g u₂, ?_⟩
    change rankOneOp (c • x) g = rankOneOp x ((1 - c * g u₂) • f₁ + (c * g u₂) • f₂)
    rw [rankOneOp_smul_left, ← rankOneOp_smul_right, hcg]
  · rintro ⟨s, hs⟩
    intro R hR
    obtain ⟨z, k, hz, hReq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp R.2
    have hRsub : R = ⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :=
      Subtype.ext hReq
    rw [hRsub] at hR ⊢
    have hmem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :
        rankOneIdempotents X) ∈ idemOrth {P, P'} := hRsub ▸ hR
    rw [mem_idemOrth_pair_iff hf₁ hf₂ hz] at hmem
    have hs' : rankOneOp y g = rankOneOp x ((1 - s) • f₁ + s • f₂) := hs
    have hrange_eq : LinearMap.range ((rankOneOp y g : X →L[ℂ] X) : X →ₗ[ℂ] X) =
        Submodule.span ℂ {x} := by
      rw [hs', range_rankOneOp_of_ne_zero x]
      intro h0
      have hval := congrArg (fun f : StrongDual ℂ X ↦ f x) h0
      simp [hf₁, hf₂] at hval
    have hyx : y ∈ Submodule.span ℂ {x} := by
      rw [← hrange_eq, range_rankOneOp_eq_span hy]
      exact Submodule.subset_span rfl
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    have hker_eq : LinearMap.ker ((rankOneOp (c • x) g : X →L[ℂ] X) : X →ₗ[ℂ] X) =
        LinearMap.ker (((1 - s) • f₁ + s • f₂ : StrongDual ℂ X) : X →ₗ[ℂ] ℂ) := by
      have h1 : ((rankOneOp (c • x) g : X →L[ℂ] X) : X →ₗ[ℂ] X) =
          ((rankOneOp x ((1 - s) • f₁ + s • f₂) : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
        ext w; exact DFunLike.congr_fun hs' w
      rw [h1, ker_rankOneOp_eq_ker (by simp [hf₁, hf₂])]
    have hgz : g z = 0 := by
      have hzker : z ∈ LinearMap.ker (((1 - s) • f₁ + s • f₂ : StrongDual ℂ X) : X →ₗ[ℂ] ℂ) := by
        simp [LinearMap.mem_ker, hmem.1, hmem.2.1]
      rw [← hker_eq, ker_rankOneOp_eq_ker hy] at hzker
      exact hzker
    have hkx : k (c • x) = 0 := by simp [hmem.2.2.1]
    exact ((idemOrtho_iff_mul hy hz).mpr ⟨hgz, hkx⟩).symm

lemma idemAdj_same_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {x : X} {f₁ f₂ : StrongDual ℂ X}
    (hf₁ : f₁ x = 1) (hf₂ : f₂ x = 1) (hne : f₁ ≠ f₂) :
    IdemAdj ⟨rankOneOp x f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
      ⟨rankOneOp x f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ := by
  set P : rankOneIdempotents X := ⟨rankOneOp x f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
  set P' : rankOneIdempotents X := ⟨rankOneOp x f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf₁
  have hPP' : P ≠ P' := by
    intro heq
    have hval := congrArg Subtype.val heq
    rw [rankOneOp_eq_rankOneOp_iff hf₁ hf₂] at hval
    obtain ⟨c, _, hcx, hcf⟩ := hval
    have hc1 : c = 1 := by
      have hsub : (c - 1) • x = 0 := by rw [sub_smul, one_smul, ← hcx, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)
    subst hc1
    simp at hcf
    exact hne hcf.symm
  refine ⟨hPP', fun Q hQ hQP ↦ ?_⟩
  rw [idemOrth_pair_same_range_char hX hf₁ hf₂ hne Q] at hQ
  obtain ⟨s, hs⟩ := hQ
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hQP
    apply Subtype.ext
    ext z
    have hz := DFunLike.congr_fun hs z
    simp [P, hz]
  let f₃ : StrongDual ℂ X := (1 - s) • f₁ + s • f₂
  have hf₃ : f₃ x = 1 := by simp [f₃, hf₁, hf₂]
  have hne₁₃ : f₁ ≠ f₃ := by
    intro heq
    have hsub : s • (f₂ - f₁) = 0 := by
      ext z
      have hz := DFunLike.congr_fun heq z
      simp only [f₃, add_apply, smul_apply, sub_apply, smul_eq_mul, zero_apply] at hz ⊢
      linear_combination -hz
    rcases (smul_eq_zero (R := ℂ) (M := StrongDual ℂ X)).mp hsub with h | h
    · exact hs0 h
    · exact hne (sub_eq_zero.mp h).symm
  have hQsub : Q = ⟨rankOneOp x f₃, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₃⟩ :=
    Subtype.ext hs
  rw [hQsub, idemOrth_pair_same_range_char hX hf₁ hf₃ hne₁₃ P']
  refine ⟨s⁻¹, ?_⟩
  ext z
  change (rankOneOp x f₂ : X →L[ℂ] X) z = (rankOneOp x ((1 - s⁻¹) • f₁ + s⁻¹ • f₃) : X →L[ℂ] X) z
  simp only [f₃, rankOneOp_apply, add_apply, smul_apply, smul_eq_mul]
  congr 1
  calc
    f₂ z = ((1 - s⁻¹) + s⁻¹ * (1 - s)) * f₁ z + (s⁻¹ * s) * f₂ z := by
      have h1 : (1 - s⁻¹) + s⁻¹ * (1 - s) = 0 := by field_simp [hs0]; ring
      have h2 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
      rw [h1, h2, zero_mul, one_mul, zero_add]
    _ = (1 - s⁻¹) * f₁ z + s⁻¹ * ((1 - s) * f₁ z + s * f₂ z) := by ring

lemma idemOrth_pair_same_ker_char {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {x₁ x₂ : X} {f : StrongDual ℂ X}
    (hf₁ : f x₁ = 1) (hf₂ : f x₂ = 1) (hne : x₁ ≠ x₂) (Q : rankOneIdempotents X) :
    Q ∈ idemOrth (idemOrth {⟨rankOneOp x₁ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩,
        ⟨rankOneOp x₂ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩}) ↔
      ∃ t : ℂ, (Q : X →L[ℂ] X) = rankOneOp ((1 - t) • x₁ + t • x₂) f := by
  set P : rankOneIdempotents X := ⟨rankOneOp x₁ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
  set P' : rankOneIdempotents X := ⟨rankOneOp x₂ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf₁
  obtain ⟨y, g, hy, hQeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp Q.2
  have hQsub : Q = ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy⟩ :=
    Subtype.ext hQeq
  rw [hQsub]
  have hx_li : LinearIndependent ℂ ![x₁, x₂] := by
    rw [LinearIndependent.pair_iff' (by rintro rfl; simp at hf₁)]
    intro c hc
    have hcx : c = 1 := by simpa [hf₁, hf₂] using congrArg f hc
    subst hcx
    rw [one_smul] at hc
    exact hne hc
  constructor
  · intro hbi
    have hy_span : y ∈ Submodule.span ℂ ({x₁, x₂} : Set X) := by
      by_contra hnot
      obtain ⟨u, hu⟩ := exists_notMem_span_pair hX x₁ x₂
      let S : Submodule ℂ X := Submodule.span ℂ ({x₁, x₂} : Set X)
      let z₀ : X := u - f u • x₁
      have hz₀_f : f z₀ = 0 := by simp [z₀, hf₁]
      have hz₀_S : z₀ ∉ S := fun hm ↦ hu <| by
        have hx₁S : f u • x₁ ∈ S := S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        simpa [z₀] using S.add_mem hm hx₁S
      have hli3 : LinearIndependent ℂ ![x₁, x₂, z₀] :=
        linearIndependent_fin3_of_pair_notMem hx_li hz₀_S
      by_cases hy_S3 : y ∈ Submodule.span ℂ ({x₁, x₂, z₀} : Set X)
      · obtain ⟨k, hk⟩ := exists_strongDual_apply_eq_of_linearIndependent hli3 ![0, 0, 1]
        have hkx₁ : k x₁ = 0 := hk 0
        have hkx₂ : k x₂ = 0 := hk 1
        have hkz₀ : k z₀ = 1 := hk 2
        have hkz_mem : (⟨rankOneOp z₀ k, rankOneOp_mem_rankOneIdempotents_iff.mpr hkz₀⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkz₀]
          exact ⟨hz₀_f, hz₀_f, hkx₁, hkx₂⟩
        have hky0 : k y = 0 := ((idemOrtho_iff_mul hkz₀ hy).mp (hbi _ hkz_mem)).1
        have hy_decomp : y ∈ Submodule.span ℂ (insert z₀ ({x₁, x₂} : Set X)) := by
          have hset : ({x₁, x₂, z₀} : Set X) = insert z₀ ({x₁, x₂} : Set X) := by
            ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rwa [← hset]
        rw [Submodule.mem_span_insert] at hy_decomp
        obtain ⟨c, w, hwS, rfl⟩ := hy_decomp
        have hkw : k w = 0 := by
          rw [Submodule.mem_span_pair] at hwS
          obtain ⟨a, b, rfl⟩ := hwS
          simp [hkx₁, hkx₂]
        have hc0 : c = 0 := by
          have hky1 := hky0
          rw [map_add, map_smul, smul_eq_mul, hkz₀, mul_one, hkw, add_zero] at hky1
          exact hky1
        subst hc0
        rw [zero_smul, zero_add] at hnot
        exact hnot hwS
      · have hli4 : LinearIndependent ℂ ![x₁, x₂, z₀, y] := by
          have hcons : LinearIndependent ℂ (Fin.cons y ![x₁, x₂, z₀]) := by
            rw [linearIndependent_finCons]
            refine ⟨hli3, ?_⟩
            have hrg : Set.range ![x₁, x₂, z₀] = ({x₁, x₂, z₀} : Set X) := by
              ext w
              simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨i, rfl⟩; fin_cases i <;> simp
              · rintro (rfl | rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
            rwa [hrg]
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let v : Fin 4 → X := Fin.cons y ![x₁, x₂, z₀]
          let d : Fin 4 → ℂ := ![c 3, c 0, c 1, c 2]
          have hd_sum : ∑ i : Fin 4, d i • v i = 0 := by
            rw [Fin.sum_univ_four] at hc ⊢
            have hc1 : c 0 • x₁ + c 1 • x₂ + c 2 • z₀ + c 3 • y = 0 := by
              simpa [add_assoc] using hc
            have hc2 : d 0 • v 0 + d 1 • v 1 + d 2 • v 2 + d 3 • v 3 =
                c 0 • x₁ + c 1 • x₂ + c 2 • z₀ + c 3 • y := by
              simp only [d, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Fin.cons_zero]
              abel
            rw [hc2, hc1]
          have h0 := Fintype.linearIndependent_iff.mp hcons d hd_sum
          intro i
          fin_cases i
          · exact h0 1
          · exact h0 2
          · exact h0 3
          · exact h0 0
        obtain ⟨k, hk⟩ := exists_strongDual_apply_eq_of_linearIndependent hli4 ![0, 0, 1, 1]
        have hkz₀ : k z₀ = 1 := hk 2
        have hkz_mem : (⟨rankOneOp z₀ k, rankOneOp_mem_rankOneIdempotents_iff.mpr hkz₀⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkz₀]
          exact ⟨hz₀_f, hz₀_f, hk 0, hk 1⟩
        have hky0 : k y = 0 := ((idemOrtho_iff_mul hkz₀ hy).mp (hbi _ hkz_mem)).1
        exact one_ne_zero ((hk 3).symm.trans hky0)
    have hker_sub : ∀ z : X, f z = 0 → g z = 0 := by
      intro z hz
      by_contra hgz
      let S : Submodule ℂ X := Submodule.span ℂ ({x₁, x₂} : Set X)
      by_cases hzS : z ∈ S
      · obtain ⟨u, hu⟩ := exists_notMem_span_pair hX x₁ x₂
        let w₀ : X := u - f u • x₁
        have hw₀_f : f w₀ = 0 := by simp [w₀, hf₁]
        have hw₀_S : w₀ ∉ S := fun hm ↦ hu <| by
          have hx₁S : f u • x₁ ∈ S := S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          simpa [w₀] using S.add_mem hm hx₁S
        have hzw_S : z + w₀ ∉ S := fun hm ↦ hw₀_S <| by
          simpa using S.sub_mem hm hzS
        obtain ⟨k₁, hk₁₁, hk₁₂, hkw₀⟩ := exists_dual_vanishing_span_pair_apply_eq_one x₁ x₂ hw₀_S
        obtain ⟨k₂, hk₂₁, hk₂₂, hkzw⟩ := exists_dual_vanishing_span_pair_apply_eq_one x₁ x₂ hzw_S
        have hk₁_mem : (⟨rankOneOp w₀ k₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hkw₀⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkw₀]
          exact ⟨hw₀_f, hw₀_f, hk₁₁, hk₁₂⟩
        have hk₂_mem : (⟨rankOneOp (z + w₀) k₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hkzw⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkzw]
          exact ⟨by simp [hz, hw₀_f], by simp [hz, hw₀_f], hk₂₁, hk₂₂⟩
        have hgw₀ : g w₀ = 0 := ((idemOrtho_iff_mul hkw₀ hy).mp (hbi _ hk₁_mem)).2
        have hgzw : g (z + w₀) = 0 := ((idemOrtho_iff_mul hkzw hy).mp (hbi _ hk₂_mem)).2
        rw [map_add, hgw₀, add_zero] at hgzw
        exact hgz hgzw
      · obtain ⟨k, hkx₁, hkx₂, hkz⟩ := exists_dual_vanishing_span_pair_apply_eq_one x₁ x₂ hzS
        have hk_mem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hkz⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := by
          rw [mem_idemOrth_pair_iff hf₁ hf₂ hkz]
          exact ⟨hz, hz, hkx₁, hkx₂⟩
        exact hgz ((idemOrtho_iff_mul hkz hy).mp (hbi _ hk_mem)).2
    have hg_eq : g = g x₁ • f := by
      ext z
      have hkerz := hker_sub (z - f z • x₁) (by simp [hf₁])
      rw [map_sub, map_smul, sub_eq_zero] at hkerz
      simp [hkerz, mul_comm]
    have hgx1_ne : g x₁ ≠ 0 := by
      rintro h0
      rw [h0] at hg_eq
      have hg0 : g = 0 := by ext z; simp [hg_eq]
      rw [hg0] at hy
      simp at hy
    have hfy : f y = (g x₁)⁻¹ := by
      have h1 : g y = 1 := hy
      rw [hg_eq, smul_apply, smul_eq_mul] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [Submodule.mem_span_pair] at hy_span
    obtain ⟨a, b, rfl⟩ := hy_span
    have hsum1 : a + b = (g x₁)⁻¹ := by
      have h1 : f (a • x₁ + b • x₂) = a + b := by simp [hf₁, hf₂]
      exact h1.symm.trans hfy
    refine ⟨g x₁ * b, ?_⟩
    have hgy_eq : g x₁ • (a • x₁ + b • x₂) = (1 - g x₁ * b) • x₁ + (g x₁ * b) • x₂ := by
      have hga : g x₁ * a = 1 - g x₁ * b := by
        have h2 := congrArg (g x₁ * ·) hsum1
        rw [mul_inv_cancel₀ hgx1_ne] at h2
        linear_combination h2
      rw [smul_add, smul_smul, smul_smul, hga]
    ext z
    rw [rankOneOp_apply, rankOneOp_apply, hg_eq]
    simp only [smul_apply, smul_eq_mul, hf₁, mul_one]
    rw [← smul_smul, smul_comm (g x₁) (f z), hgy_eq]
  · rintro ⟨t, hs⟩
    intro R hR
    obtain ⟨z, k, hz, hReq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp R.2
    have hRsub : R = ⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :=
      Subtype.ext hReq
    rw [hRsub] at hR ⊢
    have hmem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :
        rankOneIdempotents X) ∈ idemOrth {P, P'} := hRsub ▸ hR
    rw [mem_idemOrth_pair_iff hf₁ hf₂ hz] at hmem
    have hs' : rankOneOp y g = rankOneOp ((1 - t) • x₁ + t • x₂) f := hs
    have h1 : ((rankOneOp y g : X →L[ℂ] X) : X →ₗ[ℂ] X) =
        ((rankOneOp ((1 - t) • x₁ + t • x₂) f : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
      ext w; exact DFunLike.congr_fun hs' w
    have hker_eq : LinearMap.ker (g : X →ₗ[ℂ] ℂ) = LinearMap.ker (f : X →ₗ[ℂ] ℂ) := by
      rw [← ker_rankOneOp_eq_ker hy, h1, ker_rankOneOp_eq_ker (by simp [hf₁, hf₂])]
    have hgz : g z = 0 := by
      have hzker : z ∈ LinearMap.ker (f : X →ₗ[ℂ] ℂ) := hmem.1
      rw [← hker_eq] at hzker
      exact hzker
    have hrange_eq : LinearMap.range ((rankOneOp y g : X →L[ℂ] X) : X →ₗ[ℂ] X) =
        Submodule.span ℂ {(1 - t) • x₁ + t • x₂} := by
      rw [hs', range_rankOneOp_of_ne_zero _ hf0]
    have hy_mem : y ∈ Submodule.span ℂ {(1 - t) • x₁ + t • x₂} := by
      rw [← hrange_eq, range_rankOneOp_eq_span hy]
      exact Submodule.subset_span rfl
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_mem
    have hky : k (c • ((1 - t) • x₁ + t • x₂)) = 0 := by
      rw [map_smul, map_add, map_smul, map_smul, hmem.2.2.1, hmem.2.2.2,
        smul_zero, smul_zero, add_zero, smul_zero]
    exact ((idemOrtho_iff_mul hy hz).mpr ⟨hgz, hky⟩).symm

lemma idemAdj_same_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {x₁ x₂ : X} {f : StrongDual ℂ X}
    (hf₁ : f x₁ = 1) (hf₂ : f x₂ = 1) (hne : x₁ ≠ x₂) :
    IdemAdj ⟨rankOneOp x₁ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
      ⟨rankOneOp x₂ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ := by
  set P : rankOneIdempotents X := ⟨rankOneOp x₁ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
  set P' : rankOneIdempotents X := ⟨rankOneOp x₂ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩
  have hPP' : P ≠ P' := by
    intro heq
    have hval := congrArg Subtype.val heq
    rw [rankOneOp_eq_rankOneOp_iff hf₁ hf₂] at hval
    obtain ⟨c, _, hcx, _⟩ := hval
    have hc1 : c = 1 := by
      have h1 : f x₂ = c * f x₁ := by rw [hcx, map_smul, smul_eq_mul]
      rw [hf₁, hf₂, mul_one] at h1
      exact h1.symm
    subst hc1
    rw [one_smul] at hcx
    exact hne hcx.symm
  refine ⟨hPP', fun Q hQ hQP ↦ ?_⟩
  rw [idemOrth_pair_same_ker_char hX hf₁ hf₂ hne Q] at hQ
  obtain ⟨t, hs⟩ := hQ
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hQP
    apply Subtype.ext
    simpa [P] using hs
  let x₃ : X := (1 - t) • x₁ + t • x₂
  have hf₃ : f x₃ = 1 := by simp [x₃, hf₁, hf₂]
  have hne₁₃ : x₁ ≠ x₃ := by
    intro heq
    have hsub : t • (x₂ - x₁) = 0 := by
      calc
        t • (x₂ - x₁) = ((1 - t) • x₁ + t • x₂) - x₁ := by
          rw [smul_sub, sub_smul, one_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq.symm
    rcases (smul_eq_zero (R := ℂ) (M := X)).mp hsub with h | h
    · exact ht0 h
    · exact hne (sub_eq_zero.mp h).symm
  have hQsub : Q = ⟨rankOneOp x₃ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₃⟩ :=
    Subtype.ext hs
  rw [hQsub, idemOrth_pair_same_ker_char hX hf₁ hf₃ hne₁₃ P']
  refine ⟨t⁻¹, ?_⟩
  ext z
  change (rankOneOp x₂ f : X →L[ℂ] X) z =
    (rankOneOp ((1 - t⁻¹) • x₁ + t⁻¹ • x₃) f : X →L[ℂ] X) z
  simp only [x₃, rankOneOp_apply]
  congr 1
  have hc1 : t⁻¹ * (1 - t) + (1 - t⁻¹) = 0 := by field_simp [ht0]; ring
  have hc2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
  calc
    x₂ = (0 : ℂ) • x₁ + (1 : ℂ) • x₂ := by simp
    _ = ((t⁻¹ * (1 - t)) + (1 - t⁻¹)) • x₁ + (t⁻¹ * t) • x₂ := by rw [hc1, hc2]
    _ = (1 - t⁻¹) • x₁ + t⁻¹ • ((1 - t) • x₁ + t • x₂) := by
      rw [add_smul, smul_add, smul_smul, smul_smul]; abel

lemma not_idemAdj_of_independent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {x₁ x₂ : X} {f₁ f₂ : StrongDual ℂ X}
    (hf₁ : f₁ x₁ = 1) (hf₂ : f₂ x₂ = 1)
    (hx_li : LinearIndependent ℂ ![x₁, x₂]) (hf_li : LinearIndependent ℂ ![f₁, f₂]) :
    ¬ IdemAdj ⟨rankOneOp x₁ f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
        ⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ := by
  set P : rankOneIdempotents X := ⟨rankOneOp x₁ f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩
  set P' : rankOneIdempotents X := ⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩
  intro ⟨_, hadj⟩
  have hx₁0 : x₁ ≠ 0 := hx_li.ne_zero 0
  have hx₂0 : x₂ ≠ 0 := hx_li.ne_zero 1
  have hnot_span : ∀ Q : rankOneIdempotents X,
      LinearMap.range ((Q : X →L[ℂ] X) : X →ₗ[ℂ] X) = Submodule.span ℂ {x₁} →
      Q ≠ P' := by
    intro Q hQ heq
    rw [heq, range_rankOneOp_eq_span hf₂] at hQ
    have hx₂S : x₂ ∈ Submodule.span ℂ {x₁} := by
      rw [← hQ]; exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₂S
    exact ((LinearIndependent.pair_iff' hx₁0).mp hx_li) c hc
  have hnot_ker : ∀ Q : rankOneIdempotents X,
      LinearMap.ker ((Q : X →L[ℂ] X) : X →ₗ[ℂ] X) = LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) →
      Q ≠ P' := by
    intro Q hQ heq
    rw [heq, ker_rankOneOp_eq_ker hf₂] at hQ
    obtain ⟨u₁, u₂, hu₁₁, hu₁₂, _, _⟩ :=
      exists_biorthogonal_vec_of_linearIndependent_dual hf_li
    have hu₁ker : u₁ ∈ LinearMap.ker (f₂ : X →ₗ[ℂ] ℂ) := hu₁₂
    rw [hQ] at hu₁ker
    exact one_ne_zero (hu₁₁.symm.trans hu₁ker)
  by_cases h21 : f₂ x₁ ≠ 0
  · let g : StrongDual ℂ X := (f₂ x₁)⁻¹ • f₂
    have hgx₁ : g x₁ = 1 := by simp [g, h21]
    have hg_ne : f₁ ≠ g := by
      intro heq
      have hsub : (f₂ x₁)⁻¹ • f₂ - f₁ = 0 := by rw [heq, sub_self]
      have h0 := (LinearIndependent.pair_iff.mp hf_li) (-1) (f₂ x₁)⁻¹
        (by rw [neg_one_smul, add_comm, ← sub_eq_add_neg]; exact hsub)
      exact one_ne_zero (neg_eq_zero.mp h0.1)
    let Q : rankOneIdempotents X := ⟨rankOneOp x₁ g, rankOneOp_mem_rankOneIdempotents_iff.mpr hgx₁⟩
    have hQ_mem : Q ∈ idemOrth (idemOrth {P, P'}) := by
      intro R hR
      obtain ⟨z, k, hz, hReq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp R.2
      have hRsub : R = ⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :=
        Subtype.ext hReq
      have hmem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :
          rankOneIdempotents X) ∈ idemOrth {P, P'} := hRsub ▸ hR
      rw [mem_idemOrth_pair_iff hf₁ hf₂ hz] at hmem
      rw [hRsub]
      exact ((idemOrtho_iff_mul hgx₁ hz).mpr ⟨by simp [g, hmem.2.1], hmem.2.2.1⟩).symm
    have hQP : Q ≠ P := by
      intro heq
      have hval := congrArg Subtype.val heq
      rw [rankOneOp_eq_rankOneOp_iff hgx₁ hf₁] at hval
      obtain ⟨c, _, hcx, hcg⟩ := hval
      have hc1 : c = 1 := by
        have hsub : (c - 1) • x₁ = 0 := by rw [sub_smul, one_smul, ← hcx, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₁0)
      subst hc1
      simp only [inv_one, one_smul] at hcg
      exact hg_ne hcg
    have hP'mem := hadj Q hQ_mem hQP
    rw [idemOrth_pair_same_range_char hX hf₁ hgx₁ hg_ne P'] at hP'mem
    obtain ⟨s, hs⟩ := hP'mem
    have hs' : rankOneOp x₂ f₂ = rankOneOp x₁ ((1 - s) • f₁ + s • g) := hs
    have hP'range : LinearMap.range ((P' : X →L[ℂ] X) : X →ₗ[ℂ] X) = Submodule.span ℂ {x₁} := by
      change LinearMap.range ((rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) = _
      rw [hs', range_rankOneOp_of_ne_zero x₁]
      intro h0
      have h1 := congrArg (fun k : StrongDual ℂ X ↦ k x₁) h0
      simp [hf₁, hgx₁] at h1
    exact hnot_span P' hP'range rfl
  · push Not at h21
    by_cases h12 : f₁ x₂ ≠ 0
    · let y : X := (f₁ x₂)⁻¹ • x₂
      have hf₁y : f₁ y = 1 := by simp [y, h12]
      have hy_ne : x₁ ≠ y := by
        intro heq
        apply ((LinearIndependent.pair_iff' hx₁0).mp hx_li) (f₁ x₂)
        have h1 := congrArg (f₁ x₂ • ·) heq
        simpa [y, h12] using h1
      let Q : rankOneIdempotents X :=
        ⟨rankOneOp y f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁y⟩
      have hQ_mem : Q ∈ idemOrth (idemOrth {P, P'}) := by
        intro R hR
        obtain ⟨z, k, hz, hReq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp R.2
        have hRsub : R = ⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :=
          Subtype.ext hReq
        have hmem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := hRsub ▸ hR
        rw [mem_idemOrth_pair_iff hf₁ hf₂ hz] at hmem
        rw [hRsub]
        exact ((idemOrtho_iff_mul hf₁y hz).mpr ⟨hmem.1, by simp [y, hmem.2.2.2]⟩).symm
      have hQP : Q ≠ P := by
        intro heq
        have hval := congrArg Subtype.val heq
        rw [rankOneOp_eq_rankOneOp_iff hf₁y hf₁] at hval
        obtain ⟨c, _, hcx, _⟩ := hval
        have hc1 : c = 1 := by
          have h1 : f₁ x₁ = c * f₁ y := by rw [hcx, map_smul, smul_eq_mul]
          rw [hf₁, hf₁y, mul_one] at h1
          exact h1.symm
        subst hc1
        rw [one_smul] at hcx
        exact hy_ne hcx
      have hP'mem := hadj Q hQ_mem hQP
      rw [idemOrth_pair_same_ker_char hX hf₁ hf₁y hy_ne P'] at hP'mem
      obtain ⟨t, hs⟩ := hP'mem
      have hP'ker : LinearMap.ker ((P' : X →L[ℂ] X) : X →ₗ[ℂ] X) =
          LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) := by
        change LinearMap.ker ((rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) = _
        have hlin : ((rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) =
            ((rankOneOp ((1 - t) • x₁ + t • y) f₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
          ext w; exact DFunLike.congr_fun hs w
        rw [hlin, ker_rankOneOp_eq_ker (by simp [hf₁, hf₁y])]
      exact hnot_ker P' hP'ker rfl
    · push Not at h12
      let y : X := x₁ + x₂
      have hf₁y : f₁ y = 1 := by simp [y, hf₁, h12]
      have hy_ne : x₁ ≠ y := by
        intro heq
        exact hx₂0 (by simpa [y] using heq.symm)
      let Q : rankOneIdempotents X :=
        ⟨rankOneOp y f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁y⟩
      have hQ_mem : Q ∈ idemOrth (idemOrth {P, P'}) := by
        intro R hR
        obtain ⟨z, k, hz, hReq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp R.2
        have hRsub : R = ⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :=
          Subtype.ext hReq
        have hmem : (⟨rankOneOp z k, rankOneOp_mem_rankOneIdempotents_iff.mpr hz⟩ :
            rankOneIdempotents X) ∈ idemOrth {P, P'} := hRsub ▸ hR
        rw [mem_idemOrth_pair_iff hf₁ hf₂ hz] at hmem
        rw [hRsub]
        exact ((idemOrtho_iff_mul hf₁y hz).mpr ⟨hmem.1, by simp [y, hmem.2.2.1, hmem.2.2.2]⟩).symm
      have hQP : Q ≠ P := by
        intro heq
        have hval := congrArg Subtype.val heq
        rw [rankOneOp_eq_rankOneOp_iff hf₁y hf₁] at hval
        obtain ⟨c, _, hcx, _⟩ := hval
        have hc1 : c = 1 := by
          have h1 : f₁ x₁ = c * f₁ y := by rw [hcx, map_smul, smul_eq_mul]
          rw [hf₁, hf₁y, mul_one] at h1
          exact h1.symm
        subst hc1
        rw [one_smul] at hcx
        exact hy_ne hcx
      have hP'mem := hadj Q hQ_mem hQP
      rw [idemOrth_pair_same_ker_char hX hf₁ hf₁y hy_ne P'] at hP'mem
      obtain ⟨t, hs⟩ := hP'mem
      have hP'ker : LinearMap.ker ((P' : X →L[ℂ] X) : X →ₗ[ℂ] X) =
          LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) := by
        change LinearMap.ker ((rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) = _
        have hlin : ((rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) =
            ((rankOneOp ((1 - t) • x₁ + t • y) f₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
          ext w; exact DFunLike.congr_fun hs w
        rw [hlin, ker_rankOneOp_eq_ker (by simp [hf₁, hf₁y])]
      exact hnot_ker P' hP'ker rfl


end Papers.arxiv_1402_0946
