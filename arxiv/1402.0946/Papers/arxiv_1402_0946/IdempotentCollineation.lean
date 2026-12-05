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
import Papers.arxiv_1402_0946.RankOneSpectrum

import Papers.arxiv_1402_0946.IdempotentClique
import Papers.arxiv_1402_0946.IdempotentOrthogonality

/-!
# Projective Collineations and Closed-Graph Continuity from Rank-One Idempotent Bijections

This module formalizes the projective-geometric semilinear classification of Lemma 3.6 in
`arXiv:1402.0946v1` together with Closed-Graph continuity of `T` and `T.symm` when the field
automorphism `τ` is continuous and isometric, proved under standard Lean axioms. The concluding
infinite-dimensional automatic-continuity refinement of Lemma 3.6 (deriving continuity of `τ`, `T`,
and `T.symm` directly from `¬ FiniteDimensional ℂ X₁`) is proved in `IdempotentContinuity`.

## Main declarations

* `Papers.«arxiv-1402.0946».continuous_of_semilinearEquiv_rankOneIdempotents`,
  `Papers.«arxiv-1402.0946».continuous_of_dual_semilinearEquiv_rankOneIdempotents`:
  Closed-Graph automatic continuity of `T` and `T.symm` whenever `τ` is a continuous isometric
  field automorphism of `ℂ` (such as the identity or complex conjugation).
* `Papers.«arxiv-1402.0946».exists_semilinearEquiv_of_rankOneIdempotent_ortho_bijection`:
  structural classification of bi-orthogonality-preserving bijections between rank-one idempotent
  sets on complex Banach spaces of dimension at least `3` via `τ`-semilinear equivalences
  `X₁ ≃ₛₗ[τ.toRingHom] X₂` or `StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Lemma 3.6
  (lines 806–820): `exists_semilinearEquiv_of_rankOneIdempotent_ortho_bijection`,
  `continuous_of_semilinearEquiv_rankOneIdempotents`,
  `continuous_of_dual_semilinearEquiv_rankOneIdempotents` (see `IdempotentContinuity` for
  lines 822–823).
-/

@[expose] public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Projectivization

namespace Papers.arxiv_1402_0946

private lemma idemAdj_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (P P' : rankOneIdempotents X) :
    IdemAdj P P' ↔
      P ≠ P' ∧
        (LinearMap.range ((P : X →L[ℂ] X) : X →ₗ[ℂ] X) =
            LinearMap.range ((P' : X →L[ℂ] X) : X →ₗ[ℂ] X) ∨
          LinearMap.ker ((P : X →L[ℂ] X) : X →ₗ[ℂ] X) =
            LinearMap.ker ((P' : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  obtain ⟨x₁, f₁, hf₁, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
  obtain ⟨x₂, f₂, hf₂, hP'eq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P'.2
  have hPsub : P = ⟨rankOneOp x₁ f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁⟩ :=
    Subtype.ext hPeq
  have hP'sub : P' = ⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ :=
    Subtype.ext hP'eq
  rw [hPsub, hP'sub]
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; simp at hf₁
  have hf₁0 : f₁ ≠ 0 := by rintro rfl; simp at hf₁
  constructor
  · intro hadj
    refine ⟨hadj.1, ?_⟩
    by_cases hx_li : LinearIndependent ℂ ![x₁, x₂]
    · by_cases hf_li : LinearIndependent ℂ ![f₁, f₂]
      · exact (not_idemAdj_of_independent hX hf₁ hf₂ hx_li hf_li hadj).elim
      · right
        have hprop : ∃ c : ℂ, c • f₁ = f₂ := by
          by_contra! hall
          exact hf_li ((LinearIndependent.pair_iff' hf₁0).mpr hall)
        obtain ⟨c, hc⟩ := hprop
        have hc0 : c ≠ 0 := by
          rintro rfl
          have hf20 : f₂ = 0 := by ext z; simp [← hc]
          exact (by rintro rfl; simp at hf₂ : f₂ ≠ 0) hf20
        rw [ker_rankOneOp_eq_ker hf₁, ker_rankOneOp_eq_ker hf₂, ← hc]
        ext z
        simp [LinearMap.mem_ker, smul_eq_mul, hc0]
    · left
      have hprop : ∃ c : ℂ, c • x₁ = x₂ := by
        by_contra! hall
        exact hx_li ((LinearIndependent.pair_iff' hx₁0).mpr hall)
      obtain ⟨c, hc⟩ := hprop
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp only [zero_smul] at hc
        exact (by rintro rfl; simp at hf₂ : x₂ ≠ 0) hc.symm
      rw [range_rankOneOp_eq_span hf₁, range_rankOneOp_eq_span hf₂, ← hc]
      exact (Submodule.span_singleton_smul_eq hc0.isUnit x₁).symm
  · rintro ⟨hne, hrg | hker⟩
    · rw [range_rankOneOp_eq_span hf₁, range_rankOneOp_eq_span hf₂] at hrg
      have hx₂_mem : x₂ ∈ Submodule.span ℂ {x₁} := by
        rw [hrg]; exact Submodule.subset_span rfl
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₂_mem
      have hcf₂ : (c • f₂) x₁ = 1 := by
        have h1 : f₂ (c • x₁) = 1 := hc.symm ▸ hf₂
        simpa [smul_apply, map_smul, smul_eq_mul] using h1
      have hP'eq2 : (⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ :
          rankOneIdempotents X) =
          ⟨rankOneOp x₁ (c • f₂), rankOneOp_mem_rankOneIdempotents_iff.mpr hcf₂⟩ := by
        apply Subtype.ext
        have h1 : rankOneOp x₂ f₂ = rankOneOp x₁ (c • f₂) := by
          calc
            rankOneOp x₂ f₂ = rankOneOp (c • x₁) f₂ := by rw [← hc]
            _ = rankOneOp x₁ (c • f₂) := by rw [rankOneOp_smul_left, rankOneOp_smul_right]
        exact h1
      have hf_ne : f₁ ≠ c • f₂ := by
        intro heq
        apply hne
        apply Subtype.ext
        calc
          rankOneOp x₁ f₁ = rankOneOp x₁ (c • f₂) := by rw [heq]
          _ = rankOneOp x₂ f₂ := (congrArg Subtype.val hP'eq2).symm
      rw [hP'eq2]
      exact idemAdj_same_range hX hf₁ hcf₂ hf_ne
    · rw [ker_rankOneOp_eq_ker hf₁, ker_rankOneOp_eq_ker hf₂] at hker
      have hprop : ∃ c : ℂ, f₂ = c • f₁ := by
        have hker' : LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) ≤ LinearMap.ker (f₂ : X →ₗ[ℂ] ℂ) := hker.le
        refine ⟨f₂ x₁, ContinuousLinearMap.ext fun z ↦ ?_⟩
        have hzker : z - f₁ z • x₁ ∈ LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) := by
          simp [LinearMap.mem_ker, hf₁]
        have hz2 := hker' hzker
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
          smul_eq_mul, sub_eq_zero] at hz2
        simp [hz2, mul_comm]
      obtain ⟨c, hc⟩ := hprop
      have hfcx₂ : f₁ (c • x₂) = 1 := by
        have h1 : (c • f₁) x₂ = 1 := hc ▸ hf₂
        simpa [smul_apply, map_smul, smul_eq_mul] using h1
      have hP'eq2 : (⟨rankOneOp x₂ f₂, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂⟩ :
          rankOneIdempotents X) =
          ⟨rankOneOp (c • x₂) f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hfcx₂⟩ := by
        apply Subtype.ext
        calc
          rankOneOp x₂ f₂ = rankOneOp x₂ (c • f₁) := by rw [hc]
          _ = rankOneOp (c • x₂) f₁ := by rw [rankOneOp_smul_right, rankOneOp_smul_left]
      have hx_ne : x₁ ≠ c • x₂ := by
        intro heq
        apply hne
        apply Subtype.ext
        calc
          rankOneOp x₁ f₁ = rankOneOp (c • x₂) f₁ := by rw [heq]
          _ = rankOneOp x₂ f₂ := (congrArg Subtype.val hP'eq2).symm
      rw [hP'eq2]
      exact idemAdj_same_ker hX hf₁ hfcx₂ hx_ne

private lemma idemMaxClique_rangeClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (p : Projectivization ℂ X) :
    IdemMaxClique (rangeClique p) := by
  have : Nontrivial X := nontrivial_of_three_le_rank hX
  let x := p.rep
  have hx0 : x ≠ 0 := p.rep_ne_zero
  obtain ⟨z₁, hz₁⟩ := exists_notMem_span_pair hX x 0
  have hz₁x : z₁ ∉ Submodule.span ℂ {x} := fun h ↦ hz₁
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert x {0})) h)
  have hli2 : LinearIndependent ℂ ![x, z₁] := by
    rw [LinearIndependent.pair_iff' hx0]
    intro c hc
    exact hz₁x (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_apply_eq_of_linearIndependent hli2 ![1, 0]
  obtain ⟨f₁, hf₁⟩ := exists_strongDual_apply_eq_of_linearIndependent hli2 ![1, 1]
  have hf₀x : f₀ x = 1 := hf₀ 0
  have hf₁x : f₁ x = 1 := hf₁ 0
  let P₀ : rankOneIdempotents X := ⟨rankOneOp x f₀, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₀x⟩
  let P₁ : rankOneIdempotents X := ⟨rankOneOp x f₁, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁x⟩
  have hx_mem : x ∈ p.submodule := by
    rw [Projectivization.submodule_eq p]
    exact Submodule.subset_span rfl
  have hP₀M : P₀ ∈ rangeClique p := (mem_rangeClique_iff p hf₀x).mpr hx_mem
  have hP₁M : P₁ ∈ rangeClique p := (mem_rangeClique_iff p hf₁x).mpr hx_mem
  refine ⟨fun P hP Q hQ hPQ ↦ ?_, ⟨P₀, hP₀M⟩, fun R hR ↦ ?_⟩
  · exact (idemAdj_iff hX P Q).mpr ⟨hPQ, Or.inl (hP.trans hQ.symm)⟩
  · by_cases hRP₀ : R = P₀
    · exact hRP₀ ▸ hP₀M
    · by_cases hRP₁ : R = P₁
      · exact hRP₁ ▸ hP₁M
      · have hadj0 := (idemAdj_iff hX P₀ R).mp (hR P₀ hP₀M (Ne.symm hRP₀))
        have hadj1 := (idemAdj_iff hX P₁ R).mp (hR P₁ hP₁M (Ne.symm hRP₁))
        rcases hadj0.2 with hrg | hker0
        · exact hrg.symm.trans hP₀M
        · rcases hadj1.2 with hrg | hker1
          · exact hrg.symm.trans hP₁M
          · exfalso
            have hker01 : LinearMap.ker ((P₀ : X →L[ℂ] X) : X →ₗ[ℂ] X) =
                LinearMap.ker ((P₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) := hker0.trans hker1.symm
            rw [ker_rankOneOp_eq_ker hf₀x, ker_rankOneOp_eq_ker hf₁x] at hker01
            have hz₁ker : z₁ ∈ LinearMap.ker (f₀ : X →ₗ[ℂ] ℂ) := hf₀ 1
            rw [hker01] at hz₁ker
            exact one_ne_zero ((hf₁ 1).symm.trans hz₁ker)

private lemma idemMaxClique_dualClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (q : Projectivization ℂ (StrongDual ℂ X)) :
    IdemMaxClique (dualClique q) := by
  let f : StrongDual ℂ X := q.rep
  have hf0 : f ≠ 0 := q.rep_ne_zero
  have hex : ∃ x₀ : X, f x₀ = 1 := by
    have hne : ∃ z : X, f z ≠ 0 := by
      by_contra! hall
      exact hf0 (ContinuousLinearMap.ext hall)
    obtain ⟨z, hz⟩ := hne
    exact ⟨(f z)⁻¹ • z, by simp [hz]⟩
  obtain ⟨x₀, hx₀⟩ := hex
  have hker_nontriv : ∃ z₁ : X, z₁ ≠ 0 ∧ f z₁ = 0 := by
    by_contra! hall
    have hker0 : LinearMap.ker (f : X →ₗ[ℂ] ℂ) = ⊥ := by
      ext z
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun h ↦ not_ne_iff.mp fun hne ↦ hall z hne h, fun h ↦ by simp [h]⟩
    have hinj : Function.Injective (f : X →ₗ[ℂ] ℂ) := LinearMap.ker_eq_bot.mp hker0
    have hrank_le : Module.rank ℂ X ≤ 1 := by
      have h1 : ∀ z : X, ∃ c : ℂ, z = c • x₀ := fun z ↦
        ⟨f z, sub_eq_zero.mp (hinj (by simp [hx₀]))⟩
      have hsp : Submodule.span ℂ {x₀} = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        obtain ⟨c, hc⟩ := h1 z
        rw [hc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      rw [← rank_top, ← hsp]
      exact (rank_span_le {x₀}).trans (by simp)
    exact absurd (hX.trans hrank_le) (by norm_num)
  obtain ⟨z₁, hz₁_ne, hz₁_f⟩ := hker_nontriv
  let x₁ : X := x₀ + z₁
  have hx₁ : f x₁ = 1 := by simp [x₁, hx₀, hz₁_f]
  let P₀ : rankOneIdempotents X := ⟨rankOneOp x₀ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₀⟩
  let P₁ : rankOneIdempotents X := ⟨rankOneOp x₁ f, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₁⟩
  have hf_mem : f ∈ q.submodule := by
    rw [Projectivization.submodule_eq q]
    exact Submodule.subset_span rfl
  have hP₀M : P₀ ∈ dualClique q := (mem_dualClique_iff q hx₀).mpr hf_mem
  have hP₁M : P₁ ∈ dualClique q := (mem_dualClique_iff q hx₁).mpr hf_mem
  refine ⟨fun P hP Q hQ hPQ ↦ ?_, ⟨P₀, hP₀M⟩, fun R hR ↦ ?_⟩
  · exact (idemAdj_iff hX P Q).mpr ⟨hPQ, Or.inr (hP.trans hQ.symm)⟩
  · by_cases hRP₀ : R = P₀
    · exact hRP₀ ▸ hP₀M
    · by_cases hRP₁ : R = P₁
      · exact hRP₁ ▸ hP₁M
      · have hadj0 := (idemAdj_iff hX P₀ R).mp (hR P₀ hP₀M (Ne.symm hRP₀))
        have hadj1 := (idemAdj_iff hX P₁ R).mp (hR P₁ hP₁M (Ne.symm hRP₁))
        rcases hadj0.2 with hrg0 | hker0
        · rcases hadj1.2 with hrg1 | hker1
          · exfalso
            have hrg01 : LinearMap.range ((P₀ : X →L[ℂ] X) : X →ₗ[ℂ] X) =
                LinearMap.range ((P₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) := hrg0.trans hrg1.symm
            rw [range_rankOneOp_eq_span hx₀, range_rankOneOp_eq_span hx₁] at hrg01
            have hx₁_mem : x₁ ∈ Submodule.span ℂ {x₀} := by
              rw [hrg01]; exact Submodule.subset_span rfl
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₁_mem
            have hc1 : c = 1 := by
              have h1 : f x₁ = c * f x₀ := by rw [← hc, map_smul, smul_eq_mul]
              rw [hx₀, hx₁, mul_one] at h1
              exact h1.symm
            subst hc1
            rw [one_smul] at hc
            exact hz₁_ne (by simpa [x₁] using hc)
          · exact hker1.symm.trans hP₁M
        · exact hker0.symm.trans hP₀M

private lemma idemMaxClique_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (M : Set (rankOneIdempotents X)) :
    IdemMaxClique M ↔
      (∃ p : Projectivization ℂ X, M = rangeClique p) ∨
        (∃ q : Projectivization ℂ (StrongDual ℂ X), M = dualClique q) := by
  constructor
  · rintro ⟨hpair, ⟨P₀, hP₀M⟩, hmax⟩
    obtain ⟨x₀, f₀, hx₀, hP₀eq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P₀.2
    have hP₀sub : P₀ = ⟨rankOneOp x₀ f₀, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₀⟩ :=
      Subtype.ext hP₀eq
    have hx₀0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have hf₀0 : f₀ ≠ 0 := by rintro rfl; simp at hx₀
    let p₀ : Projectivization ℂ X := Projectivization.mk ℂ x₀ hx₀0
    let q₀ : Projectivization ℂ (StrongDual ℂ X) := Projectivization.mk ℂ f₀ hf₀0
    have hker₀ : P₀ ∈ dualClique q₀ := by
      rw [hP₀sub, mem_dualClique_iff q₀ hx₀, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    have hrg₀ : P₀ ∈ rangeClique p₀ := by
      rw [hP₀sub, mem_rangeClique_iff p₀ hx₀, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    by_cases hsub_rg : M ⊆ rangeClique p₀
    · left
      refine ⟨p₀, Set.Subset.antisymm hsub_rg fun R hR ↦ hmax R fun P hP hPR ↦ ?_⟩
      exact (idemAdj_iff hX P R).mpr ⟨hPR, Or.inl ((hsub_rg hP).trans hR.symm)⟩
    · have hex_not_rg : ∃ P₁ ∈ M, P₁ ∉ rangeClique p₀ := Set.not_subset.mp hsub_rg
      obtain ⟨P₁, hP₁M, hP₁_not_rg⟩ := hex_not_rg
      have hP₀₁ : P₀ ≠ P₁ := fun heq ↦ hP₁_not_rg (heq ▸ hrg₀)
      have hadj01 := (idemAdj_iff hX P₀ P₁).mp (hpair P₀ hP₀M P₁ hP₁M hP₀₁)
      have hP₁_ker : P₁ ∈ dualClique q₀ := by
        rcases hadj01.2 with hrg01 | hker01
        · exact (hP₁_not_rg (hrg01.symm.trans hrg₀)).elim
        · exact hker01.symm.trans hker₀
      right
      refine ⟨q₀, Set.Subset.antisymm (fun P hP ↦ ?_) fun R hR ↦ hmax R fun P hP hPR ↦ ?_⟩
      · by_cases hPP₀ : P = P₀
        · exact hPP₀ ▸ hker₀
        · by_cases hPP₁ : P = P₁
          · exact hPP₁ ▸ hP₁_ker
          · have hadj0 := (idemAdj_iff hX P₀ P).mp (hpair P₀ hP₀M P hP (Ne.symm hPP₀))
            have hadj1 := (idemAdj_iff hX P₁ P).mp (hpair P₁ hP₁M P hP (Ne.symm hPP₁))
            rcases hadj0.2 with hrg0 | hker0'
            · rcases hadj1.2 with hrg1 | hker1'
              · exact (hP₁_not_rg ((hrg1.trans hrg0.symm).trans hrg₀)).elim
              · exact hker1'.symm.trans hP₁_ker
            · exact hker0'.symm.trans hker₀
      · refine (idemAdj_iff hX P R).mpr ⟨hPR, Or.inr ?_⟩
        by_cases hPP₀ : P = P₀
        · exact (hPP₀ ▸ hker₀).trans hR.symm
        · by_cases hPP₁ : P = P₁
          · exact (hPP₁ ▸ hP₁_ker).trans hR.symm
          · have hadj0 := (idemAdj_iff hX P₀ P).mp (hpair P₀ hP₀M P hP (Ne.symm hPP₀))
            have hadj1 := (idemAdj_iff hX P₁ P).mp (hpair P₁ hP₁M P hP (Ne.symm hPP₁))
            rcases hadj0.2 with hrg0 | hker0'
            · rcases hadj1.2 with hrg1 | hker1'
              · exact (hP₁_not_rg ((hrg1.trans hrg0.symm).trans hrg₀)).elim
              · exact (hker1'.symm.trans hP₁_ker).trans hR.symm
            · exact (hker0'.symm.trans hker₀).trans hR.symm
  · rintro (⟨p, rfl⟩ | ⟨q, rfl⟩)
    · exact idemMaxClique_rangeClique hX p
    · exact idemMaxClique_dualClique hX q

private lemma rangeClique_ne_dualClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (p : Projectivization ℂ X)
    (q : Projectivization ℂ (StrongDual ℂ X)) :
    rangeClique p ≠ dualClique q := by
  intro heq
  obtain ⟨P₀, hP₀M⟩ := (idemMaxClique_rangeClique hX p).2.1
  obtain ⟨x, f, hf, hP₀eq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P₀.2
  have hP₀sub : P₀ = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
    Subtype.ext hP₀eq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨z₁, hz₁⟩ := exists_notMem_span_pair hX x 0
  have hz₁x : z₁ ∉ Submodule.span ℂ {x} := fun h ↦ hz₁
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert x {0})) h)
  have hli2 : LinearIndependent ℂ ![x, z₁] := by
    rw [LinearIndependent.pair_iff' hx0]
    intro c hc
    exact hz₁x (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  obtain ⟨g', hg'⟩ := exists_strongDual_apply_eq_of_linearIndependent hli2
    ![1, if f z₁ = 0 then 1 else 0]
  have hg'x : g' x = 1 := hg' 0
  let Q' : rankOneIdempotents X := ⟨rankOneOp x g', rankOneOp_mem_rankOneIdempotents_iff.mpr hg'x⟩
  have hQ'_rg : Q' ∈ rangeClique p :=
    (mem_rangeClique_iff p hg'x).mpr ((mem_rangeClique_iff p hf).mp (hP₀sub ▸ hP₀M))
  have hQ'_dual : Q' ∈ dualClique q := heq ▸ hQ'_rg
  have hP₀_dual : P₀ ∈ dualClique q := heq ▸ hP₀M
  have hker_eq' : LinearMap.ker (f : X →ₗ[ℂ] ℂ) = LinearMap.ker (g' : X →ₗ[ℂ] ℂ) := by
    rw [← ker_rankOneOp_eq_ker hf, ← ker_rankOneOp_eq_ker hg'x]
    exact (hP₀sub ▸ hP₀_dual).trans hQ'_dual.symm
  by_cases hfz : f z₁ = 0
  · have hmem : z₁ ∈ LinearMap.ker (f : X →ₗ[ℂ] ℂ) := hfz
    rw [hker_eq'] at hmem
    have hg'z : g' z₁ = 1 := by simpa [hfz] using hg' 1
    exact one_ne_zero (hg'z.symm.trans hmem)
  · have hmem : z₁ ∈ LinearMap.ker (g' : X →ₗ[ℂ] ℂ) := by
      change g' z₁ = 0; simpa [hfz] using hg' 1
    rw [← hker_eq'] at hmem
    exact hfz hmem

private lemma rangeClique_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) : Function.Injective (rangeClique (X := X)) := by
  intro p₁ p₂ heq
  obtain ⟨P, hP⟩ := (idemMaxClique_rangeClique hX p₁).2.1
  obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
  have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
    Subtype.ext hPeq
  have hx1 : x ∈ p₁.submodule := (mem_rangeClique_iff p₁ hf).mp (hPsub ▸ hP)
  have hx2 : x ∈ p₂.submodule := (mem_rangeClique_iff p₂ hf).mp (hPsub ▸ (heq ▸ hP))
  have hx0 : x ≠ 0 := by rintro rfl; simp at hf
  rw [Projectivization.submodule_eq p₁] at hx1
  rw [Projectivization.submodule_eq p₂] at hx2
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx1
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx2
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hx0 hc₁.symm
  rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨c₁⁻¹ * c₂, ?_⟩
  rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]

private lemma dualClique_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) : Function.Injective (dualClique (X := X)) := by
  intro q₁ q₂ heq
  obtain ⟨P, hP⟩ := (idemMaxClique_dualClique hX q₁).2.1
  obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
  have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
    Subtype.ext hPeq
  have hf1 : f ∈ q₁.submodule := (mem_dualClique_iff q₁ hf).mp (hPsub ▸ hP)
  have hf2 : f ∈ q₂.submodule := (mem_dualClique_iff q₂ hf).mp (hPsub ▸ (heq ▸ hP))
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  rw [Projectivization.submodule_eq q₁] at hf1
  rw [Projectivization.submodule_eq q₂] at hf2
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hf1
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hf2
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hf0 hc₁.symm
  rw [← q₁.mk_rep, ← q₂.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨c₁⁻¹ * c₂, ?_⟩
  rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]

private lemma rangeClique_inter_dualClique_nonempty_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (p : Projectivization ℂ X) (q : Projectivization ℂ (StrongDual ℂ X)) :
    (rangeClique p ∩ dualClique q).Nonempty ↔ q.rep p.rep ≠ 0 := by
  constructor
  · rintro ⟨P, hPp, hPq⟩
    obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
    have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
      Subtype.ext hPeq
    have hx : x ∈ p.submodule := (mem_rangeClique_iff p hf).mp (hPsub ▸ hPp)
    have hfq : f ∈ q.submodule := (mem_dualClique_iff q hf).mp (hPsub ▸ hPq)
    rw [Projectivization.submodule_eq p, Submodule.mem_span_singleton] at hx
    rw [Projectivization.submodule_eq q, Submodule.mem_span_singleton] at hfq
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hfq
    intro h0
    simp [h0] at hf
  · intro hne
    let c : ℂ := (q.rep p.rep)⁻¹
    have hc : (c • q.rep) p.rep = 1 := by simp [c, hne]
    have hp_mem : p.rep ∈ p.submodule := by
      rw [Projectivization.submodule_eq p]; exact Submodule.subset_span rfl
    have hq_mem : q.rep ∈ q.submodule := by
      rw [Projectivization.submodule_eq q]; exact Submodule.subset_span rfl
    refine ⟨⟨rankOneOp p.rep (c • q.rep), rankOneOp_mem_rankOneIdempotents_iff.mpr hc⟩, ?_, ?_⟩
    · exact (mem_rangeClique_iff p hc).mpr hp_mem
    · exact (mem_dualClique_iff q hc).mpr (q.submodule.smul_mem c hq_mem)

private lemma idemSameType_rangeClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (p₁ p₂ : Projectivization ℂ X) :
    IdemSameType (rangeClique p₁) (rangeClique p₂) := by
  by_cases hp : p₁ = p₂
  · left; rw [hp]
  · right
    refine ⟨?_, ?_⟩
    · ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      apply hp
      obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
        Subtype.ext hPeq
      have hx1 := (mem_rangeClique_iff p₁ hf).mp (hPsub ▸ h1)
      have hx2 := (mem_rangeClique_iff p₂ hf).mp (hPsub ▸ h2)
      have hx0 : x ≠ 0 := by rintro rfl; simp at hf
      rw [Projectivization.submodule_eq p₁] at hx1
      rw [Projectivization.submodule_eq p₂] at hx2
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx1
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx2
      have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hx0 hc₁.symm
      rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨c₁⁻¹ * c₂, ?_⟩
      rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]
    · have hli : LinearIndependent ℂ ![p₁.rep, p₂.rep] := by
        rw [LinearIndependent.pair_iff' p₁.rep_ne_zero]
        intro c hc
        apply hp
        by_cases hc0 : c = 0
        · exfalso; rw [hc0, zero_smul] at hc; exact p₂.rep_ne_zero hc.symm
        · rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
          refine ⟨c⁻¹, ?_⟩
          rw [← hc, inv_smul_smul₀ hc0]
      obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1, 1]
      have hf0 : f ≠ 0 := by
        intro h0
        have h1 := hf 0
        rw [h0, zero_apply] at h1
        exact zero_ne_one h1
      let q : Projectivization ℂ (StrongDual ℂ X) := Projectivization.mk ℂ f hf0
      refine ⟨dualClique q, idemMaxClique_dualClique hX q, ?_, ?_⟩
      · rw [rangeClique_inter_dualClique_nonempty_iff]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ f hf0
        have ha_rep : q.rep = (a : ℂ) • f := by simpa [q, Units.smul_def] using ha.symm
        have hf0' : f p₁.rep = 1 := hf 0
        rw [ha_rep, smul_apply, smul_eq_mul, hf0', mul_one]
        exact a.ne_zero
      · rw [rangeClique_inter_dualClique_nonempty_iff]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ f hf0
        have ha_rep : q.rep = (a : ℂ) • f := by simpa [q, Units.smul_def] using ha.symm
        have hf1' : f p₂.rep = 1 := hf 1
        rw [ha_rep, smul_apply, smul_eq_mul, hf1', mul_one]
        exact a.ne_zero

private lemma idemSameType_dualClique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (q₁ q₂ : Projectivization ℂ (StrongDual ℂ X)) :
    IdemSameType (dualClique q₁) (dualClique q₂) := by
  by_cases hq : q₁ = q₂
  · left; rw [hq]
  · right
    refine ⟨?_, ?_⟩
    · ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
        Subtype.ext hPeq
      have hf1 := (mem_dualClique_iff q₁ hf).mp (hPsub ▸ h1)
      have hf2 := (mem_dualClique_iff q₂ hf).mp (hPsub ▸ h2)
      have hf0 : f ≠ 0 := by rintro rfl; simp at hf
      apply hq
      rw [Projectivization.submodule_eq q₁] at hf1
      rw [Projectivization.submodule_eq q₂] at hf2
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hf1
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hf2
      have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hf0 hc₁.symm
      rw [← q₁.mk_rep, ← q₂.mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨c₁⁻¹ * c₂, ?_⟩
      rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]
    · have hex : ∃ x : X, q₁.rep x ≠ 0 ∧ q₂.rep x ≠ 0 := by
        have h1 : ∃ x₁ : X, q₁.rep x₁ ≠ 0 := by
          by_contra! h0; exact q₁.rep_ne_zero (ContinuousLinearMap.ext h0)
        have h2 : ∃ x₂ : X, q₂.rep x₂ ≠ 0 := by
          by_contra! h0; exact q₂.rep_ne_zero (ContinuousLinearMap.ext h0)
        obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₂, hx₂⟩ := h2
        by_cases hx₁₂ : q₂.rep x₁ ≠ 0
        · exact ⟨x₁, hx₁, hx₁₂⟩
        · by_cases hx₂₁ : q₁.rep x₂ ≠ 0
          · exact ⟨x₂, hx₂₁, hx₂⟩
          · push Not at hx₁₂ hx₂₁
            exact ⟨x₁ + x₂, by simp [hx₁, hx₂₁], by simp [hx₁₂, hx₂]⟩
      obtain ⟨x, hx₁, hx₂⟩ := hex
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx₁
      let p : Projectivization ℂ X := Projectivization.mk ℂ x hx0
      refine ⟨rangeClique p, idemMaxClique_rangeClique hX p, ?_, ?_⟩
      · rw [Set.inter_comm, rangeClique_inter_dualClique_nonempty_iff]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0
        have ha_rep : p.rep = (a : ℂ) • x := by simpa [p, Units.smul_def] using ha.symm
        rw [ha_rep, map_smul, smul_eq_mul]
        exact mul_ne_zero a.ne_zero hx₁
      · rw [Set.inter_comm, rangeClique_inter_dualClique_nonempty_iff]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0
        have ha_rep : p.rep = (a : ℂ) • x := by simpa [p, Units.smul_def] using ha.symm
        rw [ha_rep, map_smul, smul_eq_mul]
        exact mul_ne_zero a.ne_zero hx₂

private lemma not_idemSameType_rangeClique_dualClique {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) (p : Projectivization ℂ X)
    (q : Projectivization ℂ (StrongDual ℂ X)) :
    ¬ IdemSameType (rangeClique p) (dualClique q) := by
  rintro (heq | ⟨hdisj, M₃, hM₃, h13, h23⟩)
  · exact rangeClique_ne_dualClique hX p q heq
  · rcases ((idemMaxClique_iff hX M₃).mp hM₃) with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · rcases h13 with ⟨P, hPp, hPp'⟩
      obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
        Subtype.ext hPeq
      have hx1 := (mem_rangeClique_iff p hf).mp (hPsub ▸ hPp)
      have hx2 := (mem_rangeClique_iff p' hf).mp (hPsub ▸ hPp')
      have hx0 : x ≠ 0 := by rintro rfl; simp at hf
      have hpp' : p = p' := by
        rw [Projectivization.submodule_eq p] at hx1
        rw [Projectivization.submodule_eq p'] at hx2
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx1
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx2
        have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hx0 hc₁.symm
        rw [← p.mk_rep, ← p'.mk_rep, Projectivization.mk_eq_mk_iff']
        refine ⟨c₁⁻¹ * c₂, ?_⟩
        rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]
      subst hpp'
      obtain ⟨Q, hQ1, hQ2⟩ := h23
      have hQempty : Q ∈ rangeClique p ∩ dualClique q := ⟨hQ2, hQ1⟩
      rw [hdisj] at hQempty
      exact hQempty
    · rcases h23 with ⟨P, hPq, hPq'⟩
      obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
        Subtype.ext hPeq
      have hf1 := (mem_dualClique_iff q hf).mp (hPsub ▸ hPq)
      have hf2 := (mem_dualClique_iff q' hf).mp (hPsub ▸ hPq')
      have hf0 : f ≠ 0 := by rintro rfl; simp at hf
      have hqq' : q = q' := by
        rw [Projectivization.submodule_eq q] at hf1
        rw [Projectivization.submodule_eq q'] at hf2
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hf1
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hf2
        have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁; exact hf0 hc₁.symm
        rw [← q.mk_rep, ← q'.mk_rep, Projectivization.mk_eq_mk_iff']
        refine ⟨c₁⁻¹ * c₂, ?_⟩
        rw [mul_smul, hc₂, ← hc₁, inv_smul_smul₀ hc₁0]
      subst hqq'
      obtain ⟨Q, hQ1, hQ2⟩ := h13
      have hQempty : Q ∈ rangeClique p ∩ dualClique q := ⟨hQ1, hQ2⟩
      rw [hdisj] at hQempty
      exact hQempty

private lemma mem_joinLine_iff_dual_vanish {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p₁ p₂ r : Projectivization ℂ X) :
    r ∈ Projectivization.joinLine p₁ p₂ ↔
      ∀ q : Projectivization ℂ (StrongDual ℂ X),
        q.rep p₁.rep = 0 → q.rep p₂.rep = 0 → q.rep r.rep = 0 := by
  have hmem : r ∈ Projectivization.joinLine p₁ p₂ ↔
      r.rep ∈ Submodule.span ℂ ({p₁.rep, p₂.rep} : Set X) := by
    have h1 : Projectivization.mk ℂ r.rep r.rep_ne_zero ∈ Projectivization.joinLine p₁ p₂ ↔
        r.rep ∈ (Projectivization.joinLine p₁ p₂).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ r.rep_ne_zero).symm
    rw [Projectivization.mk_rep] at h1
    rw [h1, Projectivization.submodule_joinLine, Projectivization.submodule_eq p₁,
      Projectivization.submodule_eq p₂, ← Submodule.span_union, Set.singleton_union]
  rw [hmem]
  constructor
  · intro hr q h1 h2
    rw [Submodule.mem_span_pair] at hr
    obtain ⟨a, b, hab⟩ := hr
    rw [← hab, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
  · intro hall
    by_contra hnot
    obtain ⟨h, hh1, hh2, hhr⟩ := exists_dual_vanishing_span_pair_apply_eq_one p₁.rep p₂.rep hnot
    have hh0 : h ≠ 0 := by rintro rfl; simp at hhr
    let q : Projectivization ℂ (StrongDual ℂ X) := Projectivization.mk ℂ h hh0
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ h hh0
    have ha_rep : q.rep = (a : ℂ) • h := by simpa [q, Units.smul_def] using ha.symm
    have hq1 : q.rep p₁.rep = 0 := by simp [ha_rep, smul_apply, hh1]
    have hq2 : q.rep p₂.rep = 0 := by simp [ha_rep, smul_apply, hh2]
    have hqr := hall q hq1 hq2
    rw [ha_rep, smul_apply, smul_eq_mul, hhr, mul_one] at hqr
    exact a.ne_zero hqr

private lemma mem_joinLine_dual_iff_ker_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (q₁ q₂ r : Projectivization ℂ (StrongDual ℂ X)) :
    r ∈ Projectivization.joinLine q₁ q₂ ↔
      ∀ p : Projectivization ℂ X, q₁.rep p.rep = 0 → q₂.rep p.rep = 0 → r.rep p.rep = 0 := by
  have hmem : r ∈ Projectivization.joinLine q₁ q₂ ↔
      ∃ a b : ℂ, a • q₁.rep + b • q₂.rep = r.rep := by
    have h1 : Projectivization.mk ℂ r.rep r.rep_ne_zero ∈ Projectivization.joinLine q₁ q₂ ↔
        r.rep ∈ (Projectivization.joinLine q₁ q₂).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ r.rep_ne_zero).symm
    rw [Projectivization.mk_rep] at h1
    rw [h1, Projectivization.submodule_joinLine, Projectivization.submodule_eq q₁,
      Projectivization.submodule_eq q₂, ← Submodule.span_union, Set.singleton_union,
      Submodule.mem_span_pair]
  rw [hmem]
  constructor
  · rintro ⟨a, b, hab⟩ p h1 h2
    have hrep := congrArg (fun f : StrongDual ℂ X ↦ f p.rep) hab
    simpa [add_apply, smul_apply, h1, h2] using hrep.symm
  · intro hall
    have hker : ∀ z : X, q₁.rep z = 0 → q₂.rep z = 0 → r.rep z = 0 := by
      intro z h1 h2
      by_cases hz : z = 0
      · simp [hz]
      · let p : Projectivization ℂ X := Projectivization.mk ℂ z hz
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
        have ha_rep : p.rep = (a : ℂ) • z := by simpa [p, Units.smul_def] using ha.symm
        have hp1 : q₁.rep p.rep = 0 := by simp [ha_rep, h1]
        have hp2 : q₂.rep p.rep = 0 := by simp [ha_rep, h2]
        have hpr := hall p hp1 hp2
        rw [ha_rep, map_smul, smul_eq_mul] at hpr
        exact (mul_eq_zero.mp hpr).resolve_left a.ne_zero
    let L : X →ₗ[ℂ] ℂ × ℂ := LinearMap.prod (q₁.rep : X →ₗ[ℂ] ℂ) (q₂.rep : X →ₗ[ℂ] ℂ)
    have hker_le : LinearMap.ker L ≤ LinearMap.ker (r.rep : X →ₗ[ℂ] ℂ) := by
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have hz' : q₁.rep z = 0 ∧ q₂.rep z = 0 := Prod.ext_iff.mp hz
      exact hker z hz'.1 hz'.2
    by_cases h10 : ∃ u₁ : X, q₁.rep u₁ = 1 ∧ q₂.rep u₁ = 0
    · obtain ⟨u₁, hu₁₁, hu₁₂⟩ := h10
      by_cases h01 : ∃ u₂ : X, q₁.rep u₂ = 0 ∧ q₂.rep u₂ = 1
      · obtain ⟨u₂, hu₂₁, hu₂₂⟩ := h01
        refine ⟨r.rep u₁, r.rep u₂, ContinuousLinearMap.ext fun z ↦ ?_⟩
        have hzker : z - q₁.rep z • u₁ - q₂.rep z • u₂ ∈ LinearMap.ker L := by
          rw [LinearMap.mem_ker]
          apply Prod.ext <;> simp [L, hu₁₁, hu₁₂, hu₂₁, hu₂₂]
        have hrz := hker_le hzker
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
          smul_eq_mul, sub_eq_zero] at hrz
        simp only [add_apply, smul_apply, smul_eq_mul]
        linear_combination -hrz
      · have hq₂_c : q₂.rep = q₂.rep u₁ • q₁.rep := by
          ext z
          have hker1 : q₁.rep (z - q₁.rep z • u₁) = 0 := by simp [hu₁₁]
          have hker2 : q₂.rep (z - q₁.rep z • u₁) = 0 := by
            by_contra hne2
            exact h01 ⟨(q₂.rep (z - q₁.rep z • u₁))⁻¹ • (z - q₁.rep z • u₁),
              by simp [hker1], by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne2]⟩
          simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hker2
          simp [hker2, mul_comm]
        refine ⟨r.rep u₁, 0, ContinuousLinearMap.ext fun z ↦ ?_⟩
        have hzker : z - q₁.rep z • u₁ ∈ LinearMap.ker L := by
          rw [LinearMap.mem_ker]
          apply Prod.ext
          · simp [L, hu₁₁]
          · change q₂.rep (z - q₁.rep z • u₁) = 0
            rw [hq₂_c, map_sub, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
              smul_eq_mul, hu₁₁, mul_one, mul_comm, sub_self]
        have hrz := hker_le hzker
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
          smul_eq_mul, sub_eq_zero] at hrz
        simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
        linear_combination -hrz
    · have hhex2 : ∃ x₂ : X, q₂.rep x₂ = 1 := by
        have hne : ∃ z : X, q₂.rep z ≠ 0 := by
          by_contra! hall2; exact q₂.rep_ne_zero (ContinuousLinearMap.ext hall2)
        obtain ⟨z, hz⟩ := hne
        exact ⟨(q₂.rep z)⁻¹ • z, by simp [hz]⟩
      obtain ⟨x₂, hx₂⟩ := hhex2
      have hq₁_c : q₁.rep = q₁.rep x₂ • q₂.rep := by
        ext z
        have hker2 : q₂.rep (z - q₂.rep z • x₂) = 0 := by simp [hx₂]
        have hker1 : q₁.rep (z - q₂.rep z • x₂) = 0 := by
          by_contra hne1
          exact h10 ⟨(q₁.rep (z - q₂.rep z • x₂))⁻¹ • (z - q₂.rep z • x₂),
            by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne1], by simp [hker2]⟩
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hker1
        simp [hker1, mul_comm]
      refine ⟨0, r.rep x₂, ContinuousLinearMap.ext fun z ↦ ?_⟩
      have hzker : z - q₂.rep z • x₂ ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker]
        apply Prod.ext
        · change q₁.rep (z - q₂.rep z • x₂) = 0
          rw [hq₁_c, map_sub, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, hx₂, mul_one, mul_comm, sub_self]
        · simp [L, hx₂]
      have hrz := hker_le hzker
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
        smul_eq_mul, sub_eq_zero] at hrz
      simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, zero_add]
      linear_combination -hrz

private lemma three_le_rank_strongDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) : 3 ≤ Module.rank ℂ (StrongDual ℂ X) := by
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hX
  obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual hv
  have h3 : ((3 : ℕ) : Cardinal) ≤ Module.rank ℂ (StrongDual ℂ X) := by
    rw [Module.le_rank_iff]
    refine ⟨f, Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
    have hval := congrArg (fun g : StrongDual ℂ X ↦ g (v i)) hc
    have hval' : ∑ j : Fin 3, c j * (f j) (v i) = 0 := by
      simpa [Finset.sum_apply, smul_apply, smul_eq_mul] using hval
    simpa [hf, Finset.sum_ite_eq'] using hval'
  simpa using h3

private lemma clm_eq_of_range_ker_idem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X)
    (hrg : LinearMap.range (P : X →ₗ[ℂ] X) = LinearMap.range (Q : X →ₗ[ℂ] X))
    (hker : LinearMap.ker (P : X →ₗ[ℂ] X) = LinearMap.ker (Q : X →ₗ[ℂ] X)) : P = Q := by
  obtain ⟨x₁, f₁, hf₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  obtain ⟨x₂, f₂, hf₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
  rw [range_rankOneOp_eq_span hf₁, range_rankOneOp_eq_span hf₂] at hrg
  rw [ker_rankOneOp_eq_ker hf₁, ker_rankOneOp_eq_ker hf₂] at hker
  have hx₂_mem : x₂ ∈ Submodule.span ℂ {x₁} := by rw [hrg]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₂_mem
  have hf₂_eq : f₂ = f₂ x₁ • f₁ := by
    ext z
    have hzker : z - f₁ z • x₁ ∈ LinearMap.ker (f₁ : X →ₗ[ℂ] ℂ) := by simp [LinearMap.mem_ker, hf₁]
    rw [hker] at hzker
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
      smul_eq_mul, sub_eq_zero] at hzker
    simp [hzker, mul_comm]
  have hcf : c * f₂ x₁ = 1 := by
    have h1 : f₂ x₂ = 1 := hf₂
    rw [← hc, map_smul, smul_eq_mul] at h1
    exact h1
  ext z
  have hz1 : rankOneOp x₁ f₁ z = f₁ z • x₁ := rankOneOp_apply x₁ f₁ z
  have hz2 : rankOneOp x₂ f₂ z = f₂ z • x₂ := rankOneOp_apply x₂ f₂ z
  rw [hz1, hz2, ← hc, hf₂_eq, smul_apply, smul_eq_mul, smul_smul]
  congr 1
  calc
    f₁ z = (c * f₂ x₁) * f₁ z := by rw [hcf, one_mul]
    _ = (f₂ x₁ * f₁ z) * c := by ring

private lemma image_idemOrth_eq {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    (S : Set (rankOneIdempotents X₁)) :
    Φ '' idemOrth S = idemOrth (Φ '' S) := by
  ext R'
  constructor
  · rintro ⟨R, hR, rfl⟩ P' ⟨P, hP, rfl⟩
    exact (hortho P R).mp (hR P hP)
  · intro hR'
    refine ⟨Φ.symm R', fun P hP ↦ ?_, Φ.apply_symm_apply R'⟩
    have h1 := hR' (Φ P) ⟨P, hP, rfl⟩
    rw [← Φ.apply_symm_apply R'] at h1
    exact (hortho P (Φ.symm R')).mpr h1

private lemma idemAdj_map_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    (P P' : rankOneIdempotents X₁) :
    IdemAdj (Φ P) (Φ P') ↔ IdemAdj P P' := by
  have hpair : Φ '' ({P, P'} : Set (rankOneIdempotents X₁)) = {Φ P, Φ P'} := by
    ext R'; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨R, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨P, Or.inl rfl, rfl⟩
      · exact ⟨P', Or.inr rfl, rfl⟩
  have hpair_q : ∀ Q : rankOneIdempotents X₁,
      Φ '' ({P, Q} : Set (rankOneIdempotents X₁)) = {Φ P, Φ Q} := fun Q ↦ by
    ext R'; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨R, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨P, Or.inl rfl, rfl⟩
      · exact ⟨Q, Or.inr rfl, rfl⟩
  rw [idemAdj_def, idemAdj_def, ne_eq, ne_eq, Φ.injective.eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ hQP ↦ ?_, fun h Q' hQ' hQ'P ↦ ?_⟩
  · have hΦQ : Φ Q ∈ idemOrth (idemOrth {Φ P, Φ P'}) := by
      rw [← hpair, ← image_idemOrth_eq Φ hortho, ← image_idemOrth_eq Φ hortho]
      exact ⟨Q, hQ, rfl⟩
    have hmem := h (Φ Q) hΦQ (fun heq ↦ hQP (Φ.injective heq))
    rw [← hpair_q Q, ← image_idemOrth_eq Φ hortho, ← image_idemOrth_eq Φ hortho] at hmem
    obtain ⟨R, hR, hReq⟩ := hmem
    exact Φ.injective hReq ▸ hR
  · rw [← hpair, ← image_idemOrth_eq Φ hortho, ← image_idemOrth_eq Φ hortho] at hQ'
    obtain ⟨Q, hQ, rfl⟩ := hQ'
    have hmem := h Q hQ (fun heq ↦ hQ'P (congrArg Φ heq))
    rw [← hpair_q Q, ← image_idemOrth_eq Φ hortho, ← image_idemOrth_eq Φ hortho]
    exact ⟨P', hmem, rfl⟩

private lemma idemMaxClique_image_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    (M : Set (rankOneIdempotents X₁)) :
    IdemMaxClique (Φ '' M) ↔ IdemMaxClique M := by
  rw [idemMaxClique_def, idemMaxClique_def, Set.image_nonempty]
  refine ⟨fun ⟨hp, hne, hm⟩ ↦ ⟨fun P hP Q hQ hPQ ↦ ?_, hne, fun R hR ↦ ?_⟩,
    fun ⟨hp, hne, hm⟩ ↦ ⟨?_, hne, fun R' hR' ↦ ?_⟩⟩
  · exact (idemAdj_map_iff Φ hortho P Q).mp
      (hp (Φ P) ⟨P, hP, rfl⟩ (Φ Q) ⟨Q, hQ, rfl⟩ (fun h ↦ hPQ (Φ.injective h)))
  · have hmem := hm (Φ R) (by
      rintro _ ⟨P, hP, rfl⟩ hPR
      exact (idemAdj_map_iff Φ hortho P R).mpr (hR P hP (fun h ↦ hPR (congrArg Φ h))))
    obtain ⟨P, hP, hPR⟩ := hmem
    exact Φ.injective hPR ▸ hP
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hPQ
    exact (idemAdj_map_iff Φ hortho P Q).mpr (hp P hP Q hQ (fun h ↦ hPQ (congrArg Φ h)))
  · refine ⟨Φ.symm R', hm (Φ.symm R') fun P hP hPR ↦ ?_, Φ.apply_symm_apply R'⟩
    have h1 := hR' (Φ P) ⟨P, hP, rfl⟩
      (fun h ↦ hPR (Φ.injective (h.trans (Φ.apply_symm_apply R').symm)))
    rw [← Φ.apply_symm_apply R'] at h1
    exact (idemAdj_map_iff Φ hortho P (Φ.symm R')).mp h1

private lemma idemSameType_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M₁ M₂ : Set (rankOneIdempotents X)} (h : IdemSameType M₁ M₂) :
    IdemSameType M₂ M₁ := by
  rcases h with rfl | ⟨hdisj, M₃, hM₃, h13, h23⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Set.inter_comm M₁ M₂ ▸ hdisj, M₃, hM₃, h23, h13⟩

private lemma idemSameType_image_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    (M₁ M₂ : Set (rankOneIdempotents X₁)) :
    IdemSameType (Φ '' M₁) (Φ '' M₂) ↔ IdemSameType M₁ M₂ := by
  have himg_inter : ∀ A B : Set (rankOneIdempotents X₁),
      (Φ '' A) ∩ (Φ '' B) = Φ '' (A ∩ B) := fun A B ↦
    (Set.image_inter Φ.injective).symm
  rw [idemSameType_def, idemSameType_def, Φ.injective.image_injective.eq_iff, himg_inter,
    Set.image_eq_empty]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨M₃', hM₃', ⟨R₁', hR₁_img, hR₁_3⟩, ⟨R₂', hR₂_img, hR₂_3⟩⟩
    obtain ⟨P₁, hP₁, rfl⟩ := hR₁_img
    obtain ⟨P₂, hP₂, rfl⟩ := hR₂_img
    refine ⟨Φ.symm '' M₃', ?_, ⟨P₁, hP₁, Φ.symm_apply_apply P₁ ▸ ⟨Φ P₁, hR₁_3, rfl⟩⟩,
      ⟨P₂, hP₂, Φ.symm_apply_apply P₂ ▸ ⟨Φ P₂, hR₂_3, rfl⟩⟩⟩
    have heq : Φ '' (Φ.symm '' M₃') = M₃' := by
      ext R'; simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.apply_symm_apply,
        exists_eq_right]
    have hM₃'' : IdemMaxClique (Φ '' (Φ.symm '' M₃')) := by rwa [heq]
    exact (idemMaxClique_image_iff Φ hortho (Φ.symm '' M₃')).mp hM₃''
  · rintro ⟨M₃, hM₃, ⟨P₁, hP₁, hP₁_3⟩, ⟨P₂, hP₂, hP₂_3⟩⟩
    exact ⟨Φ '' M₃, (idemMaxClique_image_iff Φ hortho M₃).mpr hM₃,
      ⟨Φ P₁, ⟨P₁, hP₁, rfl⟩, ⟨P₁, hP₁_3, rfl⟩⟩, ⟨Φ P₂, ⟨P₂, hP₂, rfl⟩, ⟨P₂, hP₂_3, rfl⟩⟩⟩

private theorem ringEquiv_complex_real_eq {τ : ℂ ≃+* ℂ} (hτ : Continuous τ) (r : ℝ) :
    τ (r : ℂ) = (r : ℂ) := by
  have hfun : (fun t : ℝ ↦ τ (t : ℂ)) = (fun t : ℝ ↦ (t : ℂ)) := by
    refine Rat.denseRange_cast.equalizer (hτ.comp Complex.continuous_ofReal)
      Complex.continuous_ofReal (funext fun q ↦ ?_)
    simp [map_ratCast]
  exact congrFun hfun r

private theorem eq_of_forall_strongDual_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x y : X} (h : ∀ g : StrongDual ℂ X, g x = g y) :
    x = y := by
  by_contra hne
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ x - y) :=
    linearIndependent_unique_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨g, hg⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1]
  have hg1 : g (x - y) = 1 := hg 0
  rw [map_sub, h g, sub_self] at hg1
  exact zero_ne_one hg1

/-- Automatic continuity of a continuous-field semilinear equivalence
`T : X₁ ≃ₛₗ[τ.toRingHom] X₂` and its inverse when `T` conjugates a bijection
`Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂`. -/
theorem continuous_of_semilinearEquiv_rankOneIdempotents {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} [RingHomIsometric τ.toRingHom] [RingHomIsometric τ.symm.toRingHom]
    (hτ : Continuous τ)
    (T : X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z = T ((P : X₁ →L[ℂ] X₁) (T.symm z))) :
    Continuous T ∧ Continuous T.symm := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  let T_real : X₁ →ₗ[ℝ] X₂ :=
    { toFun := T
      map_add' := map_add T
      map_smul' := fun r x ↦ by
        change T ((r : ℂ) • x) = (r : ℂ) • T x
        rw [map_smulₛₗ]
        exact congrArg (· • T x) (ringEquiv_complex_real_eq hτ r) }
  have hT : Continuous T :=
    T_real.continuous_of_seq_closed_graph fun u x y hu hTu ↦ by
    refine eq_of_forall_strongDual_eq fun g ↦ ?_
    by_cases hg : g = 0
    · simp [hg]
    · have hex : ∃ y₀ : X₂, g y₀ = 1 := by
        have hne : ∃ z : X₂, g z ≠ 0 := by
          by_contra! hall; exact hg (ContinuousLinearMap.ext hall)
        obtain ⟨z, hz⟩ := hne
        exact ⟨(g z)⁻¹ • z, by simp [hz]⟩
      obtain ⟨y₀, hy₀⟩ := hex
      let Q : rankOneIdempotents X₂ :=
        ⟨rankOneOp y₀ g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy₀⟩
      let P : rankOneIdempotents X₁ := Φ.symm Q
      have hΦP : Φ P = Q := Φ.apply_symm_apply Q
      obtain ⟨x₀, f₀, hf₀, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hQ_eval : ∀ w : X₁, (Q : X₂ →L[ℂ] X₂) (T w) = τ (f₀ w) • T x₀ := fun w ↦ by
        rw [← hΦP, hconj P (T w), T.symm_apply_apply, hPeq, rankOneOp_apply, map_smulₛₗ T]
        rfl
      have hlim1 : Filter.Tendsto (fun n ↦ (Q : X₂ →L[ℂ] X₂) (T (u n)))
          Filter.atTop (nhds ((Q : X₂ →L[ℂ] X₂) y)) :=
        ((Q : X₂ →L[ℂ] X₂).continuous.tendsto y).comp hTu
      have hlim2 : Filter.Tendsto (fun n ↦ (Q : X₂ →L[ℂ] X₂) (T (u n)))
          Filter.atTop (nhds ((Q : X₂ →L[ℂ] X₂) (T x))) := by
        simp only [hQ_eval]
        exact ((hτ.tendsto (f₀ x)).comp ((f₀.continuous.tendsto x).comp hu)).smul_const (T x₀)
      have hQy : (Q : X₂ →L[ℂ] X₂) y = (Q : X₂ →L[ℂ] X₂) (T x) :=
        tendsto_nhds_unique hlim1 hlim2
      have hgy : g y • y₀ = g (T x) • y₀ := by
        simpa [Q, rankOneOp_apply] using hQy
      exact smul_left_injective ℂ (by rintro rfl; simp at hy₀) hgy
  exact ⟨hT, (T.toContinuousLinearEquivOfContinuous hT).symm.continuous⟩

/-- Dual-space counterpart of `continuous_of_semilinearEquiv_rankOneIdempotents` for a
continuous-field semilinear equivalence `T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂`. -/
theorem continuous_of_dual_semilinearEquiv_rankOneIdempotents {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} [RingHomIsometric τ.toRingHom] [RingHomIsometric τ.symm.toRingHom]
    (hτ : Continuous τ)
    (T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z =
        T (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (T.symm z))) :
    Continuous T ∧ Continuous T.symm := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  let T_real : StrongDual ℂ X₁ →ₗ[ℝ] X₂ :=
    { toFun := T
      map_add' := map_add T
      map_smul' := fun r f ↦ by
        change T ((r : ℂ) • f) = (r : ℂ) • T f
        rw [map_smulₛₗ]
        exact congrArg (· • T f) (ringEquiv_complex_real_eq hτ r) }
  have hT : Continuous T :=
    T_real.continuous_of_seq_closed_graph fun u f y hu hTu ↦ by
    refine eq_of_forall_strongDual_eq fun g ↦ ?_
    by_cases hg : g = 0
    · simp [hg]
    · have hex : ∃ y₀ : X₂, g y₀ = 1 := by
        have hne : ∃ z : X₂, g z ≠ 0 := by
          by_contra! hall; exact hg (ContinuousLinearMap.ext hall)
        obtain ⟨z, hz⟩ := hne
        exact ⟨(g z)⁻¹ • z, by simp [hz]⟩
      obtain ⟨y₀, hy₀⟩ := hex
      let Q : rankOneIdempotents X₂ :=
        ⟨rankOneOp y₀ g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy₀⟩
      let P : rankOneIdempotents X₁ := Φ.symm Q
      have hΦP : Φ P = Q := Φ.apply_symm_apply Q
      obtain ⟨x₀, f₀, hf₀, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
      have hQ_eval : ∀ w : StrongDual ℂ X₁, (Q : X₂ →L[ℂ] X₂) (T w) = τ (w x₀) • T f₀ := fun w ↦ by
        have hpre : ContinuousLinearMap.precomp ℂ (rankOneOp x₀ f₀) w = w x₀ • f₀ := by
          ext z; simp [mul_comm]
        rw [← hΦP, hconj P (T w), T.symm_apply_apply, hPeq, hpre, map_smulₛₗ T]
        rfl
      have hlim1 : Filter.Tendsto (fun n ↦ (Q : X₂ →L[ℂ] X₂) (T (u n)))
          Filter.atTop (nhds ((Q : X₂ →L[ℂ] X₂) y)) :=
        ((Q : X₂ →L[ℂ] X₂).continuous.tendsto y).comp hTu
      have hlim2 : Filter.Tendsto (fun n ↦ (Q : X₂ →L[ℂ] X₂) (T (u n)))
          Filter.atTop (nhds ((Q : X₂ →L[ℂ] X₂) (T f))) := by
        simp only [hQ_eval]
        let evx : StrongDual ℂ X₁ →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ x₀
        exact ((hτ.tendsto (f x₀)).comp ((evx.continuous.tendsto f).comp hu)).smul_const (T f₀)
      have hQy : (Q : X₂ →L[ℂ] X₂) y = (Q : X₂ →L[ℂ] X₂) (T f) :=
        tendsto_nhds_unique hlim1 hlim2
      have hgy : g y • y₀ = g (T f) • y₀ := by
        simpa [Q, rankOneOp_apply] using hQy
      exact smul_left_injective ℂ (by rintro rfl; simp at hy₀) hgy
  exact ⟨hT, (T.toContinuousLinearEquivOfContinuous hT).symm.continuous⟩

private lemma exists_rangeClique_map_of_base_range {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    {p₀ : Projectivization ℂ X₁} {p₂ : Projectivization ℂ X₂}
    (hbase : Φ '' rangeClique p₀ = rangeClique p₂) :
    (∃ α : Projectivization ℂ X₁ ≃ Projectivization ℂ X₂,
        ∀ p : Projectivization ℂ X₁, Φ '' rangeClique p = rangeClique (α p)) ∧
      (∃ β : Projectivization ℂ (StrongDual ℂ X₁) ≃ Projectivization ℂ (StrongDual ℂ X₂),
        ∀ q : Projectivization ℂ (StrongDual ℂ X₁), Φ '' dualClique q = dualClique (β q)) := by
  have hortho_symm : ∀ P' Q' : rankOneIdempotents X₂,
      IdemOrtho P' Q' ↔ IdemOrtho (Φ.symm P') (Φ.symm Q') := fun P' Q' ↦ by
    have h := hortho (Φ.symm P') (Φ.symm Q')
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h
    exact h.symm
  have hbase_symm : Φ.symm '' rangeClique p₂ = rangeClique p₀ := by
    rw [← hbase]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  have hα_fwd : ∀ p : Projectivization ℂ X₁,
      ∃ p' : Projectivization ℂ X₂, Φ '' rangeClique p = rangeClique p' := by
    intro p
    have hst : IdemSameType (rangeClique p₂) (Φ '' rangeClique p) := by
      rw [← hbase]
      exact (idemSameType_image_iff Φ hortho _ _).mpr (idemSameType_rangeClique hX₁ p₀ p)
    have hmax : IdemMaxClique (Φ '' rangeClique p) :=
      (idemMaxClique_image_iff Φ hortho _).mpr (idemMaxClique_rangeClique hX₁ p)
    rcases (idemMaxClique_iff hX₂ _).mp hmax with ⟨p', hp'⟩ | ⟨q', hq'⟩
    · exact ⟨p', hp'⟩
    · exfalso
      rw [hq'] at hst
      exact not_idemSameType_rangeClique_dualClique hX₂ p₂ q' hst
  have hα_bwd : ∀ p' : Projectivization ℂ X₂,
      ∃ p : Projectivization ℂ X₁, Φ.symm '' rangeClique p' = rangeClique p := by
    intro p'
    have hst : IdemSameType (rangeClique p₀) (Φ.symm '' rangeClique p') := by
      rw [← hbase_symm]
      exact (idemSameType_image_iff Φ.symm hortho_symm _ _).mpr
        (idemSameType_rangeClique hX₂ p₂ p')
    have hmax : IdemMaxClique (Φ.symm '' rangeClique p') :=
      (idemMaxClique_image_iff Φ.symm hortho_symm _).mpr (idemMaxClique_rangeClique hX₂ p')
    rcases (idemMaxClique_iff hX₁ _).mp hmax with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨p, hp⟩
    · exfalso
      rw [hq] at hst
      exact not_idemSameType_rangeClique_dualClique hX₁ p₀ q hst
  have hβ_fwd : ∀ q : Projectivization ℂ (StrongDual ℂ X₁),
      ∃ q' : Projectivization ℂ (StrongDual ℂ X₂), Φ '' dualClique q = dualClique q' := by
    intro q
    have hnst : ¬ IdemSameType (rangeClique p₂) (Φ '' dualClique q) := by
      rw [← hbase, idemSameType_image_iff Φ hortho]
      exact not_idemSameType_rangeClique_dualClique hX₁ p₀ q
    have hmax : IdemMaxClique (Φ '' dualClique q) :=
      (idemMaxClique_image_iff Φ hortho _).mpr (idemMaxClique_dualClique hX₁ q)
    rcases (idemMaxClique_iff hX₂ _).mp hmax with ⟨p', hp'⟩ | ⟨q', hq'⟩
    · exfalso
      rw [hp'] at hnst
      exact hnst (idemSameType_rangeClique hX₂ p₂ p')
    · exact ⟨q', hq'⟩
  have hβ_bwd : ∀ q' : Projectivization ℂ (StrongDual ℂ X₂),
      ∃ q : Projectivization ℂ (StrongDual ℂ X₁), Φ.symm '' dualClique q' = dualClique q := by
    intro q'
    have hnst : ¬ IdemSameType (rangeClique p₀) (Φ.symm '' dualClique q') := by
      rw [← hbase_symm, idemSameType_image_iff Φ.symm hortho_symm]
      exact not_idemSameType_rangeClique_dualClique hX₂ p₂ q'
    have hmax : IdemMaxClique (Φ.symm '' dualClique q') :=
      (idemMaxClique_image_iff Φ.symm hortho_symm _).mpr (idemMaxClique_dualClique hX₂ q')
    rcases (idemMaxClique_iff hX₁ _).mp hmax with ⟨p, hp⟩ | ⟨q, hq⟩
    · exfalso
      rw [hp] at hnst
      exact hnst (idemSameType_rangeClique hX₁ p₀ p)
    · exact ⟨q, hq⟩
  choose α hα using hα_fwd
  choose α_inv hα_inv using hα_bwd
  choose β hβ using hβ_fwd
  choose β_inv hβ_inv using hβ_bwd
  refine ⟨⟨⟨α, α_inv, fun p ↦ rangeClique_injective hX₁ ?_, fun p' ↦ rangeClique_injective hX₂ ?_⟩,
      hα⟩,
    ⟨⟨β, β_inv, fun q ↦ dualClique_injective hX₁ ?_, fun q' ↦ dualClique_injective hX₂ ?_⟩, hβ⟩⟩
  · rw [← hα_inv (α p), ← hα p]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  · rw [← hα (α_inv p'), ← hα_inv p']; ext P'
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.apply_symm_apply, exists_eq_right]
  · rw [← hβ_inv (β q), ← hβ q]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  · rw [← hβ (β_inv q'), ← hβ_inv q']; ext P'
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.apply_symm_apply, exists_eq_right]

private lemma exists_clique_map_of_base_dual {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q))
    {p₀ : Projectivization ℂ X₁} {q₂ : Projectivization ℂ (StrongDual ℂ X₂)}
    (hbase : Φ '' rangeClique p₀ = dualClique q₂) :
    (∃ α : Projectivization ℂ X₁ ≃ Projectivization ℂ (StrongDual ℂ X₂),
        ∀ p : Projectivization ℂ X₁, Φ '' rangeClique p = dualClique (α p)) ∧
      (∃ β : Projectivization ℂ (StrongDual ℂ X₁) ≃ Projectivization ℂ X₂,
        ∀ q : Projectivization ℂ (StrongDual ℂ X₁), Φ '' dualClique q = rangeClique (β q)) := by
  have hortho_symm : ∀ P' Q' : rankOneIdempotents X₂,
      IdemOrtho P' Q' ↔ IdemOrtho (Φ.symm P') (Φ.symm Q') := fun P' Q' ↦ by
    have h := hortho (Φ.symm P') (Φ.symm Q')
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h
    exact h.symm
  have hbase_symm : Φ.symm '' dualClique q₂ = rangeClique p₀ := by
    rw [← hbase]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  have hα_fwd : ∀ p : Projectivization ℂ X₁,
      ∃ q' : Projectivization ℂ (StrongDual ℂ X₂), Φ '' rangeClique p = dualClique q' := by
    intro p
    have hst : IdemSameType (dualClique q₂) (Φ '' rangeClique p) := by
      rw [← hbase]
      exact (idemSameType_image_iff Φ hortho _ _).mpr (idemSameType_rangeClique hX₁ p₀ p)
    have hmax : IdemMaxClique (Φ '' rangeClique p) :=
      (idemMaxClique_image_iff Φ hortho _).mpr (idemMaxClique_rangeClique hX₁ p)
    rcases (idemMaxClique_iff hX₂ _).mp hmax with ⟨p', hp'⟩ | ⟨q', hq'⟩
    · exfalso
      rw [hp'] at hst
      exact not_idemSameType_rangeClique_dualClique hX₂ p' q₂ (idemSameType_symm hst)
    · exact ⟨q', hq'⟩
  have hα_bwd : ∀ q' : Projectivization ℂ (StrongDual ℂ X₂),
      ∃ p : Projectivization ℂ X₁, Φ.symm '' dualClique q' = rangeClique p := by
    intro q'
    have hst : IdemSameType (rangeClique p₀) (Φ.symm '' dualClique q') := by
      rw [← hbase_symm]
      exact (idemSameType_image_iff Φ.symm hortho_symm _ _).mpr (idemSameType_dualClique hX₂ q₂ q')
    have hmax : IdemMaxClique (Φ.symm '' dualClique q') :=
      (idemMaxClique_image_iff Φ.symm hortho_symm _).mpr (idemMaxClique_dualClique hX₂ q')
    rcases (idemMaxClique_iff hX₁ _).mp hmax with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨p, hp⟩
    · exfalso
      rw [hq] at hst
      exact not_idemSameType_rangeClique_dualClique hX₁ p₀ q hst
  have hβ_fwd : ∀ q : Projectivization ℂ (StrongDual ℂ X₁),
      ∃ p' : Projectivization ℂ X₂, Φ '' dualClique q = rangeClique p' := by
    intro q
    have hnst : ¬ IdemSameType (dualClique q₂) (Φ '' dualClique q) := by
      rw [← hbase, idemSameType_image_iff Φ hortho]
      exact not_idemSameType_rangeClique_dualClique hX₁ p₀ q
    have hmax : IdemMaxClique (Φ '' dualClique q) :=
      (idemMaxClique_image_iff Φ hortho _).mpr (idemMaxClique_dualClique hX₁ q)
    rcases (idemMaxClique_iff hX₂ _).mp hmax with ⟨p', hp'⟩ | ⟨q', hq'⟩
    · exact ⟨p', hp'⟩
    · exfalso
      rw [hq'] at hnst
      exact hnst (idemSameType_dualClique hX₂ q₂ q')
  have hβ_bwd : ∀ p' : Projectivization ℂ X₂,
      ∃ q : Projectivization ℂ (StrongDual ℂ X₁), Φ.symm '' rangeClique p' = dualClique q := by
    intro p'
    have hnst : ¬ IdemSameType (rangeClique p₀) (Φ.symm '' rangeClique p') := by
      rw [← hbase_symm, idemSameType_image_iff Φ.symm hortho_symm]
      exact fun h ↦ not_idemSameType_rangeClique_dualClique hX₂ p' q₂ (idemSameType_symm h)
    have hmax : IdemMaxClique (Φ.symm '' rangeClique p') :=
      (idemMaxClique_image_iff Φ.symm hortho_symm _).mpr (idemMaxClique_rangeClique hX₂ p')
    rcases (idemMaxClique_iff hX₁ _).mp hmax with ⟨p, hp⟩ | ⟨q, hq⟩
    · exfalso
      rw [hp] at hnst
      exact hnst (idemSameType_rangeClique hX₁ p₀ p)
    · exact ⟨q, hq⟩
  choose α hα using hα_fwd
  choose α_inv hα_inv using hα_bwd
  choose β hβ using hβ_fwd
  choose β_inv hβ_inv using hβ_bwd
  refine ⟨⟨⟨α, α_inv, fun p ↦ rangeClique_injective hX₁ ?_, fun q' ↦ dualClique_injective hX₂ ?_⟩,
      hα⟩,
    ⟨⟨β, β_inv, fun q ↦ dualClique_injective hX₁ ?_, fun p' ↦ rangeClique_injective hX₂ ?_⟩, hβ⟩⟩
  · rw [← hα_inv (α p), ← hα p]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  · rw [← hα (α_inv q'), ← hα_inv q']; ext P'
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.apply_symm_apply, exists_eq_right]
  · rw [← hβ_inv (β q), ← hβ q]; ext P
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.symm_apply_apply, exists_eq_right]
  · rw [← hβ (β_inv p'), ← hβ_inv p']; ext P'
    simp only [Set.mem_image, exists_exists_and_eq_and, Equiv.apply_symm_apply, exists_eq_right]

/-- Structural characterization of bi-orthogonality-preserving bijections between rank-one
idempotents on complex Banach spaces of dimension at least `3` (Lemma 3.6): there exists a field
automorphism `τ : ℂ ≃+* ℂ` and either a `τ`-semilinear isomorphism `T : X₁ ≃ₛₗ[τ.toRingHom] X₂`
conjugating `Φ` (`Φ(P) = T P T⁻¹`) or a `τ`-semilinear isomorphism
`T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂` conjugating `Φ` (`Φ(P) = T P* T⁻¹`). -/
theorem exists_semilinearEquiv_of_rankOneIdempotent_ortho_bijection {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁,
      ((P : X₁ →L[ℂ] X₁) * Q = 0 ∧ (Q : X₁ →L[ℂ] X₁) * P = 0) ↔
        ((Φ P : X₂ →L[ℂ] X₂) * Φ Q = 0 ∧ (Φ Q : X₂ →L[ℂ] X₂) * Φ P = 0)) :
    (∃ (τ : ℂ ≃+* ℂ) (T : X₁ ≃ₛₗ[τ.toRingHom] X₂),
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z = T ((P : X₁ →L[ℂ] X₁) (T.symm z))) ∨
    (∃ (τ : ℂ ≃+* ℂ) (T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂),
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z =
          T (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (T.symm z))) := by
  have hortho' : ∀ P Q : rankOneIdempotents X₁, IdemOrtho P Q ↔ IdemOrtho (Φ P) (Φ Q) := hortho
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hX₁
  let p₀ : Projectivization ℂ X₁ := Projectivization.mk ℂ (v 0) (hv.ne_zero 0)
  have hmax₀ : IdemMaxClique (Φ '' rangeClique p₀) :=
    (idemMaxClique_image_iff Φ hortho' _).mpr (idemMaxClique_rangeClique hX₁ p₀)
  rcases (idemMaxClique_iff hX₂ _).mp hmax₀ with ⟨p₂, hp₂⟩ | ⟨q₂, hq₂⟩
  · left
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := exists_rangeClique_map_of_base_range hX₁ hX₂ Φ hortho' hp₂
    have hinc : ∀ (p : Projectivization ℂ X₁) (q : Projectivization ℂ (StrongDual ℂ X₁)),
        q.rep p.rep = 0 ↔ (β q).rep (α p).rep = 0 := by
      intro p q
      have hne_iff : (rangeClique p ∩ dualClique q).Nonempty ↔
          (rangeClique (α p) ∩ dualClique (β q)).Nonempty := by
        rw [← hα p, ← hβ q, ← Set.image_inter Φ.injective, Set.image_nonempty]
      rw [rangeClique_inter_dualClique_nonempty_iff,
        rangeClique_inter_dualClique_nonempty_iff] at hne_iff
      exact not_iff_not.mp hne_iff
    have hα_col : Projectivization.IsCollineation α := by
      intro p₁ p₂ r
      rw [mem_joinLine_iff_dual_vanish, mem_joinLine_iff_dual_vanish]
      refine ⟨fun h q' hq'1 hq'2 ↦ ?_, fun h q hq1 hq2 ↦ ?_⟩
      · have h1 := h (β.symm q') ((hinc p₁ (β.symm q')).mpr (by simpa using hq'1))
          ((hinc p₂ (β.symm q')).mpr (by simpa using hq'2))
        have h2 := (hinc r (β.symm q')).mp h1
        simpa using h2
      · have h1 := h (β q) ((hinc p₁ q).mp hq1) ((hinc p₂ q).mp hq2)
        exact (hinc r q).mpr h1
    obtain ⟨τ, T, hT_eq⟩ := hα_col.exists_semilinearEquiv_apply hX₁
    refine ⟨τ, T, fun P z ↦ ?_⟩
    obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
    obtain ⟨y, g, hg, hΦPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp (Φ P).2
    have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
      Subtype.ext hPeq
    have hΦPsub : Φ P = ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hg⟩ :=
      Subtype.ext hΦPeq
    have hx0 : x ≠ 0 := by rintro rfl; simp at hf
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have hy0 : y ≠ 0 := by rintro rfl; simp at hg
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    let p : Projectivization ℂ X₁ := Projectivization.mk ℂ x hx0
    let q : Projectivization ℂ (StrongDual ℂ X₁) := Projectivization.mk ℂ f hf0
    have hΦP_rg : Φ P ∈ rangeClique (α p) := by
      rw [← hα p]
      refine ⟨P, ?_, rfl⟩
      rw [hPsub, mem_rangeClique_iff p hf, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    have hΦP_ker : Φ P ∈ dualClique (β q) := by
      rw [← hβ q]
      refine ⟨P, ?_, rfl⟩
      rw [hPsub, mem_dualClique_iff q hf, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    have hTx0 : T x ≠ 0 := fun h0 ↦ hx0 (T.injective (h0.trans (map_zero T).symm))
    have hαp : α p = Projectivization.mk ℂ (T x) hTx0 := by
      rw [hT_eq p]; simp only [p, Projectivization.semilinearMapEquiv_mk]
    have hy_mem : y ∈ Submodule.span ℂ {T x} := by
      rw [hΦPsub] at hΦP_rg
      have hm := (mem_rangeClique_iff (α p) hg).mp hΦP_rg
      rwa [hαp, Projectivization.submodule_mk] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hy0 hc.symm
    have hker_eq : ∀ w : X₂, g w = 0 ↔ f (T.symm w) = 0 := by
      intro w
      by_cases hw : w = 0
      · rw [hw, map_zero, map_zero]; simp
      · let u : X₁ := T.symm w
        have hu : u ≠ 0 := fun h0 ↦ hw (T.symm.injective (h0.trans (map_zero T.symm).symm))
        have hTu : T u = w := T.apply_symm_apply w
        let pu : Projectivization ℂ X₁ := Projectivization.mk ℂ u hu
        have hαpu : α pu = Projectivization.mk ℂ w hw := by
          rw [hT_eq pu]
          simp only [pu, Projectivization.semilinearMapEquiv_mk]
          congr 1
        obtain ⟨a₁, ha₁⟩ := Projectivization.exists_smul_eq_mk_rep ℂ f hf0
        have ha₁_rep : q.rep = (a₁ : ℂ) • f := by simpa [q, Units.smul_def] using ha₁.symm
        obtain ⟨a₂, ha₂⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
        have ha₂_rep : pu.rep = (a₂ : ℂ) • u := by simpa [pu, Units.smul_def] using ha₂.symm
        obtain ⟨a₃, ha₃⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
        have ha₃_rep : (α pu).rep = (a₃ : ℂ) • w := by
          rw [hαpu]; simpa [Units.smul_def] using ha₃.symm
        have hker_g : LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) =
            LinearMap.ker ((β q).rep : X₂ →ₗ[ℂ] ℂ) := by
          rw [← ker_rankOneOp_eq_ker hg]
          rw [hΦPsub] at hΦP_ker
          exact hΦP_ker
        have h1 : q.rep pu.rep = 0 ↔ f u = 0 := by
          simp [ha₁_rep, ha₂_rep, smul_apply, map_smul, smul_eq_mul, a₁.ne_zero, a₂.ne_zero]
        have h2 : (β q).rep (α pu).rep = 0 ↔ g w = 0 := by
          have hmem_ker : w ∈ LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) ↔
              w ∈ LinearMap.ker ((β q).rep : X₂ →ₗ[ℂ] ℂ) := by rw [hker_g]
          simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem_ker
          simp [ha₃_rep, map_smul, smul_eq_mul, a₃.ne_zero, hmem_ker]
        exact h2.symm.trans ((hinc pu q).symm.trans h1)
    have hcoeff : ∀ w : X₂, τ (f (T.symm w)) = c * g w := by
      intro w
      have hdecomp : w - g w • y ∈ LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) := by
        simp [LinearMap.mem_ker, hg]
      have hw0 : f (T.symm (w - g w • y)) = 0 := (hker_eq _).mp hdecomp
      rw [map_sub, ← hc, smul_smul, map_smulₛₗ T.symm, T.symm_apply_apply,
        map_sub, map_smul, smul_eq_mul, hf, mul_one, sub_eq_zero] at hw0
      rw [hw0, map_mul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul,
        τ.apply_symm_apply, τ.apply_symm_apply, mul_comm]
    rw [hΦPeq, hPeq, rankOneOp_apply, rankOneOp_apply, map_smulₛₗ]
    change g z • y = τ (f (T.symm z)) • T x
    rw [hcoeff z, ← hc, smul_smul, mul_comm]
  · right
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := exists_clique_map_of_base_dual hX₁ hX₂ Φ hortho' hq₂
    have hinc : ∀ (p : Projectivization ℂ X₁) (q : Projectivization ℂ (StrongDual ℂ X₁)),
        q.rep p.rep = 0 ↔ (α p).rep (β q).rep = 0 := by
      intro p q
      have hne_iff : (rangeClique p ∩ dualClique q).Nonempty ↔
          (rangeClique (β q) ∩ dualClique (α p)).Nonempty := by
        rw [← hα p, ← hβ q, Set.inter_comm, ← Set.image_inter Φ.injective, Set.image_nonempty]
      rw [rangeClique_inter_dualClique_nonempty_iff,
        rangeClique_inter_dualClique_nonempty_iff] at hne_iff
      exact not_iff_not.mp hne_iff
    have hβ_col : Projectivization.IsCollineation β := by
      intro q₁ q₂ r
      rw [mem_joinLine_dual_iff_ker_le, mem_joinLine_iff_dual_vanish]
      refine ⟨fun h p' hp'1 hp'2 ↦ ?_, fun h p hp1 hp2 ↦ ?_⟩
      · have h1 := h (α.symm p') ((hinc (α.symm p') q₁).mpr (by simpa using hp'1))
          ((hinc (α.symm p') q₂).mpr (by simpa using hp'2))
        have h2 := (hinc (α.symm p') r).mp h1
        simpa using h2
      · have h1 := h (α p) ((hinc p q₁).mp hp1) ((hinc p q₂).mp hp2)
        exact (hinc p r).mpr h1
    obtain ⟨τ, T, hT_eq⟩ := hβ_col.exists_semilinearEquiv_apply (three_le_rank_strongDual hX₁)
    refine ⟨τ, T, fun P z ↦ ?_⟩
    obtain ⟨x, f, hf, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
    obtain ⟨y, g, hg, hΦPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp (Φ P).2
    have hPsub : P = ⟨rankOneOp x f, rankOneOp_mem_rankOneIdempotents_iff.mpr hf⟩ :=
      Subtype.ext hPeq
    have hΦPsub : Φ P = ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hg⟩ :=
      Subtype.ext hΦPeq
    have hx0 : x ≠ 0 := by rintro rfl; simp at hf
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have hy0 : y ≠ 0 := by rintro rfl; simp at hg
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    let p : Projectivization ℂ X₁ := Projectivization.mk ℂ x hx0
    let q : Projectivization ℂ (StrongDual ℂ X₁) := Projectivization.mk ℂ f hf0
    have hΦP_rg : Φ P ∈ rangeClique (β q) := by
      rw [← hβ q]
      refine ⟨P, ?_, rfl⟩
      rw [hPsub, mem_dualClique_iff q hf, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    have hΦP_ker : Φ P ∈ dualClique (α p) := by
      rw [← hα p]
      refine ⟨P, ?_, rfl⟩
      rw [hPsub, mem_rangeClique_iff p hf, Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    have hTf0 : T f ≠ 0 := fun h0 ↦ hf0 (T.injective (h0.trans (map_zero T).symm))
    have hβq : β q = Projectivization.mk ℂ (T f) hTf0 := by
      rw [hT_eq q]; simp only [q, Projectivization.semilinearMapEquiv_mk]
    have hy_mem : y ∈ Submodule.span ℂ {T f} := by
      rw [hΦPsub] at hΦP_rg
      have hm := (mem_rangeClique_iff (β q) hg).mp hΦP_rg
      rwa [hβq, Projectivization.submodule_mk] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hy0 hc.symm
    have hker_eq : ∀ w : X₂, g w = 0 ↔ (T.symm w) x = 0 := by
      intro w
      by_cases hw : w = 0
      · rw [hw, map_zero, map_zero, zero_apply]
      · let h : StrongDual ℂ X₁ := T.symm w
        have hh : h ≠ 0 := fun h0 ↦ hw (T.symm.injective (h0.trans (map_zero T.symm).symm))
        have hTh : T h = w := T.apply_symm_apply w
        let qh : Projectivization ℂ (StrongDual ℂ X₁) := Projectivization.mk ℂ h hh
        have hβqh : β qh = Projectivization.mk ℂ w hw := by
          rw [hT_eq qh]
          simp only [qh, Projectivization.semilinearMapEquiv_mk]
          congr 1
        obtain ⟨a₁, ha₁⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0
        have ha₁_rep : p.rep = (a₁ : ℂ) • x := by simpa [p, Units.smul_def] using ha₁.symm
        obtain ⟨a₂, ha₂⟩ := Projectivization.exists_smul_eq_mk_rep ℂ h hh
        have ha₂_rep : qh.rep = (a₂ : ℂ) • h := by simpa [qh, Units.smul_def] using ha₂.symm
        obtain ⟨a₃, ha₃⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
        have ha₃_rep : (β qh).rep = (a₃ : ℂ) • w := by
          rw [hβqh]; simpa [Units.smul_def] using ha₃.symm
        have hker_g : LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) =
            LinearMap.ker ((α p).rep : X₂ →ₗ[ℂ] ℂ) := by
          rw [← ker_rankOneOp_eq_ker hg]
          rw [hΦPsub] at hΦP_ker
          exact hΦP_ker
        have h1 : qh.rep p.rep = 0 ↔ h x = 0 := by
          simp [ha₁_rep, ha₂_rep, smul_apply, map_smul, smul_eq_mul, a₁.ne_zero, a₂.ne_zero]
        have h2 : (α p).rep (β qh).rep = 0 ↔ g w = 0 := by
          have hmem_ker : w ∈ LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) ↔
              w ∈ LinearMap.ker ((α p).rep : X₂ →ₗ[ℂ] ℂ) := by rw [hker_g]
          simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem_ker
          simp [ha₃_rep, map_smul, smul_eq_mul, a₃.ne_zero, hmem_ker]
        exact h2.symm.trans ((hinc p qh).symm.trans h1)
    have hcoeff : ∀ w : X₂, τ ((T.symm w) x) = c * g w := by
      intro w
      have hdecomp : w - g w • y ∈ LinearMap.ker (g : X₂ →ₗ[ℂ] ℂ) := by
        simp [LinearMap.mem_ker, hg]
      have hw0 : (T.symm (w - g w • y)) x = 0 := (hker_eq _).mp hdecomp
      rw [map_sub, ← hc, smul_smul, map_smulₛₗ T.symm, T.symm_apply_apply,
        sub_apply, smul_apply, smul_eq_mul, hf, mul_one, sub_eq_zero] at hw0
      rw [hw0, map_mul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul,
        τ.apply_symm_apply, τ.apply_symm_apply, mul_comm]
    have hpre : ContinuousLinearMap.precomp ℂ (rankOneOp x f) (T.symm z) =
        (T.symm z) x • f := by
      ext u; simp [mul_comm]
    rw [hΦPeq, hPeq, rankOneOp_apply, hpre, map_smulₛₗ]
    change g z • y = τ ((T.symm z) x) • T f
    rw [hcoeff z, ← hc, smul_smul, mul_comm]

end Papers.arxiv_1402_0946

