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

/-!
# Spectral Characterization of Bi-Orthogonal Rank-One Idempotents

This module establishes the peripheral-spectrum characterization of bi-orthogonality
`P * Q = 0 ∧ Q * P = 0` among rank-one idempotents on complex Banach spaces of dimension at least
`3` (Lemma 3.5 of `arXiv:1402.0946v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff`,
  `Papers.«arxiv-1402.0946».peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff`:
  vanishing of the peripheral spectrum of `A * R + R * A` for a rank-one idempotent `R = z ⊗ h`
  (`h z = 1`) in terms of `h (A z) = 0 ∧ h ((A ^ 2) z) = 0`, and specialization to two rank-one
  idempotents.
* `Papers.«arxiv-1402.0946».sub_rankOneIdempotent_ortho_spec`,
  `Papers.«arxiv-1402.0946».exists_pow_eq_sub_of_rankOneIdempotent_ortho`,
  `Papers.«arxiv-1402.0946».exists_rank_two_of_rankOneIdempotent_ortho`,
  `Papers.«arxiv-1402.0946».rankOneIdempotent_ortho_iff`,
  `Papers.«arxiv-1402.0946».rankOneIdempotent_ortho_iff_exists_rank_two`:
  peripheral-spectrum characterization of `P * Q = 0 ∧ Q * P = 0` for rank-one idempotents `P, Q`,
  including explicit rank-two witnesses `B = P - Q` and rank-two `s`-th roots `C ^ s = P - Q`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Lemma 3.5
  (lines 724–796): `exists_rank_two_of_rankOneIdempotent_ortho`, `rankOneIdempotent_ortho_iff`,
  `rankOneIdempotent_ortho_iff_exists_rank_two`.
-/

@[expose] public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Projectivization

namespace Papers.arxiv_1402_0946

/-! ### 1. Linear-algebraic and Hahn–Banach separation helpers -/

lemma nontrivial_of_three_le_rank {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) : Nontrivial X := by
  have hpos : 0 < Module.rank ℂ X := lt_of_lt_of_le (by norm_num) hX
  exact rank_pos_iff_nontrivial.mp hpos

private lemma nontrivial_of_mem_rankOneIdempotents {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {P : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) : Nontrivial X := by
  obtain ⟨x, f, hfx, _⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  refine ⟨⟨x, 0, fun h ↦ ?_⟩⟩
  rw [h, map_zero] at hfx
  exact zero_ne_one hfx

lemma exists_notMem_span_pair {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (x₁ x₂ : X) :
    ∃ y : X, y ∉ Submodule.span ℂ ({x₁, x₂} : Set X) := by
  by_contra! hall
  have htop : Submodule.span ℂ ({x₁, x₂} : Set X) = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  have hle : Module.rank ℂ X ≤ 2 := by
    rw [← rank_top, ← htop]
    exact (rank_span_le _).trans (Cardinal.mk_insert_le.trans (by
      rw [Cardinal.mk_singleton]
      exact one_add_one_eq_two.le))
  exact absurd (hX.trans hle) (by norm_num)

lemma linearIndependent_fin3_of_pair_notMem {E : Type*} [AddCommGroup E] [Module ℂ E]
    {x₁ x₂ z : E} (hli : LinearIndependent ℂ ![x₁, x₂])
    (hz : z ∉ Submodule.span ℂ ({x₁, x₂} : Set E)) :
    LinearIndependent ℂ ![x₁, x₂, z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    have h1 : c 2 • z = -(c 0 • x₁ + c 1 • x₂) := eq_neg_of_add_eq_zero_right hc
    have hzeq : z = (-(c 2)⁻¹ * c 0) • x₁ + (-(c 2)⁻¹ * c 1) • x₂ := by
      calc
        z = (c 2)⁻¹ • (c 2 • z) := (inv_smul_smul₀ hc20 z).symm
        _ = (c 2)⁻¹ • (-(c 0 • x₁ + c 1 • x₂)) := by rw [h1]
        _ = (-(c 2)⁻¹ * c 0) • x₁ + (-(c 2)⁻¹ * c 1) • x₂ := by
          simp only [smul_neg, smul_add, smul_smul, neg_mul, neg_smul, neg_add_rev, add_comm]
    refine hz (hzeq ▸ Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [hc2, zero_smul, add_zero] at hc
  have h01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc)
  intro i
  fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hc2

lemma exists_dual_vanishing_span_pair_apply_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (x₁ x₂ : X) {w : X} (hw : w ∉ Submodule.span ℂ ({x₁, x₂} : Set X)) :
    ∃ h : StrongDual ℂ X, h x₁ = 0 ∧ h x₂ = 0 ∧ h w = 1 := by
  let S : Submodule ℂ X := Submodule.span ℂ ({x₁, x₂} : Set X)
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite ({x₁, x₂} : Set X))
  have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Submodule.zero_mem _)
  have hli : LinearIndependent ℂ (![w] : Fin 1 → X) := linearIndependent_unique_iff.mpr hw0
  have hdisj : Disjoint S (Submodule.span ℂ (Set.range (![w] : Fin 1 → X))) := by
    rw [disjoint_iff_inf_le]
    rintro u ⟨huS, huW⟩
    have hrange : Set.range (![w] : Fin 1 → X) = {w} := by
      ext v; simp
    change u ∈ Submodule.span ℂ (Set.range (![w] : Fin 1 → X)) at huW
    rw [hrange, Submodule.mem_span_singleton] at huW
    obtain ⟨c, rfl⟩ := huW
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      exact hw (by simpa [inv_smul_smul₀ hc] using S.smul_mem c⁻¹ huS)
  obtain ⟨g, hg1, hg0⟩ := exists_biorthogonal_strongDual_disjoint S hli hdisj
  refine ⟨g 0, hg0 0 x₁ (Submodule.subset_span (Set.mem_insert _ _)),
    hg0 0 x₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), ?_⟩
  simpa using hg1 0 0

lemma exists_biorthogonal_vec_of_linearIndependent_dual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {f₁ f₂ : StrongDual ℂ X}
    (hf : LinearIndependent ℂ ![f₁, f₂]) :
    ∃ u₁ u₂ : X, f₁ u₁ = 1 ∧ f₂ u₁ = 0 ∧ f₁ u₂ = 0 ∧ f₂ u₂ = 1 := by
  have hf1_ne : f₁ ≠ 0 := hf.ne_zero 0
  have hf2_ne : f₂ ≠ 0 := hf.ne_zero 1
  have hex1 : ∃ x : X, f₁ x ≠ 0 := by
    by_contra! hall
    exact hf1_ne (ContinuousLinearMap.ext hall)
  obtain ⟨y₁, hy₁⟩ := hex1
  let v₁ : X := (f₁ y₁)⁻¹ • y₁
  have hv₁ : f₁ v₁ = 1 := by simp [v₁, hy₁]
  have hex_ker1 : ∃ w : X, f₁ w = 0 ∧ f₂ w ≠ 0 := by
    by_contra! hsub
    have hrel : f₂ - f₂ v₁ • f₁ = 0 := by
      ext z
      have hz0 : f₁ (z - f₁ z • v₁) = 0 := by simp [hv₁]
      have hz2 := hsub (z - f₁ z • v₁) hz0
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz2
      simp [hz2, mul_comm]
    have hcomb : (-(f₂ v₁)) • f₁ + (1 : ℂ) • f₂ = 0 := by
      ext z
      have hrz := DFunLike.congr_fun hrel z
      simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply] at hrz
      simp only [add_apply, smul_apply, smul_eq_mul, one_mul, zero_apply]
      linear_combination hrz
    exact one_ne_zero ((LinearIndependent.pair_iff.mp hf _ _ hcomb).2)
  obtain ⟨w₂, hw₂_1, hw₂_2⟩ := hex_ker1
  let u₂ : X := (f₂ w₂)⁻¹ • w₂
  have hu₂_1 : f₁ u₂ = 0 := by simp [u₂, hw₂_1]
  have hu₂_2 : f₂ u₂ = 1 := by simp [u₂, hw₂_2]
  let u₁ : X := v₁ - f₂ v₁ • u₂
  refine ⟨u₁, u₂, ?_, ?_, hu₂_1, hu₂_2⟩
  · simp [u₁, hv₁, hu₂_1]
  · simp [u₁, hu₂_2]

/-! ### 2. Peripheral spectrum of Jordan products with rank-one idempotents (Lemma 3.5) -/

/-- For a bounded operator `A` on a nontrivial complex normed space and a rank-one idempotent
`rankOneOp z h` (`h z = 1`), the peripheral spectrum of `A * rankOneOp z h + rankOneOp z h * A`
equals `{0}` if and only if `h (A z) = 0` and `h ((A ^ 2) z) = 0`. -/
theorem peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (A : X →L[ℂ] X) {z : X} {h : StrongDual ℂ X} (hz : h z = 1) :
    peripheralSpectrum (A * rankOneOp z h + rankOneOp z h * A) = {0} ↔
      h (A z) = 0 ∧ h ((A ^ 2) z) = 0 := by
  have hform : A * rankOneOp z h + rankOneOp z h * A =
      rankOneOp (A z) h + rankOneOp z (h.comp A) := by
    rw [mul_rankOneOp, rankOneOp_mul]
  rw [hform]
  constructor
  · intro hper
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (h ((A ^ 2) z) * h z)
    have hw' : w ^ 2 = h ((A ^ 2) z) * h z := by rw [sq, ← hw]
    rw [peripheralSpectrum_rankOneOp_jordan z h A hw'] at hper
    set b := h (A z)
    have hbw : b = 0 ∧ w = 0 := by
      rcases le_total ‖b + w‖ ‖b - w‖ with hle | hle
      · have hm : b - w ∈ ({0} : Set ℂ) := by
          rw [← hper]
          exact ⟨Or.inr rfl, (max_eq_right hle).symm⟩
        have h1 : b - w = 0 := Set.mem_singleton_iff.mp hm
        rw [h1, norm_zero] at hle
        have h2 : b + w = 0 := norm_le_zero_iff.mp hle
        exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h2 - h1) / 2⟩
      · have hm : b + w ∈ ({0} : Set ℂ) := by
          rw [← hper]
          exact ⟨Or.inl rfl, (max_eq_left hle).symm⟩
        have h1 : b + w = 0 := Set.mem_singleton_iff.mp hm
        rw [h1, norm_zero] at hle
        have h2 : b - w = 0 := norm_le_zero_iff.mp hle
        exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
    refine ⟨hbw.1, ?_⟩
    rw [hbw.2, hz, mul_one] at hw'
    simpa using hw'.symm
  · rintro ⟨hAz, hA2z⟩
    have hw0 : (0 : ℂ) ^ 2 = h ((A ^ 2) z) * h z := by simp [hA2z]
    rw [peripheralSpectrum_rankOneOp_jordan z h A hw0, hAz]
    ext u
    simp

/-- For two rank-one idempotents `rankOneOp x f` (`f x = 1`) and `rankOneOp z h` (`h z = 1`) on a
nontrivial complex normed space, the peripheral spectrum of their Jordan product equals `{0}` if
and only if `f z * h x = 0`. -/
theorem peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {x : X} {f : StrongDual ℂ X} (hx : f x = 1)
    {z : X} {h : StrongDual ℂ X} (hz : h z = 1) :
    peripheralSpectrum (rankOneOp x f * rankOneOp z h + rankOneOp z h * rankOneOp x f) = {0} ↔
      f z * h x = 0 := by
  rw [peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff (rankOneOp x f) hz]
  have hidem : (rankOneOp x f) ^ 2 = rankOneOp x f := by
    rw [sq, rankOneOp_mul_rankOneOp, hx, one_smul]
  rw [hidem, and_self]
  simp [smul_eq_mul]

/-- Explicit rank-two difference witness for bi-orthogonal rank-one idempotents: if
`P, Q ∈ rankOneIdempotents X` satisfy `P * Q = 0 ∧ Q * P = 0`, then `B = P - Q` has rank `2` and
satisfies `peripheralSpectrum (P * B + B * P) = {2}`,
`peripheralSpectrum (Q * B + B * Q) = {-2}`, and `peripheralSpectrum (B * R + R * B) = {0}` for
every `R ∈ rankOneIdempotents X` whose Jordan products with `P` and `Q` have peripheral spectrum
`{0}`. -/
theorem sub_rankOneIdempotent_ortho_spec {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X)
    (hPQ : P * Q = 0 ∧ Q * P = 0) :
    LinearMap.rank ((P - Q : X →L[ℂ] X) : X →ₗ[ℂ] X) = 2 ∧
      peripheralSpectrum (P * (P - Q) + (P - Q) * P) = {2} ∧
      peripheralSpectrum (Q * (P - Q) + (P - Q) * Q) = {-2} ∧
      ∀ R ∈ rankOneIdempotents X,
        peripheralSpectrum (P * R + R * P) = {0} →
        peripheralSpectrum (Q * R + R * Q) = {0} →
        peripheralSpectrum ((P - Q) * R + R * (P - Q)) = {0} := by
  have : Nontrivial X := nontrivial_of_mem_rankOneIdempotents hP
  obtain ⟨x₁, f₁, hf₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  obtain ⟨x₂, f₂, hf₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
  have hx₁_ne : x₁ ≠ 0 := by rintro rfl; simp at hf₁
  have hx₂_ne : x₂ ≠ 0 := by rintro rfl; simp at hf₂
  have hf₁_ne : f₁ ≠ 0 := by rintro rfl; simp at hf₁
  have hf₂_ne : f₂ ≠ 0 := by rintro rfl; simp at hf₂
  have hf₁₂ : f₁ x₂ = 0 := by
    have hmul := hPQ.1
    rw [rankOneOp_mul_rankOneOp] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (by simp [hx₁_ne, hf₂_ne])
  have hf₂₁ : f₂ x₁ = 0 := by
    have hmul := hPQ.2
    rw [rankOneOp_mul_rankOneOp] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (by simp [hx₂_ne, hf₁_ne])
  have hbio : ∀ i j : Fin 2, (![f₁, f₂] i) (![x₁, x₂] j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hf₁, hf₂, hf₁₂, hf₂₁]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  have hB_eq : rankOneOp x₁ f₁ - rankOneOp x₂ f₂ = blockOp ![x₁, x₂] ![f₁, f₂] M := by
    ext z
    simp [blockOp_apply, Fin.sum_univ_two, M, sub_eq_add_neg]
  have hrank :
      LinearMap.rank ((rankOneOp x₁ f₁ - rankOneOp x₂ f₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) = 2 := by
    rw [hB_eq, rank_blockOp_eq_rank_matrix hbio M]
    have hM : M.rank = 2 := by
      have hdet : M.det ≠ 0 := by simp [M]
      have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit
      have hfull := Matrix.rank_of_isUnit M hunit
      simpa using hfull
    exact congrArg Nat.cast hM
  have hPP : rankOneOp x₁ f₁ * rankOneOp x₁ f₁ = rankOneOp x₁ f₁ := by
    rw [rankOneOp_mul_rankOneOp, hf₁, one_smul]
  have hQQ : rankOneOp x₂ f₂ * rankOneOp x₂ f₂ = rankOneOp x₂ f₂ := by
    rw [rankOneOp_mul_rankOneOp, hf₂, one_smul]
  have hPB : rankOneOp x₁ f₁ * (rankOneOp x₁ f₁ - rankOneOp x₂ f₂) +
      (rankOneOp x₁ f₁ - rankOneOp x₂ f₂) * rankOneOp x₁ f₁ =
      rankOneOp ((2 : ℂ) • x₁) f₁ := by
    rw [mul_sub, sub_mul, hPP, hPQ.1, hPQ.2]
    ext z
    simp [two_smul]
  have hQB : rankOneOp x₂ f₂ * (rankOneOp x₁ f₁ - rankOneOp x₂ f₂) +
      (rankOneOp x₁ f₁ - rankOneOp x₂ f₂) * rankOneOp x₂ f₂ =
      rankOneOp ((-2 : ℂ) • x₂) f₂ := by
    rw [mul_sub, sub_mul, hQQ, hPQ.1, hPQ.2]
    ext z
    simp [two_smul]
  have hB2 : (rankOneOp x₁ f₁ - rankOneOp x₂ f₂) ^ 2 = rankOneOp x₁ f₁ + rankOneOp x₂ f₂ := by
    rw [sq, mul_sub, sub_mul, sub_mul, hPP, hQQ, hPQ.1, hPQ.2, sub_zero, zero_sub, sub_neg_eq_add]
  refine ⟨hrank, ?_, ?_, ?_⟩
  · rw [hPB, peripheralSpectrum_rankOneOp, map_smul, hf₁, smul_eq_mul, mul_one]
  · rw [hQB, peripheralSpectrum_rankOneOp, map_smul, hf₂, smul_eq_mul, mul_one]
  · intro R hR hPR hQR
    obtain ⟨z, h, hz, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hR
    rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₁ hz] at hPR
    rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₂ hz] at hQR
    rw [peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff _ hz, hB2]
    refine ⟨?_, ?_⟩
    · simp only [sub_apply, rankOneOp_apply, map_sub, map_smul, smul_eq_mul]
      rw [hPR, hQR, sub_zero]
    · simp only [add_apply, rankOneOp_apply, map_add, map_smul, smul_eq_mul]
      rw [hPR, hQR, add_zero]

/-- For bi-orthogonal rank-one idempotents `P, Q ∈ rankOneIdempotents X` and any positive exponent
`0 < s`, there exists a bounded operator `C` of rank `2` satisfying `C ^ s = P - Q`. -/
theorem exists_pow_eq_sub_of_rankOneIdempotent_ortho {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X)
    (hPQ : P * Q = 0 ∧ Q * P = 0) {s : ℕ} (hs : 0 < s) :
    ∃ C : X →L[ℂ] X, LinearMap.rank (C : X →ₗ[ℂ] X) = 2 ∧ C ^ s = P - Q := by
  obtain ⟨x₁, f₁, hf₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  obtain ⟨x₂, f₂, hf₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
  have hx₁_ne : x₁ ≠ 0 := by rintro rfl; simp at hf₁
  have hx₂_ne : x₂ ≠ 0 := by rintro rfl; simp at hf₂
  have hf₁_ne : f₁ ≠ 0 := by rintro rfl; simp at hf₁
  have hf₂_ne : f₂ ≠ 0 := by rintro rfl; simp at hf₂
  have hf₁₂ : f₁ x₂ = 0 :=
    (smul_eq_zero.mp (rankOneOp_mul_rankOneOp x₁ f₁ x₂ f₂ ▸ hPQ.1)).resolve_right
      (by simp [hx₁_ne, hf₂_ne])
  have hf₂₁ : f₂ x₁ = 0 :=
    (smul_eq_zero.mp (rankOneOp_mul_rankOneOp x₂ f₂ x₁ f₁ ▸ hPQ.2)).resolve_right
      (by simp [hx₂_ne, hf₁_ne])
  have hbio : ∀ i j : Fin 2, (![f₁, f₂] i) (![x₁, x₂] j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hf₁, hf₂, hf₁₂, hf₂₁]
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  have hB_eq : rankOneOp x₁ f₁ - rankOneOp x₂ f₂ = blockOp ![x₁, x₂] ![f₁, f₂] N := by
    ext z
    simp [blockOp_apply, Fin.sum_univ_two, N, sub_eq_add_neg]
  let μ : Fin 2 → ℂ := ![1, -1]
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [μ] at hij
    · norm_num [μ] at hij
    · rfl
  have hμ_det : ∀ i : Fin 2, (μ i • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).det = 0 := by
    intro i
    fin_cases i
    · rw [Matrix.det_fin_two]; simp [μ, N]
    · rw [Matrix.det_fin_two]; simp [μ, N]
  obtain ⟨C, hCs, hCrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hbio hs N hμ_inj hμ_det
  have hB_rank := (sub_rankOneIdempotent_ortho_spec
    (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁)
    (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂) hPQ).1
  rw [hB_eq, rank_blockOp_eq_rank_matrix hbio N] at hB_rank
  exact ⟨C, hCrank.trans hB_rank, hCs.trans hB_eq.symm⟩

/-- Forward direction of the peripheral-spectrum orthogonality criterion with rank-two witness:
if `P, Q ∈ rankOneIdempotents X` satisfy `P * Q = 0 ∧ Q * P = 0`, then there exists a rank-two
operator `B : X →L[ℂ] X` satisfying `peripheralSpectrum (P * B + B * P) = {2}`,
`peripheralSpectrum (Q * B + B * Q) = {-2}`, and `peripheralSpectrum (B * R + R * B) = {0}`
whenever `R ∈ rankOneIdempotents X` has Jordan peripheral spectrum `{0}` with both `P` and `Q`. -/
theorem exists_rank_two_of_rankOneIdempotent_ortho {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X)
    (hPQ : P * Q = 0 ∧ Q * P = 0) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) = 2 ∧
      peripheralSpectrum (P * B + B * P) = {2} ∧
      peripheralSpectrum (Q * B + B * Q) = {-2} ∧
      ∀ R ∈ rankOneIdempotents X,
        peripheralSpectrum (P * R + R * P) = {0} →
        peripheralSpectrum (Q * R + R * Q) = {0} →
        peripheralSpectrum (B * R + R * B) = {0} :=
  ⟨P - Q, sub_rankOneIdempotent_ortho_spec hP hQ hPQ⟩

private lemma converse_ker_of_ortho_witness {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₁ x₂ : X} {f₁ f₂ : StrongDual ℂ X} (hf₁ : f₁ x₁ = 1) (hf₂ : f₂ x₂ = 1)
    {B : X →L[ℂ] X}
    (hRB : ∀ R ∈ rankOneIdempotents X,
      peripheralSpectrum (rankOneOp x₁ f₁ * R + R * rankOneOp x₁ f₁) = {0} →
      peripheralSpectrum (rankOneOp x₂ f₂ * R + R * rankOneOp x₂ f₂) = {0} →
      peripheralSpectrum (B * R + R * B) = {0})
    {z : X} (hz₁ : f₁ z = 0) (hz₂ : f₂ z = 0) :
    B z = 0 := by
  have : Nontrivial X :=
    nontrivial_of_mem_rankOneIdempotents (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁)
  by_contra hBz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hBz
  have hex_h : ∃ h : StrongDual ℂ X, h z = 1 ∧ h (B z) ≠ 0 := by
    by_cases hspan : B z ∈ Submodule.span ℂ {z}
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hBz hc.symm
      obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_of_linearIndependent
        (linearIndependent_unique_iff.mpr (show (![z] : Fin 1 → X) default ≠ 0 from hz0)) ![1]
      have hhz : h z = 1 := hh 0
      refine ⟨h, hhz, ?_⟩
      rw [← hc, map_smul, hhz, smul_eq_mul, mul_one]
      exact hc0
    · have hli : LinearIndependent ℂ ![z, B z] := by
        rw [LinearIndependent.pair_iff' hz0]
        intro c hc
        exact hspan (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
      obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1, 1]
      exact ⟨h, hh 0, by have h1 := hh 1; exact h1 ▸ one_ne_zero⟩
  obtain ⟨h, hhz, hhBz⟩ := hex_h
  have hR : rankOneOp z h ∈ rankOneIdempotents X := rankOneOp_mem_rankOneIdempotents_iff.mpr hhz
  have hPR : peripheralSpectrum
      (rankOneOp x₁ f₁ * rankOneOp z h + rankOneOp z h * rankOneOp x₁ f₁) = {0} := by
    rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₁ hhz, hz₁, zero_mul]
  have hQR : peripheralSpectrum
      (rankOneOp x₂ f₂ * rankOneOp z h + rankOneOp z h * rankOneOp x₂ f₂) = {0} := by
    rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₂ hhz, hz₂, zero_mul]
  have hBR := hRB (rankOneOp z h) hR hPR hQR
  rw [peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff B hhz] at hBR
  exact hhBz hBR.1

private lemma converse_range_mem_span_of_ortho_witness {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₁ x₂ : X} {f₁ f₂ : StrongDual ℂ X} (hf₁ : f₁ x₁ = 1) (hf₂ : f₂ x₂ = 1)
    {B : X →L[ℂ] X}
    (hRB : ∀ R ∈ rankOneIdempotents X,
      peripheralSpectrum (rankOneOp x₁ f₁ * R + R * rankOneOp x₁ f₁) = {0} →
      peripheralSpectrum (rankOneOp x₂ f₂ * R + R * rankOneOp x₂ f₂) = {0} →
      peripheralSpectrum (B * R + R * B) = {0})
    (z : X) :
    B z ∈ Submodule.span ℂ ({x₁, x₂} : Set X) := by
  have : Nontrivial X :=
    nontrivial_of_mem_rankOneIdempotents (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁)
  by_contra hnot
  obtain ⟨h, hh₁, hh₂, hhBz⟩ := exists_dual_vanishing_span_pair_apply_eq_one x₁ x₂ hnot
  have hunit : ∀ w : X, h w = 1 → h (B w) = 0 := by
    intro w hhw
    have hR : rankOneOp w h ∈ rankOneIdempotents X := rankOneOp_mem_rankOneIdempotents_iff.mpr hhw
    have hPR : peripheralSpectrum
        (rankOneOp x₁ f₁ * rankOneOp w h + rankOneOp w h * rankOneOp x₁ f₁) = {0} := by
      rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₁ hhw, hh₁, mul_zero]
    have hQR : peripheralSpectrum
        (rankOneOp x₂ f₂ * rankOneOp w h + rankOneOp w h * rankOneOp x₂ f₂) = {0} := by
      rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₂ hhw, hh₂, mul_zero]
    exact ((peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff B hhw).mp
      (hRB _ hR hPR hQR)).1
  by_cases hhz : h z = 0
  · have hsum : h (z + B z) = 1 := by rw [map_add, hhz, hhBz, zero_add]
    have h1 := hunit (z + B z) hsum
    have h2 := hunit (B z) hhBz
    rw [map_add, map_add, h2, add_zero] at h1
    exact one_ne_zero (hhBz.symm.trans h1)
  · have hw1 : h ((h z)⁻¹ • z) = 1 := by simp [hhz]
    have h1 := hunit ((h z)⁻¹ • z) hw1
    rw [map_smul, map_smul, smul_eq_mul] at h1
    have hBz0 : h (B z) = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hhz)
    rw [hBz0] at hhBz
    exact one_ne_zero hhBz.symm

private lemma converse_ortho_apply_ker_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X)
    {x₁ x₂ : X} {f₁ f₂ : StrongDual ℂ X} (hf₁ : f₁ x₁ = 1) (hf₂ : f₂ x₂ = 1)
    (hx_li : LinearIndependent ℂ ![x₁, x₂])
    {k₁ : StrongDual ℂ X} (hk₁₁ : k₁ x₁ = 1) (hk₁₂ : k₁ x₂ = 0)
    {B : X →L[ℂ] X}
    (hspan : ∀ z : X, B z ∈ Submodule.span ℂ ({x₁, x₂} : Set X))
    (hRB : ∀ R ∈ rankOneIdempotents X,
      peripheralSpectrum (rankOneOp x₁ f₁ * R + R * rankOneOp x₁ f₁) = {0} →
      peripheralSpectrum (rankOneOp x₂ f₂ * R + R * rankOneOp x₂ f₂) = {0} →
      peripheralSpectrum (B * R + R * B) = {0})
    {v : X} (hfv : f₁ v = 0) :
    k₁ (B v) = 0 ∧ k₁ ((B ^ 2) v) = 0 := by
  have : Nontrivial X := nontrivial_of_three_le_rank hX
  let S : Submodule ℂ X := Submodule.span ℂ ({x₁, x₂} : Set X)
  have hdecomp_S : ∀ w ∈ S, w = k₁ w • x₁ + (w - k₁ w • x₁) := fun _ _ ↦ by abel
  have hout : ∀ z : X, f₁ z = 0 → z ∉ S → k₁ (B z) = 0 ∧ k₁ ((B ^ 2) z) = 0 := by
    intro z hfz hzS
    have hli3 : LinearIndependent ℂ ![x₁, x₂, z] :=
      linearIndependent_fin3_of_pair_notMem hx_li hzS
    obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_of_linearIndependent hli3 ![1, 0, 1]
    have hhx₁ : h x₁ = 1 := hh 0
    have hhx₂ : h x₂ = 0 := hh 1
    have hhz : h z = 1 := hh 2
    have hagree : ∀ w ∈ S, h w = k₁ w := by
      intro w hw
      rw [Submodule.mem_span_pair] at hw
      obtain ⟨a, b, rfl⟩ := hw
      simp [hhx₁, hhx₂, hk₁₁, hk₁₂]
    have hR : rankOneOp z h ∈ rankOneIdempotents X :=
      rankOneOp_mem_rankOneIdempotents_iff.mpr hhz
    have hPR : peripheralSpectrum
        (rankOneOp x₁ f₁ * rankOneOp z h + rankOneOp z h * rankOneOp x₁ f₁) = {0} := by
      rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₁ hhz, hfz, zero_mul]
    have hQR : peripheralSpectrum
        (rankOneOp x₂ f₂ * rankOneOp z h + rankOneOp z h * rankOneOp x₂ f₂) = {0} := by
      rw [peripheralSpectrum_jordan_rankOneOp_rankOneOp_eq_zero_iff hf₂ hhz, hhx₂, mul_zero]
    have hBR := (peripheralSpectrum_jordan_rankOneIdempotent_eq_zero_iff B hhz).mp
      (hRB _ hR hPR hQR)
    have hB2_mem : (B ^ 2) z ∈ S := by
      change B (B z) ∈ S
      exact hspan (B z)
    exact ⟨(hagree (B z) (hspan z)).symm.trans hBR.1,
      (hagree ((B ^ 2) z) hB2_mem).symm.trans hBR.2⟩
  obtain ⟨y, hy⟩ := exists_notMem_span_pair hX x₁ x₂
  let w₀ : X := y - f₁ y • x₁
  have hw₀_f₁ : f₁ w₀ = 0 := by simp [w₀, hf₁]
  have hw₀_S : w₀ ∉ S := fun hm ↦ hy <| by
    have hx₁S : f₁ y • x₁ ∈ S :=
      S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    simpa [w₀] using S.add_mem hm hx₁S
  by_cases hvS : v ∈ S
  · have hvw_S : v + w₀ ∉ S := fun hm ↦ hw₀_S <| by
      simpa using S.sub_mem hm hvS
    have h1 := hout (v + w₀) (by simp [hfv, hw₀_f₁]) hvw_S
    have h2 := hout w₀ hw₀_f₁ hw₀_S
    refine ⟨?_, ?_⟩
    · have := congrArg₂ (· - ·) h1.1 h2.1
      simpa [map_add] using this
    · have := congrArg₂ (· - ·) h1.2 h2.2
      simpa [map_add] using this
  · exact hout v hfv hvS

/-- **Spectral characterization of bi-orthogonal rank-one idempotents**: on a complex Banach space
`X` of dimension at least `3`, two rank-one idempotents `P, Q ∈ rankOneIdempotents X` satisfy
`P * Q = 0 ∧ Q * P = 0` if and only if there exists `B : X →L[ℂ] X` such that
`peripheralSpectrum (P * B + B * P) = {2}`, `peripheralSpectrum (Q * B + B * Q) = {-2}`, and
`peripheralSpectrum (B * R + R * B) = {0}` for every `R ∈ rankOneIdempotents X` satisfying
`peripheralSpectrum (P * R + R * P) = {0}` and `peripheralSpectrum (Q * R + R * Q) = {0}`. -/
theorem rankOneIdempotent_ortho_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X)
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X) :
    P * Q = 0 ∧ Q * P = 0 ↔
      ∃ B : X →L[ℂ] X,
        peripheralSpectrum (P * B + B * P) = {2} ∧
        peripheralSpectrum (Q * B + B * Q) = {-2} ∧
        ∀ R ∈ rankOneIdempotents X,
          peripheralSpectrum (P * R + R * P) = {0} →
          peripheralSpectrum (Q * R + R * Q) = {0} →
          peripheralSpectrum (B * R + R * B) = {0} := by
  refine ⟨fun hPQ ↦ ?_, ?_⟩
  · obtain ⟨B, _, hPB, hQB, hRB⟩ := exists_rank_two_of_rankOneIdempotent_ortho hP hQ hPQ
    exact ⟨B, hPB, hQB, hRB⟩
  · rintro ⟨B, hPB, hQB, hRB⟩
    have : Nontrivial X := nontrivial_of_three_le_rank hX
    obtain ⟨x₁, f₁, hf₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
    obtain ⟨x₂, f₂, hf₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
    have hx₁_ne : x₁ ≠ 0 := by rintro rfl; simp at hf₁
    have hf₁_ne : f₁ ≠ 0 := by rintro rfl; simp at hf₁
    have hker := fun {z : X} hz₁ hz₂ ↦ converse_ker_of_ortho_witness hf₁ hf₂ hRB (z := z) hz₁ hz₂
    have hspan := converse_range_mem_span_of_ortho_witness hf₁ hf₂ hRB
    by_cases hx_li : LinearIndependent ℂ ![x₁, x₂]
    · by_cases hf_li : LinearIndependent ℂ ![f₁, f₂]
      · obtain ⟨k, hk⟩ := exists_biorthogonal_strongDual hx_li
        let k₁ : StrongDual ℂ X := k 0
        let k₂ : StrongDual ℂ X := k 1
        have hk₁₁ : k₁ x₁ = 1 := by simpa [k₁] using hk 0 0
        have hk₁₂ : k₁ x₂ = 0 := by simpa [k₁] using hk 0 1
        have hk₂₁ : k₂ x₁ = 0 := by simpa [k₂] using hk 1 0
        have hk₂₂ : k₂ x₂ = 1 := by simpa [k₂] using hk 1 1
        have hdecomp_S : ∀ v ∈ Submodule.span ℂ ({x₁, x₂} : Set X),
            v = k₁ v • x₁ + k₂ v • x₂ := by
          intro v hv
          rw [Submodule.mem_span_pair] at hv
          obtain ⟨a, b, rfl⟩ := hv
          simp [hk₁₁, hk₁₂, hk₂₁, hk₂₂]
        obtain ⟨u₁, u₂, hu₁₁, hu₁₂, hu₂₁, hu₂₂⟩ :=
          exists_biorthogonal_vec_of_linearIndependent_dual hf_li
        have hB_u : ∀ z : X, B z = f₁ z • B u₁ + f₂ z • B u₂ := by
          intro z
          have hz0 : B (z - f₁ z • u₁ - f₂ z • u₂) = 0 := by
            apply hker
            · simp [hu₁₁, hu₂₁]
            · simp [hu₁₂, hu₂₂]
          rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at hz0
          exact hz0
        have htest₁ : ∀ v : X, f₁ v = 0 → k₁ (B v) = 0 ∧ k₁ ((B ^ 2) v) = 0 :=
          fun v hfv ↦ converse_ortho_apply_ker_eq_zero hX hf₁ hf₂ hx_li hk₁₁ hk₁₂ hspan hRB hfv
        have hx_li_swap : LinearIndependent ℂ ![x₂, x₁] := by
          rw [LinearIndependent.pair_iff]
          intro c d hcd
          have := (LinearIndependent.pair_iff.mp hx_li) d c (by rw [add_comm]; exact hcd)
          exact ⟨this.2, this.1⟩
        have hspan_swap : ∀ z : X, B z ∈ Submodule.span ℂ ({x₂, x₁} : Set X) := by
          intro z; simpa [Set.pair_comm] using hspan z
        have hRB_swap : ∀ R ∈ rankOneIdempotents X,
            peripheralSpectrum (rankOneOp x₂ f₂ * R + R * rankOneOp x₂ f₂) = {0} →
            peripheralSpectrum (rankOneOp x₁ f₁ * R + R * rankOneOp x₁ f₁) = {0} →
            peripheralSpectrum (B * R + R * B) = {0} :=
          fun R hR hQ0 hP0 ↦ hRB R hR hP0 hQ0
        have htest₂ : ∀ v : X, f₂ v = 0 → k₂ (B v) = 0 ∧ k₂ ((B ^ 2) v) = 0 :=
          fun v hfv ↦ converse_ortho_apply_ker_eq_zero hX hf₂ hf₁ hx_li_swap hk₂₂ hk₂₁
            hspan_swap hRB_swap hfv
        let a : ℂ := k₁ (B u₁)
        let b : ℂ := k₂ (B u₂)
        have hBu₁ : B u₁ = a • x₁ := by
          rw [hdecomp_S (B u₁) (hspan u₁), (htest₂ u₁ hu₁₂).1, zero_smul, add_zero]
        have hBu₂ : B u₂ = b • x₂ := by
          rw [hdecomp_S (B u₂) (hspan u₂), (htest₁ u₂ hu₂₁).1, zero_smul, zero_add]
        have hB_eq : B = a • rankOneOp x₁ f₁ + b • rankOneOp x₂ f₂ := by
          ext z
          rw [hB_u z, hBu₁, hBu₂, smul_comm (f₁ z) a x₁, smul_comm (f₂ z) b x₂]
          simp
        have hb_ne : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_smul, add_zero] at hB_eq
          have hP2 : rankOneOp x₁ f₁ * B + B * rankOneOp x₁ f₁ =
              rankOneOp ((2 * a) • x₁) f₁ := by
            rw [hB_eq, mul_smul_comm, smul_mul_assoc, rankOneOp_mul_rankOneOp, hf₁, one_smul,
              ← add_smul, ← two_mul, rankOneOp_smul_left]
          rw [hP2, peripheralSpectrum_rankOneOp, map_smul, hf₁, smul_eq_mul, mul_one,
            Set.singleton_eq_singleton_iff] at hPB
          have ha1 : a = 1 := by linear_combination hPB / 2
          rw [ha1, one_smul] at hB_eq
          rw [hB_eq] at hQB
          exact peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two
            (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂)
            (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁) hQB
        have ha_ne : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_smul, zero_add] at hB_eq
          have hQ2 : rankOneOp x₂ f₂ * B + B * rankOneOp x₂ f₂ =
              rankOneOp ((2 * b) • x₂) f₂ := by
            rw [hB_eq, mul_smul_comm, smul_mul_assoc, rankOneOp_mul_rankOneOp, hf₂, one_smul,
              ← add_smul, ← two_mul, rankOneOp_smul_left]
          rw [hQ2, peripheralSpectrum_rankOneOp, map_smul, hf₂, smul_eq_mul, mul_one,
            Set.singleton_eq_singleton_iff] at hQB
          have hb1 : b = -1 := by linear_combination hQB / 2
          rw [hb1, neg_one_smul] at hB_eq
          have hneg : rankOneOp x₁ f₁ * B + B * rankOneOp x₁ f₁ =
              -(rankOneOp x₁ f₁ * rankOneOp x₂ f₂ + rankOneOp x₂ f₂ * rankOneOp x₁ f₁) := by
            rw [hB_eq, mul_neg, neg_mul, ← neg_add]
          rw [hneg, peripheralSpectrum_neg] at hPB
          have hcontra : peripheralSpectrum
              (rankOneOp x₁ f₁ * rankOneOp x₂ f₂ + rankOneOp x₂ f₂ * rankOneOp x₁ f₁) = {-2} := by
            ext z
            have := Set.ext_iff.mp hPB (-z)
            simpa [neg_eq_iff_eq_neg] using this
          exact peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two
            (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₁)
            (rankOneOp_mem_rankOneIdempotents_iff.mpr hf₂) hcontra
        have hf₁₂ : f₁ x₂ = 0 := by
          have h0 := (htest₁ u₂ hu₂₁).2
          have hB2u₂ : (B ^ 2) u₂ = (b * a * f₁ x₂) • x₁ + (b * b) • x₂ := by
            change B (B u₂) = _
            rw [hBu₂, map_smul, hB_eq]
            simp only [add_apply, smul_apply, rankOneOp_apply, hf₂, one_smul, smul_add, smul_smul]
            ring_nf
          rw [hB2u₂, map_add, map_smul, map_smul, hk₁₁, hk₁₂, smul_eq_mul, smul_eq_mul, mul_one,
            mul_zero, add_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hb_ne ha_ne)
        have hf₂₁ : f₂ x₁ = 0 := by
          have h0 := (htest₂ u₁ hu₁₂).2
          have hB2u₁ : (B ^ 2) u₁ = (a * a) • x₁ + (a * b * f₂ x₁) • x₂ := by
            change B (B u₁) = _
            rw [hBu₁, map_smul, hB_eq]
            simp only [add_apply, smul_apply, rankOneOp_apply, hf₁, one_smul, smul_add, smul_smul]
            ring_nf
          rw [hB2u₁, map_add, map_smul, map_smul, hk₂₁, hk₂₂, smul_eq_mul, smul_eq_mul, mul_zero,
            mul_one, zero_add] at h0
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha_ne hb_ne)
        exact ⟨by rw [rankOneOp_mul_rankOneOp, hf₁₂, zero_smul],
          by rw [rankOneOp_mul_rankOneOp, hf₂₁, zero_smul]⟩
      · exfalso
        have hprop : ∃ c : ℂ, c • f₁ = f₂ := by
          by_contra! hall
          exact hf_li ((LinearIndependent.pair_iff' hf₁_ne).mpr hall)
        obtain ⟨c, hc⟩ := hprop
        have hcf₁ : f₁ (c • x₂) = 1 := by
          have h1 : (c • f₁) x₂ = 1 := hc ▸ hf₂
          simpa [smul_apply, map_smul, smul_eq_mul] using h1
        let u : X := B x₁
        have hB_eq : B = rankOneOp u f₁ := by
          ext z
          have hz0 : B (z - f₁ z • x₁) = 0 := by
            apply hker (by simp [hf₁])
            rw [← hc]
            simp [hf₁]
          rw [map_sub, map_smul, sub_eq_zero] at hz0
          exact hz0
        have hPB' : rankOneOp x₁ f₁ * B + B * rankOneOp x₁ f₁ =
            rankOneOp (f₁ u • x₁ + u) f₁ := by
          rw [hB_eq, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, hf₁, one_smul,
            ← rankOneOp_smul_left, ← rankOneOp_add_left]
        have hQ_eq : rankOneOp x₂ f₂ = rankOneOp (c • x₂) f₁ := by
          rw [← hc, rankOneOp_smul_right, rankOneOp_smul_left]
        have hQB' : rankOneOp x₂ f₂ * B + B * rankOneOp x₂ f₂ =
            rankOneOp (f₁ u • (c • x₂) + u) f₁ := by
          rw [hQ_eq, hB_eq, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, hcf₁, one_smul,
            ← rankOneOp_smul_left, ← rankOneOp_add_left]
        rw [hPB', peripheralSpectrum_rankOneOp, map_add, map_smul, hf₁, smul_eq_mul, mul_one,
          Set.singleton_eq_singleton_iff] at hPB
        rw [hQB', peripheralSpectrum_rankOneOp, map_add, map_smul, hcf₁, smul_eq_mul, mul_one,
          Set.singleton_eq_singleton_iff] at hQB
        have h2eq : (2 : ℂ) = -2 := hPB.symm.trans hQB
        norm_num at h2eq
    · exfalso
      have hprop : ∃ c : ℂ, c • x₁ = x₂ := by
        by_contra! hall
        exact hx_li ((LinearIndependent.pair_iff' hx₁_ne).mpr hall)
      obtain ⟨c, hc⟩ := hprop
      let g : StrongDual ℂ X := f₁.comp B
      have hB_eq : B = rankOneOp x₁ g := by
        ext z
        have hzS : B z ∈ Submodule.span ℂ {x₁} := by
          have hz2 := hspan z
          rw [← hc] at hz2
          refine (Submodule.span_le.mpr ?_) hz2
          intro v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl
          · exact Submodule.mem_span_singleton_self _
          · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hzS
        have hd_eq : g z = d := by
          change f₁ (B z) = d
          rw [← hd, map_smul, hf₁, smul_eq_mul, mul_one]
        simpa [hd_eq] using hd.symm
      have hPB' : rankOneOp x₁ f₁ * B + B * rankOneOp x₁ f₁ =
          rankOneOp x₁ (g + g x₁ • f₁) := by
        rw [hB_eq, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, hf₁, one_smul,
          ← rankOneOp_smul_right, ← rankOneOp_add_right]
      have hcf₂ : (c • f₂) x₁ = 1 := by
        have h1 : f₂ (c • x₁) = 1 := hc ▸ hf₂
        simpa [smul_apply, map_smul, smul_eq_mul] using h1
      have hQ_eq : rankOneOp x₂ f₂ = rankOneOp x₁ (c • f₂) := by
        rw [← hc, rankOneOp_smul_left, rankOneOp_smul_right]
      have hQB' : rankOneOp x₂ f₂ * B + B * rankOneOp x₂ f₂ =
          rankOneOp x₁ (g + g x₁ • (c • f₂)) := by
        rw [hQ_eq, hB_eq, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, hcf₂, one_smul,
          ← rankOneOp_smul_right, ← rankOneOp_add_right]
      rw [hPB', peripheralSpectrum_rankOneOp, add_apply, smul_apply, hf₁, smul_eq_mul, mul_one,
        Set.singleton_eq_singleton_iff] at hPB
      rw [hQB', peripheralSpectrum_rankOneOp, add_apply, smul_apply, hcf₂, smul_eq_mul, mul_one,
        Set.singleton_eq_singleton_iff] at hQB
      have h2eq : (2 : ℂ) = -2 := hPB.symm.trans hQB
      norm_num at h2eq

/-- Variant of `rankOneIdempotent_ortho_iff` requiring `LinearMap.rank B = 2` on the right-hand
side. -/
theorem rankOneIdempotent_ortho_iff_exists_rank_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X)
    {P Q : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) (hQ : Q ∈ rankOneIdempotents X) :
    P * Q = 0 ∧ Q * P = 0 ↔
      ∃ B : X →L[ℂ] X,
        LinearMap.rank (B : X →ₗ[ℂ] X) = 2 ∧
        peripheralSpectrum (P * B + B * P) = {2} ∧
        peripheralSpectrum (Q * B + B * Q) = {-2} ∧
        ∀ R ∈ rankOneIdempotents X,
          peripheralSpectrum (P * R + R * P) = {0} →
          peripheralSpectrum (Q * R + R * Q) = {0} →
          peripheralSpectrum (B * R + R * B) = {0} :=
  ⟨exists_rank_two_of_rankOneIdempotent_ortho hP hQ,
    fun ⟨B, _, hPB, hQB, hRB⟩ ↦ (rankOneIdempotent_ortho_iff hX hP hQ).mpr ⟨B, hPB, hQB, hRB⟩⟩


end Papers.arxiv_1402_0946
