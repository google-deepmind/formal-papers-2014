module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.Examples

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1412_5805.DiskCheck

/-!
# Balanced and Strictly Balanced Simplicial Complexes

Formalization of Section 4 (`Balanced simplicial complexes`: Definitions 4.1 and 4.6, Lemmas 4.2,
4.7, and 4.8, and Examples 3.9 and 4.3) of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015):

- **Definition 4.1 & Lemma 4.2**: balanced simplicial complexes (`\tilde{\mu}(S) = \mu(S)`) and
  their equivalence with `\mu(S) \subseteq \mu(T)` and `\mu_i(T) \ge \mu_i(S)` for all nonempty
  subcomplexes `T \subset S`.
- **Example 3.9 & Example 4.3 (Eq. (25))**: non-balancedness of `S_t` (`t \ge 3`) and of
  triangulated disks with `v_i > 3` internal vertices containing a proper subdisk with the same
  `v_i` internal vertices, together with an explicit 8-vertex unbalanced disk triangulation
  `unbalancedDisk`.
- **Definition 4.6, Lemma 4.8 (Eq. (28)), and Lemma 4.7**: strictly balanced simplicial complexes,
  expression of `\mu_i(S)` via average simplex degrees `\bar{d}_j(S)`, and strict balancedness of
  degree-regular complexes.

## Main declarations

- `Papers.«arxiv-1412.5805».IsBalanced`,
  `Papers.«arxiv-1412.5805».isBalanced_iff_forall_reducedDensityDomain_subset`,
  `Papers.«arxiv-1412.5805».isBalanced_iff_forall_densityInvariant_le`: Definition 4.1 and
  Lemma 4.2.
- `Papers.«arxiv-1412.5805».exampleNiceComplex_not_isBalanced`,
  `Papers.«arxiv-1412.5805».diskTriangulation_edge_face_counts`,
  `Papers.«arxiv-1412.5805».diskTriangulation_densityInvariants`,
  `Papers.«arxiv-1412.5805».diskTriangulation_unbalanced`,
  `Papers.«arxiv-1412.5805».unbalancedSubdisk`,
  `Papers.«arxiv-1412.5805».unbalancedDisk`,
  `Papers.«arxiv-1412.5805».exists_unbalanced_diskTriangulation`: Example 3.9 and Example 4.3
  (Eq. (25)).
- `Papers.«arxiv-1412.5805».IsStrictlyBalanced`,
  `Papers.«arxiv-1412.5805».avgDegree`,
  `Papers.«arxiv-1412.5805».densityInvariant_eq_factorial_div_prod_avgDegree`,
  `Papers.«arxiv-1412.5805».strictlyBalanced_of_regular`: Definition 4.6, Lemma 4.8 (Eq. (28)),
  and Lemma 4.7.
-/

open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

/-! ### 1. Balanced simplicial complexes (Definition 4.1 & Lemma 4.2) -/

section BalancedDefinition

/-- An `r`-dimensional simplicial complex `S` is **balanced** (Definition 4.1) if its reduced
hereditary density domain `\tilde{\mu}(S)` coincides with `\mu(S) \subset \mathbb{R}^r`. -/
def IsBalanced {ι : Type*} (r : ℕ) (S : PreAbstractSimplicialComplex ι) : Prop :=
  reducedHereditaryDomain r S = reducedDensityDomain r S

/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def {ι : Type*} (r : ℕ) (S : PreAbstractSimplicialComplex ι) :
    IsBalanced r S ↔ reducedHereditaryDomain r S = reducedDensityDomain r S :=
  Iff.rfl

/-- **Lemma 4.2 (a ↔ b)**: `S` is balanced iff `\mu(S) \subseteq \mu(T)` for every nonempty
subcomplex `T \le S`. -/
theorem isBalanced_iff_forall_reducedDensityDomain_subset {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    IsBalanced r S ↔
      ∀ T : PreAbstractSimplicialComplex ι, T ≤ S → 0 < T.faceCount 0 →
        reducedDensityDomain r S ⊆ reducedDensityDomain r T := by
  rw [isBalanced_def]
  constructor
  · intro heq T hTS hT0 β hβ
    rw [← heq, mem_reducedHereditaryDomain] at hβ
    exact hβ T hTS hT0
  · intro hsub
    apply Set.Subset.antisymm
    · intro β hβ
      rw [mem_reducedHereditaryDomain] at hβ
      exact hβ S le_rfl h0
    · intro β hβ
      rw [mem_reducedHereditaryDomain]
      exact fun T hTS hT0 ↦ hsub T hTS hT0 hβ

private lemma densityInvariant_le_of_reducedDensityDomain_subset {ι : Type*} {r : ℕ}
    {S T : PreAbstractSimplicialComplex ι} (hS0 : 0 < S.faceCount 0) (hT0 : 0 < T.faceCount 0)
    (hsub : reducedDensityDomain r S ⊆ reducedDensityDomain r T) {i : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    densityInvariant S i ≤ densityInvariant T i := by
  by_cases hTi : T.faceCount i = 0
  · simp [densityInvariant_def, hTi]
  · have hidx : i - 1 < r := by omega
    let k : Fin r := ⟨i - 1, hidx⟩
    have hk_succ : (k : ℕ) + 1 = i := by simp [k]; omega
    have hSi : S.faceCount i ≠ 0 := by
      intro hSi0
      let B : ℝ := 2 * (T.faceCount 0 : ℝ) / (T.faceCount i : ℝ) + 1
      have hB_pos : 0 < B := by positivity
      let β : Fin r → ℝ := fun j ↦ if j = k then B else 0
      have hβk : β k = B := ite_eq_left rfl
      have hβ_mem : β ∈ reducedDensityDomain r S := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp only [β]
          split_ifs <;> positivity
        · rw [Finset.sum_eq_single k]
          · simp only [hβk, Fin.val_succ, hk_succ, densityRatioTerm_def, hSi0, ↓reduceIte]
            norm_num
          · intro j _ hjk
            simp [β, hjk]
          · intro hk_not
            exact absurd (Finset.mem_univ k) hk_not
      have hβ_T := (hsub hβ_mem).2
      have hle_T : densityRatioTerm T i B ≤
          ∑ j : Fin r, densityRatioTerm T j.succ (β j) := by
        rw [← hβk, ← hk_succ]
        refine Finset.single_le_sum (f := fun j : Fin r ↦ densityRatioTerm T j.succ (β j))
          (fun j _ ↦ ?_) (Finset.mem_univ k)
        dsimp only [β]
        split_ifs
        · exact densityRatioTerm_nonneg T j.succ hB_pos.le
        · simp
      have hterm_gt : 1 < densityRatioTerm T i B := by
        rw [densityRatioTerm_def, ite_eq_right hTi]
        have hT0_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr hT0
        have hTi_pos : (0 : ℝ) < (T.faceCount i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTi)
        rw [one_lt_div hT0_pos]
        dsimp only [B]
        have hcancel : (2 * (T.faceCount 0 : ℝ) / (T.faceCount i : ℝ)) *
            (T.faceCount i : ℝ) = 2 * (T.faceCount 0 : ℝ) :=
          div_mul_cancel₀ _ hTi_pos.ne'
        nlinarith
      linarith
    rw [densityInvariant_def, densityInvariant_def, ite_eq_right hSi, ite_eq_right hTi,
      EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hS0_pos : (0 : ℝ) < (S.faceCount 0 : ℝ) := Nat.cast_pos.mpr hS0
    have hT0_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr hT0
    have hSi_pos : (0 : ℝ) < (S.faceCount i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSi)
    have hTi_pos : (0 : ℝ) < (T.faceCount i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTi)
    let μS : ℝ := (S.faceCount 0 : ℝ) / (S.faceCount i : ℝ)
    let μT : ℝ := (T.faceCount 0 : ℝ) / (T.faceCount i : ℝ)
    have hμT_pos : 0 < μT := div_pos hT0_pos hTi_pos
    let c : ℝ := (μT + μS) / 2
    have hc_pos : 0 < c := by dsimp only [c, μT, μS] at *; linarith
    have hc_lt_μS : c < μS := by dsimp only [c, μT, μS] at *; linarith
    have hμT_lt_c : μT < c := by dsimp only [c, μT, μS] at *; linarith
    let β : Fin r → ℝ := fun j ↦ if j = k then c else 0
    have hβk : β k = c := ite_eq_left rfl
    have hβ_mem : β ∈ reducedDensityDomain r S := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [β]
        split_ifs <;> positivity
      · rw [Finset.sum_eq_single k]
        · simp only [hβk, Fin.val_succ, hk_succ, densityRatioTerm_def, ite_eq_right hSi]
          rw [div_lt_one hS0_pos]
          have hmul := (mul_lt_mul_iff_of_pos_right hSi_pos).mpr hc_lt_μS
          dsimp only [μS] at hmul
          rwa [div_mul_cancel₀ _ hSi_pos.ne'] at hmul
        · intro j _ hjk
          simp [β, hjk]
        · intro hk_not
          exact absurd (Finset.mem_univ k) hk_not
    have hβ_T := (hsub hβ_mem).2
    have hle_T : densityRatioTerm T i c ≤
        ∑ j : Fin r, densityRatioTerm T j.succ (β j) := by
      rw [← hβk, ← hk_succ]
      refine Finset.single_le_sum (f := fun j : Fin r ↦ densityRatioTerm T j.succ (β j))
        (fun j _ ↦ ?_) (Finset.mem_univ k)
      dsimp only [β]
      split_ifs
      · exact densityRatioTerm_nonneg T j.succ hc_pos.le
      · simp
    have hterm_gt : 1 < densityRatioTerm T i c := by
      rw [densityRatioTerm_def, ite_eq_right hTi, one_lt_div hT0_pos]
      have hmul := (mul_lt_mul_iff_of_pos_right hTi_pos).mpr hμT_lt_c
      dsimp only [μT] at hmul
      rwa [div_mul_cancel₀ _ hTi_pos.ne'] at hmul
    linarith

/-- **Lemma 4.2 (a ↔ b ↔ c)**: For a nonempty `r`-dimensional complex `S`, being balanced is
equivalent to `\mu_i(T) \ge \mu_i(S)` for every nonempty subcomplex `T \le S` and every
`1 \le i \le r`. -/
theorem isBalanced_iff_forall_densityInvariant_le {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    IsBalanced r S ↔
      ∀ T : PreAbstractSimplicialComplex ι, T ≤ S → 0 < T.faceCount 0 →
        ∀ i ∈ Finset.Icc 1 r, densityInvariant S i ≤ densityInvariant T i := by
  rw [isBalanced_iff_forall_reducedDensityDomain_subset h0]
  refine ⟨fun h T hTS hT0 i hi ↦ ?_, fun h T hTS hT0 β hβ ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi
    exact densityInvariant_le_of_reducedDensityDomain_subset h0 hT0 (h T hTS hT0) hi.1 hi.2
  · refine ⟨hβ.1, lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hβ.2⟩
    have hj_mem : (j : ℕ) + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hμ := h T hTS hT0 ((j : ℕ) + 1) hj_mem
    have hT0_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr hT0
    have hS0_pos : (0 : ℝ) < (S.faceCount 0 : ℝ) := Nat.cast_pos.mpr h0
    by_cases hTj : T.faceCount ((j : ℕ) + 1) = 0
    · simp only [Fin.val_succ, densityRatioTerm_def, hTj, ↓reduceIte]
      exact densityRatioTerm_nonneg S ((j : ℕ) + 1) (hβ.1 j)
    · have hSj : S.faceCount ((j : ℕ) + 1) ≠ 0 := by
        intro hSj0
        simp [densityInvariant_def, hSj0, hTj] at hμ
      rw [densityInvariant_def, densityInvariant_def, ite_eq_right hSj, ite_eq_right hTj,
        EReal.coe_le_coe_iff] at hμ
      simp only [Fin.val_succ]
      rw [densityRatioTerm_def, densityRatioTerm_def, ite_eq_right hTj, ite_eq_right hSj]
      have hSj_pos : (0 : ℝ) < (S.faceCount ((j : ℕ) + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSj)
      have hTj_pos : (0 : ℝ) < (T.faceCount ((j : ℕ) + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTj)
      have hcross : (S.faceCount 0 : ℝ) * (T.faceCount ((j : ℕ) + 1) : ℝ) ≤
          (T.faceCount 0 : ℝ) * (S.faceCount ((j : ℕ) + 1) : ℝ) := by
        rw [div_le_div_iff₀ hSj_pos hTj_pos] at hμ
        exact hμ
      rw [div_le_div_iff₀ hT0_pos hS0_pos]
      have hmul := mul_le_mul_of_nonneg_left hcross (hβ.1 j)
      linarith

end BalancedDefinition

/-! ### 2. Examples 3.9 and 4.3: Non-balanced complexes and triangulated disks (Eq. (25)) -/

section UnbalancedExamples

/-- **Example 3.9 (unbalancedness)**: For every `t \ge 3`, the 2-complex `S_t` of Example 3.9 is
not balanced. -/
theorem exampleNiceComplex_not_isBalanced {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsBalanced 2 (exampleNiceComplex t) := by
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have htp1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  let W₂ : Finset (Fin (t + 1)) := Finset.univ.erase (Fin.last t)
  let SW₂ := inducedSubcomplex (exampleNiceComplex t) (W₂ : Set (Fin (t + 1)))
  have hW₁_eq : inducedSubcomplex (exampleNiceComplex t)
      ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) = exampleNiceComplex t := by
    ext σ
    change σ ∈ exampleNiceComplex t ∧ (σ : Set (Fin (t + 1))) ⊆ _ ↔ σ ∈ exampleNiceComplex t
    simp
  have h0_S : (exampleNiceComplex t).faceCount 0 = t + 1 := by
    rw [← hW₁_eq, faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp
  have h2_S : (exampleNiceComplex t).faceCount 2 = t.choose 3 := by
    rw [← hW₁_eq, faceCount_two_inducedSubcomplex_exampleNiceComplex]
    simp
  have h0_W2 : SW₂.faceCount 0 = t := by
    rw [faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp [W₂]
  have h2_W2 : SW₂.faceCount 2 = t.choose 3 := by
    rw [faceCount_two_inducedSubcomplex_exampleNiceComplex]
    simp [W₂]
  have h0_pos : 0 < (exampleNiceComplex t).faceCount 0 := by omega
  have hW2_pos : 0 < SW₂.faceCount 0 := by omega
  intro hbal
  have hμ := (isBalanced_iff_forall_densityInvariant_le h0_pos).mp hbal
    SW₂ (inducedSubcomplex_le _ _) hW2_pos 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  have h2_ne : t.choose 3 ≠ 0 := (Nat.choose_pos ht).ne'
  rw [densityInvariant_def, densityInvariant_def, h0_S, h2_S, h0_W2, h2_W2,
    ite_eq_right h2_ne, ite_eq_right h2_ne, EReal.coe_le_coe_iff] at hμ
  have hpos_den : (0 : ℝ) < ((t.choose 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  rw [div_le_div_iff₀ hpos_den hpos_den] at hμ
  push_cast at hμ
  nlinarith

/-- **Example 4.3 (Edge and face counts of a triangulated disk)**: If `S` is a triangulated disk
with `v` vertices and `v_i` interior vertices (`v = v_i + v_\partial`), then
`f_1(S) = 2 v + v_i - 3` and `f_2(S) = v + v_i - 2`. -/
theorem diskTriangulation_edge_face_counts {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsDiskTriangulation) :
    let _ : Finite ι := by
      rw [AbstractSimplicialComplex.isDiskTriangulation_def] at hS
      exact hS.1.isSurfaceTriangulation.finite
    let v : ℕ := S.faceCount 0
    let vi : ℕ := Set.ncard {x : ι | S.IsInteriorVertex x}
    (S.faceCount 1 : ℤ) = 2 * (v : ℤ) + (vi : ℤ) - 3 ∧
    (S.faceCount 2 : ℤ) = (v : ℤ) + (vi : ℤ) - 2 := by
  rw [AbstractSimplicialComplex.isDiskTriangulation_def] at hS
  obtain ⟨hS_punc, -, hS_euler⟩ := hS
  have hS_surf : S.IsSurfaceTriangulation := hS_punc.isSurfaceTriangulation
  intro _ v vi
  classical
  have hfin : Finite ι := hS_surf.finite
  let _ := Fintype.ofFinite ι
  have heuler : (v : ℤ) - (S.faceCount 1 : ℤ) + (S.faceCount 2 : ℤ) = 1 := by
    have h1 := hS_surf.eulerChar_eq
    dsimp only [v]
    omega
  have hbdry_cycle := PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    hS_punc.pseudomanifoldBoundary_isLinkCycle
  have hbdry_verts : (S.pseudomanifoldBoundary 2).vertices =
      {x : ι | S.IsBoundaryVertex x} := by
    ext x
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.isBoundaryVertex_iff,
      PreAbstractSimplicialComplex.mem_vertices]
    rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def,
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
      PreAbstractSimplicialComplex.isLinkPath_iff]
    constructor
    · rintro ⟨_, ρ, hρ, hxρ⟩
      obtain ⟨hρridge, hρ1⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
      obtain ⟨hρS, hρ2⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρridge
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hρ2
      rcases hS_surf.vertexLink_isLinkCycle_or_isLinkPath x with hc | hp
      · exfalso
        simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hxρ
        rcases hxρ with rfl | rfl
        · have h2 : (S.toPreAbstractSimplicialComplex.incidentFacets 2 {x, v}).encard = 2 := by
            rw [← AbstractSimplicialComplex.encard_neighbors_vertexLink_eq_incidentFacets huv]
            exact hc.encard_neighbors_eq_two
              (AbstractSimplicialComplex.mem_vertices_vertexLink_iff.mpr
                (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hρS⟩))
          exact absurd (hρ1.symm.trans h2) (by decide)
        · have h2 : (S.toPreAbstractSimplicialComplex.incidentFacets 2 {u, x}).encard = 2 := by
            rw [Finset.pair_comm u x,
              ← AbstractSimplicialComplex.encard_neighbors_vertexLink_eq_incidentFacets huv.symm]
            exact hc.encard_neighbors_eq_two
              (AbstractSimplicialComplex.mem_vertices_vertexLink_iff.mpr
                (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv.symm,
                  by simpa [Finset.pair_comm] using hρS⟩))
          exact absurd (hρ1.symm.trans h2) (by decide)
      · exact PreAbstractSimplicialComplex.isLinkPath_iff.mp hp
    · intro hp
      obtain ⟨u, hu, hdeg1⟩ :=
        Set.nonempty_of_ncard_ne_zero (by rw [hp.2.2.2.2.2]; decide)
      obtain ⟨hxu, hedge⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp
        (AbstractSimplicialComplex.mem_vertices_vertexLink_iff.mp
          (PreAbstractSimplicialComplex.mem_vertices.mpr hu))
      have hinc1 : (S.toPreAbstractSimplicialComplex.incidentFacets 2 {x, u}).encard = 1 := by
        rw [← AbstractSimplicialComplex.encard_neighbors_vertexLink_eq_incidentFacets hxu,
          ← (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hp.1 u).cast_ncard_eq,
          hdeg1]
        rfl
      refine ⟨Finset.singleton_nonempty x, {x, u},
        PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
          ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hedge, Finset.card_pair hxu⟩, hinc1⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {u})⟩
  have hpart : Disjoint {x : ι | S.IsInteriorVertex x} {x : ι | S.IsBoundaryVertex x} := by
    rw [Set.disjoint_left]
    intro x hxi hxb
    rw [Set.mem_ofPred_eq, AbstractSimplicialComplex.isInteriorVertex_iff] at hxi
    rw [Set.mem_ofPred_eq, AbstractSimplicialComplex.isBoundaryVertex_iff] at hxb
    exact PreAbstractSimplicialComplex.not_isLinkCycle_and_isLinkPath _ ⟨hxi, hxb⟩
  have hunion : {x : ι | S.IsInteriorVertex x} ∪ {x : ι | S.IsBoundaryVertex x} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, AbstractSimplicialComplex.isInteriorVertex_iff,
      AbstractSimplicialComplex.isBoundaryVertex_iff, Set.mem_univ, iff_true]
    exact hS_surf.vertexLink_isLinkCycle_or_isLinkPath x
  have hv_split : v = vi + Set.ncard {x : ι | S.IsBoundaryVertex x} := by
    dsimp only [v, vi]
    rw [S.faceCount_zero_eq_natCard, ← Set.ncard_univ, ← hunion,
      Set.ncard_union_eq hpart (Set.toFinite _) (Set.toFinite _)]
  have hbdry_ef :
      (S.pseudomanifoldBoundary 2).faceCount 1 = Set.ncard {x : ι | S.IsBoundaryVertex x} := by
    rw [← hbdry_verts]
    let L := S.pseudomanifoldBoundary 2
    have hL_deg : ∀ x ∈ L.vertices, L.oneSkeleton.degree x = 2 := by
      intro x hx
      rw [SimpleGraph.degree]
      have hset : (L.oneSkeleton.neighborFinset x : Set ι) = {w : ι | L.oneSkeleton.Adj x w} := by
        ext w; simp
      rw [← Set.ncard_coe_finset, hset]
      exact hbdry_cycle.2.2.2.2 x hx
    have hL_hand := L.oneSkeleton.sum_degrees_eq_twice_card_edges
    let Vfin := (Set.toFinite L.vertices).toFinset
    have hVfin_coe : (Vfin : Set ι) = L.vertices := (Set.toFinite L.vertices).coe_toFinset
    have hsum_deg : ∑ x : ι, L.oneSkeleton.degree x = 2 * L.vertices.ncard := by
      rw [← Finset.sum_subset (Finset.subset_univ Vfin)]
      · calc
          ∑ x ∈ Vfin, L.oneSkeleton.degree x
            = ∑ _x ∈ Vfin, 2 := Finset.sum_congr rfl fun x hx ↦
                hL_deg x ((Set.Finite.mem_toFinset _).mp hx)
          _ = Vfin.card * 2 := by simp
          _ = 2 * L.vertices.ncard := by
                rw [mul_comm, ← Set.ncard_coe_finset, hVfin_coe]
      · intro x _ hx_not
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : L.oneSkeleton.Adj x w := (L.oneSkeleton.mem_neighborFinset x w).mp hw
        exact hx_not ((Set.Finite.mem_toFinset _).mpr
          (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj.symm))
    let symToFin : Sym2 ι → Finset ι :=
      Sym2.lift ⟨fun u w ↦ ({u, w} : Finset ι), fun _ _ ↦ Finset.pair_comm _ _⟩
    have hL_edges : L.faceCount 1 = L.oneSkeleton.edgeFinset.card := by
      rw [PreAbstractSimplicialComplex.faceCount_def,
        ← (Set.toFinite {σ : Finset ι | σ ∈ L ∧ σ.card = 1 + 1}).coe_toFinset,
        Set.ncard_coe_finset]
      symm
      refine Finset.card_bij (fun e _ ↦ symToFin e) (fun e he ↦ ?_) (fun e₁ he₁ e₂ _ h ↦ ?_)
        (fun σ hσ ↦ ?_)
      · rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u w =>
          obtain ⟨huw, hmem⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp he
          rw [Set.Finite.mem_toFinset]
          exact ⟨hmem, Finset.card_pair huw⟩
      · induction e₁ using Sym2.ind with
        | _ u₁ w₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ w₂ =>
            dsimp only [symToFin, Sym2.lift_mk] at h
            have hu₁ : u₁ ∈ ({u₂, w₂} : Finset ι) := h ▸ Finset.mem_insert_self u₁ {w₁}
            have hw₁ : w₁ ∈ ({u₂, w₂} : Finset ι) :=
              h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hw₁
            rcases hu₁ with rfl | rfl <;> rcases hw₁ with rfl | rfl
            · exact absurd rfl
                (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
                  (SimpleGraph.mem_edgeFinset.mp he₁)).1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl
                (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
                  (SimpleGraph.mem_edgeFinset.mp he₁)).1
      · rw [Set.Finite.mem_toFinset] at hσ
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hσ.2
        refine ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr
          (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hσ.1⟩), rfl⟩
    dsimp only [L] at hL_edges hsum_deg hL_hand
    omega
  have hhand := surfaceTriangulation_two_mul_edges_eq hS_surf
  have hbdry_z : ((S.pseudomanifoldBoundary 2).faceCount 1 : ℤ) = (v : ℤ) - (vi : ℤ) := by
    omega
  omega

/-- **Example 4.3 (Eq. (25))**: For any triangulated disk `S` with `v` vertices and `v_i`
interior vertices, `\mu_1(S) = v / (2v + v_i - 3)` and `\mu_2(S) = v / (v + v_i - 2)`. -/
theorem diskTriangulation_densityInvariants {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsDiskTriangulation) :
    let v : ℝ := (S.faceCount 0 : ℝ)
    let vi : ℝ := (Set.ncard {x : ι | S.IsInteriorVertex x} : ℝ)
    densityInvariant S.toPreAbstractSimplicialComplex 1 = ((v / (2 * v + vi - 3)) : ℝ) ∧
    densityInvariant S.toPreAbstractSimplicialComplex 2 = ((v / (v + vi - 2)) : ℝ) := by
  intro v vi
  obtain ⟨hf1_z, hf2_z⟩ := diskTriangulation_edge_face_counts hS
  have hS_surf : S.IsSurfaceTriangulation := by
    rw [AbstractSimplicialComplex.isDiskTriangulation_def] at hS
    exact hS.1.isSurfaceTriangulation
  have hf0_ge : 3 ≤ S.faceCount 0 := by
    rw [S.faceCount_zero_eq_natCard]
    exact hS_surf.three_le_natCard
  have hf1_pos : 0 < S.faceCount 1 := by omega
  have hf2_pos : 0 < S.faceCount 2 := by omega
  have hf1_r : (S.faceCount 1 : ℝ) = 2 * v + vi - 3 := by
    dsimp only [v, vi]
    exact_mod_cast hf1_z
  have hf2_r : (S.faceCount 2 : ℝ) = v + vi - 2 := by
    dsimp only [v, vi]
    exact_mod_cast hf2_z
  refine ⟨?_, ?_⟩
  · rw [densityInvariant_def, S.toPreAbstractSimplicialComplex_faceCount,
      S.toPreAbstractSimplicialComplex_faceCount, ite_eq_right hf1_pos.ne', EReal.coe_eq_coe_iff,
      hf1_r]
  · rw [densityInvariant_def, S.toPreAbstractSimplicialComplex_faceCount,
      S.toPreAbstractSimplicialComplex_faceCount, ite_eq_right hf2_pos.ne', EReal.coe_eq_coe_iff,
      hf2_r]

/-- **Example 4.3 (Unbalanced triangulated disks)**: If a triangulated disk `S` has `v_i > 3`
interior vertices and contains a proper embedded subdisk `T \hookrightarrow S`
(`v' = f_0(T) < v = f_0(S)`) with the same `v_i` interior vertices, then
`\mu_1(T) < \mu_1(S) < 1/2`, `\mu_2(T) < \mu_2(S) < 1`, and `S` is not balanced. -/
theorem diskTriangulation_unbalanced {ι κ : Type*} [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} {T : AbstractSimplicialComplex κ}
    (hS : S.IsDiskTriangulation) (hT : T.IsDiskTriangulation)
    (hvi_gt : 3 < Set.ncard {x : ι | S.IsInteriorVertex x})
    (hvi_eq : Set.ncard {y : κ | T.IsInteriorVertex y} =
      Set.ncard {x : ι | S.IsInteriorVertex x})
    (hv_lt : T.faceCount 0 < S.faceCount 0)
    (hsub : IsEmbeddable T.toPreAbstractSimplicialComplex S.toPreAbstractSimplicialComplex) :
    densityInvariant T.toPreAbstractSimplicialComplex 1 <
      densityInvariant S.toPreAbstractSimplicialComplex 1 ∧
    densityInvariant T.toPreAbstractSimplicialComplex 2 <
      densityInvariant S.toPreAbstractSimplicialComplex 2 ∧
    ¬ IsBalanced 2 S.toPreAbstractSimplicialComplex := by
  obtain ⟨hf1S_z, hf2S_z⟩ := diskTriangulation_edge_face_counts hS
  obtain ⟨hf1T_z, hf2T_z⟩ := diskTriangulation_edge_face_counts hT
  have hT_surf : T.IsSurfaceTriangulation := by
    rw [AbstractSimplicialComplex.isDiskTriangulation_def] at hT
    exact hT.1.isSurfaceTriangulation
  have hf0T_ge : 3 ≤ T.faceCount 0 := by
    rw [T.faceCount_zero_eq_natCard]
    exact hT_surf.three_le_natCard
  have hf1S_pos : 0 < S.faceCount 1 := by omega
  have hf2S_pos : 0 < S.faceCount 2 := by omega
  have hf1T_pos : 0 < T.faceCount 1 := by omega
  have hf2T_pos : 0 < T.faceCount 2 := by omega
  obtain ⟨hμ1S, hμ2S⟩ := diskTriangulation_densityInvariants hS
  obtain ⟨hμ1T, hμ2T⟩ := diskTriangulation_densityInvariants hT
  have hvi_r : (Set.ncard {y : κ | T.IsInteriorVertex y} : ℝ) =
      (Set.ncard {x : ι | S.IsInteriorVertex x} : ℝ) := by
    exact_mod_cast hvi_eq
  have hv_lt_r : (T.faceCount 0 : ℝ) < (S.faceCount 0 : ℝ) := Nat.cast_lt.mpr hv_lt
  have hvi_gt_r : (3 : ℝ) < (Set.ncard {x : ι | S.IsInteriorVertex x} : ℝ) :=
    Nat.cast_lt.mpr hvi_gt
  have hvT_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvS_pos : (0 : ℝ) < (S.faceCount 0 : ℝ) := by linarith
  have hlt1 : densityInvariant T.toPreAbstractSimplicialComplex 1 <
      densityInvariant S.toPreAbstractSimplicialComplex 1 := by
    rw [hμ1T, hμ1S, EReal.coe_lt_coe_iff]
    rw [hvi_r, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlt2 : densityInvariant T.toPreAbstractSimplicialComplex 2 <
      densityInvariant S.toPreAbstractSimplicialComplex 2 := by
    rw [hμ2T, hμ2S, EReal.coe_lt_coe_iff]
    rw [hvi_r, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hlt1, hlt2, fun hbal ↦ ?_⟩
  obtain ⟨J, hinj, hmap⟩ := hsub
  let T' : PreAbstractSimplicialComplex ι := mapComplex J T.toPreAbstractSimplicialComplex
  have hT'S : T' ≤ S.toPreAbstractSimplicialComplex := by
    rintro τ ⟨σ, hσ, rfl⟩
    exact hmap σ hσ
  have hT'0_eq : T'.faceCount 0 = T.faceCount 0 :=
    (faceCount_mapComplex_eq hinj 0).trans (T.toPreAbstractSimplicialComplex_faceCount 0)
  have hT'1_eq : T'.faceCount 1 = T.faceCount 1 :=
    (faceCount_mapComplex_eq hinj 1).trans (T.toPreAbstractSimplicialComplex_faceCount 1)
  have hT'0_pos : 0 < T'.faceCount 0 := by omega
  have hS0_pos : 0 < S.toPreAbstractSimplicialComplex.faceCount 0 := by
    rw [S.toPreAbstractSimplicialComplex_faceCount]
    omega
  have hμ1_T' : densityInvariant T' 1 = densityInvariant T.toPreAbstractSimplicialComplex 1 := by
    rw [densityInvariant_def, densityInvariant_def, hT'0_eq, hT'1_eq,
      T.toPreAbstractSimplicialComplex_faceCount, T.toPreAbstractSimplicialComplex_faceCount]
  have hle := (isBalanced_iff_forall_densityInvariant_le hS0_pos).mp hbal T' hT'S hT'0_pos
    1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  rw [hμ1_T'] at hle
  exact not_lt_of_ge hle hlt1

private def unbalancedSubdiskList : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 6), (0, 5, 6), (1, 5, 6), (0, 4, 5), (1, 4, 5),
   (0, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]

private def unbalancedSubdiskPos : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 6), (1, 5, 6), (1, 4, 5), (1, 3, 4), (1, 2, 3)]

/-- Explicit 7-vertex triangulated disk `T` with `4` interior vertices `{3, 4, 5, 6}` and
`9` triangles (Example 4.3). -/
def unbalancedSubdisk : AbstractSimplicialComplex (Fin 7) :=
  AbstractSimplicialComplex.ofTriangles
    {{0, 1, 6}, {0, 5, 6}, {1, 5, 6}, {0, 4, 5}, {1, 4, 5},
     {0, 3, 4}, {1, 3, 4}, {1, 2, 3}, {0, 2, 3}}
    (fun v ↦ by fin_cases v <;> simp)

private lemma unbalancedSubdisk_eq_ofList :
    unbalancedSubdisk = AbstractSimplicialComplex.ofTriangles
      (DiskCheck.listTris unbalancedSubdiskList)
      (DiskCheck.cover_ofList unbalancedSubdiskList (by decide)) := by
  have heq : ({{0, 1, 6}, {0, 5, 6}, {1, 5, 6}, {0, 4, 5}, {1, 4, 5},
      {0, 3, 4}, {1, 3, 4}, {1, 2, 3}, {0, 2, 3}} : Finset (Finset (Fin 7))) =
      DiskCheck.listTris unbalancedSubdiskList := by decide
  exact SetLike.ext fun σ ↦ by
    simp [unbalancedSubdisk, AbstractSimplicialComplex.mem_ofTriangles_iff, heq]

private def unbalancedDiskList : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 6), (0, 5, 6), (1, 5, 6), (0, 4, 5), (1, 4, 5),
   (0, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 2, 7)]

private def unbalancedDiskPos : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 6), (1, 5, 6), (1, 4, 5), (1, 3, 4), (1, 2, 3), (0, 2, 7)]

/-- Explicit 8-vertex triangulated disk `S` obtained from `unbalancedSubdisk` by attaching the ear
triangle `{0, 2, 7}` along boundary edge `{0, 2}`: `4` interior vertices `{3, 4, 5, 6}` and
`10` triangles (Example 4.3). -/
def unbalancedDisk : AbstractSimplicialComplex (Fin 8) :=
  AbstractSimplicialComplex.ofTriangles
    {{0, 1, 6}, {0, 5, 6}, {1, 5, 6}, {0, 4, 5}, {1, 4, 5},
     {0, 3, 4}, {1, 3, 4}, {1, 2, 3}, {0, 2, 3}, {0, 2, 7}}
    (fun v ↦ by fin_cases v <;> simp)

private lemma unbalancedDisk_eq_ofList :
    unbalancedDisk = AbstractSimplicialComplex.ofTriangles
      (DiskCheck.listTris unbalancedDiskList)
      (DiskCheck.cover_ofList unbalancedDiskList (by decide)) := by
  have heq : ({{0, 1, 6}, {0, 5, 6}, {1, 5, 6}, {0, 4, 5}, {1, 4, 5},
      {0, 3, 4}, {1, 3, 4}, {1, 2, 3}, {0, 2, 3}, {0, 2, 7}} : Finset (Finset (Fin 8))) =
      DiskCheck.listTris unbalancedDiskList := by decide
  exact SetLike.ext fun σ ↦ by
    simp [unbalancedDisk, AbstractSimplicialComplex.mem_ofTriangles_iff, heq]

/-- `unbalancedSubdisk` is a combinatorial disk triangulation with `4` interior vertices. -/
theorem isDiskTriangulation_unbalancedSubdisk :
    unbalancedSubdisk.IsDiskTriangulation ∧
    Set.ncard {x : Fin 7 | unbalancedSubdisk.IsInteriorVertex x} = 4 := by
  rw [unbalancedSubdisk_eq_ofList]
  have h := DiskCheck.isDiskTriangulation_ofTriList unbalancedSubdiskList unbalancedSubdiskPos
    ![false, false, false, true, true, true, true]
    [0, 1, 2, 3, 4, 5, 6] [0, 1, 2]
    ![[1, 6, 5, 4, 3, 2], [0, 6, 5, 4, 3, 2], [0, 3, 1],
      [0, 4, 1, 2], [0, 5, 1, 3], [0, 6, 1, 4], [0, 1, 5]]
    (DiskCheck.cover_ofList unbalancedSubdiskList (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.1, ?_⟩
  have hset : {x : Fin 7 | (AbstractSimplicialComplex.ofTriangles
        (DiskCheck.listTris unbalancedSubdiskList)
        (DiskCheck.cover_ofList unbalancedSubdiskList (by decide))).IsInteriorVertex x} =
      ↑(({3, 4, 5, 6} : Finset (Fin 7))) := by
    ext x
    simp only [Set.mem_ofPred_eq, h.2.1 x, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  rw [hset, Set.ncard_coe_finset]
  decide

/-- `unbalancedDisk` is a combinatorial disk triangulation with `4` interior vertices. -/
theorem isDiskTriangulation_unbalancedDisk :
    unbalancedDisk.IsDiskTriangulation ∧
    Set.ncard {x : Fin 8 | unbalancedDisk.IsInteriorVertex x} = 4 := by
  rw [unbalancedDisk_eq_ofList]
  have h := DiskCheck.isDiskTriangulation_ofTriList unbalancedDiskList unbalancedDiskPos
    ![false, false, false, true, true, true, true, false]
    [7, 0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 7]
    ![[1, 6, 5, 4, 3, 2, 7], [0, 6, 5, 4, 3, 2], [1, 3, 0, 7],
      [0, 4, 1, 2], [0, 5, 1, 3], [0, 6, 1, 4], [0, 1, 5], [0, 2]]
    (DiskCheck.cover_ofList unbalancedDiskList (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.1, ?_⟩
  have hset : {x : Fin 8 | (AbstractSimplicialComplex.ofTriangles
        (DiskCheck.listTris unbalancedDiskList)
        (DiskCheck.cover_ofList unbalancedDiskList (by decide))).IsInteriorVertex x} =
      ↑(({3, 4, 5, 6} : Finset (Fin 8))) := by
    ext x
    simp only [Set.mem_ofPred_eq, h.2.1 x, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  rw [hset, Set.ncard_coe_finset]
  decide

/-- **Explicit Example 4.3 witness**: `unbalancedDisk` is a combinatorial disk triangulation
that is not balanced (`\mu_1(T) = 7/15 < 8/17 = \mu_1(S)` and
`\mu_2(T) = 7/9 < 8/10 = \mu_2(S)`). -/
theorem exists_unbalanced_diskTriangulation :
    unbalancedDisk.IsDiskTriangulation ∧
    ¬ IsBalanced 2 unbalancedDisk.toPreAbstractSimplicialComplex := by
  obtain ⟨hT, hviT⟩ := isDiskTriangulation_unbalancedSubdisk
  obtain ⟨hS, hviS⟩ := isDiskTriangulation_unbalancedDisk
  have hv_lt : unbalancedSubdisk.faceCount 0 < unbalancedDisk.faceCount 0 := by
    rw [AbstractSimplicialComplex.faceCount_zero_eq_natCard,
      AbstractSimplicialComplex.faceCount_zero_eq_natCard,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    decide
  have hsub : IsEmbeddable unbalancedSubdisk.toPreAbstractSimplicialComplex
      unbalancedDisk.toPreAbstractSimplicialComplex := by
    refine ⟨Fin.castSucc, Fin.castSucc_injective 7 |>.injOn, fun σ hσ ↦ ?_⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, unbalancedSubdisk,
      AbstractSimplicialComplex.mem_ofTriangles_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, unbalancedDisk,
      AbstractSimplicialComplex.mem_ofTriangles_iff]
    obtain ⟨hσne, t, ht, hσt⟩ := hσ
    refine ⟨hσne.image _, t.image Fin.castSucc, ?_, Finset.image_subset_image hσt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hS, (diskTriangulation_unbalanced hS hT (by omega) (by omega) hv_lt hsub).2.2⟩

end UnbalancedExamples

/-! ### 3. Strictly balanced complexes, average degrees (Eq. (28)), and Lemma 4.7 -/

section StrictlyBalanced

/-- An `r`-dimensional simplicial complex `S` is **strictly balanced** (Definition 4.6) if for
every proper nonempty subcomplex `T < S`, `\mu_i(S) \le \mu_i(T)` for all `1 \le i \le r` and
`\mu_i(S) < \mu_i(T)` for at least one `1 \le i \le r`. -/
def IsStrictlyBalanced {ι : Type*} (r : ℕ) (S : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ T : PreAbstractSimplicialComplex ι, T < S → 0 < T.faceCount 0 →
    (∀ i ∈ Finset.Icc 1 r, densityInvariant S i ≤ densityInvariant T i) ∧
    (∃ i ∈ Finset.Icc 1 r, densityInvariant S i < densityInvariant T i)

/-- Definitional unfolding of `IsStrictlyBalanced`. -/
theorem isStrictlyBalanced_def {ι : Type*} (r : ℕ) (S : PreAbstractSimplicialComplex ι) :
    IsStrictlyBalanced r S ↔
      ∀ T : PreAbstractSimplicialComplex ι, T < S → 0 < T.faceCount 0 →
        (∀ i ∈ Finset.Icc 1 r, densityInvariant S i ≤ densityInvariant T i) ∧
        (∃ i ∈ Finset.Icc 1 r, densityInvariant S i < densityInvariant T i) :=
  Iff.rfl

/-- Every strictly balanced complex is balanced. -/
theorem IsStrictlyBalanced.isBalanced {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0)
    (h : IsStrictlyBalanced r S) : IsBalanced r S := by
  rw [isBalanced_iff_forall_densityInvariant_le h0]
  intro T hTS hT0 i hi
  rcases eq_or_lt_of_le hTS with rfl | hlt
  · exact le_rfl
  · exact (h T hlt hT0).1 i hi

/-- Average degree `\bar{d}_i(S) = (\sum_{\dim \sigma = i} \deg_S(\sigma)) / f_i(S)` of
`i`-dimensional simplices in a finite simplicial complex `S` (Section 4). -/
noncomputable def avgDegree {ι : Type*} [Finite ι]
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) : ℝ :=
  (∑ σ ∈ (Set.toFinite {σ : Finset ι | σ ∈ S ∧ σ.card = i + 1}).toFinset,
    (simplexDegree S σ : ℝ)) / (S.faceCount i : ℝ)

/-- Identity `\bar{d}_i(S) = (i + 2) f_{i+1}(S) / f_i(S)` (proof of Lemma 4.8). -/
theorem avgDegree_eq {ι : Type*} [Finite ι]
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) :
    avgDegree S i = ((i + 2 : ℝ) * (S.faceCount (i + 1) : ℝ)) / (S.faceCount i : ℝ) := by
  unfold avgDegree
  have hsum : (∑ σ ∈ (Set.toFinite {σ : Finset ι | σ ∈ S ∧ σ.card = i + 1}).toFinset,
      (simplexDegree S σ : ℝ)) = ((i + 2 : ℕ) : ℝ) * (S.faceCount (i + 1) : ℝ) := by
    exact_mod_cast sum_simplexDegree_eq S i
  rw [hsum]
  push_cast
  ring

/-- **Lemma 4.8 (Eq. (28))**: For any finite simplicial complex `S` and `1 \le i \le r`
with `f_i(S) > 0`,
`\mu_i(S) = (i + 1)! / (\bar{d}_0(S) \cdot \bar{d}_1(S) \cdots \bar{d}_{i-1}(S))`. -/
theorem densityInvariant_eq_factorial_div_prod_avgDegree {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} {i : ℕ} (hi : 1 ≤ i) (hfi : 0 < S.faceCount i) :
    densityInvariant S i =
      ((((i + 1).factorial : ℝ) / ∏ j ∈ Finset.range i, avgDegree S j) : ℝ) := by
  classical
  have hpos_all : ∀ k ≤ i, 0 < S.faceCount k := by
    intro k hk
    have hfi' : 0 < Set.ncard {τ : Finset ι | τ ∈ S ∧ τ.card = i + 1} := by
      rwa [PreAbstractSimplicialComplex.faceCount_def] at hfi
    obtain ⟨τ, hτS, hcτ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hfi'
    obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := k + 1) (by omega)
    have hσS : σ ∈ S := (S.isRelLowerSet_faces hτS).2 hστ (Finset.card_pos.mp (by omega))
    rw [PreAbstractSimplicialComplex.faceCount_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, hσS, hcσ⟩
  have hprod : ∀ m ≤ i,
      ∏ j ∈ Finset.range m, avgDegree S j =
        ((m + 1).factorial : ℝ) * (S.faceCount m : ℝ) / (S.faceCount 0 : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      have hf0_ne : (S.faceCount 0 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hpos_all 0 (by omega)).ne'
      simp [div_self hf0_ne]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega), avgDegree_eq]
      have hfk_ne : (S.faceCount k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hpos_all k (by omega)).ne'
      have hf0_ne : (S.faceCount 0 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hpos_all 0 (by omega)).ne'
      have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℝ)) * ((k + 1).factorial : ℝ) := by
        have hnat : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
          Nat.factorial_succ (k + 1)
        exact_mod_cast hnat
      rw [hfac]
      field_simp [hfk_ne, hf0_ne]
  rw [densityInvariant_def, ite_eq_right hfi.ne', EReal.coe_eq_coe_iff, hprod i le_rfl]
  have hfi_ne : (S.faceCount i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfi.ne'
  have hf0_ne : (S.faceCount 0 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hpos_all 0 (by omega)).ne'
  have hfac_ne : (((i + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfi_ne, hf0_ne, hfac_ne]

/-- **Lemma 4.7**: Let `S` be a finite connected `r`-dimensional simplicial complex
(`1 \le r`, `f_r(S) > 0`, every simplex has dimension `\le r`) such that for every `0 \le i < r`,
all `i`-dimensional simplices of `S` have the same degree `d i`. Then `S` is strictly balanced. -/
theorem strictlyBalanced_of_regular {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : PreAbstractSimplicialComplex ι} {r : ℕ} (hr : 1 ≤ r)
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (hfr : 0 < S.faceCount r)
    (hconn : S.IsConnected)
    (d : ℕ → ℕ)
    (hreg : ∀ i < r, ∀ σ ∈ S, σ.card = i + 1 → simplexDegree S σ = d i) :
    IsStrictlyBalanced r S := by
  classical
  have hpos_S : ∀ k ≤ r, 0 < S.faceCount k := by
    intro k hk
    have hfr' : 0 < Set.ncard {τ : Finset ι | τ ∈ S ∧ τ.card = r + 1} := by
      rwa [PreAbstractSimplicialComplex.faceCount_def] at hfr
    obtain ⟨τ, hτS, hcτ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hfr'
    obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := k + 1) (by omega)
    have hσS : σ ∈ S := (S.isRelLowerSet_faces hτS).2 hστ (Finset.card_pos.mp (by omega))
    rw [PreAbstractSimplicialComplex.faceCount_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, hσS, hcσ⟩
  have havg_S : ∀ j < r, avgDegree S j = (d j : ℝ) := by
    intro j hj
    unfold avgDegree
    let Fj := (Set.toFinite {σ : Finset ι | σ ∈ S ∧ σ.card = j + 1}).toFinset
    have hFj_card : Fj.card = S.faceCount j := by
      rw [PreAbstractSimplicialComplex.faceCount_def]
      have hset : {σ : Finset ι | σ ∈ S ∧ σ.card = j + 1} = (Fj : Set (Finset ι)) := by
        ext σ; simp [Fj]
      rw [hset, Set.ncard_coe_finset]
    have hsum : (∑ σ ∈ Fj, (simplexDegree S σ : ℝ)) = (Fj.card : ℝ) * (d j : ℝ) := by
      calc
        (∑ σ ∈ Fj, (simplexDegree S σ : ℝ))
          = ∑ _σ ∈ Fj, (d j : ℝ) := by
              refine Finset.sum_congr rfl fun σ hσ ↦ ?_
              obtain ⟨hσS, hcσ⟩ := (Set.Finite.mem_toFinset _).mp hσ
              exact_mod_cast hreg j hj σ hσS hcσ
        _ = (Fj.card : ℝ) * (d j : ℝ) := by simp
    have hfj_ne : (S.faceCount j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hpos_S j (by omega)).ne'
    rw [hsum, hFj_card, mul_div_cancel_left₀ _ hfj_ne]
  intro T hTS_lt hT0
  have hTS : T ≤ S := le_of_lt hTS_lt
  have havg_T_le : ∀ j < r, avgDegree T j ≤ (d j : ℝ) := by
    intro j hj
    unfold avgDegree
    let FTj := (Set.toFinite {σ : Finset ι | σ ∈ T ∧ σ.card = j + 1}).toFinset
    have hFTj_card : FTj.card = T.faceCount j := by
      rw [PreAbstractSimplicialComplex.faceCount_def]
      have hset : {σ : Finset ι | σ ∈ T ∧ σ.card = j + 1} = (FTj : Set (Finset ι)) := by
        ext σ; simp [FTj]
      rw [hset, Set.ncard_coe_finset]
    by_cases hTj0 : T.faceCount j = 0
    · simp [hTj0]
    · have hsum_le : (∑ σ ∈ FTj, (simplexDegree T σ : ℝ)) ≤ (FTj.card : ℝ) * (d j : ℝ) := by
        calc
          (∑ σ ∈ FTj, (simplexDegree T σ : ℝ))
            ≤ ∑ _σ ∈ FTj, (d j : ℝ) := by
                refine Finset.sum_le_sum fun σ hσ ↦ ?_
                obtain ⟨hσT, hcσ⟩ := (Set.Finite.mem_toFinset _).mp hσ
                have hle := simplexDegree_mono hTS σ
                rw [hreg j hj σ (hTS hσT) hcσ] at hle
                exact Nat.cast_le.mpr hle
          _ = (FTj.card : ℝ) * (d j : ℝ) := by simp
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTj0)), ← hFTj_card, mul_comm]
      exact hsum_le
  have hex_lt : ∃ k ≤ r, T.faceCount k < S.faceCount k := by
    by_contra hall
    push Not at hall
    have heq_all : ∀ k ≤ r, T.faceCount k = S.faceCount k := by
      intro k hk
      have hle : T.faceCount k ≤ S.faceCount k := by
        rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
        exact Set.ncard_le_ncard (fun _ ⟨h1, h2⟩ ↦ ⟨hTS h1, h2⟩) (Set.toFinite _)
      exact le_antisymm hle (hall k hk)
    apply ne_of_lt hTS_lt
    ext σ
    refine ⟨fun hσ ↦ hTS hσ, fun hσS ↦ ?_⟩
    have hc_pos : 1 ≤ σ.card := Finset.card_pos.mpr (S.isRelLowerSet_faces hσS).1
    have hc_le : σ.card ≤ r + 1 := hdim σ hσS
    have heq_set : (Set.toFinite {τ : Finset ι | τ ∈ T ∧ τ.card = σ.card}).toFinset =
        (Set.toFinite {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card}).toFinset := by
      refine Finset.eq_of_subset_of_card_le
        (fun τ hτ ↦ by
          rw [Set.Finite.mem_toFinset] at hτ ⊢
          exact ⟨hTS hτ.1, hτ.2⟩) ?_
      have h1 : (Set.toFinite {τ : Finset ι | τ ∈ T ∧ τ.card = σ.card}).toFinset.card =
          T.faceCount (σ.card - 1) := by
        rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset,
          Set.Finite.coe_toFinset]
        congr 1; ext τ; simp; omega
      have h2 : (Set.toFinite {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card}).toFinset.card =
          S.faceCount (σ.card - 1) := by
        rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset,
          Set.Finite.coe_toFinset]
        congr 1; ext τ; simp; omega
      rw [h1, h2, heq_all (σ.card - 1) (by omega)]
    have hmem : σ ∈ (Set.toFinite {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card}).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨hσS, rfl⟩
    rw [← heq_set, Set.Finite.mem_toFinset] at hmem
    exact hmem.1
  have hex_strict_avg : ∃ j < r, 0 < T.faceCount j ∧ avgDegree T j < (d j : ℝ) := by
    by_cases hf0_lt : T.faceCount 0 < S.faceCount 0
    · refine ⟨0, hr, hT0, ?_⟩
      have hT0' : 0 < Set.ncard {σ : Finset ι | σ ∈ T ∧ σ.card = 1} := by
        rwa [PreAbstractSimplicialComplex.faceCount_def] at hT0
      obtain ⟨σ₀, hσ₀T, hcσ₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hT0'
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hcσ₀
      have hv₀_mem : v₀ ∈ S.vertices :=
        PreAbstractSimplicialComplex.mem_vertices_of_mem (hTS hσ₀T) (Finset.mem_singleton_self v₀)
      have hex_w : ∃ w ∈ S.vertices, ({w} : Finset ι) ∉ T := by
        by_contra hall_w
        push Not at hall_w
        have hle0 : S.faceCount 0 ≤ T.faceCount 0 := by
          rw [PreAbstractSimplicialComplex.faceCount_def,
            PreAbstractSimplicialComplex.faceCount_def]
          refine Set.ncard_le_ncard (fun σ ⟨hσS, hc1⟩ ↦ ?_) (Set.toFinite _)
          obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc1
          exact ⟨hall_w w (PreAbstractSimplicialComplex.mem_vertices_of_mem hσS
            (Finset.mem_singleton_self w)), rfl⟩
        omega
      obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := hex_w
      have hrt := (SimpleGraph.reachable_iff_reflTransGen v₀ w₀).mp
        ((PreAbstractSimplicialComplex.isConnected_iff_oneSkeleton_reachable.mp hconn).2
          v₀ hv₀_mem w₀ hw₀_mem)
      have hstep : ∀ x y : ι, Relation.ReflTransGen S.oneSkeleton.Adj x y →
          ({x} : Finset ι) ∈ T → ({y} : Finset ι) ∉ T →
          ∃ a b : ι, ({a} : Finset ι) ∈ T ∧ ({b} : Finset ι) ∉ T ∧ S.oneSkeleton.Adj a b :=
        fun _ _ hxy ↦
          hxy.rec (fun hx hnx ↦ (hnx hx).elim) fun {y z} _ hadj ih hx hnq ↦
            if hp : ({y} : Finset ι) ∈ T then ⟨y, z, hp, hnq, hadj⟩ else ih hx hp
      obtain ⟨a, b, haT, hb_not, hab⟩ := hstep v₀ w₀ hrt hσ₀T hw₀_not
      obtain ⟨hab_ne, heS⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hab
      have hdeg_lt : simplexDegree T {a} < simplexDegree S {a} := by
        rw [simplexDegree_def, simplexDegree_def]
        refine Set.ncard_lt_ncard ⟨fun τ ⟨hτT, hcτ, haτ⟩ ↦ ⟨hTS hτT, hcτ, haτ⟩, ?_⟩
          (Set.toFinite _)
        intro hsub
        have he_in : ({a, b} : Finset ι) ∈
            {τ : Finset ι | τ ∈ S ∧ τ.card = ({a} : Finset ι).card + 1 ∧ ({a} : Finset ι) ⊆ τ} :=
          ⟨heS, by rw [Finset.card_pair hab_ne, Finset.card_singleton],
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})⟩
        have heT := (hsub he_in).1
        exact hb_not ((T.isRelLowerSet_faces heT).2
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
          (Finset.singleton_nonempty b))
      rw [hreg 0 hr {a} (hTS haT) (Finset.card_singleton a)] at hdeg_lt
      unfold avgDegree
      let FT0 := (Set.toFinite {σ : Finset ι | σ ∈ T ∧ σ.card = 1}).toFinset
      have ha_FT0 : ({a} : Finset ι) ∈ FT0 := by
        rw [Set.Finite.mem_toFinset]; exact ⟨haT, Finset.card_singleton a⟩
      have hFT0_card : FT0.card = T.faceCount 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset,
          Set.Finite.coe_toFinset]
      have hsum_lt : (∑ σ ∈ FT0, (simplexDegree T σ : ℝ)) < (FT0.card : ℝ) * (d 0 : ℝ) := by
        calc
          (∑ σ ∈ FT0, (simplexDegree T σ : ℝ))
            < ∑ _σ ∈ FT0, (d 0 : ℝ) := by
                refine Finset.sum_lt_sum (fun σ hσ ↦ ?_) ⟨{a}, ha_FT0, Nat.cast_lt.mpr hdeg_lt⟩
                obtain ⟨hσT, hcσ⟩ := (Set.Finite.mem_toFinset _).mp hσ
                have hle := simplexDegree_mono hTS σ
                rw [hreg 0 hr σ (hTS hσT) hcσ] at hle
                exact Nat.cast_le.mpr hle
          _ = (FT0.card : ℝ) * (d 0 : ℝ) := by simp
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hT0), ← hFT0_card, mul_comm]
      exact hsum_lt
    · obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := hex_lt
      have hex_m : ∃ m, m ≤ r ∧ T.faceCount m < S.faceCount m := ⟨k₀, hk₀_le, hk₀_lt⟩
      set k := Nat.find hex_m with hk_def
      have hk_spec := Nat.find_spec hex_m
      rw [← hk_def] at hk_spec
      have hk_pos : 1 ≤ k := by
        by_contra h0k
        have hk0 : k = 0 := by omega
        have := hk_spec.2
        rw [hk0] at this
        omega
      let j := k - 1
      have hj_lt : j < r := by omega
      have hfj_eq : T.faceCount j = S.faceCount j := by
        have hle : T.faceCount j ≤ S.faceCount j := by
          rw [PreAbstractSimplicialComplex.faceCount_def,
            PreAbstractSimplicialComplex.faceCount_def]
          exact Set.ncard_le_ncard (fun _ ⟨h1, h2⟩ ↦ ⟨hTS h1, h2⟩) (Set.toFinite _)
        by_contra hne
        exact Nat.find_min hex_m (by omega : j < k) ⟨by omega, by omega⟩
      have hfj_pos : 0 < T.faceCount j := by rw [hfj_eq]; exact hpos_S j (by omega)
      refine ⟨j, hj_lt, hfj_pos, ?_⟩
      have h1 := avgDegree_eq T j
      have h2 := avgDegree_eq S j
      rw [havg_S j hj_lt] at h2
      rw [h1, h2, hfj_eq]
      have hfk_lt : (T.faceCount (j + 1) : ℝ) < (S.faceCount (j + 1) : ℝ) := by
        have : j + 1 = k := by omega
        rw [this]
        exact Nat.cast_lt.mpr hk_spec.2
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hfk_lt (by positivity))
        (Nat.cast_pos.mpr (hpos_S j (by omega)))
  obtain ⟨j₀, hj₀_lt, hj₀_pos, hj₀_avg_lt⟩ := hex_strict_avg
  have hprod_le_aux : ∀ (n : ℕ) (hn : n ≤ r),
      (∀ m < n, 0 < avgDegree T m) →
      (∏ m ∈ Finset.range n, avgDegree T m) ≤ ∏ m ∈ Finset.range n, avgDegree S m := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk hpos_T
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 := ih (by omega) fun m hm ↦ hpos_T m (by omega)
      have h2 : avgDegree T k ≤ avgDegree S k := by
        rw [havg_S k (by omega)]
        exact havg_T_le k (by omega)
      exact mul_le_mul h1 h2 (hpos_T k (by omega)).le
        (Finset.prod_nonneg fun m hm ↦ by
          rw [havg_S m (by have := Finset.mem_range.mp hm; omega)]
          exact Nat.cast_nonneg _)
  have hle_all : ∀ i ∈ Finset.Icc 1 r, densityInvariant S i ≤ densityInvariant T i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hTi : T.faceCount i = 0
    · simp [densityInvariant_def, hTi]
    · have hTi_pos : 0 < T.faceCount i := Nat.pos_of_ne_zero hTi
      rw [densityInvariant_eq_factorial_div_prod_avgDegree hi.1 (hpos_S i hi.2),
        densityInvariant_eq_factorial_div_prod_avgDegree hi.1 hTi_pos, EReal.coe_le_coe_iff]
      have hpos_T : ∀ m ∈ Finset.range i, 0 < avgDegree T m := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hTi' : 0 < Set.ncard {τ : Finset ι | τ ∈ T ∧ τ.card = i + 1} := by
          rwa [PreAbstractSimplicialComplex.faceCount_def] at hTi_pos
        obtain ⟨τ, hτT, hcτ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hTi'
        have hfm_pos : 0 < T.faceCount m := by
          obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := m + 1) (by omega)
          rw [PreAbstractSimplicialComplex.faceCount_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨σ, (T.isRelLowerSet_faces hτT).2 hστ (Finset.card_pos.mp (by omega)), hcσ⟩
        have hfmp1_pos : 0 < T.faceCount (m + 1) := by
          obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := m + 2) (by omega)
          rw [PreAbstractSimplicialComplex.faceCount_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨σ, (T.isRelLowerSet_faces hτT).2 hστ (Finset.card_pos.mp (by omega)), hcσ⟩
        rw [avgDegree_eq]
        exact div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hfmp1_pos))
          (Nat.cast_pos.mpr hfm_pos)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Finset.prod_pos hpos_T)
        (hprod_le_aux i hi.2 fun m hm ↦ hpos_T m (Finset.mem_range.mpr hm))
  refine ⟨hle_all, ⟨j₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  by_cases hTj0p1 : T.faceCount (j₀ + 1) = 0
  · rw [densityInvariant_def, densityInvariant_def, ite_eq_right (hpos_S (j₀ + 1) (by omega)).ne',
      hTj0p1]
    simp
  · have hTj0p1_pos : 0 < T.faceCount (j₀ + 1) := Nat.pos_of_ne_zero hTj0p1
    rw [densityInvariant_eq_factorial_div_prod_avgDegree (by omega) (hpos_S (j₀ + 1) (by omega)),
      densityInvariant_eq_factorial_div_prod_avgDegree (by omega) hTj0p1_pos, EReal.coe_lt_coe_iff]
    have hpos_T : ∀ m ∈ Finset.range (j₀ + 1), 0 < avgDegree T m := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hTj' : 0 < Set.ncard {τ : Finset ι | τ ∈ T ∧ τ.card = j₀ + 2} := by
        rwa [PreAbstractSimplicialComplex.faceCount_def] at hTj0p1_pos
      obtain ⟨τ, hτT, hcτ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hTj'
      have hfm_pos : 0 < T.faceCount m := by
        obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := m + 1) (by omega)
        rw [PreAbstractSimplicialComplex.faceCount_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨σ, (T.isRelLowerSet_faces hτT).2 hστ (Finset.card_pos.mp (by omega)), hcσ⟩
      have hfmp1_pos : 0 < T.faceCount (m + 1) := by
        obtain ⟨σ, hστ, hcσ⟩ := Finset.exists_subset_card_eq (s := τ) (n := m + 2) (by omega)
        rw [PreAbstractSimplicialComplex.faceCount_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨σ, (T.isRelLowerSet_faces hτT).2 hστ (Finset.card_pos.mp (by omega)), hcσ⟩
      rw [avgDegree_eq]
      exact div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hfmp1_pos))
        (Nat.cast_pos.mpr hfm_pos)
    have hprod_lt : (∏ m ∈ Finset.range (j₀ + 1), avgDegree T m) <
        ∏ m ∈ Finset.range (j₀ + 1), avgDegree S m := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 := hprod_le_aux j₀ (by omega) fun m hm ↦ hpos_T m (Finset.mem_range.mpr (by omega))
      have h2 : avgDegree T j₀ < avgDegree S j₀ := by
        rw [havg_S j₀ hj₀_lt]
        exact hj₀_avg_lt
      calc
        (∏ m ∈ Finset.range j₀, avgDegree T m) * avgDegree T j₀
          ≤ (∏ m ∈ Finset.range j₀, avgDegree S m) * avgDegree T j₀ :=
              mul_le_mul_of_nonneg_right h1 (hpos_T j₀ (Finset.mem_range.mpr (by omega))).le
        _ < (∏ m ∈ Finset.range j₀, avgDegree S m) * avgDegree S j₀ :=
              mul_lt_mul_of_pos_left h2
                (lt_of_lt_of_le (Finset.prod_pos fun m hm ↦
                  hpos_T m (Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))) h1)
    exact div_lt_div_of_pos_left
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos hpos_T) hprod_lt

end StrictlyBalanced

end

end Papers.arxiv_1412_5805
