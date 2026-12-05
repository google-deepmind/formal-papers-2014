module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.RelativeForest

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancedness of Closed Surfaces with Nonnegative Euler Characteristic

Formalization of Section 4, Theorem 4.4 of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015):

- **Theorem 4.4 (`closedSurface_isBalanced`)**: Every connected closed triangulated surface `S`
  with Euler characteristic `\chi(S) \ge 0` is balanced (`\tilde{\mu}(S) = \mu(S)`).

## Main declarations

- `Papers.«arxiv-1412.5805».closedSurface_isBalanced`: Theorem 4.4.
-/

open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

section SurfaceBalanced

/-! ### 1. Exterior dual graph and Euler-deficit inequality (`3(\chi(S) - \chi(T)) \le L(T)`) -/

private lemma card_triple_of_edges {ι : Type*} [DecidableEq ι] {a b : Finset ι} {u v : ι}
    (ha : a.card = 3) (hb : b.card = 3) (hab : a ≠ b) (huv : u ≠ v)
    (ha_sub : ({u, v} : Finset ι) ⊆ a) (hb_sub : ({u, v} : Finset ι) ⊆ b) :
    a ∩ b = {u, v} := by
  have hlt3 : (a ∩ b).card < 3 := by
    by_contra hge
    have e1 := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left (s₁ := a) (s₂ := b)) (by rw [ha]; omega)
    have e2 := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right (s₁ := a) (s₂ := b)) (by rw [hb]; omega)
    exact hab (e1.symm.trans e2)
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter ha_sub hb_sub)
    (by rw [Finset.card_pair huv]; omega)).symm

private lemma incidentFacets_eq_pair_of_closedSurface {ι : Type*} [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {u v : ι} (huv : u ≠ v) (hedge : ({u, v} : Finset ι) ∈ S) :
    ∃ t₁ t₂ : Finset ι, t₁ ≠ t₂ ∧ t₁ ∈ S ∧ t₂ ∈ S ∧ t₁.card = 3 ∧ t₂.card = 3 ∧
      ({u, v} : Finset ι) ⊆ t₁ ∧ ({u, v} : Finset ι) ⊆ t₂ ∧
      ∀ t : Finset ι, t ∈ S → t.card = 3 → ({u, v} : Finset ι) ⊆ t → t = t₁ ∨ t = t₂ := by
  have hinc2 : (S.toPreAbstractSimplicialComplex.incidentFacets 2 {u, v}).encard = 2 := by
    rw [← S.encard_neighbors_vertexLink_eq_incidentFacets huv]
    exact (S.isInteriorVertex_iff.mp (hS.isInteriorVertex u)).encard_neighbors_eq_two
      (S.mem_vertices_vertexLink_iff.mpr
        (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hedge⟩))
  obtain ⟨t₁, t₂, htne, hinc_eq⟩ := Set.encard_eq_two.mp hinc2
  obtain ⟨ht₁S, ht₁sub, ht₁card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
    (hinc_eq.symm ▸ Set.mem_insert t₁ {t₂})
  obtain ⟨ht₂S, ht₂sub, ht₂card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
    (hinc_eq.symm ▸ Set.mem_insert_of_mem t₁ (Set.mem_singleton t₂))
  refine ⟨t₁, t₂, htne, ht₁S, ht₂S, ht₁card, ht₂card, ht₁sub, ht₂sub, fun t htS htcard htsub ↦ ?_⟩
  have hmem : t ∈ ({t₁, t₂} : Set (Finset ι)) :=
    hinc_eq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨htS, htsub, htcard⟩
  simpa using hmem

private lemma card_vertices_finset_eq_faceCount_zero {ι : Type*} [Fintype ι]
    (T : PreAbstractSimplicialComplex ι) [DecidablePred (· ∈ T.vertices)] :
    (Finset.univ.filter fun v : ι ↦ v ∈ T.vertices).card = T.faceCount 0 := by
  classical
  let W : Finset ι := Finset.univ.filter fun v ↦ v ∈ T.vertices
  have himg : (W.image (fun v : ι ↦ ({v} : Finset ι)) : Set (Finset ι)) =
      {σ : Finset ι | σ ∈ T ∧ σ.card = 1} := by
    ext σ
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, W, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨PreAbstractSimplicialComplex.mem_vertices.mp hv, Finset.card_singleton v⟩
    · rintro ⟨hσT, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, PreAbstractSimplicialComplex.mem_vertices.mpr hσT, rfl⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, ← himg, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.singleton_injective]

private lemma card_graph_le_edgeFinset_add_comp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ G.edgeFinset.card + Fintype.card G.ConnectedComponent := by
  classical
  have hcomp_sum :
      ∑ K : G.ConnectedComponent, Fintype.card K.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have hedge_sum :
      ∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeFinset.card ≤ G.edgeFinset.card := by
    have himg : (Finset.univ.biUnion fun K : G.ConnectedComponent ↦
        K.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)) ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heK
      induction p using Sym2.ind with
      | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr
          (show G.Adj a.1 b.1 from SimpleGraph.mem_edgeFinset.mp hp)
    have hdisj : ∀ K₁ ∈ (Finset.univ : Finset G.ConnectedComponent),
        ∀ K₂ ∈ (Finset.univ : Finset G.ConnectedComponent), K₁ ≠ K₂ →
          Disjoint (K₁.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val))
            (K₂.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)) := by
      intro K₁ _ K₂ _ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h2
      induction p₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction p₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha₁ : a₁.1 ∈ (Sym2.map Subtype.val s(a₂, b₂)) := heq ▸ Sym2.mem_mk_left _ _
          simp only [Sym2.map_mk, Sym2.mem_iff] at ha₁
          rcases ha₁ with h | h
          · exact hne (((K₁.mem_supp_iff a₁.1).mp a₁.2).symm.trans
              ((K₂.mem_supp_iff a₁.1).mp (h ▸ a₂.2)))
          · exact hne (((K₁.mem_supp_iff a₁.1).mp a₁.2).symm.trans
              ((K₂.mem_supp_iff a₁.1).mp (h ▸ b₂.2)))
    calc
      ∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeFinset.card
        = ∑ K : G.ConnectedComponent,
            (K.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)).card := by
          refine Finset.sum_congr rfl fun K _ ↦ (Finset.card_image_of_injective _ ?_).symm
          exact Sym2.map.injective Subtype.val_injective
      _ = (Finset.univ.biUnion fun K : G.ConnectedComponent ↦
            K.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card himg
  have htree_sum :
      ∑ K : G.ConnectedComponent, Fintype.card K.supp ≤
        ∑ K : G.ConnectedComponent, (K.toSimpleGraph.edgeFinset.card + 1) := by
    refine Finset.sum_le_sum fun K _ ↦ ?_
    obtain ⟨TD, hTDle, hTDtree⟩ := K.connected_toSimpleGraph.exists_isTree_le
    have h1 : TD.edgeFinset.card + 1 = Fintype.card K.supp := hTDtree.card_edgeFinset
    have h2 := Finset.card_le_card (SimpleGraph.edgeFinset_mono hTDle)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hcomp_sum] at htree_sum
  exact le_trans htree_sum (Nat.add_le_add_right hedge_sum _)

private abbrev SurfaceTri {ι : Type*} (S : AbstractSimplicialComplex ι) :=
  {t : Finset ι // t ∈ S.toPreAbstractSimplicialComplex ∧ t.card = 3}

private abbrev ExteriorTri {ι : Type*}
    (S : AbstractSimplicialComplex ι) (T : PreAbstractSimplicialComplex ι) :=
  {t : SurfaceTri S // t.1 ∉ T}

private def exteriorDualGraph {ι : Type*} [DecidableEq ι]
    (S : AbstractSimplicialComplex ι) (T : PreAbstractSimplicialComplex ι)
    (T_U : SimpleGraph ι) : SimpleGraph (ExteriorTri S T) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ u v : ι, u ≠ v ∧ ¬ T_U.Adj u v ∧
    ({u, v} : Finset ι) ∉ T ∧ ({u, v} : Finset ι) ⊆ t₁.1.1 ∧ ({u, v} : Finset ι) ⊆ t₂.1.1
  symm := ⟨fun _ _ ⟨hne, u, v, huv, hTU, hnotT, h1, h2⟩ ↦
    ⟨hne.symm, u, v, huv, hTU, hnotT, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma eulerChar_sub_le_card_exteriorDualComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S.toPreAbstractSimplicialComplex)
    {T_U : SimpleGraph ι} (hTU_le : T_U ≤ S.oneSkeleton)
    {W : Finset ι} (hW : ∀ v : ι, v ∈ W ↔ v ∈ T.vertices)
    (hTU_card : T_U.edgeSet.ncard = (Finset.univ \ W).card)
    (hTU_no_WW : ∀ u v : ι, T_U.Adj u v → ¬ (u ∈ W ∧ v ∈ W)) :
    S.toPreAbstractSimplicialComplex.eulerChar - T.eulerChar ≤
      (Nat.card (exteriorDualGraph S T T_U).ConnectedComponent : ℤ) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hdimS : ∀ σ ∈ S.toPreAbstractSimplicialComplex, σ.card ≤ 3 := by
    intro σ hσ
    obtain ⟨τ, _, hστ, hcτ⟩ := hS.isSurfaceTriangulation.isPure_two.exists_coface hσ
    exact (Finset.card_le_card hστ).trans (by omega)
  have hdimT : ∀ σ ∈ T, σ.card ≤ 3 := fun σ hσ ↦ hdimS σ (hTS hσ)
  let U : Finset ι := Finset.univ \ W
  have hW_card : W.card = T.faceCount 0 := by
    have hWeq : W = Finset.univ.filter fun v ↦ v ∈ T.vertices := by ext v; simp [hW]
    rw [hWeq]
    exact card_vertices_finset_eq_faceCount_zero T
  have hf0S : S.faceCount 0 = Fintype.card ι := by
    rw [S.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card]
  have hU_card : U.card + T.faceCount 0 = S.faceCount 0 := by
    rw [← hW_card, hf0S, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  let E_S : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ S ∧ e.card = 2
  let E_T : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ T ∧ e.card = 2
  let E_out : Finset (Finset ι) := E_S \ E_T
  have hET_sub : E_T ⊆ E_S := fun e he ↦ by
    obtain ⟨_, heT, hc⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS heT, hc⟩
  have hES_card : E_S.card = S.faceCount 1 := by
    rw [S.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [E_S]
  have hET_card : E_T.card = T.faceCount 1 := by
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [E_T]
  have hEout_card : E_out.card + T.faceCount 1 = S.faceCount 1 := by
    rw [← hET_card, ← hES_card]
    exact Finset.card_sdiff_add_card_eq_card hET_sub
  let Tri_T : Finset (SurfaceTri S) := Finset.univ.filter fun t ↦ t.1 ∈ T
  have hTri_card : Fintype.card (SurfaceTri S) = S.faceCount 2 := by
    rw [S.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred,
      Nat.card_eq_fintype_card]
  have hTriT_card : Tri_T.card = T.faceCount 2 := by
    have himg : (Tri_T.image Subtype.val : Set (Finset ι)) =
        {t : Finset ι | t ∈ T ∧ t.card = 3} := by
      ext t
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Tri_T, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, haT, rfl⟩
        exact ⟨haT, a.2.2⟩
      · rintro ⟨htT, hct⟩
        exact ⟨⟨t, hTS htT, hct⟩, htT, rfl⟩
    rw [PreAbstractSimplicialComplex.faceCount_def, ← himg, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hExt_card : Fintype.card (ExteriorTri S T) + T.faceCount 2 = S.faceCount 2 := by
    have hcoe : Fintype.card (ExteriorTri S T) =
        (Finset.univ.filter fun t : SurfaceTri S ↦ t.1 ∉ T).card :=
      Fintype.card_subtype _
    have hsplit : (Finset.univ.filter fun t : SurfaceTri S ↦ t.1 ∉ T).card + Tri_T.card =
        Fintype.card (SurfaceTri S) := by
      dsimp only [Tri_T]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> omega
    omega
  let TEdges : Finset (Finset ι) := T_U.edgeFinset.image symToFin
  have hTE_sub_Eout : TEdges ⊆ E_out := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    induction p using Sym2.ind with
    | _ u v =>
      have hadjTU : T_U.Adj u v := SimpleGraph.mem_edgeFinset.mp hp
      obtain ⟨huv, hedgeS⟩ :=
        PreAbstractSimplicialComplex.oneSkeleton_adj.mp (hTU_le hadjTU)
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedgeS, Finset.card_pair huv⟩, ?_⟩
      intro hET
      obtain ⟨_, hedgeT, _⟩ := Finset.mem_filter.mp hET
      have huW : u ∈ W := (hW u).mpr
        (PreAbstractSimplicialComplex.mem_vertices_of_mem hedgeT (Finset.mem_insert_self u {v}))
      have hvW : v ∈ W := (hW v).mpr
        (PreAbstractSimplicialComplex.mem_vertices_of_mem hedgeT
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      exact hTU_no_WW u v hadjTU ⟨huW, hvW⟩
  have hTE_card : TEdges.card = U.card := by
    have hTU_fin : T_U.edgeFinset.card = U.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      exact hTU_card
    rw [← hTU_fin]
    exact Finset.card_image_of_injective _ symToFin_injective
  let phi : Sym2 (ExteriorTri S T) → Finset ι :=
    Sym2.lift ⟨fun t₁ t₂ ↦ t₁.1.1 ∩ t₂.1.1, fun _ _ ↦ Finset.inter_comm _ _⟩
  have hD_le_Eout : (exteriorDualGraph S T T_U).edgeFinset.card ≤ (E_out \ TEdges).card := by
    refine Finset.card_le_card_of_injOn phi (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · induction e using Sym2.ind with
      | _ t₁ t₂ =>
        obtain ⟨hne, u, v, huv, hnotTU, hnotT, h1, h2⟩ := SimpleGraph.mem_edgeFinset.mp he
        have hint := card_triple_of_edges t₁.1.2.2 t₂.1.2.2
          (fun h ↦ hne (Subtype.ext (Subtype.ext h))) huv h1 h2
        change phi s(t₁, t₂) ∈ E_out \ TEdges
        rw [Finset.mem_sdiff]
        simp only [phi, Sym2.lift_mk, hint]
        have hedgeS : ({u, v} : Finset ι) ∈ S :=
          (S.isRelLowerSet_faces t₁.1.2.1).2 h1 (Finset.insert_nonempty u {v})
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hedgeS, Finset.card_pair huv⟩,
          fun hET ↦ hnotT (Finset.mem_filter.mp hET).2.1⟩, fun hmem ↦ ?_⟩
        obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hmem
        induction p using Sym2.ind with
        | _ x y =>
          have hTxy : T_U.Adj x y := SimpleGraph.mem_edgeFinset.mp hp
          simp only [symToFin_mk] at hpq
          have hx : x ∈ ({u, v} : Finset ι) := hpq ▸ by simp
          have hy : y ∈ ({u, v} : Finset ι) := hpq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact T_U.loopless.irrefl _ hTxy
          · exact hnotTU hTxy
          · exact hnotTU hTxy.symm
          · exact T_U.loopless.irrefl _ hTxy
    · induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne1, u, v, huv, -, -, ha1, hb1⟩ := SimpleGraph.mem_edgeFinset.mp he₁
          obtain ⟨hne2, -, -, -, -, -, -, -⟩ := SimpleGraph.mem_edgeFinset.mp he₂
          have h1 := card_triple_of_edges a₁.1.2.2 b₁.1.2.2
            (fun h ↦ hne1 (Subtype.ext (Subtype.ext h))) huv ha1 hb1
          simp only [phi, Sym2.lift_mk, h1] at heq
          have hedgeS : ({u, v} : Finset ι) ∈ S :=
            (S.isRelLowerSet_faces a₁.1.2.1).2 ha1 (Finset.insert_nonempty u {v})
          obtain ⟨τ₁, τ₂, hτne, _, _, _, _, _, _, hall⟩ :=
            incidentFacets_eq_pair_of_closedSurface hS huv hedgeS
          have hpair1 := hall a₁.1.1 a₁.1.2.1 a₁.1.2.2 ha1
          have hpair2 := hall b₁.1.1 b₁.1.2.1 b₁.1.2.2 hb1
          have hpair3 := hall a₂.1.1 a₂.1.2.1 a₂.1.2.2 (heq ▸ Finset.inter_subset_left)
          have hpair4 := hall b₂.1.1 b₂.1.2.1 b₂.1.2.2 (heq ▸ Finset.inter_subset_right)
          have hne_val1 : a₁.1.1 ≠ b₁.1.1 := fun h ↦ hne1 (Subtype.ext (Subtype.ext h))
          have hne_val2 : a₂.1.1 ≠ b₂.1.1 := fun h ↦ hne2 (Subtype.ext (Subtype.ext h))
          rcases hpair1 with h1' | h1' <;> rcases hpair2 with h2' | h2' <;>
            rcases hpair3 with h3' | h3' <;> rcases hpair4 with h4' | h4' <;>
            first
            | exact absurd (h1'.trans h2'.symm) hne_val1
            | exact absurd (h3'.trans h4'.symm) hne_val2
            | rw [Subtype.ext (Subtype.ext (h3'.trans h1'.symm)),
                Subtype.ext (Subtype.ext (h4'.trans h2'.symm))]
            | (rw [Subtype.ext (Subtype.ext (h3'.trans h2'.symm)),
                Subtype.ext (Subtype.ext (h4'.trans h1'.symm)), Sym2.eq_swap])
  have hExt_le_comp := card_graph_le_edgeFinset_add_comp (exteriorDualGraph S T T_U)
  have heuler_S : S.toPreAbstractSimplicialComplex.eulerChar =
      (S.faceCount 0 : ℤ) - (S.faceCount 1 : ℤ) + (S.faceCount 2 : ℤ) := by
    rw [← S.eulerChar_def, hS.isSurfaceTriangulation.eulerChar_eq]
  have heuler_T : T.eulerChar =
      (T.faceCount 0 : ℤ) - (T.faceCount 1 : ℤ) + (T.faceCount 2 : ℤ) := by
    rw [T.eulerChar_eq_sum_faceCount (Set.toFinite _) hdimT,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hsdiff_Eout := Finset.card_sdiff_of_subset hTE_sub_Eout
  have hTE_le_Eout := Finset.card_le_card hTE_sub_Eout
  dsimp only [U] at hU_card hTE_card
  omega

private noncomputable def exteriorCompDeficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : AbstractSimplicialComplex ι) (T : PreAbstractSimplicialComplex ι)
    (T_U : SimpleGraph ι) (K : (exteriorDualGraph S T T_U).ConnectedComponent) : ℕ :=
  ∑ e ∈ (Set.toFinite {e : Finset ι | e ∈ T ∧ e.card = 2}).toFinset,
    {t : ExteriorTri S T | t ∈ K.supp ∧ e ⊆ t.1.1}.ncard

private lemma exteriorCompDeficit_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : AbstractSimplicialComplex ι) (T : PreAbstractSimplicialComplex ι)
    (T_U : SimpleGraph ι) (K : (exteriorDualGraph S T T_U).ConnectedComponent)
    [DecidablePred fun e : Finset ι ↦ e ∈ T ∧ e.card = 2]
    [Fintype (ExteriorTri S T)] [DecidablePred fun t : ExteriorTri S T ↦ t ∈ K.supp] :
    exteriorCompDeficit S T T_U K =
      ∑ e ∈ Finset.univ.filter (fun e : Finset ι ↦ e ∈ T ∧ e.card = 2),
        (Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧ e ⊆ t.1.1).card := by
  unfold exteriorCompDeficit
  have hE : (Set.toFinite {e : Finset ι | e ∈ T ∧ e.card = 2}).toFinset =
      Finset.univ.filter (fun e : Finset ι ↦ e ∈ T ∧ e.card = 2) := by
    ext e; simp
  rw [hE]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have ht : {t : ExteriorTri S T | t ∈ K.supp ∧ e ⊆ t.1.1} =
      ((Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧ e ⊆ t.1.1) :
        Set (ExteriorTri S T)) := by
    ext t; simp
  rw [ht, Set.ncard_coe_finset]

private lemma edgeDegreeDeficit_eq_sum_exteriorCompDeficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S.toPreAbstractSimplicialComplex)
    (T_U : SimpleGraph ι) [Fintype (exteriorDualGraph S T T_U).ConnectedComponent] :
    edgeDegreeDeficit T =
      ∑ K : (exteriorDualGraph S T T_U).ConnectedComponent,
        (exteriorCompDeficit S T T_U K : ℤ) := by
  classical
  let E_T : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ T ∧ e.card = 2
  have hEF1 : (Set.toFinite {e : Finset ι | e ∈ T ∧ e.card = 2}).toFinset = E_T := by
    ext e; simp [E_T]
  have hdeg_split : ∀ e ∈ E_T,
      2 - (simplexDegree T e : ℤ) =
        ((Finset.univ.filter fun t : ExteriorTri S T ↦ e ⊆ t.1.1).card : ℤ) := by
    intro e he
    obtain ⟨_, heT, hce⟩ := Finset.mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hce
    obtain ⟨τ₁, τ₂, hτne, hτ₁S, hτ₂S, hτ₁c, hτ₂c, hτ₁sub, hτ₂sub, hall⟩ :=
      incidentFacets_eq_pair_of_closedSurface hS huv (hTS heT)
    let a₁ : SurfaceTri S := ⟨τ₁, hτ₁S, hτ₁c⟩
    let a₂ : SurfaceTri S := ⟨τ₂, hτ₂S, hτ₂c⟩
    have hane : a₁ ≠ a₂ := fun h ↦ hτne (congrArg Subtype.val h)
    have hsetT : {τ : Finset ι | τ ∈ T ∧ τ.card = ({u, v} : Finset ι).card + 1 ∧
        ({u, v} : Finset ι) ⊆ τ} =
        ((({a₁, a₂} : Finset (SurfaceTri S)).filter fun t ↦ t.1 ∈ T).image Subtype.val :
          Set (Finset ι)) := by
      ext τ
      simp only [Finset.card_pair huv, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hτT, hcτ, hsub⟩
        rcases hall τ (hTS hτT) (by omega) hsub with rfl | rfl
        · exact ⟨a₁, ⟨Or.inl rfl, hτT⟩, rfl⟩
        · exact ⟨a₂, ⟨Or.inr rfl, hτT⟩, rfl⟩
      · rintro ⟨t, ⟨ht12, htT⟩, rfl⟩
        rcases ht12 with rfl | rfl
        · exact ⟨htT, by omega, hτ₁sub⟩
        · exact ⟨htT, by omega, hτ₂sub⟩
    have hdeg_card : simplexDegree T {u, v} =
        (({a₁, a₂} : Finset (SurfaceTri S)).filter fun t ↦ t.1 ∈ T).card := by
      rw [simplexDegree_def, hsetT, Set.ncard_coe_finset,
        Finset.card_image_of_injective _ Subtype.val_injective]
    let outPair : Finset (SurfaceTri S) :=
      ({a₁, a₂} : Finset (SurfaceTri S)).filter fun t ↦ t.1 ∉ T
    let emb : {x : SurfaceTri S // x ∈ outPair} ↪ ExteriorTri S T :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (fun z : ExteriorTri S T ↦ z.1) h)⟩
    have hout_fil : (Finset.univ.filter fun t : ExteriorTri S T ↦ ({u, v} : Finset ι) ⊆ t.1.1) =
        outPair.attach.map emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hsub ↦ ?_, ?_⟩
      · have ht_not : t.1.1 ∉ T := t.2
        rcases hall t.1.1 t.1.2.1 t.1.2.2 hsub with h | h
        · have ha1 : t.1 = a₁ := Subtype.ext h
          have hm1 : a₁ ∈ outPair :=
            Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ha1 ▸ ht_not⟩
          exact ⟨⟨a₁, hm1⟩, Finset.mem_attach _ _, Subtype.ext ha1.symm⟩
        · have ha2 : t.1 = a₂ := Subtype.ext h
          have hm2 : a₂ ∈ outPair := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ha2 ▸ ht_not⟩
          exact ⟨⟨a₂, hm2⟩, Finset.mem_attach _ _, Subtype.ext ha2.symm⟩
      · rintro ⟨a, _, rfl⟩
        have ha12 := (Finset.mem_filter.mp a.2).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha12
        change ({u, v} : Finset ι) ⊆ a.1.1
        rcases ha12 with h | h
        · rw [h]
          exact hτ₁sub
        · rw [h]
          exact hτ₂sub
    rw [hdeg_card, hout_fil, Finset.card_map, Finset.card_attach]
    have hsplit : (({a₁, a₂} : Finset (SurfaceTri S)).filter fun t ↦ t.1 ∈ T).card +
        outPair.card = ({a₁, a₂} : Finset (SurfaceTri S)).card := by
      dsimp only [outPair]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
        Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> omega
    rw [Finset.card_pair hane] at hsplit
    omega
  rw [edgeDegreeDeficit_def, hEF1]
  have hsum_cast : (∑ e ∈ E_T, (2 - (simplexDegree T e : ℤ))) =
      ((∑ e ∈ E_T,
        (Finset.univ.filter fun t : ExteriorTri S T ↦ e ⊆ t.1.1).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl hdeg_split
  rw [hsum_cast]
  simp only [exteriorCompDeficit_eq_sum]
  rw [← Nat.cast_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hpart : (Finset.univ.filter fun t : ExteriorTri S T ↦ e ⊆ t.1.1) =
      Finset.univ.biUnion fun K : (exteriorDualGraph S T T_U).ConnectedComponent ↦
        Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧ e ⊆ t.1.1 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨(exteriorDualGraph S T T_U).connectedComponentMk t, rfl, h⟩,
      fun ⟨_, _, h⟩ ↦ h⟩
  rw [hpart, Finset.card_biUnion]
  intro K₁ _ K₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro t h1 h2
  have h1' := (Finset.mem_filter.mp h1).2.1
  have h2' := (Finset.mem_filter.mp h2).2.1
  exact hne (((K₁.mem_supp_iff t).mp h1').symm.trans ((K₂.mem_supp_iff t).mp h2'))

private lemma three_le_exteriorCompDeficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S.toPreAbstractSimplicialComplex)
    {T_U : SimpleGraph ι} [Fintype (exteriorDualGraph S T T_U).ConnectedComponent]
    (hTU_acyc : T_U.IsAcyclic) {W : Finset ι} (hW : ∀ v : ι, v ∈ W ↔ v ∈ T.vertices)
    (hTU_W : ∀ u v : ι, T_U.Reachable u v → u ∈ W → v ∈ W → u = v)
    (hnontriv : ¬ (T.faceCount 2 = 0 ∧
      Fintype.card (exteriorDualGraph S T T_U).ConnectedComponent ≤ 1))
    (K : (exteriorDualGraph S T T_U).ConnectedComponent) :
    3 ≤ exteriorCompDeficit S T T_U K := by
  classical
  let E_S : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ S ∧ e.card = 2
  let E_T : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ T ∧ e.card = 2
  obtain ⟨t₀, ht₀K⟩ := K.nonempty_supp
  let K_tri : Set (SurfaceTri S) :=
    {t : SurfaceTri S | ∃ h : t.1 ∉ T, (⟨t, h⟩ : ExteriorTri S T) ∈ K.supp}
  have ht₀_in : t₀.1 ∈ K_tri := ⟨t₀.2, ht₀K⟩
  have hex_outside : ∃ t₁ : SurfaceTri S, t₁ ∉ K_tri := by
    by_cases hT2 : T.faceCount 2 = 0
    · have h2 : 2 ≤ Fintype.card (exteriorDualGraph S T T_U).ConnectedComponent := by
        have := hnontriv; omega
      obtain ⟨K', hKne⟩ := Fintype.exists_ne_of_one_lt_card h2 K
      obtain ⟨t₁', ht₁'K'⟩ := K'.nonempty_supp
      refine ⟨t₁'.1, fun ⟨h1, h2'⟩ ↦ hKne ?_⟩
      have heq : (⟨t₁'.1, h1⟩ : ExteriorTri S T) = t₁' := Subtype.ext rfl
      rw [heq] at h2'
      exact ((K'.mem_supp_iff t₁').mp ht₁'K').symm.trans ((K.mem_supp_iff t₁').mp h2')
    · have hT2_ne : {t : Finset ι | t ∈ T ∧ t.card = 3}.ncard ≠ 0 := by
        rw [← PreAbstractSimplicialComplex.faceCount_def]; exact hT2
      obtain ⟨τ, hτT, hcτ⟩ := Set.nonempty_of_ncard_ne_zero hT2_ne
      exact ⟨⟨τ, hTS hτT, hcτ⟩, fun ⟨h1, _⟩ ↦ h1 hτT⟩
  obtain ⟨t₁, ht₁_out⟩ := hex_outside
  let B_K : SimpleGraph ι :=
    { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Finset ι) ∈ E_S ∧
        Odd ((Finset.univ.filter fun t : ExteriorTri S T ↦
          t ∈ K.supp ∧ ({u, v} : Finset ι) ⊆ t.1.1).card)
      symm := ⟨fun u v ⟨huv, he, hodd⟩ ↦ ⟨huv.symm, by rwa [Finset.pair_comm],
        by simpa [Finset.pair_comm] using hodd⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hBK_ne : ∃ u v, B_K.Adj u v := by
    have hrt := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
      (S.isPseudomanifold_iff.mp hS.isSurfaceTriangulation.isPseudomanifold_two)).2 t₀.1 t₁
    have hstep : ∀ x y : SurfaceTri S, Relation.ReflTransGen
        (fun τ₁ τ₂ : SurfaceTri S ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1) x y →
        x ∈ K_tri → y ∉ K_tri → ∃ a b : SurfaceTri S, a ∈ K_tri ∧ b ∉ K_tri ∧
          PreAbstractSimplicialComplex.RidgeAdjacent 2 a.1 b.1 := fun _ _ hxy ↦
      hxy.rec (fun hx hnx ↦ (hnx hx).elim) fun _ hpq ih hx hnq ↦
        if hp : _ ∈ K_tri then ⟨_, _, hp, hnq, hpq⟩ else ih hx hp
    obtain ⟨a, b, haK, hbK, hr⟩ := hstep t₀.1 t₁ hrt ht₀_in ht₁_out
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp
      (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hr).2
    have hauv : ({u, v} : Finset ι) ⊆ a.1 := huv_eq ▸ Finset.inter_subset_left
    have hbuv : ({u, v} : Finset ι) ⊆ b.1 := huv_eq ▸ Finset.inter_subset_right
    have hedgeS : ({u, v} : Finset ι) ∈ S :=
      (S.isRelLowerSet_faces a.2.1).2 hauv (Finset.insert_nonempty u {v})
    obtain ⟨τ₁, τ₂, hτne, _, _, _, _, _, _, hall⟩ :=
      incidentFacets_eq_pair_of_closedSurface hS huv hedgeS
    have hne_ab : a.1 ≠ b.1 := fun h ↦ hbK (Subtype.ext h ▸ haK)
    have hfil1 : (Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧
        ({u, v} : Finset ι) ⊆ t.1.1).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨ha_out, ha_supp⟩ := haK
      refine ⟨⟨a, ha_out⟩, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨ht_supp, htsub⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hne_tb : t.1.1 ≠ b.1 := by
          intro htb
          by_cases hbT : b.1 ∈ T
          · exact t.2 (htb ▸ hbT)
          · have hb_eq : (⟨b, hbT⟩ : ExteriorTri S T) = t := Subtype.ext (Subtype.ext htb.symm)
            exact hbK ⟨hbT, hb_eq ▸ ht_supp⟩
        rcases hall t.1.1 t.1.2.1 t.1.2.2 htsub with ht1 | ht2 <;>
          rcases hall a.1 a.2.1 a.2.2 hauv with ha1 | ha2 <;>
          rcases hall b.1 b.2.1 b.2.2 hbuv with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hne_ab
        · exact Subtype.ext (Subtype.ext (ht1.trans ha1.symm))
        · exact absurd (ht1.trans hb1.symm) hne_tb
        · exact absurd (ha2.trans hb2.symm) hne_ab
        · exact absurd (ha1.trans hb1.symm) hne_ab
        · exact absurd (ht2.trans hb2.symm) hne_tb
        · exact Subtype.ext (Subtype.ext (ht2.trans ha2.symm))
        · exact absurd (ha2.trans hb2.symm) hne_ab
      · subst h
        exact ⟨ha_supp, hauv⟩
    refine ⟨u, v, huv,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedgeS, Finset.card_pair huv⟩, ?_⟩
    rw [hfil1]
    exact odd_one
  have hBK_even : ∀ v : ι, Even (B_K.degree v) := by
    intro v
    let Kfin : Finset (ExteriorTri S T) := Finset.univ.filter fun t ↦ t ∈ K.supp
    let N : Finset ι := Finset.univ.filter (S.oneSkeleton.Adj v)
    have hdouble : ∑ t ∈ Kfin.filter (fun t ↦ v ∈ t.1.1), 2 =
        ∑ u ∈ N, (Kfin.filter fun t ↦ ({v, u} : Finset ι) ⊆ t.1.1).card := by
      trans ∑ t ∈ Kfin.filter (fun t ↦ v ∈ t.1.1),
          ∑ u ∈ N, if ({v, u} : Finset ι) ⊆ t.1.1 then 1 else 0
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hv : v ∈ t.1.1 := (Finset.mem_filter.mp ht).2
        rw [← Finset.card_filter]
        have heq : N.filter (fun u ↦ ({v, u} : Finset ι) ⊆ t.1.1) = t.1.1.erase v := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, N,
            Finset.insert_subset_iff, Finset.singleton_subset_iff]
          refine ⟨fun ⟨⟨hvu, _⟩, _, hut⟩ ↦ ⟨hvu.symm, hut⟩, fun ⟨huv, hut⟩ ↦ ⟨?_, hv, hut⟩⟩
          exact PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
            ⟨huv.symm, (S.isRelLowerSet_faces t.1.2.1).2
              (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hut⟩)
              (Finset.insert_nonempty v {u})⟩
        rw [heq, Finset.card_erase_of_mem hv, t.1.2.2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1; ext t
        simp [Finset.insert_subset_iff]; tauto
    have hterm : ∀ u ∈ N,
        (Kfin.filter fun t ↦ ({v, u} : Finset ι) ⊆ t.1.1).card % 2 =
          if B_K.Adj v u then 1 else 0 := by
      intro u hu
      obtain ⟨hvu, hedgeS⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp
        (Finset.mem_filter.mp hu).2
      have heS : ({v, u} : Finset ι) ∈ E_S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedgeS, Finset.card_pair hvu⟩
      have hfil_eq : Kfin.filter (fun t ↦ ({v, u} : Finset ι) ⊆ t.1.1) =
          Finset.univ.filter fun t : ExteriorTri S T ↦
            t ∈ K.supp ∧ ({v, u} : Finset ι) ⊆ t.1.1 := by
        ext t; simp [Kfin]
      rw [hfil_eq]
      by_cases hodd : Odd ((Finset.univ.filter fun t : ExteriorTri S T ↦
          t ∈ K.supp ∧ ({v, u} : Finset ι) ⊆ t.1.1).card)
      · have hadj : B_K.Adj v u := ⟨hvu, heS, hodd⟩
        simp only [hadj, ↓reduceIte]
        exact Nat.odd_iff.mp hodd
      · have hnot : ¬ B_K.Adj v u := fun h ↦ hodd h.2.2
        simp only [hnot, ↓reduceIte]
        exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
    have hdeg_eq : B_K.degree v = ∑ u ∈ N, if B_K.Adj v u then 1 else 0 := by
      rw [← Finset.card_filter, SimpleGraph.degree]
      congr 1; ext u
      simp only [B_K.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, N]
      refine ⟨fun hBK ↦ ⟨?_, hBK⟩, And.right⟩
      obtain ⟨hvu, heS, _⟩ := hBK
      exact PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
        ⟨hvu, (Finset.mem_filter.mp heS).2.1⟩
    exact Nat.even_iff.mpr (by
      rw [hdeg_eq, ← Finset.sum_congr rfl hterm, ← Finset.sum_nat_mod, ← hdouble,
        Finset.sum_const, smul_eq_mul]
      omega)
  have hBout_edgeT : ∀ u v : ι, B_K.Adj u v → ¬ T_U.Adj u v → ({u, v} : Finset ι) ∈ T := by
    intro u v ⟨huv, heS, hodd⟩ hnotTU
    have hedgeS : ({u, v} : Finset ι) ∈ S := (Finset.mem_filter.mp heS).2.1
    obtain ⟨τ₁, τ₂, hτne, hτ₁S, hτ₂S, hτ₁c, hτ₂c, hτ₁sub, hτ₂sub, hall⟩ :=
      incidentFacets_eq_pair_of_closedSurface hS huv hedgeS
    have hodd_pos : 0 < (Finset.univ.filter fun t : ExteriorTri S T ↦
        t ∈ K.supp ∧ ({u, v} : Finset ι) ⊆ t.1.1).card :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hodd
        exact Nat.not_odd_iff_even.mpr Even.zero hodd
    obtain ⟨t_in, ht_in_mem⟩ := Finset.card_pos.mp hodd_pos
    obtain ⟨ht_in_supp, ht_in_sub⟩ := (Finset.mem_filter.mp ht_in_mem).2
    by_contra hnotT
    let a₁ : SurfaceTri S := ⟨τ₁, hτ₁S, hτ₁c⟩
    let a₂ : SurfaceTri S := ⟨τ₂, hτ₂S, hτ₂c⟩
    have ha₁_out : a₁.1 ∉ T := fun hT ↦
      hnotT ((T.isRelLowerSet_faces hT).2 hτ₁sub (Finset.insert_nonempty u {v}))
    have ha₂_out : a₂.1 ∉ T := fun hT ↦
      hnotT ((T.isRelLowerSet_faces hT).2 hτ₂sub (Finset.insert_nonempty u {v}))
    let x₁ : ExteriorTri S T := ⟨a₁, ha₁_out⟩
    let x₂ : ExteriorTri S T := ⟨a₂, ha₂_out⟩
    have hxne : x₁ ≠ x₂ := fun h ↦ hτne (congrArg (fun x : ExteriorTri S T ↦ x.1.1) h)
    have hD_adj : (exteriorDualGraph S T T_U).Adj x₁ x₂ :=
      ⟨hxne, u, v, huv, hnotTU, hnotT, hτ₁sub, hτ₂sub⟩
    have hx_pair : t_in = x₁ ∨ t_in = x₂ := by
      rcases hall t_in.1.1 t_in.1.2.1 t_in.1.2.2 ht_in_sub with h | h
      · exact Or.inl (Subtype.ext (Subtype.ext h))
      · exact Or.inr (Subtype.ext (Subtype.ext h))
    have hboth : x₁ ∈ K.supp ∧ x₂ ∈ K.supp := by
      rcases hx_pair with rfl | rfl
      · exact ⟨ht_in_supp, (K.mem_supp_iff x₂).mpr
          ((SimpleGraph.ConnectedComponent.sound hD_adj.reachable).symm.trans
            ((K.mem_supp_iff x₁).mp ht_in_supp))⟩
      · exact ⟨(K.mem_supp_iff x₁).mpr
          ((SimpleGraph.ConnectedComponent.sound hD_adj.reachable).trans
            ((K.mem_supp_iff x₂).mp ht_in_supp)), ht_in_supp⟩
    have hfil_pair : (Finset.univ.filter fun t : ExteriorTri S T ↦
        t ∈ K.supp ∧ ({u, v} : Finset ι) ⊆ t.1.1) = {x₁, x₂} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hall t.1.1 t.1.2.1 t.1.2.2 hsub with h | h
        · exact Or.inl (Subtype.ext (Subtype.ext h))
        · exact Or.inr (Subtype.ext (Subtype.ext h))
      · rcases h with rfl | rfl
        · exact ⟨hboth.1, hτ₁sub⟩
        · exact ⟨hboth.2, hτ₂sub⟩
    rw [hfil_pair, Finset.card_pair hxne] at hodd
    exact Nat.not_odd_iff_even.mpr (even_two_mul 1) hodd
  have hBout_W : ∀ u v : ι, B_K.Adj u v → ¬ T_U.Adj u v → u ∈ W ∧ v ∈ W := by
    intro u v hadj hnotTU
    have hedgeT := hBout_edgeT u v hadj hnotTU
    exact ⟨(hW u).mpr (PreAbstractSimplicialComplex.mem_vertices_of_mem hedgeT (by simp)),
      (hW v).mpr (PreAbstractSimplicialComplex.mem_vertices_of_mem hedgeT (by simp))⟩
  have h3_card := even_degree_sdiff_acyclic_card_ge_three
    hBK_ne hBK_even hTU_acyc hTU_W hBout_W
  have hinj : (B_K.edgeFinset \ T_U.edgeFinset).card ≤
      (E_T.filter fun e ↦ 1 ≤ (Finset.univ.filter fun t : ExteriorTri S T ↦
        t ∈ K.supp ∧ e ⊆ t.1.1).card).card := by
    refine Finset.card_le_card_of_injOn symToFin (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ symToFin_injective heq)
    induction p using Sym2.ind with
    | _ u v =>
      obtain ⟨hBKp, hnotTUp⟩ := Finset.mem_sdiff.mp hp
      rw [SimpleGraph.mem_edgeFinset] at hBKp hnotTUp
      have hedgeT := hBout_edgeT u v hBKp hnotTUp
      obtain ⟨huv, _, hodd⟩ := hBKp
      have hodd_pos : 0 < (Finset.univ.filter fun t : ExteriorTri S T ↦
          t ∈ K.supp ∧ ({u, v} : Finset ι) ⊆ t.1.1).card :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0] at hodd
          exact Nat.not_odd_iff_even.mpr Even.zero hodd
      change ({u, v} : Finset ι) ∈ E_T.filter fun e ↦
        1 ≤ (Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧ e ⊆ t.1.1).card
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hedgeT, Finset.card_pair huv⟩, hodd_pos⟩
  have hBout_le_L : (B_K.edgeFinset \ T_U.edgeFinset).card ≤ exteriorCompDeficit S T T_U K := by
    calc
      (B_K.edgeFinset \ T_U.edgeFinset).card
        ≤ (E_T.filter fun e ↦ 1 ≤ (Finset.univ.filter fun t : ExteriorTri S T ↦
            t ∈ K.supp ∧ e ⊆ t.1.1).card).card := hinj
      _ = ∑ e ∈ E_T.filter (fun e ↦ 1 ≤ (Finset.univ.filter fun t : ExteriorTri S T ↦
            t ∈ K.supp ∧ e ⊆ t.1.1).card), 1 := by simp
      _ ≤ ∑ e ∈ E_T.filter (fun e ↦ 1 ≤ (Finset.univ.filter fun t : ExteriorTri S T ↦
            t ∈ K.supp ∧ e ⊆ t.1.1).card),
            (Finset.univ.filter fun t : ExteriorTri S T ↦ t ∈ K.supp ∧ e ⊆ t.1.1).card :=
          Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2
      _ ≤ ∑ e ∈ E_T, (Finset.univ.filter fun t : ExteriorTri S T ↦
            t ∈ K.supp ∧ e ⊆ t.1.1).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = exteriorCompDeficit S T T_U K := (exteriorCompDeficit_eq_sum S T T_U K).symm
  exact le_trans h3_card hBout_le_L

private lemma three_mul_eulerChar_sub_le_edgeDegreeDeficit {ι : Type*} [Finite ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S.toPreAbstractSimplicialComplex)
    (hT0 : 0 < T.faceCount 0) (hT1 : 2 ≤ T.faceCount 1) :
    3 * (S.toPreAbstractSimplicialComplex.eulerChar - T.eulerChar) ≤ edgeDegreeDeficit T ∧
      0 ≤ edgeDegreeDeficit T := by
  classical
  let _ := Fintype.ofFinite ι
  let W : Finset ι := Finset.univ.filter fun v ↦ v ∈ T.vertices
  have hW_mem : ∀ v : ι, v ∈ W ↔ v ∈ T.vertices := fun v ↦ by simp [W]
  have hW_card : W.card = T.faceCount 0 := card_vertices_finset_eq_faceCount_zero T
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T_U, hTU_le, hTU_acyc, hTU_W, hTU_card, hTU_no_WW⟩ :=
    exists_relative_spanning_forest hS W hW_ne
  have heuler_comp :=
    eulerChar_sub_le_card_exteriorDualComponent hS hTS hTU_le hW_mem hTU_card hTU_no_WW
  rw [Nat.card_eq_fintype_card] at heuler_comp
  have hL_sum := edgeDegreeDeficit_eq_sum_exteriorCompDeficit hS hTS T_U
  have hL_nonneg : 0 ≤ edgeDegreeDeficit T := by
    rw [hL_sum]
    exact Finset.sum_nonneg fun K _ ↦ Nat.cast_nonneg _
  have h3comp : 3 * (Fintype.card (exteriorDualGraph S T T_U).ConnectedComponent : ℤ) ≤
      edgeDegreeDeficit T := by
    by_cases htriv : T.faceCount 2 = 0 ∧
        Fintype.card (exteriorDualGraph S T T_U).ConnectedComponent ≤ 1
    · rw [edgeDegreeDeficit_eq_two_mul_sub_three_mul, htriv.1]
      omega
    · rw [hL_sum]
      calc
        3 * (Fintype.card (exteriorDualGraph S T T_U).ConnectedComponent : ℤ)
          = ∑ _K : (exteriorDualGraph S T T_U).ConnectedComponent, (3 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ K : (exteriorDualGraph S T T_U).ConnectedComponent,
              (exteriorCompDeficit S T T_U K : ℤ) :=
            Finset.sum_le_sum fun K _ ↦
              Int.ofNat_le.mpr
                (three_le_exteriorCompDeficit hS hTS hTU_acyc hW_mem hTU_W htriv K)
  exact ⟨by omega, hL_nonneg⟩

/-! ### 2. Theorem 4.4: Closed surfaces with `\chi(S) \ge 0` are balanced -/

/-- **Theorem 4.4**: Every connected closed triangulated surface `S` with nonnegative
Euler characteristic (`\chi(S) \ge 0`) is balanced. -/
theorem closedSurface_isBalanced {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) (hchi : 0 ≤ S.eulerChar) :
    IsBalanced 2 S.toPreAbstractSimplicialComplex := by
  have _ : Finite ι := hS.isSurfaceTriangulation.finite
  let _ := Fintype.ofFinite ι
  classical
  let _ := Classical.decEq ι
  have hS0_pos : 0 < S.toPreAbstractSimplicialComplex.faceCount 0 := by
    rw [S.toPreAbstractSimplicialComplex_faceCount, S.faceCount_zero_eq_natCard]
    have h4 := hS.four_le_natCard
    omega
  rw [isBalanced_iff_forall_densityInvariant_le hS0_pos]
  intro T hTS hT0 i hi
  rw [Finset.mem_Icc] at hi
  by_cases hTi_zero : T.faceCount i = 0
  · simp [densityInvariant_def, hTi_zero]
  · have hTi_pos : 0 < T.faceCount i := Nat.pos_of_ne_zero hTi_zero
    obtain ⟨T', hT'T, hT'0, hT'i, hT'conn, hT'le⟩ :=
      exists_connected_subcomplex_densityInvariant_le hi.1 hTi_pos
    refine le_trans ?_ hT'le
    have hT'S : T' ≤ S.toPreAbstractSimplicialComplex := le_trans hT'T hTS
    by_cases hT'1_le : T'.faceCount 1 ≤ 1
    · have hi1 : i = 1 := by
        by_contra hne
        have hi2 : i = 2 := by omega
        subst hi2
        have hT'2 := faceCount_two_eq_zero_of_faceCount_one_le_one hT'1_le
        omega
      subst hi1
      have hT'1_eq : T'.faceCount 1 = 1 := by omega
      exact densityInvariant_one_le_of_faceCount_one_eq_one hS hT'conn hT'1_eq
    · have hT'1_ge : 2 ≤ T'.faceCount 1 := by omega
      obtain ⟨hL_bound, hL_nonneg⟩ :=
        three_mul_eulerChar_sub_le_edgeDegreeDeficit hS hT'S hT'0 hT'1_ge
      have hdimS : ∀ σ ∈ S.toPreAbstractSimplicialComplex, σ.card ≤ 3 := by
        intro σ hσ
        obtain ⟨τ, _, hστ, hcτ⟩ := hS.isSurfaceTriangulation.isPure_two.exists_coface hσ
        exact (Finset.card_le_card hστ).trans (by omega)
      have hdimT' : ∀ σ ∈ T', σ.card ≤ 3 := fun σ hσ ↦ hdimS σ (hT'S hσ)
      have hchiS_nonneg : (0 : ℝ) ≤ (S.eulerChar : ℝ) := by exact_mod_cast hchi
      have hL_nonneg_r : (0 : ℝ) ≤ (edgeDegreeDeficit T' : ℝ) := by exact_mod_cast hL_nonneg
      have hL_r : 3 * ((S.toPreAbstractSimplicialComplex.eulerChar : ℝ) -
          (T'.eulerChar : ℝ)) ≤ (edgeDegreeDeficit T' : ℝ) := by
        exact_mod_cast hL_bound
      rw [← S.eulerChar_def] at hL_r
      have hi_cases : i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl
      · have hS1_pos : (0 : ℝ) < (S.faceCount 1 : ℝ) :=
          Nat.cast_pos.mpr (closedSurface_faceCount_one_pos hS)
        have hT'1_pos : (0 : ℝ) < (T'.faceCount 1 : ℝ) := Nat.cast_pos.mpr hT'i
        have hT'1_le_S1 : (T'.faceCount 1 : ℝ) ≤ (S.faceCount 1 : ℝ) := by
          have hsub : {e : Finset ι | e ∈ T' ∧ e.card = 2} ⊆
              {e : Finset ι | e ∈ S.toPreAbstractSimplicialComplex ∧ e.card = 2} :=
            fun e ⟨he, hc⟩ ↦ ⟨hT'S he, hc⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [← PreAbstractSimplicialComplex.faceCount_def,
            ← PreAbstractSimplicialComplex.faceCount_def,
            S.toPreAbstractSimplicialComplex_faceCount] at hle
          exact_mod_cast hle
        rw [closedSurface_densityInvariant_one hS,
          twoComplex_densityInvariant_one_eq hdimT' hT'i, EReal.coe_le_coe_iff]
        have hnum_le : (S.eulerChar : ℝ) ≤
            (T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 3 := by linarith
        have hnum_nonneg : (0 : ℝ) ≤
            (T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 3 := by linarith
        have hdiv_le : (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ) ≤
            ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 3) / (T'.faceCount 1 : ℝ) := by
          calc
            (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ)
              ≤ ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 3) / (S.faceCount 1 : ℝ) :=
                  div_le_div_of_nonneg_right hnum_le hS1_pos.le
            _ ≤ ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 3) / (T'.faceCount 1 : ℝ) :=
                  div_le_div_of_nonneg_left hnum_nonneg hT'1_pos hT'1_le_S1
        linarith
      · have hS2_pos : (0 : ℝ) < (S.faceCount 2 : ℝ) :=
          Nat.cast_pos.mpr (closedSurface_faceCount_two_pos hS)
        have hT'2_pos : (0 : ℝ) < (T'.faceCount 2 : ℝ) := Nat.cast_pos.mpr hT'i
        have hT'2_le_S2 : (T'.faceCount 2 : ℝ) ≤ (S.faceCount 2 : ℝ) := by
          have hsub : {t : Finset ι | t ∈ T' ∧ t.card = 3} ⊆
              {t : Finset ι | t ∈ S.toPreAbstractSimplicialComplex ∧ t.card = 3} :=
            fun t ⟨ht, hc⟩ ↦ ⟨hT'S ht, hc⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [← PreAbstractSimplicialComplex.faceCount_def,
            ← PreAbstractSimplicialComplex.faceCount_def,
            S.toPreAbstractSimplicialComplex_faceCount] at hle
          exact_mod_cast hle
        rw [closedSurface_densityInvariant_two hS,
          twoComplex_densityInvariant_two_eq hdimT' hT'i, EReal.coe_le_coe_iff]
        have hnum_le : (S.eulerChar : ℝ) ≤
            (T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 2 := by linarith
        have hnum_nonneg : (0 : ℝ) ≤
            (T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 2 := by linarith
        have hdiv_le : (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ) ≤
            ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 2) / (T'.faceCount 2 : ℝ) := by
          calc
            (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ)
              ≤ ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 2) / (S.faceCount 2 : ℝ) :=
                  div_le_div_of_nonneg_right hnum_le hS2_pos.le
            _ ≤ ((T'.eulerChar : ℝ) + (edgeDegreeDeficit T' : ℝ) / 2) / (T'.faceCount 2 : ℝ) :=
                  div_le_div_of_nonneg_left hnum_nonneg hT'2_pos hT'2_le_S2
        linarith

end SurfaceBalanced

end

end Papers.arxiv_1412_5805
