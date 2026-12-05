module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, "Introduction to the
   McPherson number, $\Upsilon(G)$ of a simple connected graph", arXiv:1410.8637 (v1),
   https://arxiv.org/abs/1410.8637. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_1410_8637.Defs

/-!
# Basic Theory and Exact Characterizations of the McPherson Number (`arXiv:1410.8637`)

Foundational structural characterizations, exact clique-number and vertex-cover formulas,
isomorphism invariance, monotonicity, McPherson digraph orientation and arc-count identities,
Lemma 2.1 edge-count upper bounds, and tightness witnesses (`perfectMatchingCompl`) for the
McPherson number $\Upsilon$ on `MixedGraph`, `SimpleGraph`, and `Digraph`.

## Source correspondence (`main.tex`, `arXiv:1410.8637v1`)

- Section 1 (lines 46–48): `McPherson.explodeList_underlyingGraph_eq_top_iff_isVertexCover`,
  `McPherson.explodeList_underlyingGraph_eq_top_iff_isClique`,
  `McPherson.arcCount_explodeList_ofSimpleGraph_eq_choose_two`,
  `SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum`,
  `SimpleGraph.mcPhersonNum_eq_toNat_vertexCoverNum`, `SimpleGraph.mcPhersonNum_top`,
  `SimpleGraph.mcPhersonNum_deleteEdge_top`.
- Section 2, Lemma 2.1 (lines 54–59): `SimpleGraph.mcPhersonNum_le_card_edgeFinset_top_sub`,
  `SimpleGraph.mcPhersonNum_le_card_choose_two_sub_card_edgeFinset`,
  `SimpleGraph.perfectMatchingCompl` and its clique, McPherson, edge-count, and connectivity API.
- Section 2.1 (line 71): `Digraph.mcPhersonNum_eq_toSimpleGraphInclusive`,
  `Digraph.mcPhersonNum_eq_ofOrientedDigraph`.
- Section 2, Open problems (line 174): `SimpleGraph.IsMcPhersonDigraph.isOrientationOf`,
  `SimpleGraph.IsMcPhersonDigraph.arcCount`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset McPherson

namespace McPherson

section Structural
variable {V : Type*}

/-- Exploding `vs` in `M` produces a complete underlying graph iff `{v | v ∈ vs}` is a vertex
cover of `M.underlyingGraphᶜ`. -/
theorem explodeList_underlyingGraph_eq_top_iff_isVertexCover
    (M : MixedGraph V) (vs : List V) :
    (explodeList M vs).underlyingGraph = ⊤ ↔ M.underlyingGraphᶜ.IsVertexCover {v | v ∈ vs} := by
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj, _root_.SimpleGraph.IsVertexCover]
  constructor
  · intro h x y ⟨hne, hnadj⟩
    rcases (explodeList_underlyingGraph_adj M vs x y).mp (h x y hne) with hadj | ⟨_, hmem⟩
    · exact (hnadj hadj).elim
    · exact hmem
  · intro h x y hne
    rw [explodeList_underlyingGraph_adj]
    by_cases hadj : M.underlyingGraph.Adj x y
    · exact .inl hadj
    · exact .inr ⟨hne, h ⟨hne, hadj⟩⟩

/-- Exploding `vs` in `M` produces a complete underlying graph iff `{v | v ∉ vs}` is a clique in
`M.underlyingGraph`. -/
theorem explodeList_underlyingGraph_eq_top_iff_isClique
    (M : MixedGraph V) (vs : List V) :
    (explodeList M vs).underlyingGraph = ⊤ ↔ M.underlyingGraph.IsClique {v | v ∉ vs} := by
  rw [explodeList_underlyingGraph_eq_top_iff_isVertexCover, _root_.SimpleGraph.IsVertexCover,
    _root_.SimpleGraph.isClique_iff, Set.Pairwise]
  simp only [_root_.SimpleGraph.compl_adj, Set.mem_ofPred_eq]
  constructor
  · intro h x hx y hy hne
    by_contra hnadj
    exact (h ⟨hne, hnadj⟩).elim hx hy
  · intro h x y ⟨hne, hnadj⟩
    by_contra! hnot
    exact hnadj (h hnot.1 hnot.2 hne)

/-- When exploding `vs` in `MixedGraph.ofSimpleGraph G` yields a complete underlying graph, the
resulting directed arc relation is a digraph orientation of `⊤ \ G`. -/
theorem isOrientationOf_explodeList_ofSimpleGraph {G : SimpleGraph V} {vs : List V}
    (h : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤) :
    (⟨(explodeList (MixedGraph.ofSimpleGraph G) vs).arc⟩ : Digraph V).IsOrientationOf
      (⊤ \ G) := by
  set M := explodeList (MixedGraph.ofSimpleGraph G) vs
  refine ⟨fun u v huv hvu ↦ M.arc_asymm huv hvu, ?_⟩
  ext u v
  simp only [_root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj,
    _root_.SimpleGraph.sdiff_adj, _root_.SimpleGraph.top_adj]
  refine and_congr_right fun hne ↦ ⟨fun hor ↦ ?_, fun hnG ↦ ?_⟩
  · have hdig : M.digon = G := by simp [M]
    rcases hor with huv | hvu
    · exact hdig ▸ M.not_digon_of_arc huv
    · exact hdig ▸ M.not_digon_of_arc_symm hvu
  · have hadj : M.underlyingGraph.Adj u v := by rw [h]; exact hne
    rcases (M.underlyingGraph_adj u v).mp hadj with hd | ha | ha
    · have hdig : M.digon = G := by simp [M]
      exact (hnG (hdig ▸ hd)).elim
    · exact .inl ha
    · exact .inr ha

/-- When exploding `vs` in `MixedGraph.ofSimpleGraph G` yields a complete underlying graph, the
directed arc count equals `#(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset`. -/
theorem arcCount_explodeList_ofSimpleGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {vs : List V}
    (h : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤) :
    (explodeList (MixedGraph.ofSimpleGraph G) vs).arcCount =
      #(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset := by
  let M := explodeList (MixedGraph.ofSimpleGraph G) vs
  change M.arcCount = #(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset
  have hdig : M.digon = G := by simp [M]
  have hcard_dig : Nat.card M.digon.edgeSet = #G.edgeFinset := by
    rw [hdig, Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
  have hcard_arc : Nat.card {p : V × V // M.arc p.1 p.2} = M.arcCount := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, MixedGraph.arcCount_def,
      MixedGraph.arcFinset_def]
  have hcard_und : Nat.card M.underlyingGraph.edgeSet = #(⊤ : SimpleGraph V).edgeFinset := by
    rw [h, Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
  have hsum : Nat.card M.digon.edgeSet + Nat.card {p : V × V // M.arc p.1 p.2} =
      Nat.card M.underlyingGraph.edgeSet := by
    rw [← Nat.card_sum]
    exact Nat.card_congr M.edgeSumEquiv
  omega

/-- When exploding `vs` in `MixedGraph.ofSimpleGraph G` yields a complete underlying graph, the
directed arc count equals `(Fintype.card V).choose 2 - #G.edgeFinset`. -/
theorem arcCount_explodeList_ofSimpleGraph_eq_choose_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {vs : List V}
    (h : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤) :
    (explodeList (MixedGraph.ofSimpleGraph G) vs).arcCount =
      (Fintype.card V).choose 2 - #G.edgeFinset := by
  rw [arcCount_explodeList_ofSimpleGraph h,
    _root_.SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

end Structural

section Cardinality
variable {V : Type*} [Fintype V]

/-- Every finite mixed graph `M` admits a vertex-explosion list of length `mcPhersonNum M`
completing `M.underlyingGraph`. -/
theorem exists_explodeList_mcPhersonNum (M : MixedGraph V) :
    ∃ vs : List V, vs.length = mcPhersonNum M ∧ (explodeList M vs).underlyingGraph = ⊤ := by
  classical exact Nat.find_spec (exists_explodeList_underlyingGraph_eq_top M)

/-- Any vertex-explosion list completing `M.underlyingGraph` has length at least `mcPhersonNum M`.
-/
theorem mcPhersonNum_le_length_of_underlyingGraph_eq_top
    {M : MixedGraph V} {vs : List V} (h : (explodeList M vs).underlyingGraph = ⊤) :
    mcPhersonNum M ≤ vs.length := by
  classical exact Nat.find_le ⟨vs, rfl, h⟩

/-- Any vertex-explosion list whose underlying graph is isomorphic to a complete graph has length
at least `mcPhersonNum M`. -/
theorem mcPhersonNum_le_length_of_iso_top {W : Type*}
    {M : MixedGraph V} {vs : List V}
    (e : (explodeList M vs).underlyingGraph ≃g (⊤ : SimpleGraph W)) :
    mcPhersonNum M ≤ vs.length := by
  refine mcPhersonNum_le_length_of_underlyingGraph_eq_top ?_
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
  exact fun x y hxy ↦ e.map_rel_iff.mp (by simp [e.injective.ne hxy])

/-- Exact formula `mcPhersonNum M = Fintype.card V - M.underlyingGraph.cliqueNum`. -/
theorem mcPhersonNum_eq_card_sub_cliqueNum (M : MixedGraph V) :
    mcPhersonNum M = Fintype.card V - M.underlyingGraph.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := M.underlyingGraph.exists_isNClique_cliqueNum
    let vs : List V := (Finset.univ \ s).toList
    have htop : (explodeList M vs).underlyingGraph = ⊤ := by
      rw [explodeList_underlyingGraph_eq_top_iff_isClique]
      have hset : {v : V | v ∉ vs} = (s : Set V) := by ext v; simp [vs]
      exact hset ▸ hs.isClique
    have hlen : vs.length = Fintype.card V - M.underlyingGraph.cliqueNum := by
      rw [Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ s),
        Finset.card_univ, hs.card_eq]
    exact hlen ▸ mcPhersonNum_le_length_of_underlyingGraph_eq_top htop
  · obtain ⟨vs, hlen, htop⟩ := exists_explodeList_mcPhersonNum M
    have hcl : M.underlyingGraph.IsClique {v | v ∉ vs} :=
      (explodeList_underlyingGraph_eq_top_iff_isClique M vs).mp htop
    let s : Finset V := Finset.univ \ vs.toFinset
    have hs_set : (s : Set V) = {v | v ∉ vs} := by ext v; simp [s]
    have hcard_le : s.card ≤ M.underlyingGraph.cliqueNum :=
      (hs_set ▸ hcl).card_le_cliqueNum
    have hs_card : s.card = Fintype.card V - vs.toFinset.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have htoFinset : vs.toFinset.card ≤ vs.length := List.toFinset_card_le vs
    omega

/-- `mcPhersonNum M` coincides with `SimpleGraph.mcPhersonNum M.underlyingGraph`. -/
theorem mcPhersonNum_eq_underlyingGraph (M : MixedGraph V) :
    mcPhersonNum M = SimpleGraph.mcPhersonNum M.underlyingGraph := by
  rw [SimpleGraph.mcPhersonNum_def, mcPhersonNum_eq_card_sub_cliqueNum,
    mcPhersonNum_eq_card_sub_cliqueNum, MixedGraph.underlyingGraph_ofSimpleGraph]

end Cardinality

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph

section BasicResults

/-- Any simple graph isomorphic to a complete graph `⊤` is itself equal to `⊤`. -/
theorem eq_top_of_iso_top {V W : Type*} {H : SimpleGraph V}
    (e : H ≃g (⊤ : SimpleGraph W)) : H = ⊤ := by
  rw [eq_top_iff_forall_ne_adj]
  exact fun x y hxy ↦ e.map_rel_iff.mp (by simp [e.injective.ne hxy])

/-- A simple graph `H` on `V` is isomorphic to `⊤ : SimpleGraph V` iff `H = ⊤`. -/
theorem iso_top_iff_eq_top {V : Type*} {H : SimpleGraph V} :
    Nonempty (H ≃g (⊤ : SimpleGraph V)) ↔ H = ⊤ :=
  ⟨fun ⟨e⟩ ↦ eq_top_of_iso_top e, fun h ↦ ⟨by subst h; exact ⟨Equiv.refl V, .rfl⟩⟩⟩

/-- A finite simple graph `H` on `V` is isomorphic to `⊤ : SimpleGraph (Fin (Fintype.card V))`
iff `H = ⊤`. -/
theorem iso_top_fin_iff_eq_top {V : Type*} [Fintype V] {H : SimpleGraph V} :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ↔ H = ⊤ :=
  ⟨fun ⟨e⟩ ↦ eq_top_of_iso_top e, fun h ↦ ⟨by subst h; exact ⟨Fintype.equivFin V, by simp⟩⟩⟩

/-- Every finite simple graph `G` admits an explosion list of length `mcPhersonNum G` completing
`G`. -/
theorem exists_explodeList_mcPhersonNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ vs : List V, vs.length = SimpleGraph.mcPhersonNum G ∧
      (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ :=
  McPherson.exists_explodeList_mcPhersonNum (MixedGraph.ofSimpleGraph G)

/-- Any explosion list completing `G` has length at least `SimpleGraph.mcPhersonNum G`. -/
theorem mcPhersonNum_le_length_of_underlyingGraph_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} {vs : List V}
    (h : (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤) :
    SimpleGraph.mcPhersonNum G ≤ vs.length :=
  McPherson.mcPhersonNum_le_length_of_underlyingGraph_eq_top h

/-- Any explosion list on `G` whose underlying graph is isomorphic to `⊤` has length at least
`SimpleGraph.mcPhersonNum G`. -/
theorem mcPhersonNum_le_length_of_iso_top {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {vs : List V}
    (e : (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
      (⊤ : SimpleGraph W)) :
    SimpleGraph.mcPhersonNum G ≤ vs.length :=
  McPherson.mcPhersonNum_le_length_of_iso_top e

/-- Every finite simple graph `G` admits an explosion list of length `mcPhersonNum G` whose
underlying graph is isomorphic to `⊤ : SimpleGraph (Fin (Fintype.card V))`. -/
theorem exists_explodeList_iso_top_mcPhersonNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ vs : List V, vs.length = SimpleGraph.mcPhersonNum G ∧
      Nonempty ((McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  obtain ⟨vs, hlen, htop⟩ := exists_explodeList_mcPhersonNum G
  exact ⟨vs, hlen, iso_top_fin_iff_eq_top.mpr htop⟩

/-- `SimpleGraph.mcPhersonNum G` is the least length of a vertex-explosion list whose
underlying graph is isomorphic to `⊤ : SimpleGraph (Fin (Fintype.card V))`. -/
theorem isLeast_explodeList_length_iso_top {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsLeast {k : ℕ | ∃ vs : List V, vs.length = k ∧
      Nonempty ((McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin (Fintype.card V))))} (SimpleGraph.mcPhersonNum G) := by
  refine ⟨exists_explodeList_iso_top_mcPhersonNum G, ?_⟩
  rintro k ⟨vs, rfl, ⟨e⟩⟩
  exact mcPhersonNum_le_length_of_iso_top e

/-- Exact clique-number formula `SimpleGraph.mcPhersonNum G = Fintype.card V - G.cliqueNum`. -/
theorem mcPhersonNum_eq_card_sub_cliqueNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.mcPhersonNum G = Fintype.card V - G.cliqueNum := by
  rw [SimpleGraph.mcPhersonNum_def, McPherson.mcPhersonNum_eq_card_sub_cliqueNum,
    MixedGraph.underlyingGraph_ofSimpleGraph]

/-- Exact vertex-cover duality `SimpleGraph.mcPhersonNum G = Gᶜ.vertexCoverNum.toNat`. -/
theorem mcPhersonNum_eq_toNat_vertexCoverNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.mcPhersonNum G = Gᶜ.vertexCoverNum.toNat := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_card, hs_cov⟩ := Gᶜ.vertexCoverNum_exists
    let vs : List V := s.toFinite.toFinset.toList
    have htop : (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ := by
      rw [explodeList_underlyingGraph_eq_top_iff_isVertexCover,
        MixedGraph.underlyingGraph_ofSimpleGraph]
      have hset : {v : V | v ∈ vs} = s := by ext v; simp [vs]
      rwa [hset]
    have hlen : vs.length = Gᶜ.vertexCoverNum.toNat := by
      have henc : (vs.length : ℕ∞) = Gᶜ.vertexCoverNum := by
        rw [Finset.length_toList, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
          hs_card]
      exact (ENat.toNat_natCast vs.length).symm.trans (congrArg ENat.toNat henc)
    exact hlen ▸ mcPhersonNum_le_length_of_underlyingGraph_eq_top htop
  · obtain ⟨vs, hlen, htop⟩ := exists_explodeList_mcPhersonNum G
    have hcov : Gᶜ.IsVertexCover {v | v ∈ vs} := by
      have h := (explodeList_underlyingGraph_eq_top_iff_isVertexCover
        (MixedGraph.ofSimpleGraph G) vs).mp htop
      rwa [MixedGraph.underlyingGraph_ofSimpleGraph] at h
    have henc_le : ({v | v ∈ vs} : Set V).encard ≤ (vs.length : ℕ∞) := by
      have hset : ({v : V | v ∈ vs} : Set V) = (vs.toFinset : Set V) := by ext v; simp
      rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact List.toFinset_card_le vs
    have htoNat : Gᶜ.vertexCoverNum.toNat ≤ vs.length := by
      simpa using ENat.toNat_le_of_le_natCast (hcov.vertexCoverNum_le.trans henc_le)
    exact hlen ▸ htoNat

private lemma cliqueNum_le_of_iso {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let t : Finset W := s.map e.toEquiv.toEmbedding
  have ht_cl : H.IsClique (t : Set W) := by
    intro a ha b hb hne
    simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact e.map_rel_iff.mpr (hs.isClique hx hy fun h ↦ hne (congrArg e h))
  simpa [t, hs.card_eq] using ht_cl.card_le_cliqueNum

/-- Graph isomorphisms preserve the McPherson number. -/
theorem Iso.mcPhersonNum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    SimpleGraph.mcPhersonNum G = SimpleGraph.mcPhersonNum H := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, mcPhersonNum_eq_card_sub_cliqueNum,
    Fintype.card_congr e.toEquiv, le_antisymm (cliqueNum_le_of_iso e) (cliqueNum_le_of_iso e.symm)]

/-- The McPherson number is antitone with respect to spanning subgraph inclusion. -/
theorem mcPhersonNum_anti {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    SimpleGraph.mcPhersonNum H ≤ SimpleGraph.mcPhersonNum G := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, mcPhersonNum_eq_card_sub_cliqueNum]
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hcl : G.cliqueNum ≤ H.cliqueNum := hs.card_eq ▸ (hs.isClique.mono h).card_le_cliqueNum
  omega

/-- On any nonempty finite vertex type `V`, `SimpleGraph.mcPhersonNum G < Fintype.card V`. -/
theorem mcPhersonNum_lt_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    SimpleGraph.mcPhersonNum G < Fintype.card V := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hcl : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
  omega

/-- A finite simple graph `G` has McPherson number `0` iff `G = ⊤`. -/
theorem mcPhersonNum_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.mcPhersonNum G = 0 ↔ G = ⊤ := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, ← cliqueNum_eq_natCard, Nat.card_eq_fintype_card]
  have hle : G.cliqueNum ≤ Fintype.card V :=
    Nat.card_eq_fintype_card (α := V) ▸ G.cliqueNum_le_natCard
  omega

/-- Every complete finite simple graph `⊤` has McPherson number `0`. -/
@[simp]
theorem mcPhersonNum_top (V : Type*) [Fintype V] :
    SimpleGraph.mcPhersonNum (⊤ : SimpleGraph V) = 0 :=
  (mcPhersonNum_eq_zero_iff (⊤ : SimpleGraph V)).mpr rfl

/-- Deleting a single edge from a complete finite simple graph yields McPherson number `1`. -/
theorem mcPhersonNum_deleteEdge_top {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    SimpleGraph.mcPhersonNum ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}) = 1 := by
  let G := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  refine le_antisymm ?_ ?_
  · have htop : (McPherson.explodeList (MixedGraph.ofSimpleGraph G) [u]).underlyingGraph = ⊤ := by
      rw [eq_top_iff_forall_ne_adj]
      intro x y hxy
      rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
        deleteEdges_adj, top_adj]
      by_cases hxu : x = u
      · exact .inr ⟨hxy, .inl (by simp [hxu])⟩
      · by_cases hyu : y = u
        · exact .inr ⟨hxy, .inr (by simp [hyu])⟩
        · refine .inl ⟨hxy, fun hmem ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    simpa using mcPhersonNum_le_length_of_underlyingGraph_eq_top htop
  · by_contra! hlt
    have hG : G = ⊤ := (mcPhersonNum_eq_zero_iff G).mp (Nat.lt_one_iff.mp hlt)
    have hadj : G.Adj u v := by rw [hG]; exact huv
    rw [deleteEdges_adj] at hadj
    exact hadj.2 (Set.mem_singleton s(u, v))

/-- Any McPherson digraph `D` of `G` is a digraph orientation of `⊤ \ G`. -/
theorem IsMcPhersonDigraph.isOrientationOf {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (h : IsMcPhersonDigraph G D) :
    D.IsOrientationOf (⊤ \ G) := by
  obtain ⟨vs, _, htop, rfl⟩ := h
  exact McPherson.isOrientationOf_explodeList_ofSimpleGraph htop

/-- Any McPherson digraph `D` of `G` has `(Fintype.card V).choose 2 - #G.edgeFinset` arcs. -/
theorem IsMcPhersonDigraph.arcCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (h : IsMcPhersonDigraph G D) :
    D.arcCount = (Fintype.card V).choose 2 - #G.edgeFinset := by
  classical
  obtain ⟨vs, _, htop, rfl⟩ := h
  have harc := McPherson.arcCount_explodeList_ofSimpleGraph_eq_choose_two htop
  rw [← harc, MixedGraph.arcCount_def, MixedGraph.arcFinset_def,
    _root_.Digraph.arcCount_eq_card_filter]

/-- **Lemma 2.1 (edge-difference form)**:
`SimpleGraph.mcPhersonNum G ≤ #(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset`. -/
theorem mcPhersonNum_le_card_edgeFinset_top_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.mcPhersonNum G ≤ #(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset := by
  rw [mcPhersonNum_eq_toNat_vertexCoverNum]
  have hcov : Gᶜ.vertexCoverNum ≤ Gᶜ.edgeSet.encard := Gᶜ.vertexCoverNum_le_encard_edgeSet
  rw [← Gᶜ.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at hcov
  have htoNat : Gᶜ.vertexCoverNum.toNat ≤ #Gᶜ.edgeFinset := by
    simpa using ENat.toNat_le_of_le_natCast hcov
  have hedge : #Gᶜ.edgeFinset = #(⊤ : SimpleGraph V).edgeFinset - #G.edgeFinset := by
    have hfin : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
      ext e; induction e using Sym2.ind with | _ u v => simp [compl_adj]
    rw [hfin, Finset.card_sdiff_of_subset (edgeFinset_mono le_top)]
  exact htoNat.trans_eq hedge

/-- **Lemma 2.1**: `SimpleGraph.mcPhersonNum G ≤ (Fintype.card V).choose 2 - #G.edgeFinset`. -/
theorem mcPhersonNum_le_card_choose_two_sub_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.mcPhersonNum G ≤ (Fintype.card V).choose 2 - #G.edgeFinset := by
  classical
  have h1 := mcPhersonNum_le_card_edgeFinset_top_sub G
  rwa [card_edgeFinset_top_eq_card_choose_two] at h1

/-- Complement of a `k`-edge perfect matching on `2 * k` vertices (`K_{2k} - M`), witnessing
tightness of Lemma 2.1. -/
def perfectMatchingCompl (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u.1 / 2 ≠ v.1 / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of `SimpleGraph.perfectMatchingCompl`. -/
lemma perfectMatchingCompl_def (k : ℕ) :
    perfectMatchingCompl k =
      { Adj := fun u v ↦ u.1 / 2 ≠ v.1 / 2
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.perfectMatchingCompl`. -/
@[simp]
theorem perfectMatchingCompl_adj {k : ℕ} (u v : Fin (2 * k)) :
    (perfectMatchingCompl k).Adj u v ↔ u.1 / 2 ≠ v.1 / 2 := .rfl

/-- Decidability of adjacency in `SimpleGraph.perfectMatchingCompl k`. -/
instance instDecidableRelPerfectMatchingComplAdj (k : ℕ) :
    DecidableRel (perfectMatchingCompl k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 / 2 ≠ v.1 / 2))

/-- The clique number of `perfectMatchingCompl k` is `k`. -/
theorem perfectMatchingCompl_cliqueNum (k : ℕ) :
    (perfectMatchingCompl k).cliqueNum = k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (perfectMatchingCompl k).exists_isNClique_cliqueNum
    let f : Fin (2 * k) → Fin k := fun u ↦ ⟨u.1 / 2, by omega⟩
    have hinj : Set.InjOn f s := by
      intro u hu v hv huv
      by_contra hne
      exact (hs.isClique hu hv hne) (congrArg Fin.val huv)
    exact hs.card_eq ▸ by simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) hinj
  · let g : Fin k → Fin (2 * k) := fun i ↦ ⟨2 * i.1, by omega⟩
    have hginj : Function.Injective g := fun i j hij ↦
      Fin.ext (by have h := congrArg Fin.val hij; dsimp [g] at h; omega)
    let s : Finset (Fin (2 * k)) := Finset.univ.image g
    have hcl : (perfectMatchingCompl k).IsClique (s : Set (Fin (2 * k))) := by
      intro u hu v hv hne
      simp only [s, coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at hu hv
      rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩
      have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne (fun h ↦ hne (congrArg g h))
      rw [perfectMatchingCompl_adj]; dsimp [g]; omega
    exact (by rw [card_image_of_injective _ hginj, card_fin] : s.card = k).symm.trans_le
      hcl.card_le_cliqueNum

/-- The McPherson number of `perfectMatchingCompl k` is `k`, attaining equality in Lemma 2.1. -/
theorem perfectMatchingCompl_mcPhersonNum (k : ℕ) :
    SimpleGraph.mcPhersonNum (perfectMatchingCompl k) = k := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, perfectMatchingCompl_cliqueNum, Fintype.card_fin]
  omega

/-- The edge count of `perfectMatchingCompl k` is `(2 * k).choose 2 - k`. -/
theorem perfectMatchingCompl_card_edgeFinset (k : ℕ) :
    #(perfectMatchingCompl k).edgeFinset = (2 * k).choose 2 - k := by
  let f : Fin k → Sym2 (Fin (2 * k)) :=
    fun i ↦ s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      · have hv := congrArg Fin.val h1; dsimp at hv; exact Fin.ext (by omega)
  let M : Finset (Sym2 (Fin (2 * k))) := Finset.univ.image f
  have hM_sub : M ⊆ (⊤ : SimpleGraph (Fin (2 * k))).edgeFinset := by
    intro e he
    simp only [M, mem_image, mem_univ, true_and] at he
    rcases he with ⟨i, rfl⟩
    simp [f, Fin.ext_iff]
  have hedge : (perfectMatchingCompl k).edgeFinset =
      (⊤ : SimpleGraph (Fin (2 * k))).edgeFinset \ M := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, perfectMatchingCompl_adj, mem_sdiff,
        top_adj, M, mem_image, mem_univ, true_and, f]
      constructor
      · intro hdiv
        refine ⟨fun heq ↦ hdiv (congrArg (fun x : Fin (2 * k) ↦ x.1 / 2) heq), ?_⟩
        rintro ⟨i, hi⟩
        rcases Sym2.eq_iff.mp hi with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          · have hu' := congrArg Fin.val hu; have hv' := congrArg Fin.val hv
            dsimp at hu' hv'; omega
      · rintro ⟨hne, hnM⟩ hdiv
        apply hnM
        refine ⟨⟨u.1 / 2, by omega⟩, Sym2.eq_iff.mpr ?_⟩
        have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
        rcases Nat.even_or_odd u.1 with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact .inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
        · exact .inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  rw [hedge, card_sdiff_of_subset hM_sub, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, card_image_of_injective _ hfinj, card_fin]

/-- Explicit Lemma 2.1 tightness on `perfectMatchingCompl k`: `SimpleGraph.mcPhersonNum` attains
equality in `(Fintype.card (Fin (2 * k))).choose 2 - #(perfectMatchingCompl k).edgeFinset`. -/
theorem perfectMatchingCompl_mcPhersonNum_eq_edge_diff (k : ℕ) :
    SimpleGraph.mcPhersonNum (perfectMatchingCompl k) =
      (Fintype.card (Fin (2 * k))).choose 2 - #(perfectMatchingCompl k).edgeFinset := by
  rw [perfectMatchingCompl_mcPhersonNum, Fintype.card_fin, perfectMatchingCompl_card_edgeFinset]
  have hle : k ≤ (2 * k).choose 2 := by
    rcases k with _ | n
    · decide
    · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by omega)]
      calc
        (n + 1) * 2 = 2 * (n + 1) * 1 := by omega
        _ ≤ 2 * (n + 1) * (2 * (n + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
  exact (Nat.sub_sub_self hle).symm

/-- For every `k ≥ 2`, `perfectMatchingCompl k` is connected. -/
theorem perfectMatchingCompl_connected {k : ℕ} (hk : 2 ≤ k) :
    (perfectMatchingCompl k).Connected := by
  let z : Fin (2 * k) := ⟨0, by omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨z⟩ }
  have reach0 (x : Fin (2 * k)) : (perfectMatchingCompl k).Reachable z x := by
    by_cases hx : x.1 / 2 = 0
    · let w : Fin (2 * k) := ⟨2, by omega⟩
      have hzw : (perfectMatchingCompl k).Adj z w := by
        rw [perfectMatchingCompl_adj]; dsimp [z, w]; omega
      have hwx : (perfectMatchingCompl k).Adj w x := by
        rw [perfectMatchingCompl_adj]; dsimp [w]; omega
      exact hzw.reachable.trans hwx.reachable
    · exact Adj.reachable (by rw [perfectMatchingCompl_adj]; dsimp [z]; omega)
  exact (reach0 u).symm.trans (reach0 v)

end BasicResults

end SimpleGraph

namespace Digraph
open _root_.Digraph

/-- `Digraph.mcPhersonNum D` equals `SimpleGraph.mcPhersonNum D.toSimpleGraphInclusive`. -/
theorem mcPhersonNum_eq_toSimpleGraphInclusive {V : Type*} [Fintype V] (D : Digraph V) :
    Digraph.mcPhersonNum D = SimpleGraph.mcPhersonNum D.toSimpleGraphInclusive := by
  rw [Digraph.mcPhersonNum_def, McPherson.mcPhersonNum_eq_underlyingGraph,
    ← MixedGraph.toSimpleGraphInclusive_toDigraph, MixedGraph.toDigraph_ofLooplessDigraph,
    _root_.Digraph.toSimpleGraphInclusive_loopless]

/-- For an oriented digraph `D` (`hD : D.IsOriented`), `Digraph.mcPhersonNum D` coincides with
`McPherson.mcPhersonNum (MixedGraph.ofOrientedDigraph D hD)`. -/
theorem mcPhersonNum_eq_ofOrientedDigraph {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) :
    Digraph.mcPhersonNum D = McPherson.mcPhersonNum (MixedGraph.ofOrientedDigraph D hD) := by
  rw [mcPhersonNum_eq_toSimpleGraphInclusive, McPherson.mcPhersonNum_eq_underlyingGraph,
    MixedGraph.underlyingGraph_ofOrientedDigraph]

end Digraph

end Papers.arxiv_1410_8637
