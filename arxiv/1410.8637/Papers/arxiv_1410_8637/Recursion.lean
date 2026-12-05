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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1410_8637.BasicTheory
public import Papers.arxiv_1410_8637.Example1

/-!
# Greedy McPherson Recursion, Maximum-Clique Repairs, Stability, and McPherson Digraphs

Formalization under standard Lean axioms of greedy and non-redundant vertex-explosion sequences,
maximum-clique-avoidance repairs for Lemmas 2.2 and 2.5 (`main.tex` lines 60–68, 130–136),
maximum McPherson number $\Upsilon^*(G)$, McPherson discrepancy $\Upsilon_d(G)$, McPherson
stability, exact characterization of McPherson digraphs (`main.tex` lines 174, 176–178), and
Example 1 / $C_4$ stability results (`main.tex` lines 49–51, 176) from Johan Kok and Susanth C,
*"Introduction to the McPherson number, $\Upsilon(G)$ of a simple connected graph"*
(`arXiv:1410.8637v1`, 2014-10-31).
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace McPherson

/-- Any greedy explosion sequence from a finite mixed graph `M` completes `M.underlyingGraph`. -/
theorem IsGreedyExplosionSeq.underlyingGraph_eq_top {V : Type*} [Finite V]
    {M : MixedGraph V} {vs : List V} (h : IsGreedyExplosionSeq M vs) :
    (explodeList M vs).underlyingGraph = ⊤ := by
  induction h with
  | nil htop => simpa using htop
  | cons _ _ _ ih => simpa using ih

/-- A greedy explosion sequence from `M` has length at least `mcPhersonNum M`. -/
theorem IsGreedyExplosionSeq.mcPhersonNum_le_length {V : Type*} [Fintype V]
    {M : MixedGraph V} {vs : List V} (h : IsGreedyExplosionSeq M vs) :
    mcPhersonNum M ≤ vs.length :=
  mcPhersonNum_le_length_of_underlyingGraph_eq_top h.underlyingGraph_eq_top

/-- In a non-complete finite simple graph `H`, any vertex `v` of minimum neighborhood cardinality
is non-universal (there exists `w ≠ v` not adjacent to `v`). -/
theorem exists_non_adj_of_min_ncard {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} (htop : H ≠ ⊤) {v : V}
    (hmin : ∀ w : V, (H.neighborSet v).ncard ≤ (H.neighborSet w).ncard) :
    ∃ w : V, w ≠ v ∧ ¬ H.Adj v w := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a, b, hab_ne, hab_not⟩ := _root_.SimpleGraph.ne_top_iff_exists_not_adj.mp htop
  by_contra hall; push Not at hall
  have hsub_v : (Finset.univ \ {v} : Finset V) ⊆ H.neighborFinset v := fun w hw ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hw
    exact (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (hall w hw)
  have hsub_a : H.neighborFinset a ⊆ Finset.univ \ {a, b} := fun w hw ↦ by
    rw [_root_.SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or]
    exact ⟨fun hwa ↦ H.irrefl (hwa ▸ hw), fun hwb ↦ hab_not (hwb ▸ hw)⟩
  have hdeg_v := Finset.card_le_card hsub_v
  have hdeg_a := Finset.card_le_card hsub_a
  have hle := hmin a
  rw [← H.coe_neighborFinset v, ← H.coe_neighborFinset a,
    Set.ncard_coe_finset, Set.ncard_coe_finset] at hle
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_singleton] at hdeg_v
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair hab_ne] at hdeg_a
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab_ne⟩
  omega

/-- Existence of a greedy minimum-degree explosion sequence starting from any finite mixed graph
`M`. -/
theorem exists_isGreedyExplosionSeq {V : Type*} [Finite V] (M : MixedGraph V) :
    ∃ vs : List V, IsGreedyExplosionSeq M vs := by
  have := Fintype.ofFinite V
  classical
  have hwf : ∀ k (N : MixedGraph V),
      #(⊤ : _root_.SimpleGraph V).edgeFinset - #N.underlyingGraph.edgeFinset = k →
      ∃ vs : List V, IsGreedyExplosionSeq N vs := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro N hk
      by_cases htop : N.underlyingGraph = ⊤
      · exact ⟨[], .nil htop⟩
      · have hne : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          by_contra hemp; have := not_nonempty_iff.mp hemp; exact htop (Subsingleton.elim _ _)
        obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
          (fun w ↦ (N.underlyingGraph.neighborSet w).ncard) hne
        have hmin : ∀ w : V,
            (N.underlyingGraph.neighborSet v).ncard ≤ (N.underlyingGraph.neighborSet w).ncard :=
          fun w ↦ hvmin w (Finset.mem_univ w)
        obtain ⟨w, hwne, hwnot⟩ := exists_non_adj_of_min_ncard htop hmin
        have hlt_edge :
            #N.underlyingGraph.edgeFinset < #(explode N v).underlyingGraph.edgeFinset := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨_root_.SimpleGraph.edgeFinset_mono (explode_underlyingGraph_le N v), fun heq ↦ ?_⟩)
          have hmem : s(v, w) ∈ (explode N v).underlyingGraph.edgeFinset := by
            rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet,
              explode_underlyingGraph_adj]
            exact .inr ⟨hwne.symm, .inl rfl⟩
          rw [← heq, _root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet] at hmem
          exact hwnot hmem
        have hlt_k :
            #(⊤ : _root_.SimpleGraph V).edgeFinset -
              #(explode N v).underlyingGraph.edgeFinset < k := by
          subst hk
          have h1 :
              #N.underlyingGraph.edgeFinset < #(explode N v).underlyingGraph.edgeFinset := by
            convert hlt_edge
          have h2 :
              #(explode N v).underlyingGraph.edgeFinset ≤
                #(⊤ : _root_.SimpleGraph V).edgeFinset :=
            Finset.card_le_card (_root_.SimpleGraph.edgeFinset_mono le_top)
          omega
        obtain ⟨vs, hvs⟩ := ih _ hlt_k (explode N v) (by convert rfl)
        exact ⟨v :: vs, .cons htop hmin hvs⟩
  exact hwf _ M rfl

/-- If `s` is a maximum clique of `M.underlyingGraph` and `v ∉ s`, then exploding `v` increases the
clique number by `1`. -/
theorem explode_cliqueNum_of_avoid_maxClique {V : Type*} [Finite V] {M : MixedGraph V}
    {s : Finset V} (hs : M.underlyingGraph.IsNClique M.underlyingGraph.cliqueNum s)
    {v : V} (hv : v ∉ s) :
    (explode M v).underlyingGraph.cliqueNum = M.underlyingGraph.cliqueNum + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht⟩ := (explode M v).underlyingGraph.exists_isNClique_cliqueNum
    have hsub : M.underlyingGraph.IsClique ((t.erase v : Finset V) : Set V) := by
      intro x hx y hy hne
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
      rcases (explode_underlyingGraph_adj M v x y).mp (ht.isClique hx.1 hy.1 hne) with
        h | ⟨_, rfl | rfl⟩
      · exact h
      · exact (hx.2 rfl).elim
      · exact (hy.2 rfl).elim
    have hcard_le : #(t.erase v) ≤ M.underlyingGraph.cliqueNum := hsub.card_le_cliqueNum
    have ht_le : #t ≤ #(t.erase v) + 1 := by
      by_cases hmem : v ∈ t
      · have hpos : 0 < #t := Finset.card_pos.mpr ⟨v, hmem⟩
        rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    rw [ht.card_eq] at ht_le
    omega
  · have hclique : (explode M v).underlyingGraph.IsClique ((insert v s : Finset V) : Set V) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rw [explode_underlyingGraph_adj]
      rcases hx with rfl | hxs <;> rcases hy with rfl | hys
      · exact (hne rfl).elim
      · exact .inr ⟨hne, .inl rfl⟩
      · exact .inr ⟨hne, .inr rfl⟩
      · exact .inl (hs.isClique hxs hys hne)
    have hcard := hclique.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hv, hs.card_eq] at hcard
    exact hcard

/-- If `s` is a maximum clique of `M.underlyingGraph` and `v ∉ s`, then
`mcPhersonNum (explode M v) + 1 = mcPhersonNum M`. -/
theorem explode_mcPhersonNum_add_one_of_avoid_maxClique {V : Type*} [Fintype V]
    {M : MixedGraph V} {s : Finset V}
    (hs : M.underlyingGraph.IsNClique M.underlyingGraph.cliqueNum s)
    {v : V} (hv : v ∉ s) :
    mcPhersonNum (explode M v) + 1 = mcPhersonNum M := by
  classical
  rw [mcPhersonNum_eq_card_sub_cliqueNum, mcPhersonNum_eq_card_sub_cliqueNum,
    explode_cliqueNum_of_avoid_maxClique hs hv]
  have hle : M.underlyingGraph.cliqueNum + 1 ≤ Fintype.card V := by
    have hcard := Finset.card_le_card (Finset.subset_univ (insert v s))
    rwa [Finset.card_insert_of_notMem hv, hs.card_eq, Finset.card_univ] at hcard
  omega

/-- If `vs` has no duplicates, avoids some maximum clique `s` of `M.underlyingGraph`, and
completes `M.underlyingGraph`, then `vs.length = mcPhersonNum M`. -/
theorem mcPhersonNum_eq_length_of_avoid_maxClique {V : Type*} [Fintype V]
    {M : MixedGraph V} {s : Finset V}
    (hs : M.underlyingGraph.IsNClique M.underlyingGraph.cliqueNum s)
    {vs : List V} (hnodup : vs.Nodup) (havoid : ∀ v ∈ vs, v ∉ s)
    (htop : (explodeList M vs).underlyingGraph = ⊤) :
    vs.length = mcPhersonNum M := by
  classical
  have hle := mcPhersonNum_le_length_of_underlyingGraph_eq_top htop
  have hsub : vs.toFinset ⊆ Finset.univ \ s := fun v hv ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact havoid v (List.mem_toFinset.mp hv)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup,
    Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs.card_eq,
    ← mcPhersonNum_eq_card_sub_cliqueNum] at hcard
  omega

private theorem not_mem_of_isNonRedundantExplosionSeq {V : Type*} {v : V}
    {N : MixedGraph V} {zs : List V} (hzs : IsNonRedundantExplosionSeq N zs)
    (hN : ∀ w : V, w ≠ v → N.underlyingGraph.Adj v w) : v ∉ zs := by
  induction hzs with
  | nil => simp
  | @cons N u zs hnonu _ ihu =>
    simp only [List.mem_cons, not_or]
    refine ⟨fun heq ↦ ?_, ihu fun w hw ↦ explode_underlyingGraph_le N u (hN w hw)⟩
    subst heq
    obtain ⟨w, hw_ne, hw_not⟩ := hnonu
    exact hw_not (hN w hw_ne)

/-- Any non-redundant explosion sequence has no duplicate vertices. -/
theorem IsNonRedundantExplosionSeq.nodup {V : Type*} {M : MixedGraph V} {vs : List V}
    (h : IsNonRedundantExplosionSeq M vs) : vs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons M v vs _ hrest ih =>
    exact List.nodup_cons.mpr ⟨not_mem_of_isNonRedundantExplosionSeq hrest fun w hw ↦
      (explode_underlyingGraph_adj M v v w).mpr (.inr ⟨hw.symm, .inl rfl⟩), ih⟩

/-- Any non-redundant explosion sequence completes `M.underlyingGraph`. -/
theorem IsNonRedundantExplosionSeq.underlyingGraph_eq_top {V : Type*}
    {M : MixedGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq M vs) :
    (explodeList M vs).underlyingGraph = ⊤ := by
  induction h with
  | nil htop => simpa using htop
  | cons _ _ ih => simpa using ih

private theorem isNonRedundantExplosionSeq_append_singleton {V : Type*}
    {M : MixedGraph V} {ps : List V} {z : V}
    (h : IsNonRedundantExplosionSeq M (ps ++ [z])) :
    IsNonRedundantExplosionSeq (explodeList M ps) [z] := by
  induction ps generalizing M with
  | nil => simpa using h
  | cons _ _ ih => cases h with | cons _ hrest => exact ih hrest

/-- Every non-redundant explosion sequence has length at most `Fintype.card V`. -/
theorem IsNonRedundantExplosionSeq.length_le_card {V : Type*} [Fintype V]
    {M : MixedGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq M vs) :
    vs.length ≤ Fintype.card V :=
  h.nodup.length_le_card

/-- On a nonempty finite vertex type, any non-redundant explosion sequence has length strictly less
than `Fintype.card V`. -/
theorem IsNonRedundantExplosionSeq.length_lt_card {V : Type*} [Fintype V] [Nonempty V]
    {M : MixedGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq M vs) :
    vs.length < Fintype.card V := by
  classical
  by_contra! hge
  have hlen : vs.length = Fintype.card V := le_antisymm h.length_le_card hge
  obtain ⟨ps, z, hps_eq⟩ :=
    List.eq_nil_or_concat vs |>.resolve_left (List.ne_nil_of_length_pos (hlen ▸ Fintype.card_pos))
  rw [List.concat_eq_append] at hps_eq; subst hps_eq
  cases isNonRedundantExplosionSeq_append_singleton h with
  | cons hnonuniv _ =>
    obtain ⟨w, hwne, hwnot⟩ := hnonuniv
    have huniv : (ps ++ [z]).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup h.nodup).trans hlen)
    have hw_mem : w ∈ ps := by
      have hw_in : w ∈ (ps ++ [z]).toFinset := by rw [huniv]; exact Finset.mem_univ w
      simpa [hwne] using hw_in
    exact hwnot
      ((explodeList_underlyingGraph_adj M ps z w).mpr (.inr ⟨hwne.symm, .inr hw_mem⟩))

/-- If `S` is a nonempty finite set of vertices whose missing edges in `M.underlyingGraph` stay
inside `S`, then every non-redundant explosion sequence `vs` omits at least one element of `S`. -/
theorem exists_notMem_of_isNonRedundantExplosionSeq_of_closed {V : Type*}
    {M : MixedGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq M vs) :
    ∀ S : Finset V, S.Nonempty →
      (∀ a ∈ S, ∀ b : V, a ≠ b → ¬ M.underlyingGraph.Adj a b → b ∈ S) →
      ∃ u ∈ S, u ∉ vs := by
  classical
  induction h with
  | nil => intro S ⟨u, hu⟩ _; exact ⟨u, hu, by simp⟩
  | @cons M v vs hnonuniv hrest ih =>
    intro S hSne hclosed
    by_cases hvS : v ∈ S
    · have hS'ne : (S.erase v).Nonempty := by
        obtain ⟨z, hzne, hznot⟩ := hnonuniv
        exact ⟨z, Finset.mem_erase.mpr ⟨hzne, hclosed v hvS z hzne.symm hznot⟩⟩
      have hclosed' : ∀ a ∈ S.erase v, ∀ b : V,
          a ≠ b → ¬ (explode M v).underlyingGraph.Adj a b → b ∈ S.erase v := by
        intro a ha b hab hnot
        rw [explode_underlyingGraph_adj] at hnot
        push Not at hnot
        exact Finset.mem_erase.mpr
          ⟨(hnot.2 hab).2, hclosed a (Finset.mem_of_mem_erase ha) b hab hnot.1⟩
      obtain ⟨u, huS', hunot⟩ := ih (S.erase v) hS'ne hclosed'
      have huv : u ≠ v := (Finset.mem_erase.mp huS').1
      exact ⟨u, Finset.mem_of_mem_erase huS', by simp [huv, hunot]⟩
    · have hclosed' : ∀ a ∈ S, ∀ b : V,
          a ≠ b → ¬ (explode M v).underlyingGraph.Adj a b → b ∈ S := fun a ha b hab hnot ↦
        hclosed a ha b hab fun hadj ↦ hnot ((explode_underlyingGraph_le M v) hadj)
      obtain ⟨u, huS, hunot⟩ := ih S hSne hclosed'
      have huv : u ≠ v := fun heq ↦ hvS (heq ▸ huS)
      exact ⟨u, huS, by simp [huv, hunot]⟩

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph McPherson

/-- Any greedy explosion sequence from `G` completes
`(McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph`. -/
theorem IsGreedyExplosionSeq.underlyingGraph_eq_top {V : Type*} [Finite V]
    {G : SimpleGraph V} {vs : List V} (h : IsGreedyExplosionSeq G vs) :
    (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ :=
  McPherson.IsGreedyExplosionSeq.underlyingGraph_eq_top h

/-- Every finite simple graph admits at least one greedy explosion sequence. -/
theorem exists_isGreedyExplosionSeq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ vs : List V, IsGreedyExplosionSeq G vs :=
  McPherson.exists_isGreedyExplosionSeq (MixedGraph.ofSimpleGraph G)

/-- Every greedy explosion sequence from `G` is non-redundant. -/
theorem IsGreedyExplosionSeq.isNonRedundantExplosionSeq {V : Type*} [Finite V]
    {G : SimpleGraph V} {vs : List V} (h : IsGreedyExplosionSeq G vs) :
    IsNonRedundantExplosionSeq G vs := by
  have go : ∀ {M : MixedGraph V} {ws : List V},
      McPherson.IsGreedyExplosionSeq M ws → McPherson.IsNonRedundantExplosionSeq M ws := by
    intro M ws hws; induction hws with
    | nil htop => exact .nil htop
    | cons hne hmin _ ih => exact .cons (exists_non_adj_of_min_ncard hne hmin) ih
  exact go h

/-- There exists at least one non-redundant explosion sequence from a finite simple graph `G`. -/
theorem exists_isNonRedundantExplosionSeq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ vs : List V, IsNonRedundantExplosionSeq G vs :=
  let ⟨vs, hvs⟩ := exists_isGreedyExplosionSeq G; ⟨vs, hvs.isNonRedundantExplosionSeq⟩

/-- Any non-redundant explosion sequence of a finite simple graph `G` has length at most
`G.maxMcPhersonNum`. -/
theorem length_le_maxMcPhersonNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq G vs) :
    vs.length ≤ maxMcPhersonNum G := by
  classical
  simpa [maxMcPhersonNum_def] using Nat.le_findGreatest
    (P := fun k ↦ ∃ ws : List V, IsNonRedundantExplosionSeq G ws ∧ ws.length = k)
    h.nodup.length_le_card ⟨vs, h, rfl⟩

/-- There exists a non-redundant explosion sequence of length `G.maxMcPhersonNum` for finite `G`.
-/
theorem exists_isNonRedundantExplosionSeq_maxMcPhersonNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ vs : List V, IsNonRedundantExplosionSeq G vs ∧ vs.length = maxMcPhersonNum G := by
  classical
  obtain ⟨vs, hvs⟩ := exists_isNonRedundantExplosionSeq G
  simpa [maxMcPhersonNum_def] using Nat.findGreatest_spec
    (P := fun k ↦ ∃ ws : List V, IsNonRedundantExplosionSeq G ws ∧ ws.length = k)
    hvs.nodup.length_le_card ⟨vs, hvs, rfl⟩

/-- The complete graph `⊤ : SimpleGraph V` on a finite type `V` has `maxMcPhersonNum = 0`. -/
@[simp]
theorem maxMcPhersonNum_top {V : Type*} [Fintype V] :
    maxMcPhersonNum (⊤ : SimpleGraph V) = 0 := by
  classical
  rw [maxMcPhersonNum_def, Nat.findGreatest_eq_zero_iff]
  rintro k hk _ ⟨vs, hvs, rfl⟩
  rcases hvs with _ | ⟨⟨w, hwne, hwnot⟩, _⟩
  · simp at hk
  · rw [MixedGraph.underlyingGraph_ofSimpleGraph, top_adj] at hwnot; exact hwnot hwne.symm

/-- Any non-redundant explosion sequence from `G` has length at most `Fintype.card V`. -/
theorem IsNonRedundantExplosionSeq.length_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {vs : List V} (h : IsNonRedundantExplosionSeq G vs) :
    vs.length ≤ Fintype.card V :=
  McPherson.IsNonRedundantExplosionSeq.length_le_card h

/-- `G.mcPhersonNum ≤ G.maxMcPhersonNum` for every finite simple graph `G`. -/
theorem mcPhersonNum_le_maxMcPhersonNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    mcPhersonNum G ≤ maxMcPhersonNum G := by
  obtain ⟨vs, hvs, hlen⟩ := exists_isNonRedundantExplosionSeq_maxMcPhersonNum G
  exact (mcPhersonNum_le_length_of_underlyingGraph_eq_top hvs.underlyingGraph_eq_top).trans_eq hlen

/-- `G` is McPherson stable iff `G.maxMcPhersonNum = G.mcPhersonNum`. -/
theorem isMcPhersonStable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsMcPhersonStable G ↔ maxMcPhersonNum G = mcPhersonNum G := by
  have hle := mcPhersonNum_le_maxMcPhersonNum G
  rw [isMcPhersonStable_def, mcPhersonDiscrepancy_def]; omega

/-- Every complete graph `⊤ : SimpleGraph V` is McPherson stable. -/
theorem isMcPhersonStable_top {V : Type*} [Fintype V] :
    IsMcPhersonStable (⊤ : SimpleGraph V) := by
  rw [isMcPhersonStable_iff, maxMcPhersonNum_top, mcPhersonNum_top]

/-- Any duplicate-free vertex-explosion list `vs` avoiding a maximum clique `s` of `G` and
completing `G` has length equal to `G.mcPhersonNum`. -/
theorem mcPhersonNum_eq_length_of_avoid_maxClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : Finset V} (hs : G.IsNClique G.cliqueNum s)
    {vs : List V} (hnodup : vs.Nodup) (havoid : ∀ v ∈ vs, v ∉ s)
    (htop : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤) :
    vs.length = mcPhersonNum G := by
  rw [mcPhersonNum_def]
  exact McPherson.mcPhersonNum_eq_length_of_avoid_maxClique
    (by simpa using hs) hnodup havoid htop

/-- Non-vacuity witness for `SimpleGraph.mcPhersonNum_eq_length_of_avoid_maxClique` on
`McPherson.example1Graph` with maximum clique `{0, 2, 4}` and sequence `[5, 1, 3]`. -/
theorem mcPhersonNum_eq_length_of_avoid_maxClique_nonvacuous :
    ∃ (s : Finset (Fin 6)) (vs : List (Fin 6)),
      McPherson.example1Graph.IsNClique McPherson.example1Graph.cliqueNum s ∧
      vs.Nodup ∧ (∀ v ∈ vs, v ∉ s) ∧
      (explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) vs).underlyingGraph = ⊤ :=
  ⟨{0, 2, 4}, [5, 1, 3], McPherson.example1_maxClique, by decide, by decide,
    McPherson.example1_seq1_complete⟩

/-- If `vs` has no duplicates, avoids some maximum clique `s` of `G`, and exploding `vs` produces
an underlying graph isomorphic to `H`, then `G.mcPhersonNum = H.mcPhersonNum + vs.length`. -/
theorem mcPhersonNum_eq_mcPhersonNum_add_length_of_avoid_maxClique {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset V}
    (hs : G.IsNClique G.cliqueNum s) {vs : List V} (hnodup : vs.Nodup)
    (havoid : ∀ v ∈ vs, v ∉ s)
    (hiso : Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g H)) :
    mcPhersonNum G = mcPhersonNum H + vs.length := by
  classical
  have hdisj : Disjoint s vs.toFinset := Finset.disjoint_left.mpr fun v hvs hv ↦
    havoid v (List.mem_toFinset.mp hv) hvs
  have hge_clique : G.cliqueNum + vs.length ≤
      (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph.cliqueNum := by
    have hcl : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph.IsClique
        ((s ∪ vs.toFinset : Finset V) : Set V) := by
      intro x hx y hy hne
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset] at hx hy
      rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph]
      rcases hx with hxs | hxv <;> rcases hy with hys | hyv
      · exact .inl (hs.isClique hxs hys hne)
      · exact .inr ⟨hne, .inr hyv⟩
      · exact .inr ⟨hne, .inl hxv⟩
      · exact .inr ⟨hne, .inl hxv⟩
    have hc := hcl.card_le_cliqueNum
    rwa [Finset.card_union_of_disjoint hdisj, hs.card_eq, List.toFinset_card_of_nodup hnodup] at hc
  have hle_clique : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph.cliqueNum ≤
      G.cliqueNum + vs.length := by
    obtain ⟨t, ht⟩ :=
      (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph.exists_isNClique_cliqueNum
    have hsub : G.IsClique ((t \ vs.toFinset : Finset V) : Set V) := by
      intro x hx y hy hne
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset] at hx hy
      rcases (explodeList_underlyingGraph_adj (MixedGraph.ofSimpleGraph G) vs x y).mp
        (ht.isClique hx.1 hy.1 hne) with h | ⟨_, hmem | hmem⟩
      · simpa using h
      · exact (hx.2 hmem).elim
      · exact (hy.2 hmem).elim
    have hc1 := hsub.card_le_cliqueNum
    have hc2 : #t ≤ #(t \ vs.toFinset) + #vs.toFinset :=
      (Finset.card_le_card fun x hx ↦ by
        by_cases hmem : x ∈ vs.toFinset <;> simp [hx, hmem]).trans (Finset.card_union_le _ _)
    rw [ht.card_eq, List.toFinset_card_of_nodup hnodup] at hc2
    omega
  obtain ⟨e⟩ := hiso
  rw [← Iso.mcPhersonNum_eq e, mcPhersonNum_eq_card_sub_cliqueNum,
    mcPhersonNum_eq_card_sub_cliqueNum, le_antisymm hle_clique hge_clique]
  have hle_card : G.cliqueNum + vs.length ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ (s ∪ vs.toFinset))
    rwa [Finset.card_union_of_disjoint hdisj, hs.card_eq, List.toFinset_card_of_nodup hnodup,
      Finset.card_univ] at hc
  omega

/-- Non-vacuity witness for
`SimpleGraph.mcPhersonNum_eq_mcPhersonNum_add_length_of_avoid_maxClique` on
`McPherson.example1Graph` with maximum clique `{0, 2, 4}` and partial sequence `[5, 1]`. -/
theorem mcPhersonNum_eq_mcPhersonNum_add_length_of_avoid_maxClique_nonvacuous :
    ∃ (H : SimpleGraph (Fin 6)) (s : Finset (Fin 6)) (vs : List (Fin 6)),
      McPherson.example1Graph.IsNClique McPherson.example1Graph.cliqueNum s ∧
      vs.Nodup ∧ (∀ v ∈ vs, v ∉ s) ∧
      Nonempty
        ((explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) vs).underlyingGraph ≃g
          H) := by
  let H := (explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) [5, 1]).underlyingGraph
  exact ⟨H, {0, 2, 4}, [5, 1], McPherson.example1_maxClique, by decide, by decide,
    ⟨_root_.SimpleGraph.Iso.refl⟩⟩

/-- If `vs ++ ws` is a minimum-length explosion sequence completing `G` and exploding the prefix
`vs` yields an underlying graph isomorphic to `H`, then `G.mcPhersonNum = H.mcPhersonNum +
vs.length`. -/
theorem mcPhersonNum_eq_mcPhersonNum_add_length_of_optimal_prefix {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {vs ws : List V}
    (htop : (explodeList (MixedGraph.ofSimpleGraph G) (vs ++ ws)).underlyingGraph = ⊤)
    (hopt : (vs ++ ws).length = mcPhersonNum G)
    (hiso : Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g H)) :
    mcPhersonNum G = mcPhersonNum H + vs.length := by
  let Gvs := (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph
  have hcomp (us : List V) :
      (explodeList (MixedGraph.ofSimpleGraph Gvs) us).underlyingGraph =
        (explodeList (MixedGraph.ofSimpleGraph G) (vs ++ us)).underlyingGraph := by
    ext x y
    rw [explodeList_append, explodeList_underlyingGraph_adj, explodeList_underlyingGraph_adj,
      MixedGraph.underlyingGraph_ofSimpleGraph]
  have hws_top : (explodeList (MixedGraph.ofSimpleGraph Gvs) ws).underlyingGraph = ⊤ := by
    rw [hcomp, htop]
  have hle_ws : mcPhersonNum Gvs ≤ ws.length :=
    mcPhersonNum_le_length_of_underlyingGraph_eq_top hws_top
  obtain ⟨zs, hzs_len, hzs_top⟩ := exists_explodeList_mcPhersonNum Gvs
  have hzs_G : (explodeList (MixedGraph.ofSimpleGraph G) (vs ++ zs)).underlyingGraph = ⊤ := by
    rw [← hcomp, hzs_top]
  have hle_G : mcPhersonNum G ≤ (vs ++ zs).length :=
    mcPhersonNum_le_length_of_underlyingGraph_eq_top hzs_G
  obtain ⟨e⟩ := hiso
  rw [← Iso.mcPhersonNum_eq e]
  change mcPhersonNum G = mcPhersonNum Gvs + vs.length
  rw [List.length_append] at hopt hle_G
  omega

/-- Non-vacuity witness for `SimpleGraph.mcPhersonNum_eq_mcPhersonNum_add_length_of_optimal_prefix`
on `McPherson.example1Graph` with optimal sequence `[5] ++ [1, 3]`. -/
theorem mcPhersonNum_eq_mcPhersonNum_add_length_of_optimal_prefix_nonvacuous :
    ∃ (H : SimpleGraph (Fin 6)) (vs ws : List (Fin 6)),
      (explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) (vs ++ ws)).underlyingGraph =
        ⊤ ∧
      (vs ++ ws).length = mcPhersonNum McPherson.example1Graph ∧
      Nonempty
        ((explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) vs).underlyingGraph ≃g
          H) := by
  let H := (explodeList (MixedGraph.ofSimpleGraph McPherson.example1Graph) [5]).underlyingGraph
  refine ⟨H, [5], [1, 3], McPherson.example1_seq1_complete, ?_,
    ⟨_root_.SimpleGraph.Iso.refl⟩⟩
  simp [mcPhersonNum_eq_card_sub_cliqueNum, McPherson.example1Graph_cliqueNum]

/-- A directed graph `D` is a McPherson digraph of `G` iff there exists a maximum clique `s` of `G`
and a duplicate-free enumeration `vs` of `V \ s` whose explosion on `G` yields arc relation `D`. -/
theorem isMcPhersonDigraph_iff_exists_maxClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Digraph V) :
    IsMcPhersonDigraph G D ↔
      ∃ s : Finset V, G.IsNClique G.cliqueNum s ∧
        ∃ vs : List V, vs.Nodup ∧ (∀ v ∈ vs, v ∉ s) ∧ (∀ v ∉ s, v ∈ vs) ∧
          D = ⟨(explodeList (MixedGraph.ofSimpleGraph G) vs).arc⟩ := by
  classical
  constructor
  · rintro ⟨vs, hlen, htop, rfl⟩
    have hcl : G.IsClique {v | v ∉ vs} := by
      simpa using (explodeList_underlyingGraph_eq_top_iff_isClique
        (MixedGraph.ofSimpleGraph G) vs).mp htop
    let s : Finset V := Finset.univ \ vs.toFinset
    have hs_cl : G.IsClique (s : Set V) := by
      convert hcl using 1; ext v; simp [s]
    have hs_card : s.card = Fintype.card V - vs.toFinset.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hle1 := hs_cl.card_le_cliqueNum
    have hle2 := List.toFinset_card_le vs
    have hle3 : G.cliqueNum ≤ Fintype.card V :=
      Nat.card_eq_fintype_card (α := V) ▸ G.cliqueNum_le_natCard
    rw [mcPhersonNum_eq_card_sub_cliqueNum] at hlen
    have hs_eq : s.card = G.cliqueNum := by omega
    have hnd : vs.Nodup := List.dedup_eq_self.mp
      ((List.dedup_sublist vs).eq_of_length (by change vs.toFinset.card = vs.length; omega))
    exact ⟨s, ⟨hs_cl, hs_eq⟩, vs, hnd, fun v hv hvs ↦ by simp [s, hv] at hvs,
      fun v hvs ↦ by simpa [s] using hvs, rfl⟩
  · rintro ⟨s, hs, vs, hnd, havoid, hcover, rfl⟩
    have htop : (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ := by
      rw [explodeList_underlyingGraph_eq_top_iff_isClique,
        MixedGraph.underlyingGraph_ofSimpleGraph]
      have hset : {v | v ∉ vs} = (s : Set V) := by
        ext v; exact ⟨fun hv ↦ by by_contra h; exact hv (hcover v h), fun h hv ↦ havoid v hv h⟩
      exact hset ▸ hs.isClique
    have hvs_fin : vs.toFinset = Finset.univ \ s := by
      ext v; simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun hv hvs ↦ havoid v hv hvs, fun hns ↦ hcover v hns⟩
    have hlen : vs.length = mcPhersonNum G := by
      rw [← List.toFinset_card_of_nodup hnd, hvs_fin,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hs.card_eq,
        mcPhersonNum_eq_card_sub_cliqueNum]
    exact ⟨vs, hlen, htop, rfl⟩

/-- The only McPherson digraph of a complete graph `⊤ : SimpleGraph V` is the empty digraph `⊥`.
-/
theorem isMcPhersonDigraph_top_iff {V : Type*} [Fintype V] (D : Digraph V) :
    IsMcPhersonDigraph (⊤ : SimpleGraph V) D ↔ D = ⊥ := by
  constructor
  · rintro ⟨vs, hlen, _, rfl⟩
    rw [mcPhersonNum_top, List.length_eq_zero_iff] at hlen; subst hlen; ext u v; simp
  · rintro rfl; exact ⟨[], by simp, by simp, by ext u v; simp⟩

end SimpleGraph

namespace McPherson

/-- The McPherson number of `McPherson.example1Graph` is `3`. -/
theorem example1Graph_mcPhersonNum : SimpleGraph.mcPhersonNum example1Graph = 3 := by
  rw [SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum, example1Graph_cliqueNum, Fintype.card_fin]

/-- For `example1Graph`, `[0, 2, 1, 4, 3]` is a non-redundant explosion sequence of length `5`. -/
theorem example1_seq2_isNonRedundant :
    SimpleGraph.IsNonRedundantExplosionSeq example1Graph [0, 2, 1, 4, 3] := by
  have hnu (vs : List (Fin 6)) (v w : Fin 6) (hne : w ≠ v) (h0 : ¬ example1Graph.Adj v w)
      (hv : v ∉ vs) (hw : w ∉ vs) :
      ∃ z, z ≠ v ∧
        ¬ (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs).underlyingGraph.Adj v z := by
    refine ⟨w, hne, ?_⟩
    rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph]; tauto
  exact .cons (hnu [] 0 5 (by decide) (by decide) (by decide) (by decide))
    (.cons (hnu [0] 2 5 (by decide) (by decide) (by decide) (by decide))
      (.cons (hnu [0, 2] 1 3 (by decide) (by decide) (by decide) (by decide))
        (.cons (hnu [0, 2, 1] 4 5 (by decide) (by decide) (by decide) (by decide))
          (.cons (hnu [0, 2, 1, 4] 3 5 (by decide) (by decide) (by decide) (by decide))
            (.nil example1_seq2_complete)))))

/-- For `example1Graph`, `Υ*(G) = 5`. -/
theorem example1Graph_maxMcPhersonNum : SimpleGraph.maxMcPhersonNum example1Graph = 5 := by
  refine le_antisymm ?_ (SimpleGraph.length_le_maxMcPhersonNum example1_seq2_isNonRedundant)
  obtain ⟨vs, hvs, hlen⟩ :=
    SimpleGraph.exists_isNonRedundantExplosionSeq_maxMcPhersonNum example1Graph
  have hlt : vs.length < 6 := by simpa using IsNonRedundantExplosionSeq.length_lt_card hvs
  omega

/-- For `example1Graph`, `Υ_d(G) = 2`. -/
theorem example1Graph_mcPhersonDiscrepancy :
    SimpleGraph.mcPhersonDiscrepancy example1Graph = 2 := by
  rw [SimpleGraph.mcPhersonDiscrepancy_def, example1Graph_maxMcPhersonNum,
    example1Graph_mcPhersonNum]

/-- The directed arc graph obtained by exploding `[5, 1, 3]` on `example1Graph` is a McPherson
digraph of `example1Graph`. -/
theorem example1_isMcPhersonDigraph :
    SimpleGraph.IsMcPhersonDigraph example1Graph
      ⟨(explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1, 3]).arc⟩ :=
  ⟨[5, 1, 3], by simp [example1Graph_mcPhersonNum], example1_seq1_complete, rfl⟩

/-- `C_4` (`SimpleGraph.cycleGraph 4`) is McPherson stable (`Υ*(C_4) = Υ(C_4) = 2`). -/
theorem isMcPhersonStable_cycleGraph_four :
    SimpleGraph.IsMcPhersonStable (_root_.SimpleGraph.cycleGraph 4) := by
  rw [SimpleGraph.isMcPhersonStable_iff]
  have hmc : SimpleGraph.mcPhersonNum (_root_.SimpleGraph.cycleGraph 4) = 2 := by
    rw [SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum, Fintype.card_fin]
    have hclq : (_root_.SimpleGraph.cycleGraph 4).cliqueNum = 2 := by
      have h2 : (_root_.SimpleGraph.cycleGraph 4).IsClique ({0, 1} : Finset (Fin 4)) := by decide
      refine le_antisymm ?_ (by simpa using h2.card_le_cliqueNum)
      obtain ⟨s, hs⟩ := (_root_.SimpleGraph.cycleGraph 4).exists_isNClique_cliqueNum
      by_contra! hgt
      obtain ⟨t, ht_sub, ht⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ hgt)
      have h3 : ∀ u : Finset (Fin 4), ¬ (_root_.SimpleGraph.cycleGraph 4).IsNClique 3 u := by decide
      exact h3 t ⟨hs.isClique.subset ht_sub, ht⟩
    rw [hclq]
  rw [hmc]
  refine le_antisymm ?_ ?_
  · obtain ⟨vs, hvs, hlen⟩ :=
      SimpleGraph.exists_isNonRedundantExplosionSeq_maxMcPhersonNum
        (_root_.SimpleGraph.cycleGraph 4)
    rw [← hlen]
    rcases hvs with _ | ⟨⟨w1, hw1ne, hw1not⟩, _ | ⟨⟨w2, hw2ne, hw2not⟩,
      _ | ⟨⟨w3, hw3ne, hw3not⟩, _⟩⟩⟩
    · simp
    · simp
    · simp
    exfalso
    rw [MixedGraph.underlyingGraph_ofSimpleGraph] at hw1not
    rw [explode_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph] at hw2not
    rw [explode_underlyingGraph_adj, explode_underlyingGraph_adj,
      MixedGraph.underlyingGraph_ofSimpleGraph] at hw3not
    have hbad : ∀ (a1 a2 a3 b1 b2 b3 : Fin 4),
        b1 ≠ a1 → b2 ≠ a2 → b3 ≠ a3 →
        ¬ (_root_.SimpleGraph.cycleGraph 4).Adj a1 b1 →
        ¬ ((_root_.SimpleGraph.cycleGraph 4).Adj a2 b2 ∨ a2 ≠ b2 ∧ (a2 = a1 ∨ b2 = a1)) →
        ¬ (((_root_.SimpleGraph.cycleGraph 4).Adj a3 b3 ∨ a3 ≠ b3 ∧ (a3 = a1 ∨ b3 = a1)) ∨
          a3 ≠ b3 ∧ (a3 = a2 ∨ b3 = a2)) → False := by decide
    exact hbad _ _ _ _ _ _ hw1ne hw2ne hw3ne hw1not hw2not hw3not
  · have hseq :
        SimpleGraph.IsNonRedundantExplosionSeq (_root_.SimpleGraph.cycleGraph 4) [0, 1] := by
      refine .cons ⟨2, by decide, by rw [MixedGraph.underlyingGraph_ofSimpleGraph]; decide⟩ ?_
      refine .cons ⟨3, by decide, by rw [explode_underlyingGraph_adj,
        MixedGraph.underlyingGraph_ofSimpleGraph]; decide⟩ ?_
      refine .nil ?_
      rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
      intro x y hxy
      simp only [explode_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph]
      fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide
    simpa using SimpleGraph.length_le_maxMcPhersonNum hseq

end McPherson

end Papers.arxiv_1410_8637
