module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_1404_0931.BranchTransformation
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Minimal Total Irregularity of Unicyclic Graphs (`Section 4`)

Formalization of Section 4 (lines 365--448) of Yingxue Zhu, Lihua You, and Jieshan Yang,
*The Minimal Total Irregularity of Graphs* (`main.tex`,
`arXiv:1404.0931v1`, dated 2014-04-03):

* Hanging-tree existence at every vertex of degree at least `3` in a finite unicyclic graph
  (`exists_isHangingTreeConnectingTo_of_isUnicyclic`, line 370).
* **Theorem 9** (`\label{thm9}`):
  - `(1)` for $n \ge 3$ and every unicyclic graph `G` on $n$ vertices, $\mathrm{irr}_t(G) = 0$ if
    and only if $G \cong C_n$ (`totalIrregularity_eq_zero_of_isUnicyclic_iff`);
  - `(2)` for $n \ge 4$ and every unicyclic graph $G \not\cong C_n$ on $n$ vertices,
    $\mathrm{irr}_t(G) \ge 2 n - 2$, with equality if and only if
    `degreeSeq G = 3 :: List.replicate (n - 2) 2 ++ [1]`.
* **Theorem 10** (`\label{thm10}`): for $n \ge 5$ and every unicyclic graph $G \not\cong C_n$ on
  $n$ vertices whose degree sequence is not `(3, 2, ..., 2, 1)`, $\mathrm{irr}_t(G) \ge 4 n - 8$,
  with equality if and only if `degreeSeq G = 3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1]`.
* **Remark 11** (`\label{rem11}`): summary of the first, second, and third minimal total
  irregularities of $n$-vertex unicyclic graphs for $n \ge 5$, together with explicit unicyclic
  witnesses on `Fin n` attaining each bound (`secondMinUnicyclic`, `thirdMinUnicyclic`).

## Main declarations

* `Papers.«arxiv-1404.0931».exists_isHangingTreeConnectingTo_of_isUnicyclic`
* `Papers.«arxiv-1404.0931».nonempty_iso_cycleGraph_iff_pendantCount_eq_zero`
* `Papers.«arxiv-1404.0931».totalIrregularity_eq_zero_of_isUnicyclic_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isUnicyclic_of_not_iso_cycleGraph`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isUnicyclic_of_not_iso_cycleGraph_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_four_mul_sub_eight_of_isUnicyclic`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_four_mul_sub_eight_of_isUnicyclic_iff`
* `Papers.«arxiv-1404.0931».secondMinUnicyclic`,
  `Papers.«arxiv-1404.0931».thirdMinUnicyclic`,
  `Papers.«arxiv-1404.0931».unicyclic_three_minimal_values`

## Source correspondence

* Section 4, lines 369--371: `exists_isHangingTreeConnectingTo_of_isUnicyclic`.
* Section 4, Theorem 9 (`\label{thm9}`, lines 374--401):
  `totalIrregularity_eq_zero_of_isUnicyclic_iff`,
  `totalIrregularity_ge_of_isUnicyclic_of_not_iso_cycleGraph`,
  `totalIrregularity_eq_of_isUnicyclic_of_not_iso_cycleGraph_iff`.
* Section 4, Theorem 10 (`\label{thm10}`, lines 404--443):
  `totalIrregularity_ge_four_mul_sub_eight_of_isUnicyclic`,
  `totalIrregularity_eq_four_mul_sub_eight_of_isUnicyclic_iff`.
* Section 4, Remark 11 (`\label{rem11}`, lines 445--448):
  `secondMinUnicyclic`, `thirdMinUnicyclic`, `unicyclic_three_minimal_values`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Structural Lemmas for Finite Unicyclic Graphs -/

section UnicyclicHelpers

/-- Branch-transformation preserves `IsUnicyclic` on finite graphs. -/
theorem IsBranchTransformation.isUnicyclic {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) (hU : G.IsUnicyclic) : G'.IsUnicyclic :=
  ⟨h.connected hU.1, (h.card_edgeFinset_eq).trans hU.2⟩

/-- Branch-excess identity for unicyclic graphs:
$\sum_{v : d_G(v) \ge 3} (d_G(v) - 2) = \mathrm{pendantCount}(G)$. -/
private lemma unicyclic_excess_eq_pendantCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hU : G.IsUnicyclic) :
    (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) =
      pendantCount G := by
  classical
  have hn3 := three_le_card_of_not_isAcyclic hU.not_isAcyclic
  have hpos := one_le_ncard_neighborSet_of_connected hU.1 (by omega)
  have hex := sum_ncard_neighborSet_add_pendantCount G hpos
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp_rw [← G.ncard_neighborSet] at hhand
  have hce := hU.2
  omega

private lemma count_one_degreeSeq_unicyclic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeq G).count 1 = pendantCount G := by
  classical
  have h1 : (degreeSeq G).count 1 = Multiset.count 1 (degreeSeq G : Multiset ℕ) :=
    (Multiset.coe_count 1 (degreeSeq G)).symm
  rw [h1, coe_degreeSeq_degree, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    pendantCount_eq_card_filter]
  congr 1; ext v; simp [eq_comm]

/-- Deleting a single cycle edge from a finite unicyclic graph produces a spanning tree. -/
private lemma isTree_deleteEdges_of_mem_cycle_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) {x y : V} (he : s(x, y) ∈ c.edges) :
    (G.deleteEdges {s(x, y)}).IsTree := by
  classical
  have hadj : G.Adj x y := c.adj_of_mem_edges he
  have hnb : ¬G.IsBridge s(x, y) := fun hb ↦ hb.notMem_edges_of_isCycle hc he
  have hconn' : (G.deleteEdges {s(x, y)}).Connected :=
    hU.1.preconnected.connected_deleteEdges_of_not_isBridge hnb
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn', ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← (G.deleteEdges {s(x, y)}).edgeFinset_card]
  have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  have hef : (G.deleteEdges {s(x, y)}).edgeFinset = G.edgeFinset.erase s(x, y) := by
    ext e
    rw [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, mem_edgeFinset, and_comm]
  have h3 := three_le_card_of_not_isAcyclic hU.not_isAcyclic
  rw [hef, Finset.card_erase_of_mem hmem, hU.2]
  omega

/-- Every `cycleGraph n` with `3 ≤ n` is unicyclic. -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg2 : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := fun _ ↦
    cycleGraph_degree_three_le
  simp only [hdeg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  rw [Fintype.card_fin]
  omega

/-- Degree sequence of `cycleGraph n` for `3 ≤ n`: `List.replicate n 2`. -/
theorem degreeSeq_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) :
    degreeSeq (cycleGraph n) = List.replicate n 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hU := isUnicyclic_cycleGraph hn3
  have hpos : ∀ v : Fin (m + 3), 1 ≤ ((cycleGraph (m + 3)).neighborSet v).ncard := fun v ↦ by
    rw [(cycleGraph (m + 3)).ncard_neighborSet, cycleGraph_degree_three_le]; omega
  have hex0 :
      (∑ v : Fin (m + 3), if 3 ≤ ((cycleGraph (m + 3)).neighborSet v).ncard then
        ((cycleGraph (m + 3)).neighborSet v).ncard - 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [(cycleGraph (m + 3)).ncard_neighborSet, cycleGraph_degree_three_le]; simp
  have hp0 : pendantCount (cycleGraph (m + 3)) = 0 := by
    have := unicyclic_excess_eq_pendantCount hU; omega
  have hds := degreeSeq_of_excess_eq_zero (cycleGraph (m + 3)) hpos hex0
  simpa [hp0, Fintype.card_fin] using hds

private lemma cycleGraph_adj_iff_pathGraph_or_endpoints {k : ℕ} (hk3 : 3 ≤ k) (x y : Fin k) :
    (cycleGraph k).Adj x y ↔
      (pathGraph k).Adj x y ∨ s(x, y) = s((⟨0, by omega⟩ : Fin k), ⟨k - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [cycleGraph_adj', pathGraph_adj, Sym2.eq_iff]
  simp only [Fin.ext_iff]
  have hx := x.2
  have hy := y.2
  constructor
  · intro h
    by_cases hxy_le : y.1 ≤ x.1
    · have hsub1 : (x - y).val = x.1 - y.1 := Fin.sub_val_of_le hxy_le
      by_cases hyx_le : x.1 ≤ y.1
      · have : x = y := Fin.ext (by omega)
        rw [this, sub_self] at h
        simp at h
      · have hsub2 : (y - x).val = (m + 3) + y.1 - x.1 :=
          Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))
        rw [hsub1, hsub2] at h
        omega
    · have hsub2 : (y - x).val = y.1 - x.1 := Fin.sub_val_of_le (by omega)
      have hsub1 : (x - y).val = (m + 3) + x.1 - y.1 :=
        Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))
      rw [hsub1, hsub2] at h
      omega
  · rintro ((h | h) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · right; rw [Fin.sub_val_of_le (by omega)]; omega
    · left; rw [Fin.sub_val_of_le (by omega)]; omega
    · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · right; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega

/-- A finite unicyclic graph `G` on $n$ vertices is isomorphic to `cycleGraph n` if and only if
`pendantCount G = 0`. -/
theorem nonempty_iso_cycleGraph_iff_pendantCount_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ↔ pendantCount G = 0 := by
  classical
  have hn3 := three_le_card_of_not_isAcyclic hU.not_isAcyclic
  constructor
  · rintro ⟨e⟩
    have hds : degreeSeq G = degreeSeq (cycleGraph (Fintype.card V)) := Iso.degreeSeq_eq e
    rw [degreeSeq_cycleGraph hn3] at hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq_unicyclic, List.count_replicate, ite_eq_right (by decide)] at hc
    exact hc
  · intro hp0
    have hex0 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 0 := by
      have := unicyclic_excess_eq_pendantCount hU; omega
    have hpos := one_le_ncard_neighborSet_of_connected hU.1 (by omega)
    have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦ by
      have hv1 := hpos v
      have hv_ne1 : (G.neighborSet v).ncard ≠ 1 := by
        intro h1
        have hmem : v ∈ Finset.univ.filter (fun x : V ↦ G.degree x = 1) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ v, by rwa [← G.ncard_neighborSet]⟩
        have hpos_p : 0 < pendantCount G := by
          rw [pendantCount_eq_card_filter]; exact Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      have hv_le2 : (G.neighborSet v).ncard ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ (G.neighborSet v).ncard := by omega
        have hle := Finset.single_le_sum
          (f := fun x : V ↦ if 3 ≤ (G.neighborSet x).ncard then (G.neighborSet x).ncard - 2 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        simp only [h3, ↓reduceIte] at hle
        omega
      rw [← G.ncard_neighborSet]; omega
    obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hU.not_isAcyclic
    have he₀ : s(v₀, c.snd) ∈ c.edges := by
      cases c with
      | nil => exact absurd Walk.Nil.nil hc.not_nil
      | cons hadj _ => simp
    have hadj₀ : G.Adj v₀ c.snd := c.adj_of_mem_edges he₀
    let T := G.deleteEdges {s(v₀, c.snd)}
    have hT : T.IsTree := isTree_deleteEdges_of_mem_cycle_of_isUnicyclic hU hc he₀
    have hT_deg_le : ∀ v : V, T.degree v ≤ 2 := fun v ↦
      (degree_le_of_le (sdiff_le : T ≤ G)).trans (hdeg2 v).le
    obtain ⟨f⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hT_deg_le
    set n := Fintype.card V
    have hdeg_T_ne : ∀ v : V, v ≠ v₀ → v ≠ c.snd → T.degree v = 2 := fun v hv1 hv2 ↦ by
      have heq_nb : T.neighborFinset v = G.neighborFinset v := by
        ext w
        simp only [mem_neighborFinset, T, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hv1 h1
        · exact hv2 h1
      rw [← card_neighborFinset_eq_degree, heq_nb, card_neighborFinset_eq_degree, hdeg2 v]
    have hpath_end_deg1 : (pathGraph n).degree ⟨0, by omega⟩ = 1 ∧
        (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
      constructor
      · rw [← card_neighborFinset_eq_degree]
        have hset : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
          ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset, Finset.card_singleton]
      · rw [← card_neighborFinset_eq_degree]
        have hset : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
          ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset, Finset.card_singleton]
    have hend0 : f.symm ⟨0, by omega⟩ = v₀ ∨ f.symm ⟨0, by omega⟩ = c.snd := by
      by_contra! hne
      have hd := hdeg_T_ne _ hne.1 hne.2
      rw [← f.degree_eq, f.apply_symm_apply, hpath_end_deg1.1] at hd
      omega
    have hendN : f.symm ⟨n - 1, by omega⟩ = v₀ ∨ f.symm ⟨n - 1, by omega⟩ = c.snd := by
      by_contra! hne
      have hd := hdeg_T_ne _ hne.1 hne.2
      rw [← f.degree_eq, f.apply_symm_apply, hpath_end_deg1.2] at hd
      omega
    have h0_ne_N : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hpair_eq : s(f v₀, f c.snd) = s((⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩) := by
      rcases hend0 with h0 | h0 <;> rcases hendN with hN | hN
      · exact absurd (f.symm.injective (h0.trans hN.symm)) h0_ne_N
      · have hv0 : f v₀ = ⟨0, by omega⟩ := by rw [← h0, f.apply_symm_apply]
        have hcs : f c.snd = ⟨n - 1, by omega⟩ := by rw [← hN, f.apply_symm_apply]
        rw [hv0, hcs]
      · have hv0 : f v₀ = ⟨n - 1, by omega⟩ := by rw [← hN, f.apply_symm_apply]
        have hcs : f c.snd = ⟨0, by omega⟩ := by rw [← h0, f.apply_symm_apply]
        rw [hv0, hcs, Sym2.eq_swap]
      · exact absurd (f.symm.injective (h0.trans hN.symm)) h0_ne_N
    refine ⟨{ toEquiv := f.toEquiv, map_rel_iff' := ?_ }⟩
    intro a b
    change (cycleGraph n).Adj (f a) (f b) ↔ G.Adj a b
    have hT_iff : (pathGraph n).Adj (f a) (f b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v₀, c.snd) :=
      f.map_adj_iff.trans (by simp [T, deleteEdges_adj])
    have hpair_iff : s(f a, f b) = s((⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩) ↔
        s(a, b) = s(v₀, c.snd) := by
      rw [← hpair_eq]
      simp only [Sym2.eq_iff, f.injective.eq_iff]
    rw [cycleGraph_adj_iff_pathGraph_or_endpoints hn3 (f a) (f b), hT_iff, hpair_iff]
    constructor
    · rintro (⟨hab, _⟩ | heq)
      · exact hab
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj₀
        · exact hadj₀.symm
    · intro hab
      by_cases heq : s(a, b) = s(v₀, c.snd)
      · exact Or.inr heq
      · exact Or.inl ⟨hab, heq⟩

private lemma notMem_edges_of_isPath_of_ne_snd {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (w : V) (hw : ¬p.Nil → w ≠ p.snd) :
    s(a, w) ∉ p.edges := by
  intro hmem
  cases p with
  | nil => simp at hmem
  | @cons _ nxt _ hadj_p p' =>
    obtain ⟨_, ha_not⟩ := (Walk.cons_isPath_iff hadj_p p').mp hp
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hh | ht
    · apply hw Walk.not_nil_cons
      rw [Walk.snd_cons]
      rcases Sym2.eq_iff.mp hh with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hadj_p (G.loopless.irrefl _)
    · exact ha_not (Walk.fst_mem_support_of_mem_edges p' ht)

private lemma hanging_of_bridge_unicyclic {V : Type*} {G : SimpleGraph V} {v₀ w₀ u w : V}
    (hT₀ : (G.deleteEdges {s(v₀, w₀)}).IsTree) (huw : G.Adj u w) (hbr : G.IsBridge s(u, w))
    (huv0 : (G.deleteEdges {s(u, w)}).Reachable u v₀) :
    IsHangingTreeAt G {z : V | (G.deleteEdges {s(u, w)}).Reachable w z} u w := by
  let H := G.deleteEdges {s(u, w)}
  let S : Set V := {z : V | H.Reachable w z}
  have hu_not_S : u ∉ S := fun huS ↦ hbr huS.symm
  have hv0_not_S : v₀ ∉ S := fun hv0S ↦ hbr (huv0.trans hv0S.symm)
  have hw_in_S : w ∈ S := Reachable.rfl
  have hcut : ∀ x ∉ S, ∀ y ∈ S, G.Adj x y → x = u ∧ y = w := by
    intro x hxS y hyS hxy
    by_cases he : s(x, y) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hyS hu_not_S
    · have hadjH : H.Adj y x := deleteEdges_adj.mpr
        ⟨hxy.symm, fun h ↦ he (Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h))⟩
      exact absurd (hyS.trans hadjH.reachable) hxS
  have hind_eq : G.induce S = H.induce S := by
    ext ⟨a, haS⟩ ⟨b, hbS⟩
    simp only [induce_adj, H, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun hab ↦ ⟨hab, ?_⟩, fun hab ↦ hab.1⟩
    rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact hu_not_S haS
    · exact hu_not_S hbS
  have hconnS : (G.induce S).Connected := by
    rw [hind_eq]
    have : Nonempty S := ⟨⟨w, hw_in_S⟩⟩
    have hw_reach : ∀ z : S, (H.induce S).Reachable ⟨w, hw_in_S⟩ z := fun ⟨z, hzS⟩ ↦ by
      obtain ⟨p⟩ := hzS
      have hsupp : ∀ v ∈ p.support, v ∈ S := fun v hv ↦ by
        obtain ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp hv
        exact ⟨q⟩
      exact ⟨(p.induce S hsupp).copy rfl rfl⟩
    exact ⟨fun a b ↦ (hw_reach a).symm.trans (hw_reach b)⟩
  have hind_T0 : G.induce S = (G.deleteEdges {s(v₀, w₀)}).induce S := by
    ext ⟨a, haS⟩ ⟨b, hbS⟩
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun hab ↦ ⟨hab, ?_⟩, fun hab ↦ hab.1⟩
    rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact hv0_not_S haS
    · exact hv0_not_S hbS
  have hacycS : (G.induce S).IsAcyclic := by
    rw [hind_T0]; exact hT₀.isAcyclic.induce S
  exact ⟨⟨hconnS, hacycS⟩, hu_not_S, hw_in_S, huw, hcut⟩

/-- Every vertex `u` of degree at least `3` in a finite unicyclic graph `G` has a hanging tree of
`G` connecting to `u`. -/
theorem exists_isHangingTreeConnectingTo_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) {u : V}
    (hu : 3 ≤ (G.neighborSet u).ncard) :
    ∃ S : Set V, IsHangingTreeConnectingTo G S u := by
  classical
  obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hU.not_isAcyclic
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ w₀ _ hadj₀ qt =>
    have he₀ : s(v₀, w₀) ∈ (Walk.cons hadj₀ qt).edges := by simp
    let T₀ := G.deleteEdges {s(v₀, w₀)}
    have hT₀ : T₀.IsTree := isTree_deleteEdges_of_mem_cycle_of_isUnicyclic hU hc he₀
    obtain ⟨_, hnot_qt⟩ := (Walk.cons_isCycle_iff qt hadj₀).mp hc
    let P_T : T₀.Walk w₀ v₀ :=
      qt.toDeleteEdges {s(v₀, w₀)} fun e he hmem ↦
        hnot_qt ((Set.mem_singleton_iff.mp hmem) ▸ he)
    let C : G.Walk v₀ v₀ := Walk.cons hadj₀ qt
    have hC : C.IsCycle := hc
    have mem_C_of_not_bridge :
        ∀ {a b : V}, G.Adj a b → ¬G.IsBridge s(a, b) → s(a, b) ∈ C.edges := by
      intro a b hab hnb
      by_cases he0 : s(a, b) = s(v₀, w₀)
      · simp [C, he0]
      · apply List.mem_cons_of_mem
        by_contra hnot_PG
        have hnot_PT : s(a, b) ∉ P_T.edges := by
          rwa [Walk.edges_transfer]
        have hab_T : T₀.Adj a b := deleteEdges_adj.mpr ⟨hab, he0⟩
        have hbr_T : T₀.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT₀.isAcyclic hab_T
        have hreach_e0 : (T₀.deleteEdges {s(a, b)}).Reachable v₀ w₀ :=
          ⟨(P_T.toDeleteEdges {s(a, b)} fun e he h_eq ↦
            hnot_PT ((Set.mem_singleton_iff.mp h_eq) ▸ he)).reverse⟩
        obtain ⟨q⟩ := isBridge_iff.not_left.mp hnb
        have hreach_ab : (T₀.deleteEdges {s(a, b)}).Reachable a b := by
          suffices ∀ {r s : V} (p : (G.deleteEdges {s(a, b)}).Walk r s),
              (T₀.deleteEdges {s(a, b)}).Reachable r s from this q
          intro r s p
          induction p with
          | nil => exact Reachable.rfl
          | @cons r t s hrt p' ih =>
            rw [deleteEdges_adj, Set.mem_singleton_iff] at hrt
            by_cases hr0 : s(r, t) = s(v₀, w₀)
            · rcases Sym2.eq_iff.mp hr0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hreach_e0.trans ih
              · exact hreach_e0.symm.trans ih
            · have hadj2 : (T₀.deleteEdges {s(a, b)}).Adj r t := by
                rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
                exact ⟨⟨hrt.1, hr0⟩, hrt.2⟩
              exact hadj2.reachable.trans ih
        exact hbr_T hreach_ab
    by_cases huC : u ∈ C.support
    · set Cr := C.rotate u huC
      have hCr : Cr.IsCycle := hC.rotate huC
      have inc_Cr : ∀ w : V, s(u, w) ∈ C.edges → w = Cr.snd ∨ w = Cr.penultimate := by
        intro w hwC
        have hmem : s(u, w) ∈ Cr.edges := ((Walk.rotate_edges C u huC).mem_iff).mpr hwC
        suffices ∀ (R : G.Walk u u), R.IsCycle → s(u, w) ∈ R.edges →
            w = R.snd ∨ w = R.penultimate from this Cr hCr hmem
        intro R hR hmemR
        cases R with
        | nil => exact absurd Walk.Nil.nil hR.not_nil
        | @cons _ z _ huz q_tail =>
          have hq_path : q_tail.IsPath := (Walk.cons_isCycle_iff q_tail huz).mp hR |>.1
          rw [Walk.edges_cons, List.mem_cons] at hmemR
          rcases hmemR with hhead | htail
          · left
            rw [Walk.snd_cons]
            rcases Sym2.eq_iff.mp hhead with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd huz (G.loopless.irrefl _)
          · right
            have hmem_rev : s(u, w) ∈ q_tail.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact htail
            have hw_eq : w = q_tail.reverse.snd := by
              by_contra hne
              exact notMem_edges_of_isPath_of_ne_snd q_tail.reverse hq_path.reverse w
                (fun _ ↦ hne) hmem_rev
            rw [Walk.snd_reverse] at hw_eq
            rw [hw_eq]
            cases q_tail with
            | nil => simp at htail
            | cons _ _ => simp [Walk.penultimate]
      have hcard_ge3 : 3 ≤ (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree, ← G.ncard_neighborSet]; exact hu
      have hnot_sub : ¬G.neighborFinset u ⊆ {Cr.snd, Cr.penultimate} := fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      obtain ⟨w, hw_mem, hw_not_pair⟩ := Finset.not_subset.mp hnot_sub
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_mem
      have hw_not_C : s(u, w) ∉ C.edges := fun hC_mem ↦ by
        rcases inc_Cr w hC_mem with rfl | rfl <;> simp at hw_not_pair
      have hbr : G.IsBridge s(u, w) := by
        by_contra hnb
        exact hw_not_C (mem_C_of_not_bridge huw hnb)
      let q_uv0 := C.dropUntil u huC
      have hq_not : s(u, w) ∉ q_uv0.edges := fun hmem ↦ by
        have hspec : (C.takeUntil u huC).append q_uv0 = C := C.take_spec huC
        have : s(u, w) ∈ C.edges := by
          rw [← hspec, Walk.edges_append]; exact List.mem_append_right _ hmem
        exact hw_not_C this
      have huv0 : (G.deleteEdges {s(u, w)}).Reachable u v₀ :=
        ⟨q_uv0.toDeleteEdges {s(u, w)} fun e he h_eq ↦
          hq_not ((Set.mem_singleton_iff.mp h_eq) ▸ he)⟩
      exact ⟨_, w, hanging_of_bridge_unicyclic hT₀ huw hbr huv0⟩
    · have hall_br : ∀ w ∈ G.neighborFinset u, G.IsBridge s(u, w) := fun w hw ↦ by
        by_contra hnb
        have heC := mem_C_of_not_bridge ((mem_neighborFinset G u w).mp hw) hnb
        exact huC (Walk.fst_mem_support_of_mem_edges C heC)
      obtain ⟨p, hp⟩ := (hU.1 u v₀).exists_isPath
      have hcard_ge3 : 3 ≤ (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree, ← G.ncard_neighborSet]; exact hu
      have her_pos : 0 < ((G.neighborFinset u).erase p.snd).card := by
        by_cases hmem_snd : p.snd ∈ G.neighborFinset u
        · rw [Finset.card_erase_of_mem hmem_snd]; omega
        · rw [Finset.erase_eq_of_notMem hmem_snd]; omega
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp her_pos
      have hne_snd : w ≠ p.snd := (Finset.mem_erase.mp hw_er).1
      have hw_mem : w ∈ G.neighborFinset u := (Finset.mem_erase.mp hw_er).2
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_mem
      have hp_not : s(u, w) ∉ p.edges :=
        notMem_edges_of_isPath_of_ne_snd p hp w (fun _ ↦ hne_snd)
      have huv0 : (G.deleteEdges {s(u, w)}).Reachable u v₀ :=
        ⟨p.toDeleteEdges {s(u, w)} fun e he h_eq ↦
          hp_not ((Set.mem_singleton_iff.mp h_eq) ▸ he)⟩
      exact ⟨_, w, hanging_of_bridge_unicyclic hT₀ huw (hall_br w hw_mem) huv0⟩

private lemma unicyclic_step_down {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hp2 : 2 ≤ pendantCount G) :
    ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
      G'.IsUnicyclic ∧ pendantCount G' = pendantCount G - 1 ∧
      totalIrregularity G' < totalIrregularity G := by
  classical
  have hex_pos :
      0 < ∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0 := by
    have := unicyclic_excess_eq_pendantCount hU; omega
  obtain ⟨z, _, hz⟩ := Finset.sum_pos_iff.mp hex_pos
  have hz3 : 3 ≤ (G.neighborSet z).ncard := by split_ifs at hz with h3 <;> [exact h3; omega]
  obtain ⟨G', u', v', hBT⟩ :=
    exists_isBranchTransformation_of_connected hU.1 hp2 ⟨z, hz3⟩
  exact ⟨G', inferInstance, hBT.isUnicyclic hU, hBT.pendantCount_eq,
    totalIrregularity_lt_of_isBranchTransformation hBT⟩

/-- Evaluation of `listTotalIrregularity` on the unicyclic extremal degree sequences. -/
private lemma listTotalIrregularity_unicyclic_two {n : ℕ} (hn2 : 2 ≤ n) :
    listTotalIrregularity (3 :: List.replicate (n - 2) 2 ++ [1]) = 2 * n - 2 := by
  have h := listTotalIrregularity_append_replicate [3] (n - 2) 1 (by simp)
  have hl0 : listTotalIrregularity [3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma listTotalIrregularity_unicyclic_four_head {n : ℕ} (hn3 : 3 ≤ n) :
    listTotalIrregularity (4 :: List.replicate (n - 3) 2 ++ [1, 1]) = 4 * n - 6 := by
  have h := listTotalIrregularity_append_replicate [4] (n - 3) 2 (by simp)
  have hl0 : listTotalIrregularity [4] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma listTotalIrregularity_unicyclic_three {n : ℕ} (hn4 : 4 ≤ n) :
    listTotalIrregularity (3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1]) = 4 * n - 8 := by
  have h := listTotalIrregularity_append_replicate [3, 3] (n - 4) 2 (by simp)
  have hl0 : listTotalIrregularity [3, 3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma pendantCount_eq_one_iff_degreeSeq_unicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) :
    pendantCount G = 1 ↔
      degreeSeq G = 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1] := by
  have hn3 := three_le_card_of_not_isAcyclic hU.not_isAcyclic
  constructor
  · intro hp1
    have hex1 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 1 := by
      have := unicyclic_excess_eq_pendantCount hU; omega
    have hpos := one_le_ncard_neighborSet_of_connected hU.1 (by omega)
    have hds := degreeSeq_of_excess_eq_one G hpos hex1
    rw [hp1, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at hds
    exact hds
  · intro hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq_unicyclic, List.count_append, List.count_cons_of_ne (by decide),
      List.count_replicate, ite_eq_right (by decide)] at hc
    simpa using hc

end UnicyclicHelpers

/-! ### 2. First and Second Minimal Total Irregularity of Unicyclic Graphs -/

section Theorem9

/-- For every finite unicyclic graph `G`, $\mathrm{irr}_t(G) = 0$ if and only if
`Nonempty (G ≃g cycleGraph (Fintype.card V))`. -/
theorem totalIrregularity_eq_zero_of_isUnicyclic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) :
    totalIrregularity G = 0 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have : Nonempty V := hU.1.nonempty
  rw [nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU, totalIrregularity_eq_zero_iff]
  have hn3 := three_le_card_of_not_isAcyclic hU.not_isAcyclic
  have hpos := one_le_ncard_neighborSet_of_connected hU.1 (by omega)
  constructor
  · rintro ⟨d, hd⟩
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by
      calc ∑ v : V, G.degree v
          = ∑ _v : V, d := Finset.sum_congr rfl fun v _ ↦ hd v
        _ = Fintype.card V * d := by simp
    have hd2 : d = 2 := by have := hU.2; nlinarith
    subst hd2
    rw [pendantCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [hd v]; decide
  · intro hp0
    refine ⟨2, fun v ↦ ?_⟩
    have hex0 :
        (∑ x : V, if 3 ≤ (G.neighborSet x).ncard then (G.neighborSet x).ncard - 2 else 0) = 0 := by
      have := unicyclic_excess_eq_pendantCount hU; omega
    have hv1 := hpos v
    have hv_ne1 : (G.neighborSet v).ncard ≠ 1 := by
      intro h1
      have hmem : v ∈ Finset.univ.filter (fun x : V ↦ G.degree x = 1) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ v, by rwa [← G.ncard_neighborSet]⟩
      have hpos_p : 0 < pendantCount G := by
        rw [pendantCount_eq_card_filter]; exact Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    have hv_le2 : (G.neighborSet v).ncard ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ (G.neighborSet v).ncard := by omega
      have hle := Finset.single_le_sum
        (f := fun x : V ↦ if 3 ≤ (G.neighborSet x).ncard then (G.neighborSet x).ncard - 2 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      simp only [h3, ↓reduceIte] at hle
      omega
    rw [← G.ncard_neighborSet]; omega

/-- For every finite unicyclic graph `G` on $n \ge 4$ vertices with $G \not\cong C_n$,
$2 n - 2 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isUnicyclic_of_not_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hn4 : 4 ≤ Fintype.card V)
    (hnotC : ¬Nonempty (G ≃g cycleGraph (Fintype.card V))) :
    2 * Fintype.card V - 2 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      H.IsUnicyclic → 1 ≤ k → pendantCount H = k →
      2 * Fintype.card V - 2 ≤ totalIrregularity H by
    have hne0 : pendantCount G ≠ 0 :=
      mt (nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU).mpr hnotC
    exact this (pendantCount G) hU (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hHU hk1 hk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · have hds := (pendantCount_eq_one_iff_degreeSeq_unicyclic hHU).mp hk
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_unicyclic_two (by omega)]
    · obtain ⟨H', _, hU', hp', hlt⟩ := unicyclic_step_down hHU (by omega)
      have hle := ih (k - 1) (by omega) hU' (by omega) (by rw [hp', hk])
      omega

/-- For every finite unicyclic graph `G` on $n \ge 4$ vertices with $G \not\cong C_n$,
$\mathrm{irr}_t(G) = 2 n - 2$ if and only if
`degreeSeq G = 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]`. -/
theorem totalIrregularity_eq_of_isUnicyclic_of_not_iso_cycleGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hn4 : 4 ≤ Fintype.card V)
    (hnotC : ¬Nonempty (G ≃g cycleGraph (Fintype.card V))) :
    totalIrregularity G = 2 * Fintype.card V - 2 ↔
      degreeSeq G = 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1] := by
  rw [← pendantCount_eq_one_iff_degreeSeq_unicyclic hU]
  constructor
  · intro heq
    have hne0 : pendantCount G ≠ 0 :=
      mt (nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU).mpr hnotC
    by_contra hne1
    obtain ⟨G', _, hU', hp', hlt⟩ := unicyclic_step_down hU (by omega)
    have hnotC' : ¬Nonempty (G' ≃g cycleGraph (Fintype.card V)) := by
      rw [nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU', hp']; omega
    have hge := totalIrregularity_ge_of_isUnicyclic_of_not_iso_cycleGraph hU' hn4 hnotC'
    omega
  · intro hp1
    have hds := (pendantCount_eq_one_iff_degreeSeq_unicyclic hU).mp hp1
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_unicyclic_two (by omega)]

end Theorem9

/-! ### 3. Third Minimal Total Irregularity of Unicyclic Graphs -/

section Theorem10

/-- For every finite unicyclic graph `G` on $n \ge 5$ vertices with $G \not\cong C_n$ and
`degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]`,
$4 n - 8 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_four_mul_sub_eight_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hn5 : 5 ≤ Fintype.card V)
    (hnotC : ¬Nonempty (G ≃g cycleGraph (Fintype.card V)))
    (hnot2 : degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]) :
    4 * Fintype.card V - 8 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      H.IsUnicyclic → 2 ≤ k → pendantCount H = k →
      4 * Fintype.card V - 8 ≤ totalIrregularity H by
    have hne0 : pendantCount G ≠ 0 :=
      mt (nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU).mpr hnotC
    have hne1 : pendantCount G ≠ 1 :=
      mt (pendantCount_eq_one_iff_degreeSeq_unicyclic hU).mp hnot2
    exact this (pendantCount G) hU (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hHU hk2 hk
    rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
    · have hex2 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 2 := by
        have := unicyclic_excess_eq_pendantCount hHU; omega
      have hpos := one_le_ncard_neighborSet_of_connected hHU.1 (by omega)
      rcases degreeSeq_of_excess_eq_two H hpos hex2 with hds4 | hds33
      · rw [hk, show Fintype.card V - 1 - 2 = Fintype.card V - 3 by omega,
          show List.replicate 2 1 = [1, 1] from rfl] at hds4
        rw [totalIrregularity_eq_listTotalIrregularity, hds4,
          listTotalIrregularity_unicyclic_four_head (by omega)]
        omega
      · rw [hk, show Fintype.card V - 2 - 2 = Fintype.card V - 4 by omega,
          show List.replicate 2 1 = [1, 1] from rfl] at hds33
        rw [totalIrregularity_eq_listTotalIrregularity, hds33,
          listTotalIrregularity_unicyclic_three (by omega)]
    · obtain ⟨H', _, hU', hp', hlt⟩ := unicyclic_step_down hHU (by omega)
      have hle := ih (k - 1) (by omega) hU' (by omega) (by rw [hp', hk])
      omega

/-- For every finite unicyclic graph `G` on $n \ge 5$ vertices with $G \not\cong C_n$ and
`degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]`,
$\mathrm{irr}_t(G) = 4 n - 8$ if and only if
`degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1]`. -/
theorem totalIrregularity_eq_four_mul_sub_eight_of_isUnicyclic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hn5 : 5 ≤ Fintype.card V)
    (hnotC : ¬Nonempty (G ≃g cycleGraph (Fintype.card V)))
    (hnot2 : degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]) :
    totalIrregularity G = 4 * Fintype.card V - 8 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1] := by
  constructor
  · intro heq
    have hne0 : pendantCount G ≠ 0 :=
      mt (nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU).mpr hnotC
    have hne1 : pendantCount G ≠ 1 :=
      mt (pendantCount_eq_one_iff_degreeSeq_unicyclic hU).mp hnot2
    have hp2 : pendantCount G = 2 := by
      by_contra hne2
      obtain ⟨G', _, hU', hp', hlt⟩ := unicyclic_step_down hU (by omega)
      have hnotC' : ¬Nonempty (G' ≃g cycleGraph (Fintype.card V)) := by
        rw [nonempty_iso_cycleGraph_iff_pendantCount_eq_zero hU', hp']; omega
      have hnot2' : degreeSeq G' ≠ 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1] := by
        intro hds'
        have := (pendantCount_eq_one_iff_degreeSeq_unicyclic hU').mpr hds'
        omega
      have hge := totalIrregularity_ge_four_mul_sub_eight_of_isUnicyclic hU' hn5 hnotC' hnot2'
      omega
    have hex2 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 2 := by
      have := unicyclic_excess_eq_pendantCount hU; omega
    have hpos := one_le_ncard_neighborSet_of_connected hU.1 (by omega)
    rcases degreeSeq_of_excess_eq_two G hpos hex2 with hds4 | hds33
    · rw [hp2, show Fintype.card V - 1 - 2 = Fintype.card V - 3 by omega,
        show List.replicate 2 1 = [1, 1] from rfl] at hds4
      rw [totalIrregularity_eq_listTotalIrregularity, hds4,
        listTotalIrregularity_unicyclic_four_head (by omega)] at heq
      omega
    · rw [hp2, show Fintype.card V - 2 - 2 = Fintype.card V - 4 by omega,
        show List.replicate 2 1 = [1, 1] from rfl] at hds33
      exact hds33
  · intro hds33
    rw [totalIrregularity_eq_listTotalIrregularity, hds33,
      listTotalIrregularity_unicyclic_three (by omega)]

end Theorem10

/-! ### 4. Remark 11 (`\label{rem11}`): Extremal Unicyclic Witnesses and Combined Ranking -/

section Remark11

/-- Canonical $n$-vertex unicyclic graph (`4 ≤ n`) with degree sequence `(3, 2, ..., 2, 1)`:
cycle on `0, ..., n - 2` (with closing edge `{0, n - 2}`) plus leaf `n - 1` attached to `0`. -/
def secondMinUnicyclic (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    ((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
      ((i.1 = 0 ∧ j.1 + 2 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 4 ≤ n)) ∨
      ((i.1 = 0 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 1 = n ∧ 4 ≤ n))
  symm := ⟨fun _ _ h ↦ by grind⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem adj_secondMinUnicyclic_iff {n : ℕ} {i j : Fin n} :
    (secondMinUnicyclic n).Adj i j ↔
      (((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
        ((i.1 = 0 ∧ j.1 + 2 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 4 ≤ n)) ∨
        ((i.1 = 0 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 1 = n ∧ 4 ≤ n))) :=
  Iff.rfl

/-- Decidable adjacency relation on `secondMinUnicyclic n`. -/
instance instDecidableRelSecondMinUnicyclic (n : ℕ) : DecidableRel (secondMinUnicyclic n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    ((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
      ((i.1 = 0 ∧ j.1 + 2 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 4 ≤ n)) ∨
      ((i.1 = 0 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 1 = n ∧ 4 ≤ n))))

/-- Canonical $n$-vertex unicyclic graph (`5 ≤ n`) with degree sequence `(3, 3, 2, ..., 2, 1, 1)`:
cycle on `0, ..., n - 3` (with closing edge `{0, n - 3}`) plus leaves `n - 2` at `0` and `n - 1`
at `1`. -/
def thirdMinUnicyclic (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    ((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
      ((i.1 = 0 ∧ j.1 + 3 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 3 = n ∧ 5 ≤ n)) ∨
      ((i.1 = 0 ∧ j.1 + 2 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 5 ≤ n)) ∨
      ((i.1 = 1 ∧ j.1 + 1 = n ∧ 5 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 5 ≤ n))
  symm := ⟨fun _ _ h ↦ by grind⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem adj_thirdMinUnicyclic_iff {n : ℕ} {i j : Fin n} :
    (thirdMinUnicyclic n).Adj i j ↔
      (((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
        ((i.1 = 0 ∧ j.1 + 3 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 3 = n ∧ 5 ≤ n)) ∨
        ((i.1 = 0 ∧ j.1 + 2 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 5 ≤ n)) ∨
        ((i.1 = 1 ∧ j.1 + 1 = n ∧ 5 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 5 ≤ n))) :=
  Iff.rfl

/-- Decidable adjacency relation on `thirdMinUnicyclic n`. -/
instance instDecidableRelThirdMinUnicyclic (n : ℕ) : DecidableRel (thirdMinUnicyclic n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    ((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
      ((i.1 = 0 ∧ j.1 + 3 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 3 = n ∧ 5 ≤ n)) ∨
      ((i.1 = 0 ∧ j.1 + 2 = n ∧ 5 ≤ n) ∨ (j.1 = 0 ∧ i.1 + 2 = n ∧ 5 ≤ n)) ∨
      ((i.1 = 1 ∧ j.1 + 1 = n ∧ 5 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 5 ≤ n))))

private lemma spine_reach_unicyclic {n m : ℕ} {G : SimpleGraph (Fin n)} (hm : m < n)
    (hadj : ∀ k : ℕ, (hk : k + 1 ≤ m) → G.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩) :
    ∀ k : ℕ, (hk : k ≤ m) → G.Reachable ⟨0, by omega⟩ ⟨k, by omega⟩
  | 0, _ => Reachable.rfl
  | k + 1, hk => (spine_reach_unicyclic hm hadj k (by omega)).trans (hadj k hk).reachable

/-- For `4 ≤ n`, `secondMinUnicyclic n` is unicyclic on `Fin n` with degree sequence
`3 :: List.replicate (n - 2) 2 ++ [1]` and total irregularity `2 * n - 2`. -/
theorem secondMinUnicyclic_spec {n : ℕ} (hn4 : 4 ≤ n) :
    (secondMinUnicyclic n).IsUnicyclic ∧
      degreeSeq (secondMinUnicyclic n) = 3 :: List.replicate (n - 2) 2 ++ [1] ∧
      totalIrregularity (secondMinUnicyclic n) = 2 * n - 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (secondMinUnicyclic n).Reachable ⟨0, by omega⟩ v := by
    have hsp := spine_reach_unicyclic (G := secondMinUnicyclic n) (m := n - 2) (by omega)
      (fun k hk ↦ Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩))
    intro ⟨v, hv⟩
    by_cases hlast : v = n - 1
    · subst hlast
      have h0v : (secondMinUnicyclic n).Adj ⟨0, by omega⟩ ⟨n - 1, hv⟩ :=
        Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, hn4⟩))
      exact h0v.reachable
    · exact hsp v (by omega)
  have hConn : (secondMinUnicyclic n).Connected :=
    ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hdeg : ∀ v : Fin n, (secondMinUnicyclic n).degree v =
      if v.1 = 0 then 3 else if v.1 = n - 1 then 1 else 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv0 : v.1 = 0
    · simp only [hv0, ↓reduceIte]
      have hset : (secondMinUnicyclic n).neighborFinset v =
          {⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
        ext w; rw [mem_neighborFinset]
        simp only [secondMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := w.2; omega
      rw [hset,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · simp only [hv0, ↓reduceIte]
      by_cases hvn1 : v.1 = n - 1
      · simp only [hvn1, ↓reduceIte]
        have hset : (secondMinUnicyclic n).neighborFinset v = {⟨0, by omega⟩} := by
          ext w; rw [mem_neighborFinset]
          simp only [secondMinUnicyclic, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset, Finset.card_singleton]
      · simp only [hvn1, ↓reduceIte]
        by_cases hvn2 : v.1 = n - 2
        · have hset : (secondMinUnicyclic n).neighborFinset v =
              {⟨0, by omega⟩, ⟨n - 3, by omega⟩} := by
            ext w; rw [mem_neighborFinset]
            simp only [secondMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            have := w.2; omega
          rw [hset, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
        · have hset : (secondMinUnicyclic n).neighborFinset v =
              {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
            ext w; rw [mem_neighborFinset]
            simp only [secondMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            have := v.2; have := w.2; omega
          rw [hset, Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)]
  have hS3 : (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (secondMinUnicyclic n).degree v) =
      {⟨0, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, hdeg v]
    split_ifs <;> omega
  have hS1 : (Finset.univ.filter fun v : Fin n ↦ (secondMinUnicyclic n).degree v = 1) =
      {⟨n - 1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hpend :
      (Finset.univ.filter fun v : Fin n ↦ (secondMinUnicyclic n).degree v = 1).card = 1 := by
    rw [hS1, Finset.card_singleton]
  have hpos : ∀ v : Fin n, 1 ≤ (secondMinUnicyclic n).degree v := fun v ↦ by
    rw [hdeg v]; split_ifs <;> omega
  have hds :
      degreeSeq (secondMinUnicyclic n) = 3 :: List.replicate (n - 2) 2 ++ [1] := by
    have hd := degreeSeq_eq_append_replicate_of_filter (secondMinUnicyclic n) [3] 1 hpos
      (by simp) (by simp) (by rw [hS3]; simp [hdeg]) hpend
    simpa [show n - 1 - 1 = n - 2 by omega] using hd
  have hsum : ∑ v : Fin n, (secondMinUnicyclic n).degree v = 2 * n := by
    have hs := sum_degreeSeq (secondMinUnicyclic n)
    simp_rw [(secondMinUnicyclic n).ncard_neighborSet] at hs
    rw [hds] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, List.sum_nil] at hs
    omega
  have hcardE : (secondMinUnicyclic n).edgeFinset.card = n := by
    have hh := (secondMinUnicyclic n).sum_degrees_eq_twice_card_edges; omega
  have hUni : (secondMinUnicyclic n).IsUnicyclic :=
    ⟨hConn, by rw [hcardE, Fintype.card_fin]⟩
  refine ⟨hUni, hds, ?_⟩
  rw [totalIrregularity_eq_listTotalIrregularity, hds,
    listTotalIrregularity_unicyclic_two (by omega)]

/-- For `5 ≤ n`, `thirdMinUnicyclic n` is unicyclic on `Fin n` with degree sequence
`3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1]` and total irregularity `4 * n - 8`. -/
theorem thirdMinUnicyclic_spec {n : ℕ} (hn5 : 5 ≤ n) :
    (thirdMinUnicyclic n).IsUnicyclic ∧
      degreeSeq (thirdMinUnicyclic n) = 3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1] ∧
      totalIrregularity (thirdMinUnicyclic n) = 4 * n - 8 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (thirdMinUnicyclic n).Reachable ⟨0, by omega⟩ v := by
    have hsp := spine_reach_unicyclic (G := thirdMinUnicyclic n) (m := n - 3) (by omega)
      (fun k hk ↦ Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩))
    intro ⟨v, hv⟩
    by_cases hv2 : v = n - 2
    · subst hv2
      have h0v : (thirdMinUnicyclic n).Adj ⟨0, by omega⟩ ⟨n - 2, hv⟩ :=
        Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by dsimp; omega, hn5⟩)))
      exact h0v.reachable
    · by_cases hv1 : v = n - 1
      · subst hv1
        have h01 := hsp 1 (by omega)
        have h1v : (thirdMinUnicyclic n).Adj ⟨1, by omega⟩ ⟨n - 1, hv⟩ :=
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, hn5⟩)))
        exact h01.trans h1v.reachable
      · exact hsp v (by omega)
  have hConn : (thirdMinUnicyclic n).Connected :=
    ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hdeg : ∀ v : Fin n, (thirdMinUnicyclic n).degree v =
      if v.1 = 0 ∨ v.1 = 1 then 3 else if v.1 = n - 2 ∨ v.1 = n - 1 then 1 else 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv0 : v.1 = 0
    · simp only [hv0, true_or, ↓reduceIte]
      have hset : (thirdMinUnicyclic n).neighborFinset v =
          {⟨1, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} := by
        ext w; rw [mem_neighborFinset]
        simp only [thirdMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := w.2; omega
      rw [hset,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · by_cases hv1 : v.1 = 1
      · simp only [hv1, or_true, ↓reduceIte]
        have hset : (thirdMinUnicyclic n).neighborFinset v =
            {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext w; rw [mem_neighborFinset]
          simp only [thirdMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset,
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      · simp only [hv0, hv1, or_self, ↓reduceIte]
        by_cases hvn2 : v.1 = n - 2
        · simp only [hvn2, true_or, ↓reduceIte]
          have hset : (thirdMinUnicyclic n).neighborFinset v = {⟨0, by omega⟩} := by
            ext w; rw [mem_neighborFinset]
            simp only [thirdMinUnicyclic, Finset.mem_singleton, Fin.ext_iff]
            have := w.2; omega
          rw [hset, Finset.card_singleton]
        · by_cases hvn1 : v.1 = n - 1
          · simp only [hvn1, or_true, ↓reduceIte]
            have hset : (thirdMinUnicyclic n).neighborFinset v = {⟨1, by omega⟩} := by
              ext w; rw [mem_neighborFinset]
              simp only [thirdMinUnicyclic, Finset.mem_singleton, Fin.ext_iff]
              have := w.2; omega
            rw [hset, Finset.card_singleton]
          · simp only [hvn2, hvn1, or_self, ↓reduceIte]
            by_cases hvn3 : v.1 = n - 3
            · have hset : (thirdMinUnicyclic n).neighborFinset v =
                  {⟨0, by omega⟩, ⟨n - 4, by omega⟩} := by
                ext w; rw [mem_neighborFinset]
                simp only [thirdMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                have := w.2; omega
              rw [hset, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
            · have hset : (thirdMinUnicyclic n).neighborFinset v =
                  {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
                ext w; rw [mem_neighborFinset]
                simp only [thirdMinUnicyclic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                have := v.2; have := w.2; omega
              rw [hset,
                Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)]
  have hS3 : (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (thirdMinUnicyclic n).degree v) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hS1 : (Finset.univ.filter fun v : Fin n ↦ (thirdMinUnicyclic n).degree v = 1) =
      {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hpend :
      (Finset.univ.filter fun v : Fin n ↦ (thirdMinUnicyclic n).degree v = 1).card = 2 := by
    rw [hS1, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hpos : ∀ v : Fin n, 1 ≤ (thirdMinUnicyclic n).degree v := fun v ↦ by
    rw [hdeg v]; split_ifs <;> omega
  have hm33 : ([3, 3] : Multiset ℕ) =
      (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (thirdMinUnicyclic n).degree v).val.map
        fun v ↦ (thirdMinUnicyclic n).degree v := by
    rw [hS3, Finset.insert_val_of_notMem (by simp [Fin.ext_iff]), Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton, hdeg ⟨0, by omega⟩, hdeg ⟨1, by omega⟩]
    rfl
  have hds :
      degreeSeq (thirdMinUnicyclic n) = 3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1] := by
    have hd := degreeSeq_eq_append_replicate_of_filter (thirdMinUnicyclic n) [3, 3] 2 hpos
      (by simp) (by simp) hm33 hpend
    simpa [show n - 2 - 2 = n - 4 by omega] using hd
  have hsum : ∑ v : Fin n, (thirdMinUnicyclic n).degree v = 2 * n := by
    have hs := sum_degreeSeq (thirdMinUnicyclic n)
    simp_rw [(thirdMinUnicyclic n).ncard_neighborSet] at hs
    rw [hds] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, List.sum_nil] at hs
    omega
  have hcardE : (thirdMinUnicyclic n).edgeFinset.card = n := by
    have hh := (thirdMinUnicyclic n).sum_degrees_eq_twice_card_edges; omega
  have hUni : (thirdMinUnicyclic n).IsUnicyclic :=
    ⟨hConn, by rw [hcardE, Fintype.card_fin]⟩
  refine ⟨hUni, hds, ?_⟩
  rw [totalIrregularity_eq_listTotalIrregularity, hds,
    listTotalIrregularity_unicyclic_three (by omega)]

/-- First, second, and third minimal total irregularities of unicyclic graphs: for every
$n \ge 5$, the values $0 < 2 n - 2 < 4 n - 8$ are strictly ordered, all three are realized on
`Fin n` with the stated extremal degree sequences, and every $n$-vertex unicyclic graph satisfies
either $\mathrm{irr}_t(G) = 0$ (with degree sequence $(2, \dots, 2)$), $\mathrm{irr}_t(G) = 2 n - 2$
(with degree sequence $(3, 2, \dots, 2, 1)$), $\mathrm{irr}_t(G) = 4 n - 8$ (with degree sequence
$(3, 3, 2, \dots, 2, 1, 1)$), or $\mathrm{irr}_t(G) > 4 n - 8$. -/
theorem unicyclic_three_minimal_values {n : ℕ} (hn5 : 5 ≤ n) :
    (0 < 2 * n - 2 ∧ 2 * n - 2 < 4 * n - 8) ∧
      ((cycleGraph n).IsUnicyclic ∧
        degreeSeq (cycleGraph n) = List.replicate n 2 ∧
        totalIrregularity (cycleGraph n) = 0) ∧
      ((secondMinUnicyclic n).IsUnicyclic ∧
        degreeSeq (secondMinUnicyclic n) = 3 :: List.replicate (n - 2) 2 ++ [1] ∧
        totalIrregularity (secondMinUnicyclic n) = 2 * n - 2) ∧
      ((thirdMinUnicyclic n).IsUnicyclic ∧
        degreeSeq (thirdMinUnicyclic n) = 3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1] ∧
        totalIrregularity (thirdMinUnicyclic n) = 4 * n - 8) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.IsUnicyclic →
          (totalIrregularity G = 0 ∧
              degreeSeq G = List.replicate n 2) ∨
            (totalIrregularity G = 2 * n - 2 ∧
              degreeSeq G = 3 :: List.replicate (n - 2) 2 ++ [1]) ∨
            (totalIrregularity G = 4 * n - 8 ∧
              degreeSeq G = 3 :: 3 :: List.replicate (n - 4) 2 ++ [1, 1]) ∨
            4 * n - 8 < totalIrregularity G := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hC_uni := isUnicyclic_cycleGraph (show 3 ≤ n by omega)
  have hC_ds := degreeSeq_cycleGraph (show 3 ≤ n by omega)
  have hC_irr : totalIrregularity (cycleGraph n) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact (totalIrregularity_eq_zero_iff (cycleGraph (m + 3))).mpr
      ⟨2, fun _ ↦ cycleGraph_degree_three_le⟩
  refine ⟨⟨by omega, by omega⟩, ⟨hC_uni, hC_ds, hC_irr⟩,
    secondMinUnicyclic_spec (by omega), thirdMinUnicyclic_spec hn5, ?_⟩
  intro V _ G _ hcard hU
  by_cases hC : Nonempty (G ≃g cycleGraph (Fintype.card V))
  · left
    obtain ⟨e⟩ := hC
    have hirr := (totalIrregularity_eq_zero_of_isUnicyclic_iff hU).mpr ⟨e⟩
    have hds := (Iso.degreeSeq_eq e).trans (degreeSeq_cycleGraph (by omega))
    rw [hcard] at hds
    exact ⟨hirr, hds⟩
  · by_cases hds2 : degreeSeq G = 3 :: List.replicate (Fintype.card V - 2) 2 ++ [1]
    · right; left
      have hirr :=
        (totalIrregularity_eq_of_isUnicyclic_of_not_iso_cycleGraph_iff hU (by omega) hC).mpr hds2
      rw [hcard] at hirr hds2
      exact ⟨hirr, hds2⟩
    · have hge := totalIrregularity_ge_four_mul_sub_eight_of_isUnicyclic hU (by omega) hC hds2
      by_cases heq3 : totalIrregularity G = 4 * Fintype.card V - 8
      · right; right; left
        have hds3 :=
          (totalIrregularity_eq_four_mul_sub_eight_of_isUnicyclic_iff hU (by omega) hC hds2).mp
            heq3
        rw [hcard] at heq3 hds3
        exact ⟨heq3, hds3⟩
      · right; right; right
        rw [hcard] at hge heq3
        omega

end Remark11

end Papers.arxiv_1404_0931
