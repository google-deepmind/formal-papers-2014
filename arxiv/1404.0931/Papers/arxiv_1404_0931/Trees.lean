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

public import Papers.arxiv_1404_0931.BranchTransformation
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Minimal Total Irregularity of Trees (`Section 3`)

Formalization of Section 3 (lines 263--363) of Yingxue Zhu, Lihua You, and Jieshan Yang,
*The Minimal Total Irregularity of Graphs* (`main.tex`,
`arXiv:1404.0931v1`, dated 2014-04-03):

* Hanging-tree existence at every vertex of degree at least `2` in a finite tree
  (`exists_isHangingTreeConnectingTo_of_isTree`, line 271).
* **Theorem 5** (`\label{thm5}`): for every finite tree `G` on $n$ vertices,
  $(2 n - 4 : \mathbb{Z}) \le (\mathrm{irr}_t(G) : \mathbb{Z})$, and for $n \ge 2$ in $\mathbb{N}$
  $\mathrm{irr}_t(G) \ge 2 n - 4$ with equality if and only if $G \cong P_n$.
* **Theorem 6** (`\label{thm6}`): for $n \ge 5$ and every tree $G \not\cong P_n$ on $n$ vertices,
  $\mathrm{irr}_t(G) \ge 4 n - 10$, with equality if and only if
  `degreeSeq G = 3 :: List.replicate (n - 4) 2 ++ [1, 1, 1]`.
* **Theorem 7** (`\label{thm7}`): for $n \ge 6$ and every tree $G \not\cong P_n$ on $n$ vertices
  whose degree sequence is not `(3, 2, ..., 2, 1, 1, 1)`, $\mathrm{irr}_t(G) \ge 6 n - 20$, with
  equality if and only if `degreeSeq G = 3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1]`.
* **Remark 8** (`\label{rem8}`): summary of the first, second, and third minimal total
  irregularities of $n$-vertex trees for $n \ge 6$, together with explicit tree witnesses on
  `Fin n` attaining each bound (`secondMinTree`, `thirdMinTree`).

## Main declarations

* `Papers.«arxiv-1404.0931».exists_isHangingTreeConnectingTo_of_isTree`
* `Papers.«arxiv-1404.0931».two_mul_card_sub_four_le_totalIrregularity_of_isTree`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isTree`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isTree_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isTree_of_not_iso_pathGraph`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isTree_of_not_iso_pathGraph_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_six_mul_sub_twenty_of_isTree`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_six_mul_sub_twenty_of_isTree_iff`
* `Papers.«arxiv-1404.0931».secondMinTree`, `Papers.«arxiv-1404.0931».thirdMinTree`,
  `Papers.«arxiv-1404.0931».tree_three_minimal_values`

## Source correspondence

* Section 3, Lemma 4 (`\label{lem4}`, lines 267--269): `sum_degree_eq_two_mul_card_edgeFinset`
  (proved in `Papers.«arxiv-1404.0931».Defs`).
* Section 3, lines 271--272: `exists_isHangingTreeConnectingTo_of_isTree`.
* Section 3, Theorem 5 (`\label{thm5}`, lines 275--297):
  `two_mul_card_sub_four_le_totalIrregularity_of_isTree`,
  `totalIrregularity_ge_of_isTree`, `totalIrregularity_eq_of_isTree_iff`.
* Section 3, Theorem 6 (`\label{thm6}`, lines 299--319):
  `totalIrregularity_ge_of_isTree_of_not_iso_pathGraph`,
  `totalIrregularity_eq_of_isTree_of_not_iso_pathGraph_iff`.
* Section 3, Theorem 7 (`\label{thm7}`, lines 321--357):
  `totalIrregularity_ge_six_mul_sub_twenty_of_isTree`,
  `totalIrregularity_eq_six_mul_sub_twenty_of_isTree_iff`.
* Section 3, Remark 8 (`\label{rem8}`, lines 359--363): `secondMinTree`, `thirdMinTree`,
  `tree_three_minimal_values`.

## Formalization notes

* In Theorem 5 (`\label{thm5}`, lines 275--278 of `arXiv:1404.0931v1`), the inequality
  $\mathrm{irr}_t(G) \ge 2 n - 4$ holds over $\mathbb{Z}$ for all $n \ge 1$, whereas equality
  $\mathrm{irr}_t(G) = 2 n - 4$ fails at $n = 1$ ($G = P_1$ has $\mathrm{irr}_t(P_1) = 0 \ne -2$,
  as line 283 uses $h \ge 2$). In `ℕ`, both the bound and equality iff $G \cong P_n$ hold for all
  $n \ge 2$ (`2 ≤ Fintype.card V`), and a concrete `Fin 1` counterexample to the $n = 1$ equality
  claim is recorded in `Papers.«arxiv-1404.0931».Errata`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Structural Lemmas for Finite Trees -/

section TreeHelpers

/-- Branch-transformation preserves `IsTree` on finite graphs. -/
theorem IsBranchTransformation.isTree {V : Type*} [Finite V] {G G' : SimpleGraph V} {u v : V}
    (h : IsBranchTransformation G G' u v) (hT : G.IsTree) : G'.IsTree := by
  classical
  cases nonempty_fintype V
  rw [isTree_iff_connected_and_card] at hT ⊢
  refine ⟨h.connected hT.1, ?_⟩
  rw [Nat.card_eq_fintype_card, ← G'.edgeFinset_card, h.card_edgeFinset_eq, G.edgeFinset_card,
    ← Nat.card_eq_fintype_card]
  exact hT.2

/-- Every vertex `u` of degree at least `2` in a finite tree `G` has a hanging tree of `G`
connecting to `u`. -/
theorem exists_isHangingTreeConnectingTo_of_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) {u : V} (hu : 2 ≤ (G.neighborSet u).ncard) :
    ∃ S : Set V, IsHangingTreeConnectingTo G S u := by
  classical
  cases nonempty_fintype V
  have hne : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by
    rw [card_neighborFinset_eq_degree, ← G.ncard_neighborSet]; omega)
  obtain ⟨w, hw_mem⟩ := hne
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_mem
  have hbridge : G.IsBridge s(u, w) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huw
  let H := G.deleteEdges {s(u, w)}
  let S : Set V := {z : V | H.Reachable w z}
  have hu_not_S : u ∉ S := fun huS ↦ hbridge huS.symm
  have hw_in_S : w ∈ S := Reachable.rfl
  have hcut : ∀ x ∉ S, ∀ y ∈ S, G.Adj x y → x = u ∧ y = w := by
    intro x hxS y hyS hxy
    by_cases he : s(x, y) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hyS hu_not_S
    · have hadjH : H.Adj y x :=
        deleteEdges_adj.mpr ⟨hxy.symm, fun h ↦ he (Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h))⟩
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
  have hacycS : (G.induce S).IsAcyclic := hT.isAcyclic.induce S
  exact ⟨S, w, ⟨hconnS, hacycS⟩, hu_not_S, hw_in_S, huw, hcut⟩

/-- Branch-excess identity for trees on $n \ge 2$ vertices:
$\sum_{v : d_G(v) \ge 3} (d_G(v) - 2) + 2 = \mathrm{pendantCount}(G)$ (so $h \ge 2$). -/
private lemma tree_excess_add_two_eq_pendantCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) + 2 =
      pendantCount G := by
  classical
  have hpos := one_le_ncard_neighborSet_of_connected hT.connected hn2
  have hex := sum_ncard_neighborSet_add_pendantCount G hpos
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp_rw [← G.ncard_neighborSet] at hhand
  have hce := hT.card_edgeFinset
  omega

/-- Every finite tree on $n \ge 2$ vertices has at least `2` pendent vertices. -/
theorem two_le_pendantCount_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) : 2 ≤ pendantCount G := by
  have h := tree_excess_add_two_eq_pendantCount hT hn2
  omega

private lemma count_one_degreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeq G).count 1 = pendantCount G := by
  classical
  have h1 : (degreeSeq G).count 1 = Multiset.count 1 (degreeSeq G : Multiset ℕ) :=
    (Multiset.coe_count 1 (degreeSeq G)).symm
  rw [h1, coe_degreeSeq_degree, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    pendantCount_eq_card_filter]
  congr 1; ext v; simp [eq_comm]

/-- Degree sequence of `pathGraph n` for `2 ≤ n`: `List.replicate (n - 2) 2 ++ [1, 1]`. -/
theorem degreeSeq_pathGraph {n : ℕ} (hn2 : 2 ≤ n) :
    degreeSeq (pathGraph n) = List.replicate (n - 2) 2 ++ [1, 1] := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hpos := one_le_ncard_neighborSet_of_connected hT.connected (by omega)
  have hle2 : ∀ x : Fin n, ((pathGraph n).neighborSet x).ncard ≤ 2 := fun x ↦ by
    rw [(pathGraph n).ncard_neighborSet, ← card_neighborFinset_eq_degree]
    let a : Fin n := ⟨if x.1 = 0 then 1 else x.1 - 1, by have := x.2; split_ifs <;> omega⟩
    let b : Fin n := ⟨if x.1 + 1 < n then x.1 + 1 else x.1 - 1, by have := x.2; split_ifs <;> omega⟩
    have hsub : (pathGraph n).neighborFinset x ⊆ {a, b} := fun y hy ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      have := x.2; have := y.2
      rcases hy with h | h
      · right; rw [ite_eq_left (by omega)]; omega
      · left; rw [ite_eq_right (by omega)]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hex0 :
      (∑ v : Fin n, if 3 ≤ ((pathGraph n).neighborSet v).ncard then
        ((pathGraph n).neighborSet v).ncard - 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have := hle2 v; split_ifs <;> omega
  have hp2 : pendantCount (pathGraph n) = 2 := by
    have := tree_excess_add_two_eq_pendantCount hT (by omega)
    omega
  have hds := degreeSeq_of_excess_eq_zero (pathGraph n) hpos hex0
  rw [hcard, hp2] at hds
  exact hds

/-- A finite tree `G` on $n \ge 2$ vertices is isomorphic to `pathGraph n` if and only if
`pendantCount G = 2`. -/
theorem nonempty_iso_pathGraph_iff_pendantCount_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ↔ pendantCount G = 2 := by
  classical
  constructor
  · rintro ⟨e⟩
    have hds : degreeSeq G = degreeSeq (pathGraph (Fintype.card V)) := Iso.degreeSeq_eq e
    rw [degreeSeq_pathGraph hn2] at hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq, List.count_append, List.count_replicate,
      ite_eq_right (by decide)] at hc
    simpa using hc
  · intro hp2
    have hex0 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 0 := by
      have := tree_excess_add_two_eq_pendantCount hT hn2
      omega
    have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      rw [← G.ncard_neighborSet]
      by_contra hgt
      have h3 : 3 ≤ (G.neighborSet v).ncard := by omega
      have hle := Finset.single_le_sum
        (f := fun x : V ↦ if 3 ≤ (G.neighborSet x).ncard then (G.neighborSet x).ncard - 2 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      simp only [h3, ↓reduceIte] at hle
      omega
    exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2

private lemma tree_step_down {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) (hp3 : 3 ≤ pendantCount G) :
    ∃ G' : SimpleGraph V, G'.IsTree ∧ pendantCount G' = pendantCount G - 1 ∧
      totalIrregularity G' < totalIrregularity G := by
  have hex_pos :
      0 < ∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0 := by
    have := tree_excess_add_two_eq_pendantCount hT hn2; omega
  obtain ⟨z, _, hz⟩ := Finset.sum_pos_iff.mp hex_pos
  have hz3 : 3 ≤ (G.neighborSet z).ncard := by split_ifs at hz with h3 <;> [exact h3; omega]
  obtain ⟨G', u', v', hBT⟩ :=
    exists_isBranchTransformation_of_connected hT.connected (by omega) ⟨z, hz3⟩
  exact ⟨G', hBT.isTree hT, hBT.pendantCount_eq, totalIrregularity_lt_of_isBranchTransformation hBT⟩

/-- Evaluation of `listTotalIrregularity` on the three extremal tree degree sequences. -/
private lemma listTotalIrregularity_tree_one {n : ℕ} (hn2 : 2 ≤ n) :
    listTotalIrregularity (List.replicate (n - 2) 2 ++ [1, 1]) = 2 * n - 4 := by
  have h := listTotalIrregularity_append_replicate [] (n - 2) 2 (by simp)
  have hl0 : listTotalIrregularity [] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma listTotalIrregularity_tree_two {n : ℕ} (hn4 : 4 ≤ n) :
    listTotalIrregularity (3 :: List.replicate (n - 4) 2 ++ [1, 1, 1]) = 4 * n - 10 := by
  have h := listTotalIrregularity_append_replicate [3] (n - 4) 3 (by simp)
  have hl0 : listTotalIrregularity [3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma listTotalIrregularity_tree_four_head {n : ℕ} (hn5 : 5 ≤ n) :
    listTotalIrregularity (4 :: List.replicate (n - 5) 2 ++ [1, 1, 1, 1]) = 6 * n - 18 := by
  have h := listTotalIrregularity_append_replicate [4] (n - 5) 4 (by simp)
  have hl0 : listTotalIrregularity [4] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

private lemma listTotalIrregularity_tree_three {n : ℕ} (hn6 : 6 ≤ n) :
    listTotalIrregularity (3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1]) = 6 * n - 20 := by
  have h := listTotalIrregularity_append_replicate [3, 3] (n - 6) 4 (by simp)
  have hl0 : listTotalIrregularity [3, 3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

end TreeHelpers

/-! ### 2. Minimal Total Irregularity of Trees -/

section Theorem5

/-- Unconditional integer lower bound for trees: for every finite tree `G` on $n$ vertices
(including $n = 1$), $2 n - 4 \le \mathrm{irr}_t(G)$ in $\mathbb{Z}$. -/
theorem two_mul_card_sub_four_le_totalIrregularity_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) :
    2 * (Fintype.card V : ℤ) - 4 ≤ (totalIrregularity G : ℤ) := by
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases (by omega : Fintype.card V = 1 ∨ 2 ≤ Fintype.card V) with hn1' | hn2
  · rw [hn1']; omega
  · suffices hnat : 2 * Fintype.card V - 4 ≤ totalIrregularity G by omega
    suffices ∀ (k : ℕ) {H : SimpleGraph V}, H.IsTree → pendantCount H = k →
        2 * Fintype.card V - 4 ≤ totalIrregularity H from this (pendantCount G) hT rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H hHT hk
      have hk2 : 2 ≤ k := hk ▸ two_le_pendantCount_of_isTree hHT hn2
      rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
      · have hex0 :
            (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then (H.neighborSet v).ncard - 2 else 0) =
              0 := by
          have := tree_excess_add_two_eq_pendantCount hHT hn2; omega
        have hpos := one_le_ncard_neighborSet_of_connected hHT.connected hn2
        have hds := degreeSeq_of_excess_eq_zero H hpos hex0
        rw [hk, show List.replicate 2 1 = [1, 1] from rfl] at hds
        rw [totalIrregularity_eq_listTotalIrregularity, hds, listTotalIrregularity_tree_one hn2]
      · obtain ⟨H', hT', hp', hlt⟩ := tree_step_down hHT hn2 (by omega)
        have hle := ih (k - 1) (by omega) hT' (by rw [hp', hk])
        omega

/-- For every finite tree `G` on $n \ge 2$ vertices, $2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G := by
  have h := two_mul_card_sub_four_le_totalIrregularity_of_isTree hT
  omega

/-- For every finite tree `G` on $n \ge 2$ vertices, $\mathrm{irr}_t(G) = 2 n - 4$ if and only if
`Nonempty (G ≃g pathGraph (Fintype.card V))`. -/
theorem totalIrregularity_eq_of_isTree_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 4 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  rw [nonempty_iso_pathGraph_iff_pendantCount_eq_two hT hn2]
  constructor
  · intro heq
    have hp2 := two_le_pendantCount_of_isTree hT hn2
    by_contra hne
    obtain ⟨G', hT', _, hlt⟩ := tree_step_down hT hn2 (by omega)
    have hge := totalIrregularity_ge_of_isTree hT' hn2
    omega
  · intro hp2
    have hex0 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 0 := by
      have := tree_excess_add_two_eq_pendantCount hT hn2; omega
    have hpos := one_le_ncard_neighborSet_of_connected hT.connected hn2
    have hds := degreeSeq_of_excess_eq_zero G hpos hex0
    rw [hp2, show List.replicate 2 1 = [1, 1] from rfl] at hds
    rw [totalIrregularity_eq_listTotalIrregularity, hds, listTotalIrregularity_tree_one hn2]

end Theorem5

/-! ### 3. Second Minimal Total Irregularity of Trees -/

section Theorem6

private lemma pendantCount_eq_three_iff_degreeSeq_tree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn4 : 4 ≤ Fintype.card V) :
    pendantCount G = 3 ↔
      degreeSeq G = 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1] := by
  constructor
  · intro hp3
    have hex1 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 1 := by
      have := tree_excess_add_two_eq_pendantCount hT (by omega); omega
    have hpos := one_le_ncard_neighborSet_of_connected hT.connected (by omega)
    have hds := degreeSeq_of_excess_eq_one G hpos hex1
    rw [hp3, show Fintype.card V - 1 - 3 = Fintype.card V - 4 by omega] at hds
    exact hds
  · intro hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq, List.count_append, List.count_cons_of_ne (by decide),
      List.count_replicate, ite_eq_right (by decide)] at hc
    simpa using hc

/-- For every finite tree `G` on $n \ge 5$ vertices with $G \not\cong P_n$,
$4 n - 10 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isTree_of_not_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (hn5 : 5 ≤ Fintype.card V)
    (hnotP : ¬Nonempty (G ≃g pathGraph (Fintype.card V))) :
    4 * Fintype.card V - 10 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V}, H.IsTree → 3 ≤ k → pendantCount H = k →
      4 * Fintype.card V - 10 ≤ totalIrregularity H by
    have hp2 := two_le_pendantCount_of_isTree hT (by omega)
    have hne2 : pendantCount G ≠ 2 :=
      mt (nonempty_iso_pathGraph_iff_pendantCount_eq_two hT (by omega)).mpr hnotP
    exact this (pendantCount G) hT (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHT hk3 hk
    rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
    · have hds := (pendantCount_eq_three_iff_degreeSeq_tree hHT (by omega)).mp hk
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_tree_two (by omega)]
    · obtain ⟨H', hT', hp', hlt⟩ := tree_step_down hHT (by omega) (by omega)
      have hle := ih (k - 1) (by omega) hT' (by omega) (by rw [hp', hk])
      omega

/-- For every finite tree `G` on $n \ge 5$ vertices with $G \not\cong P_n$,
$\mathrm{irr}_t(G) = 4 n - 10$ if and only if
`degreeSeq G = 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]`. -/
theorem totalIrregularity_eq_of_isTree_of_not_iso_pathGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (hn5 : 5 ≤ Fintype.card V)
    (hnotP : ¬Nonempty (G ≃g pathGraph (Fintype.card V))) :
    totalIrregularity G = 4 * Fintype.card V - 10 ↔
      degreeSeq G = 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1] := by
  rw [← pendantCount_eq_three_iff_degreeSeq_tree hT (by omega)]
  constructor
  · intro heq
    have hp2 := two_le_pendantCount_of_isTree hT (by omega)
    have hne2 : pendantCount G ≠ 2 :=
      mt (nonempty_iso_pathGraph_iff_pendantCount_eq_two hT (by omega)).mpr hnotP
    by_contra hne3
    obtain ⟨G', hT', hp', hlt⟩ := tree_step_down hT (by omega) (by omega)
    have hnotP' : ¬Nonempty (G' ≃g pathGraph (Fintype.card V)) := by
      rw [nonempty_iso_pathGraph_iff_pendantCount_eq_two hT' (by omega), hp']; omega
    have hge := totalIrregularity_ge_of_isTree_of_not_iso_pathGraph hT' hn5 hnotP'
    omega
  · intro hp3
    have hds := (pendantCount_eq_three_iff_degreeSeq_tree hT (by omega)).mp hp3
    rw [totalIrregularity_eq_listTotalIrregularity, hds, listTotalIrregularity_tree_two (by omega)]

end Theorem6

/-! ### 4. Third Minimal Total Irregularity of Trees -/

section Theorem7

/-- For every finite tree `G` on $n \ge 6$ vertices with $G \not\cong P_n$ and
`degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]`,
$6 n - 20 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_six_mul_sub_twenty_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (hn6 : 6 ≤ Fintype.card V)
    (hnotP : ¬Nonempty (G ≃g pathGraph (Fintype.card V)))
    (hnot2 : degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]) :
    6 * Fintype.card V - 20 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V}, H.IsTree → 4 ≤ k → pendantCount H = k →
      6 * Fintype.card V - 20 ≤ totalIrregularity H by
    have hp2 := two_le_pendantCount_of_isTree hT (by omega)
    have hne2 : pendantCount G ≠ 2 :=
      mt (nonempty_iso_pathGraph_iff_pendantCount_eq_two hT (by omega)).mpr hnotP
    have hne3 : pendantCount G ≠ 3 :=
      mt (pendantCount_eq_three_iff_degreeSeq_tree hT (by omega)).mp hnot2
    exact this (pendantCount G) hT (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHT hk4 hk
    rcases (by omega : k = 4 ∨ 5 ≤ k) with rfl | hk5
    · have hex2 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 2 := by
        have := tree_excess_add_two_eq_pendantCount hHT (by omega); omega
      have hpos := one_le_ncard_neighborSet_of_connected hHT.connected (by omega)
      rcases degreeSeq_of_excess_eq_two H hpos hex2 with hds4 | hds33
      · rw [hk, show Fintype.card V - 1 - 4 = Fintype.card V - 5 by omega,
          show List.replicate 4 1 = [1, 1, 1, 1] from rfl] at hds4
        rw [totalIrregularity_eq_listTotalIrregularity, hds4,
          listTotalIrregularity_tree_four_head (by omega)]
        omega
      · rw [hk, show Fintype.card V - 2 - 4 = Fintype.card V - 6 by omega,
          show List.replicate 4 1 = [1, 1, 1, 1] from rfl] at hds33
        rw [totalIrregularity_eq_listTotalIrregularity, hds33,
          listTotalIrregularity_tree_three hn6]
    · obtain ⟨H', hT', hp', hlt⟩ := tree_step_down hHT (by omega) (by omega)
      have hle := ih (k - 1) (by omega) hT' (by omega) (by rw [hp', hk])
      omega

/-- For every finite tree `G` on $n \ge 6$ vertices with $G \not\cong P_n$ and
`degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]`,
$\mathrm{irr}_t(G) = 6 n - 20$ if and only if
`degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 6) 2 ++ [1, 1, 1, 1]`. -/
theorem totalIrregularity_eq_six_mul_sub_twenty_of_isTree_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (hn6 : 6 ≤ Fintype.card V)
    (hnotP : ¬Nonempty (G ≃g pathGraph (Fintype.card V)))
    (hnot2 : degreeSeq G ≠ 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]) :
    totalIrregularity G = 6 * Fintype.card V - 20 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 6) 2 ++ [1, 1, 1, 1] := by
  constructor
  · intro heq
    have hp2 := two_le_pendantCount_of_isTree hT (by omega)
    have hne2 : pendantCount G ≠ 2 :=
      mt (nonempty_iso_pathGraph_iff_pendantCount_eq_two hT (by omega)).mpr hnotP
    have hne3 : pendantCount G ≠ 3 :=
      mt (pendantCount_eq_three_iff_degreeSeq_tree hT (by omega)).mp hnot2
    have hp4 : pendantCount G = 4 := by
      by_contra hne4
      obtain ⟨G', hT', hp', hlt⟩ := tree_step_down hT (by omega) (by omega)
      have hnotP' : ¬Nonempty (G' ≃g pathGraph (Fintype.card V)) := by
        rw [nonempty_iso_pathGraph_iff_pendantCount_eq_two hT' (by omega), hp']; omega
      have hnot2' : degreeSeq G' ≠ 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1] := by
        intro hds'
        have := (pendantCount_eq_three_iff_degreeSeq_tree hT' (by omega)).mpr hds'
        omega
      have hge := totalIrregularity_ge_six_mul_sub_twenty_of_isTree hT' hn6 hnotP' hnot2'
      omega
    have hex2 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 2 := by
      have := tree_excess_add_two_eq_pendantCount hT (by omega); omega
    have hpos := one_le_ncard_neighborSet_of_connected hT.connected (by omega)
    rcases degreeSeq_of_excess_eq_two G hpos hex2 with hds4 | hds33
    · rw [hp4, show Fintype.card V - 1 - 4 = Fintype.card V - 5 by omega,
        show List.replicate 4 1 = [1, 1, 1, 1] from rfl] at hds4
      rw [totalIrregularity_eq_listTotalIrregularity, hds4,
        listTotalIrregularity_tree_four_head (by omega)] at heq
      omega
    · rw [hp4, show Fintype.card V - 2 - 4 = Fintype.card V - 6 by omega,
        show List.replicate 4 1 = [1, 1, 1, 1] from rfl] at hds33
      exact hds33
  · intro hds33
    rw [totalIrregularity_eq_listTotalIrregularity, hds33, listTotalIrregularity_tree_three hn6]

end Theorem7

/-! ### 5. Remark 8 (`\label{rem8}`): Extremal Tree Witnesses and Combined Ranking -/

section Remark8

/-- Canonical $n$-vertex tree (`4 ≤ n`) with degree sequence `(3, 2, ..., 2, 1, 1, 1)`:
path on `0, ..., n - 2` plus leaf `n - 1` attached to vertex `1`. -/
def secondMinTree (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    ((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
      ((i.1 = 1 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 4 ≤ n))
  symm := ⟨fun _ _ h ↦ by grind⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem adj_secondMinTree_iff {n : ℕ} {i j : Fin n} :
    (secondMinTree n).Adj i j ↔
      (((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
        ((i.1 = 1 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 4 ≤ n))) :=
  Iff.rfl

/-- Decidable adjacency relation on `secondMinTree n`. -/
instance instDecidableRelSecondMinTree (n : ℕ) : DecidableRel (secondMinTree n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    ((i.1 + 1 = j.1 ∧ j.1 + 1 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < n)) ∨
      ((i.1 = 1 ∧ j.1 + 1 = n ∧ 4 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 1 = n ∧ 4 ≤ n))))

/-- Canonical $n$-vertex tree (`6 ≤ n`) with degree sequence `(3, 3, 2, ..., 2, 1, 1, 1, 1)`:
path on `0, ..., n - 3` plus leaves `n - 2` at `1` and `n - 1` at `2`. -/
def thirdMinTree (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    ((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
      ((i.1 = 1 ∧ j.1 + 2 = n ∧ 6 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 2 = n ∧ 6 ≤ n)) ∨
      ((i.1 = 2 ∧ j.1 + 1 = n ∧ 6 ≤ n) ∨ (j.1 = 2 ∧ i.1 + 1 = n ∧ 6 ≤ n))
  symm := ⟨fun _ _ h ↦ by grind⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem adj_thirdMinTree_iff {n : ℕ} {i j : Fin n} :
    (thirdMinTree n).Adj i j ↔
      (((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
        ((i.1 = 1 ∧ j.1 + 2 = n ∧ 6 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 2 = n ∧ 6 ≤ n)) ∨
        ((i.1 = 2 ∧ j.1 + 1 = n ∧ 6 ≤ n) ∨ (j.1 = 2 ∧ i.1 + 1 = n ∧ 6 ≤ n))) :=
  Iff.rfl

/-- Decidable adjacency relation on `thirdMinTree n`. -/
instance instDecidableRelThirdMinTree (n : ℕ) : DecidableRel (thirdMinTree n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    ((i.1 + 1 = j.1 ∧ j.1 + 2 < n) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < n)) ∨
      ((i.1 = 1 ∧ j.1 + 2 = n ∧ 6 ≤ n) ∨ (j.1 = 1 ∧ i.1 + 2 = n ∧ 6 ≤ n)) ∨
      ((i.1 = 2 ∧ j.1 + 1 = n ∧ 6 ≤ n) ∨ (j.1 = 2 ∧ i.1 + 1 = n ∧ 6 ≤ n))))

private lemma spine_reachable {n m : ℕ} {G : SimpleGraph (Fin n)} (hm : m < n)
    (hadj : ∀ k : ℕ, (hk : k + 1 ≤ m) → G.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩) :
    ∀ k : ℕ, (hk : k ≤ m) → G.Reachable ⟨0, by omega⟩ ⟨k, by omega⟩
  | 0, _ => Reachable.rfl
  | k + 1, hk => (spine_reachable hm hadj k (by omega)).trans (hadj k hk).reachable

/-- For `4 ≤ n`, `secondMinTree n` is a tree on `Fin n` with degree sequence
`3 :: List.replicate (n - 4) 2 ++ [1, 1, 1]` and total irregularity `4 * n - 10`. -/
theorem secondMinTree_spec {n : ℕ} (hn4 : 4 ≤ n) :
    (secondMinTree n).IsTree ∧
      degreeSeq (secondMinTree n) = 3 :: List.replicate (n - 4) 2 ++ [1, 1, 1] ∧
      totalIrregularity (secondMinTree n) = 4 * n - 10 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (secondMinTree n).Reachable ⟨0, by omega⟩ v := by
    have hsp := spine_reachable (G := secondMinTree n) (m := n - 2) (by omega)
      (fun k hk ↦ Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩))
    intro ⟨v, hv⟩
    by_cases hlast : v = n - 1
    · subst hlast
      have h01 := hsp 1 (by omega)
      have h1last : (secondMinTree n).Adj ⟨1, by omega⟩ ⟨n - 1, hv⟩ :=
        Or.inr (Or.inl ⟨rfl, by dsimp; omega, hn4⟩)
      exact h01.trans h1last.reachable
    · exact hsp v (by omega)
  have hConn : (secondMinTree n).Connected :=
    ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hdeg : ∀ v : Fin n, (secondMinTree n).degree v =
      if v.1 = 1 then 3 else if v.1 = 0 ∨ v.1 = n - 2 ∨ v.1 = n - 1 then 1 else 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv1 : v.1 = 1
    · simp only [hv1, ↓reduceIte]
      have hset : (secondMinTree n).neighborFinset v =
          {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩} := by
        ext w; rw [mem_neighborFinset]
        simp only [secondMinTree, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := w.2; omega
      rw [hset, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · simp only [hv1, ↓reduceIte]
      by_cases hv0 : v.1 = 0
      · simp only [hv0, true_or, ↓reduceIte]
        have hset : (secondMinTree n).neighborFinset v = {⟨1, by omega⟩} := by
          ext w; rw [mem_neighborFinset]
          simp only [secondMinTree, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset, Finset.card_singleton]
      · by_cases hvn2 : v.1 = n - 2
        · simp only [hvn2, true_or, or_true, ↓reduceIte]
          have hset : (secondMinTree n).neighborFinset v = {⟨n - 3, by omega⟩} := by
            ext w; rw [mem_neighborFinset]
            simp only [secondMinTree, Finset.mem_singleton, Fin.ext_iff]
            have := w.2; omega
          rw [hset, Finset.card_singleton]
        · by_cases hvn1 : v.1 = n - 1
          · simp only [hvn1, or_true, ↓reduceIte]
            have hset : (secondMinTree n).neighborFinset v = {⟨1, by omega⟩} := by
              ext w; rw [mem_neighborFinset]
              simp only [secondMinTree, Finset.mem_singleton, Fin.ext_iff]
              have := w.2; omega
            rw [hset, Finset.card_singleton]
          · simp only [hv0, hvn2, hvn1, or_self, ↓reduceIte]
            have hset : (secondMinTree n).neighborFinset v =
                {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
              ext w; rw [mem_neighborFinset]
              simp only [secondMinTree, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              have := v.2; have := w.2; omega
            rw [hset, Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)]
  have hS3 : (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (secondMinTree n).degree v) =
      {⟨1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, hdeg v]
    split_ifs <;> omega
  have hS1 : (Finset.univ.filter fun v : Fin n ↦ (secondMinTree n).degree v = 1) =
      {⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hpend : (Finset.univ.filter fun v : Fin n ↦ (secondMinTree n).degree v = 1).card = 3 := by
    rw [hS1, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hpos : ∀ v : Fin n, 1 ≤ (secondMinTree n).degree v := fun v ↦ by
    rw [hdeg v]; split_ifs <;> omega
  have hds : degreeSeq (secondMinTree n) = 3 :: List.replicate (n - 4) 2 ++ [1, 1, 1] := by
    have hd := degreeSeq_eq_append_replicate_of_filter (secondMinTree n) [3] 3 hpos
      (by simp) (by simp) (by rw [hS3]; simp [hdeg]) hpend
    simpa [show n - 1 - 3 = n - 4 by omega] using hd
  have hsum : ∑ v : Fin n, (secondMinTree n).degree v = 2 * (n - 1) := by
    have hs := sum_degreeSeq (secondMinTree n)
    simp_rw [(secondMinTree n).ncard_neighborSet] at hs
    rw [hds] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, List.sum_nil] at hs
    omega
  have hcardE : (secondMinTree n).edgeFinset.card = n - 1 := by
    have hh := (secondMinTree n).sum_degrees_eq_twice_card_edges; omega
  have hTree : (secondMinTree n).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hConn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← (secondMinTree n).edgeFinset_card, hcardE]
    omega
  refine ⟨hTree, hds, ?_⟩
  rw [totalIrregularity_eq_listTotalIrregularity, hds, listTotalIrregularity_tree_two hn4]

/-- For `6 ≤ n`, `thirdMinTree n` is a tree on `Fin n` with degree sequence
`3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1]` and total irregularity `6 * n - 20`. -/
theorem thirdMinTree_spec {n : ℕ} (hn6 : 6 ≤ n) :
    (thirdMinTree n).IsTree ∧
      degreeSeq (thirdMinTree n) = 3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1] ∧
      totalIrregularity (thirdMinTree n) = 6 * n - 20 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (thirdMinTree n).Reachable ⟨0, by omega⟩ v := by
    have hsp := spine_reachable (G := thirdMinTree n) (m := n - 3) (by omega)
      (fun k hk ↦ Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩))
    intro ⟨v, hv⟩
    by_cases hv2 : v = n - 2
    · subst hv2
      have h01 := hsp 1 (by omega)
      have h1v : (thirdMinTree n).Adj ⟨1, by omega⟩ ⟨n - 2, hv⟩ :=
        Or.inr (Or.inl (Or.inl ⟨rfl, by dsimp; omega, hn6⟩))
      exact h01.trans h1v.reachable
    · by_cases hv1 : v = n - 1
      · subst hv1
        have h02 := hsp 2 (by omega)
        have h2v : (thirdMinTree n).Adj ⟨2, by omega⟩ ⟨n - 1, hv⟩ :=
          Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, hn6⟩))
        exact h02.trans h2v.reachable
      · exact hsp v (by omega)
  have hConn : (thirdMinTree n).Connected :=
    ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hdeg : ∀ v : Fin n, (thirdMinTree n).degree v =
      if v.1 = 1 ∨ v.1 = 2 then 3
      else if v.1 = 0 ∨ v.1 = n - 3 ∨ v.1 = n - 2 ∨ v.1 = n - 1 then 1
      else 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv1 : v.1 = 1
    · simp only [hv1, true_or, ↓reduceIte]
      have hset : (thirdMinTree n).neighborFinset v =
          {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 2, by omega⟩} := by
        ext w; rw [mem_neighborFinset]
        simp only [thirdMinTree, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := w.2; omega
      rw [hset, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · by_cases hv2 : v.1 = 2
      · simp only [hv2, or_true, ↓reduceIte]
        have hset : (thirdMinTree n).neighborFinset v =
            {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext w; rw [mem_neighborFinset]
          simp only [thirdMinTree, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have := w.2; omega
        rw [hset,
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      · simp only [hv1, hv2, or_self, ↓reduceIte]
        by_cases hv0 : v.1 = 0
        · simp only [hv0, true_or, ↓reduceIte]
          have hset : (thirdMinTree n).neighborFinset v = {⟨1, by omega⟩} := by
            ext w; rw [mem_neighborFinset]
            simp only [thirdMinTree, Finset.mem_singleton, Fin.ext_iff]
            have := w.2; omega
          rw [hset, Finset.card_singleton]
        · by_cases hvn3 : v.1 = n - 3
          · simp only [hvn3, true_or, or_true, ↓reduceIte]
            have hset : (thirdMinTree n).neighborFinset v = {⟨n - 4, by omega⟩} := by
              ext w; rw [mem_neighborFinset]
              simp only [thirdMinTree, Finset.mem_singleton, Fin.ext_iff]
              have := w.2; omega
            rw [hset, Finset.card_singleton]
          · by_cases hvn2 : v.1 = n - 2
            · simp only [hvn2, true_or, or_true, ↓reduceIte]
              have hset : (thirdMinTree n).neighborFinset v = {⟨1, by omega⟩} := by
                ext w; rw [mem_neighborFinset]
                simp only [thirdMinTree, Finset.mem_singleton, Fin.ext_iff]
                have := w.2; omega
              rw [hset, Finset.card_singleton]
            · by_cases hvn1 : v.1 = n - 1
              · simp only [hvn1, or_true, ↓reduceIte]
                have hset : (thirdMinTree n).neighborFinset v = {⟨2, by omega⟩} := by
                  ext w; rw [mem_neighborFinset]
                  simp only [thirdMinTree, Finset.mem_singleton, Fin.ext_iff]
                  have := w.2; omega
                rw [hset, Finset.card_singleton]
              · simp only [hv0, hvn3, hvn2, hvn1, or_self, ↓reduceIte]
                have hset : (thirdMinTree n).neighborFinset v =
                    {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
                  ext w; rw [mem_neighborFinset]
                  simp only [thirdMinTree, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                  have := v.2; have := w.2; omega
                rw [hset,
                  Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)]
  have hS3 : (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (thirdMinTree n).degree v) =
      {⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hS1 : (Finset.univ.filter fun v : Fin n ↦ (thirdMinTree n).degree v = 1) =
      {⟨0, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, hdeg v]
    have := v.2; split_ifs <;> omega
  have hpend : (Finset.univ.filter fun v : Fin n ↦ (thirdMinTree n).degree v = 1).card = 4 := by
    rw [hS1,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hpos : ∀ v : Fin n, 1 ≤ (thirdMinTree n).degree v := fun v ↦ by
    rw [hdeg v]; split_ifs <;> omega
  have hm33 : ([3, 3] : Multiset ℕ) =
      (Finset.univ.filter fun v : Fin n ↦ 3 ≤ (thirdMinTree n).degree v).val.map
        fun v ↦ (thirdMinTree n).degree v := by
    rw [hS3, Finset.insert_val_of_notMem (by simp [Fin.ext_iff]), Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton, hdeg ⟨1, by omega⟩, hdeg ⟨2, by omega⟩]
    rfl
  have hds :
      degreeSeq (thirdMinTree n) = 3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1] := by
    have hd := degreeSeq_eq_append_replicate_of_filter (thirdMinTree n) [3, 3] 4 hpos
      (by simp) (by simp) hm33 hpend
    simpa [show n - 2 - 4 = n - 6 by omega] using hd
  have hsum : ∑ v : Fin n, (thirdMinTree n).degree v = 2 * (n - 1) := by
    have hs := sum_degreeSeq (thirdMinTree n)
    simp_rw [(thirdMinTree n).ncard_neighborSet] at hs
    rw [hds] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, List.sum_nil] at hs
    omega
  have hcardE : (thirdMinTree n).edgeFinset.card = n - 1 := by
    have hh := (thirdMinTree n).sum_degrees_eq_twice_card_edges; omega
  have hTree : (thirdMinTree n).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hConn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← (thirdMinTree n).edgeFinset_card, hcardE]
    omega
  refine ⟨hTree, hds, ?_⟩
  rw [totalIrregularity_eq_listTotalIrregularity, hds, listTotalIrregularity_tree_three hn6]

/-- First, second, and third minimal total irregularities of trees: for every $n \ge 6$, the
values $2 n - 4 < 4 n - 10 < 6 n - 20$ are strictly ordered, all three are realized on `Fin n` with
the stated extremal degree sequences, and every $n$-vertex tree satisfies either
$\mathrm{irr}_t(G) = 2 n - 4$ (with degree sequence $(2, \dots, 2, 1, 1)$),
$\mathrm{irr}_t(G) = 4 n - 10$ (with degree sequence $(3, 2, \dots, 2, 1, 1, 1)$),
$\mathrm{irr}_t(G) = 6 n - 20$ (with degree sequence $(3, 3, 2, \dots, 2, 1, 1, 1, 1)$), or
$\mathrm{irr}_t(G) > 6 n - 20$. -/
theorem tree_three_minimal_values {n : ℕ} (hn6 : 6 ≤ n) :
    (2 * n - 4 < 4 * n - 10 ∧ 4 * n - 10 < 6 * n - 20) ∧
      ((pathGraph n).IsTree ∧
        degreeSeq (pathGraph n) = List.replicate (n - 2) 2 ++ [1, 1] ∧
        totalIrregularity (pathGraph n) = 2 * n - 4) ∧
      ((secondMinTree n).IsTree ∧
        degreeSeq (secondMinTree n) = 3 :: List.replicate (n - 4) 2 ++ [1, 1, 1] ∧
        totalIrregularity (secondMinTree n) = 4 * n - 10) ∧
      ((thirdMinTree n).IsTree ∧
        degreeSeq (thirdMinTree n) = 3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1] ∧
        totalIrregularity (thirdMinTree n) = 6 * n - 20) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n → G.IsTree →
          (totalIrregularity G = 2 * n - 4 ∧
              degreeSeq G = List.replicate (n - 2) 2 ++ [1, 1]) ∨
            (totalIrregularity G = 4 * n - 10 ∧
              degreeSeq G = 3 :: List.replicate (n - 4) 2 ++ [1, 1, 1]) ∨
            (totalIrregularity G = 6 * n - 20 ∧
              degreeSeq G = 3 :: 3 :: List.replicate (n - 6) 2 ++ [1, 1, 1, 1]) ∨
            6 * n - 20 < totalIrregularity G := by
  have hP_tree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hP_ds := degreeSeq_pathGraph (show 2 ≤ n by omega)
  have hP_irr : totalIrregularity (pathGraph n) = 2 * n - 4 := by
    rw [totalIrregularity_eq_listTotalIrregularity, hP_ds,
      listTotalIrregularity_tree_one (by omega)]
  refine ⟨⟨by omega, by omega⟩, ⟨hP_tree, hP_ds, hP_irr⟩, secondMinTree_spec (by omega),
    thirdMinTree_spec hn6, ?_⟩
  intro V _ G hcard hT
  by_cases hP : Nonempty (G ≃g pathGraph (Fintype.card V))
  · left
    obtain ⟨e⟩ := hP
    have hirr := (totalIrregularity_eq_of_isTree_iff hT (by omega)).mpr ⟨e⟩
    have hds := (Iso.degreeSeq_eq e).trans (degreeSeq_pathGraph (by omega))
    rw [hcard] at hirr hds
    exact ⟨hirr, hds⟩
  · by_cases hds2 : degreeSeq G = 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1, 1, 1]
    · right; left
      have hirr :=
        (totalIrregularity_eq_of_isTree_of_not_iso_pathGraph_iff hT (by omega) hP).mpr hds2
      rw [hcard] at hirr hds2
      exact ⟨hirr, hds2⟩
    · have hge := totalIrregularity_ge_six_mul_sub_twenty_of_isTree hT (by omega) hP hds2
      by_cases heq3 : totalIrregularity G = 6 * Fintype.card V - 20
      · right; right; left
        have hds3 :=
          (totalIrregularity_eq_six_mul_sub_twenty_of_isTree_iff hT (by omega) hP hds2).mp heq3
        rw [hcard] at heq3 hds3
        exact ⟨heq3, hds3⟩
      · right; right; right
        rw [hcard] at hge heq3
        omega

end Remark8

end Papers.arxiv_1404_0931
