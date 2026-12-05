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

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_1410_8637.Recursion

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# McPherson Numbers of Paths, Cycles, Null Graphs, and Complete Multipartite Graphs

Formalization under standard Lean axioms of the McPherson numbers, maximum McPherson numbers,
order/permutation invariance, and stability properties of finite graph families from
Sections 2.2–2.4 (and Section 2 open-problem stability remarks) of Johan Kok and Susanth C,
*"Introduction to the McPherson number, $\Upsilon(G)$ of a simple connected graph"*
(`arXiv:1410.8637v1`, 2014-10-31).

## Main declarations

All declarations live inside `namespace Papers.arxiv_1410_8637`:
- **Paths (Section 2.2, Proposition 2.4 & line 176)**:
  `SimpleGraph.pathGraph_cliqueNum`, `SimpleGraph.pathGraph_mcPhersonNum`,
  `SimpleGraph.pathGraph_maxMcPhersonNum`, `SimpleGraph.pathGraph_mcPhersonDiscrepancy`,
  `SimpleGraph.not_isMcPhersonStable_pathGraph`.
- **Cycles (Section 2.3, Proposition 2.6)**:
  `McPherson.pathGraphExplodeZeroIsoCycleGraph`,
  `McPherson.pathGraphExplodeZeroIsoCycleGraph_apply`,
  `McPherson.pathGraphExplodeZeroIsoCycleGraph_symm_apply`,
  `SimpleGraph.cycleGraph_mcPhersonNum`.
- **Order/permutation invariance & null graphs (Section 2.4, Lemma 2.7 & line 145)**:
  `McPherson.explodeList_underlyingGraph_eq_of_mem_iff`,
  `McPherson.explodeList_underlyingGraph_eq_of_perm`,
  `SimpleGraph.bot_explodeList_underlyingGraph_eq_top_iff`, `SimpleGraph.mcPhersonNum_bot`,
  `SimpleGraph.mcPhersonNum_bot_fin`, `SimpleGraph.bot_isNonRedundantExplosionSeq_length`,
  `SimpleGraph.isMcPhersonStable_bot`.
- **Complete multipartite graphs (Section 2.4, Proposition 2.8 & line 145)**:
  `SimpleGraph.completeMultipartiteGraph_cliqueNum`,
  `SimpleGraph.completeMultipartiteGraph_mcPhersonNum`,
  `SimpleGraph.completeMultipartiteGraph_connected`,
  `SimpleGraph.completeMultipartiteGraph_fin_mcPhersonNum`,
  `SimpleGraph.completeMultipartiteGraph_fin_connected`,
  `SimpleGraph.completeMultipartiteGraph_explodeList_underlyingGraph_eq_top_iff`,
  `SimpleGraph.completeMultipartiteGraph_isNonRedundantExplosionSeq_length`,
  `SimpleGraph.isMcPhersonStable_completeMultipartiteGraph`.

## Source correspondence

All references are to `main.tex` (`arXiv:1410.8637v1`, 2014-10-31):
- Section 2.2, Proposition 2.4 (lines 120–127) and path instability (line 176):
  `SimpleGraph.pathGraph_cliqueNum`, `SimpleGraph.pathGraph_mcPhersonNum`,
  `SimpleGraph.pathGraph_maxMcPhersonNum`, `SimpleGraph.pathGraph_mcPhersonDiscrepancy`,
  `SimpleGraph.not_isMcPhersonStable_pathGraph`.
- Section 2.3, Proposition 2.6 (lines 137–143):
  `McPherson.pathGraphExplodeZeroIsoCycleGraph`, `SimpleGraph.cycleGraph_mcPhersonNum`.
- Section 2.4, Lemma 2.7 (lines 145–154):
  `McPherson.explodeList_underlyingGraph_eq_of_mem_iff`,
  `McPherson.explodeList_underlyingGraph_eq_of_perm`,
  `SimpleGraph.bot_explodeList_underlyingGraph_eq_top_iff`, `SimpleGraph.mcPhersonNum_bot`,
  `SimpleGraph.mcPhersonNum_bot_fin`, `SimpleGraph.bot_isNonRedundantExplosionSeq_length`,
  `SimpleGraph.isMcPhersonStable_bot`.
- Section 2.4, Proposition 2.8 & line 145 (lines 145, 155–162):
  `SimpleGraph.completeMultipartiteGraph_cliqueNum`,
  `SimpleGraph.completeMultipartiteGraph_mcPhersonNum`,
  `SimpleGraph.completeMultipartiteGraph_connected`,
  `SimpleGraph.completeMultipartiteGraph_fin_mcPhersonNum`,
  `SimpleGraph.completeMultipartiteGraph_fin_connected`,
  `SimpleGraph.completeMultipartiteGraph_explodeList_underlyingGraph_eq_top_iff`,
  `SimpleGraph.completeMultipartiteGraph_isNonRedundantExplosionSeq_length`,
  `SimpleGraph.isMcPhersonStable_completeMultipartiteGraph`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace SimpleGraph
open _root_.SimpleGraph

section Paths

/-- For every `n ≥ 2`, the path graph `pathGraph n` has clique number `2`. -/
theorem pathGraph_cliqueNum {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).cliqueNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (pathGraph n).exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ hgt)
    have ht_clique : (pathGraph n).IsNClique 3 t := ⟨hs.isClique.subset ht_sub, ht_card⟩
    exact (cliqueFree_hasse_three (α := Fin n)) t ht_clique
  · have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := (pathGraph_adj).mpr (.inl rfl)
    let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hcl : (pathGraph n).IsClique (s : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    have hcard : #s = 2 := Finset.card_pair (by simp [Fin.ext_iff])
    simpa [hcard] using hcl.card_le_cliqueNum

/-- For every path graph `pathGraph n` with `n ≥ 2`, `Υ(pathGraph n) = n - 2`. -/
theorem pathGraph_mcPhersonNum {n : ℕ} (hn : 2 ≤ n) : mcPhersonNum (pathGraph n) = n - 2 := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, pathGraph_cliqueNum hn, Fintype.card_fin]

private def pathMid (n : ℕ) (hn : 4 ≤ n) : (k : ℕ) → k ≤ n - 2 → List (Fin n)
  | 0, _ => []
  | k + 1, hk => pathMid n hn k (by omega) ++ [⟨k + 1, by omega⟩]

private lemma pathMid_eq_nil_of_zero {n : ℕ} (hn : 4 ≤ n) {k : ℕ} (hk : k ≤ n - 2)
    (hk0 : k = 0) : pathMid n hn k hk = [] := by subst hk0; rfl

private lemma mem_pathMid {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n - 2), u ∈ pathMid n hn k hk ↔ 1 ≤ u.1 ∧ u.1 ≤ k
  | 0, _ => by simp only [pathMid, List.not_mem_nil, false_iff, not_and]; omega
  | k + 1, hk => by
    simp only [pathMid, List.mem_append, List.mem_singleton, mem_pathMid hn u k (by omega),
      Fin.ext_iff]
    omega

private def pathTail (n : ℕ) (hn : 4 ≤ n) : (r : ℕ) → r ≤ n - 2 → List (Fin n)
  | 0, _ => [⟨0, by omega⟩]
  | r + 1, hr => ⟨n - 2 - r, by omega⟩ :: pathTail n hn r (by omega)

private lemma pathTail_length {n : ℕ} (hn : 4 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n - 2), (pathTail n hn r hr).length = r + 1
  | 0, _ => rfl
  | r + 1, hr => by simp [pathTail, pathTail_length hn r (by omega)]

private lemma pathTail_isNonRedundant {n : ℕ} (hn : 4 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n - 2),
      McPherson.IsNonRedundantExplosionSeq
        (McPherson.explodeList (MixedGraph.ofSimpleGraph (pathGraph n))
          (pathMid n hn (n - 2 - r) (by omega)))
        (pathTail n hn r hr)
  | 0, hr => by
    simp only [Nat.sub_zero, pathTail]
    refine .cons ⟨⟨n - 1, by omega⟩, fun h ↦ by simp only [Fin.ext_iff] at h; omega, ?_⟩
      (.nil ?_)
    · rw [McPherson.explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
        pathGraph_adj, mem_pathMid, mem_pathMid]
      dsimp; omega
    · rw [eq_top_iff_forall_ne_adj]
      intro x y hxy
      rw [McPherson.explode_underlyingGraph_adj, McPherson.explodeList_underlyingGraph_adj,
        mem_pathMid, mem_pathMid]
      by_cases hx0 : x.1 = 0
      · exact .inr ⟨hxy, .inl (Fin.ext (by dsimp; exact hx0))⟩
      · by_cases hy0 : y.1 = 0
        · exact .inr ⟨hxy, .inr (Fin.ext (by dsimp; exact hy0))⟩
        · by_cases hx : x.1 ≤ n - 2
          · exact .inl (.inr ⟨hxy, .inl ⟨by omega, hx⟩⟩)
          · have hy : y.1 ≤ n - 2 := by by_contra! hy'; apply hxy; ext; omega
            exact .inl (.inr ⟨hxy, .inr ⟨by omega, hy⟩⟩)
  | r + 1, hr => by
    simp only [pathTail]
    refine .cons ?_ ?_
    · by_cases hk0 : n - 2 - (r + 1) = 0
      · have hmid : pathMid n hn (n - 2 - (r + 1)) (by omega) = [] :=
          pathMid_eq_nil_of_zero hn _ hk0
        refine ⟨⟨n - 1, by omega⟩, fun h ↦ by simp only [Fin.ext_iff] at h; omega, ?_⟩
        rw [hmid, McPherson.explodeList_nil, MixedGraph.underlyingGraph_ofSimpleGraph,
          pathGraph_adj]
        dsimp; omega
      · refine ⟨⟨0, by omega⟩, fun h ↦ by simp only [Fin.ext_iff] at h; omega, ?_⟩
        rw [McPherson.explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
          pathGraph_adj, mem_pathMid, mem_pathMid]
        dsimp; omega
    · have ih := pathTail_isNonRedundant hn r (by omega)
      have hsub : n - 2 - r = (n - 2 - (r + 1)) + 1 := by omega
      have hmid_eq :
          pathMid n hn (n - 2 - r) (by omega) =
            pathMid n hn (n - 2 - (r + 1)) (by omega) ++ [⟨n - 2 - r, by omega⟩] := by
        have hstep : pathMid n hn ((n - 2 - (r + 1)) + 1) (by omega) =
            pathMid n hn (n - 2 - (r + 1)) (by omega) ++ [⟨(n - 2 - (r + 1)) + 1, by omega⟩] :=
          rfl
        simpa [hsub] using hstep
      have hexp :
          McPherson.explode
              (McPherson.explodeList (MixedGraph.ofSimpleGraph (pathGraph n))
                (pathMid n hn (n - 2 - (r + 1)) (by omega)))
              ⟨n - 2 - r, by omega⟩ =
            McPherson.explodeList (MixedGraph.ofSimpleGraph (pathGraph n))
              (pathMid n hn (n - 2 - r) (by omega)) := by
        rw [hmid_eq, McPherson.explodeList_append, McPherson.explodeList_cons,
          McPherson.explodeList_nil]
      rwa [hexp]

/-- For every `n ≥ 4`, the maximum McPherson number of `pathGraph n` is `n - 1`. -/
theorem pathGraph_maxMcPhersonNum {n : ℕ} (hn : 4 ≤ n) :
    maxMcPhersonNum (pathGraph n) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨vs, hvs, hlen⟩ := exists_isNonRedundantExplosionSeq_maxMcPhersonNum (pathGraph n)
    have hlt : vs.length < Fintype.card (Fin n) :=
      McPherson.IsNonRedundantExplosionSeq.length_lt_card hvs
    rw [Fintype.card_fin] at hlt
    omega
  · have hseq : IsNonRedundantExplosionSeq (pathGraph n) (pathTail n hn (n - 2) le_rfl) := by
      have h0 := pathTail_isNonRedundant hn (n - 2) le_rfl
      have hmid0 : pathMid n hn (n - 2 - (n - 2)) (by omega) = [] :=
        pathMid_eq_nil_of_zero hn _ (Nat.sub_self _)
      rw [hmid0, McPherson.explodeList_nil] at h0
      exact h0
    have hlen := pathTail_length hn (n - 2) le_rfl
    have hle := length_le_maxMcPhersonNum hseq
    omega

/-- For every `n ≥ 4`, the McPherson discrepancy of `pathGraph n` is `1`. -/
theorem pathGraph_mcPhersonDiscrepancy {n : ℕ} (hn : 4 ≤ n) :
    mcPhersonDiscrepancy (pathGraph n) = 1 := by
  rw [mcPhersonDiscrepancy_def, pathGraph_maxMcPhersonNum hn, pathGraph_mcPhersonNum (by omega)]
  omega

/-- For every `n ≥ 4`, the path graph `pathGraph n` is not McPherson stable. -/
theorem not_isMcPhersonStable_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsMcPhersonStable (pathGraph n) := by
  rw [isMcPhersonStable_def, pathGraph_mcPhersonDiscrepancy hn]
  omega

end Paths

end SimpleGraph

namespace McPherson

section Cycles

/-- Exploding vertex `0` of `pathGraph n` produces a mixed graph whose underlying simple graph is
isomorphic to the underlying simple graph obtained after exploding vertex `0` of `cycleGraph n`
(for `n ≥ 3`). -/
def pathGraphExplodeZeroIsoCycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((explode (MixedGraph.ofSimpleGraph (_root_.SimpleGraph.pathGraph n))
        ⟨0, by omega⟩).underlyingGraph) ≃g
      ((explode (MixedGraph.ofSimpleGraph (_root_.SimpleGraph.cycleGraph n))
        ⟨0, by omega⟩).underlyingGraph) where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' {u v} := by
    have : NeZero n := ⟨by omega⟩
    let z : Fin n := ⟨0, by omega⟩
    have hval_succ : ∀ a : Fin n, (a + 1).1 = if a.1 + 1 = n then 0 else a.1 + 1 := by
      intro a
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hstep : ∀ a b : Fin n, b = a + 1 →
        (_root_.SimpleGraph.pathGraph n).Adj a b ∨ (a = z ∨ b = z) := by
      intro a b hba
      have hv := hval_succ a
      rw [← hba] at hv
      split_ifs at hv with ha
      · exact .inr (.inr (Fin.ext (by dsimp [z]; exact hv)))
      · exact .inl ((_root_.SimpleGraph.pathGraph_adj).mpr (.inl hv.symm))
    change
      (explode (MixedGraph.ofSimpleGraph (_root_.SimpleGraph.cycleGraph n))
          z).underlyingGraph.Adj u v ↔
        (explode (MixedGraph.ofSimpleGraph (_root_.SimpleGraph.pathGraph n))
          z).underlyingGraph.Adj u v
    rw [explode_underlyingGraph_adj, explode_underlyingGraph_adj,
      MixedGraph.underlyingGraph_ofSimpleGraph, MixedGraph.underlyingGraph_ofSimpleGraph]
    constructor
    · rintro (hadj | hzero)
      · have hne : u ≠ v := hadj.ne
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hvu | huv
        · rcases hstep u v hvu with hp | hz
          · exact .inl hp
          · exact .inr ⟨hne, hz⟩
        · rcases hstep v u huv with hp | hz
          · exact .inl hp.symm
          · exact .inr ⟨hne, hz.symm⟩
      · exact .inr hzero
    · rintro (hadj | hzero)
      · exact .inl (_root_.SimpleGraph.pathGraph_le_cycleGraph hadj)
      · exact .inr hzero

@[simp]
theorem pathGraphExplodeZeroIsoCycleGraph_apply {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    pathGraphExplodeZeroIsoCycleGraph hn x = x := rfl

@[simp]
theorem pathGraphExplodeZeroIsoCycleGraph_symm_apply {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (pathGraphExplodeZeroIsoCycleGraph hn).symm x = x := rfl

end Cycles

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph

section Cycles

private lemma cycleGraph_cliqueNum_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).cliqueNum = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (cycleGraph n).exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ hgt)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hcl : (cycleGraph n).IsClique ({a, b, c} : Set (Fin n)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using hs.isClique.subset ht_sub
    have hadj_ab : (cycleGraph n).Adj a b := hcl (by simp) (by simp) hab
    have hadj_ac : (cycleGraph n).Adj a c := hcl (by simp) (by simp) hac
    have hadj_bc : (cycleGraph n).Adj b c := hcl (by simp) (by simp) hbc
    have hval_succ : ∀ x : Fin n, (x + 1).1 = if x.1 + 1 = n then 0 else x.1 + 1 := by
      intro x
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hno3 : ∀ x : Fin n, x + 1 + 1 + 1 = x → False := by
      intro x hx
      have h1 := hval_succ x
      have h2 := hval_succ (x + 1)
      have h3 := hval_succ (x + 1 + 1)
      rw [hx] at h3
      split_ifs at h1 h2 h3 <;> omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ab with hba | hab' <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ac with hca | hac'
    · exact hbc (hba.trans hca.symm)
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_bc with hcb | hbc'
      · exact hno3 c (by rw [← hac', ← hba, ← hcb])
      · exact hab (hac'.trans hbc'.symm)
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_bc with hcb | hbc'
      · exact hac (hab'.trans hcb.symm)
      · exact hno3 b (by rw [← hab', ← hca, ← hbc'])
    · exact hbc (add_right_cancel (hab'.symm.trans hac'))
  · let s : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩}
    have hadj : (cycleGraph n).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
      pathGraph_le_cycleGraph ((pathGraph_adj).mpr (.inl rfl))
    have hcl : (cycleGraph n).IsClique (s : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    have hcard : #s = 2 := Finset.card_pair (by simp [Fin.ext_iff])
    simpa [hcard] using hcl.card_le_cliqueNum

/-- For every cycle graph `cycleGraph n` with `n ≥ 4`, `Υ(cycleGraph n) = n - 2`, proved via the
maximum-clique-avoidance explosion reduction at vertex `0` between `pathGraph n` and
`cycleGraph n`. -/
theorem cycleGraph_mcPhersonNum {n : ℕ} (hn : 4 ≤ n) : mcPhersonNum (cycleGraph n) = n - 2 := by
  let z : Fin n := ⟨0, by omega⟩
  let sP : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩}
  have hsP_clique : (pathGraph n).IsClique (sP : Set (Fin n)) := by
    rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
    refine ⟨isClique_singleton _, fun w hw _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw, pathGraph_adj]
    exact .inl rfl
  have hsP : (pathGraph n).IsNClique (pathGraph n).cliqueNum sP := by
    refine ⟨hsP_clique, ?_⟩
    rw [pathGraph_cliqueNum (by omega), Finset.card_pair]
    simp [Fin.ext_iff]
  have hz_not_P : z ∉ sP := by
    simp only [z, sP, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hpath_step := mcPhersonNum_eq_mcPhersonNum_add_length_of_avoid_maxClique
    (G := pathGraph n)
    (H := (McPherson.explode (MixedGraph.ofSimpleGraph (pathGraph n)) z).underlyingGraph)
    hsP (vs := [z]) (by simp) (by simpa using hz_not_P) ⟨Iso.refl⟩
  let sC : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩}
  have hsC_clique : (cycleGraph n).IsClique (sC : Set (Fin n)) := by
    rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
    refine ⟨isClique_singleton _, fun w hw _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw]
    exact pathGraph_le_cycleGraph ((pathGraph_adj).mpr (.inl rfl))
  have hsC : (cycleGraph n).IsNClique (cycleGraph n).cliqueNum sC := by
    refine ⟨hsC_clique, ?_⟩
    rw [cycleGraph_cliqueNum_of_four_le hn, Finset.card_pair]
    simp [Fin.ext_iff]
  have hz_not_C : z ∉ sC := by
    simp only [z, sC, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hcycle_step := mcPhersonNum_eq_mcPhersonNum_add_length_of_avoid_maxClique
    (G := cycleGraph n)
    (H := (McPherson.explode (MixedGraph.ofSimpleGraph (pathGraph n)) z).underlyingGraph)
    hsC (vs := [z]) (by simp) (by simpa using hz_not_C)
    ⟨(McPherson.pathGraphExplodeZeroIsoCycleGraph (by omega)).symm⟩
  have h_eq : mcPhersonNum (cycleGraph n) = mcPhersonNum (pathGraph n) := by
    simpa only [List.length_singleton] using hcycle_step.trans hpath_step.symm
  rw [h_eq, pathGraph_mcPhersonNum (by omega)]

end Cycles

end SimpleGraph

namespace McPherson

section OrderInvariance

/-- Any two vertex-explosion lists with the same membership set yield identical underlying simple
graphs. -/
theorem explodeList_underlyingGraph_eq_of_mem_iff {V : Type*} (M : MixedGraph V)
    {vs₁ vs₂ : List V} (h : ∀ v : V, v ∈ vs₁ ↔ v ∈ vs₂) :
    (explodeList M vs₁).underlyingGraph = (explodeList M vs₂).underlyingGraph := by
  ext x y
  simp only [explodeList_underlyingGraph_adj, h]

/-- Permutation invariance for underlying simple graphs of iterated explosions: permuting a vertex
explosion sequence leaves the underlying simple graph unchanged. -/
theorem explodeList_underlyingGraph_eq_of_perm {V : Type*} (M : MixedGraph V)
    {vs₁ vs₂ : List V} (h : vs₁.Perm vs₂) :
    (explodeList M vs₁).underlyingGraph = (explodeList M vs₂).underlyingGraph :=
  explodeList_underlyingGraph_eq_of_mem_iff M fun _ ↦ h.mem_iff

end OrderInvariance

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph

section NullGraphs

/-- Exploding a vertex list `vs` in the edgeless (`n`-null) graph `⊥ : SimpleGraph V` yields a
complete underlying graph iff at most one vertex of `V` is left unexploded. -/
theorem bot_explodeList_underlyingGraph_eq_top_iff {V : Type*} (vs : List V) :
    (McPherson.explodeList (MixedGraph.ofSimpleGraph (⊥ : SimpleGraph V))
      vs).underlyingGraph = ⊤ ↔ ∀ x y : V, x ≠ y → x ∈ vs ∨ y ∈ vs := by
  rw [eq_top_iff_forall_ne_adj]
  simp only [McPherson.explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
    bot_adj, false_or]
  exact ⟨fun h x y hxy ↦ (h x y hxy).2, fun h x y hxy ↦ ⟨hxy, h x y hxy⟩⟩

/-- For any nonempty finite vertex type `V`, the edgeless (null) graph `⊥ : SimpleGraph V` has
McPherson number `Fintype.card V - 1`. -/
theorem mcPhersonNum_bot (V : Type*) [Fintype V] [Nonempty V] :
    mcPhersonNum (⊥ : SimpleGraph V) = Fintype.card V - 1 := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum]
  simp

/-- The edgeless (`n`-null) graph `⊥ : SimpleGraph (Fin n)` (`1 ≤ n`) has McPherson number
`n - 1`. -/
theorem mcPhersonNum_bot_fin {n : ℕ} (hn : 1 ≤ n) :
    mcPhersonNum (⊥ : SimpleGraph (Fin n)) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [mcPhersonNum_bot, Fintype.card_fin]

/-- Order-independence (commutativity) on null graphs: on a nonempty finite vertex type `V`, every
non-redundant vertex-explosion sequence of `⊥ : SimpleGraph V` has length `Fintype.card V - 1`. -/
theorem bot_isNonRedundantExplosionSeq_length {V : Type*} [Fintype V] [Nonempty V]
    {vs : List V} (h : IsNonRedundantExplosionSeq (⊥ : SimpleGraph V) vs) :
    vs.length = Fintype.card V - 1 := by
  have hge : Fintype.card V - 1 ≤ vs.length := by
    rw [← mcPhersonNum_bot V]
    exact mcPhersonNum_le_length_of_underlyingGraph_eq_top
      (McPherson.IsNonRedundantExplosionSeq.underlyingGraph_eq_top h)
  have hlt : vs.length < Fintype.card V :=
    McPherson.IsNonRedundantExplosionSeq.length_lt_card h
  omega

/-- Every nonempty finite null graph `⊥ : SimpleGraph V` is McPherson stable
(`Υ*(⊥) = Υ(⊥) = |V| - 1`). -/
theorem isMcPhersonStable_bot (V : Type*) [Fintype V] [Nonempty V] :
    IsMcPhersonStable (⊥ : SimpleGraph V) := by
  obtain ⟨vs, hvs, hlen⟩ := exists_isNonRedundantExplosionSeq_maxMcPhersonNum (⊥ : SimpleGraph V)
  rw [isMcPhersonStable_iff, ← hlen, bot_isNonRedundantExplosionSeq_length hvs, mcPhersonNum_bot]

end NullGraphs

section CompleteMultipartite

/-- The clique number of `completeMultipartiteGraph V` on a finite family of nonempty finite parts
equals `Fintype.card ι`. -/
theorem completeMultipartiteGraph_cliqueNum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] :
    (completeMultipartiteGraph V).cliqueNum = Fintype.card ι := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (completeMultipartiteGraph V).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hlt
    exact cliqueFree_completeMultipartiteGraph V hlt s (hs.card_eq ▸ hs)
  · have hpos : ∀ i : ι, V i := fun i ↦ Classical.arbitrary (V i)
    let emb := completeMultipartiteGraph.topEmbedding V hpos
    have hcl : (completeMultipartiteGraph V).IsClique (Set.range emb) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rw [emb.map_adj_iff, top_adj]
      exact fun hij ↦ hne (congrArg emb hij)
    have hcl_fin : (completeMultipartiteGraph V).IsClique
        ((Finset.univ.map emb.toEmbedding : Finset (Σ i, V i)) : Set (Σ i, V i)) := by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact hcl
    simpa using hcl_fin.card_le_cliqueNum

/-- For any finite family `V : ι → Type*` of nonempty finite vertex sets,
`Υ(completeMultipartiteGraph V) = ∑ i : ι, Fintype.card (V i) - Fintype.card ι`. -/
theorem completeMultipartiteGraph_mcPhersonNum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    mcPhersonNum (completeMultipartiteGraph V) =
      (∑ i : ι, Fintype.card (V i)) - Fintype.card ι := by
  rw [mcPhersonNum_eq_card_sub_cliqueNum, completeMultipartiteGraph_cliqueNum, Fintype.card_sigma]

/-- A complete multipartite graph with at least `2` nonempty parts is connected. -/
theorem completeMultipartiteGraph_connected {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Nonempty (V i)] (hι : 2 ≤ Fintype.card ι) :
    (completeMultipartiteGraph V).Connected := by
  have hnontriv : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨i₀, Classical.arbitrary (V i₀)⟩⟩ }
  by_cases hxy : x.1 = y.1
  · obtain ⟨j, hj⟩ := exists_ne x.1
    let z : Σ i, V i := ⟨j, Classical.arbitrary (V j)⟩
    have hxz : (completeMultipartiteGraph V).Adj x z := by
      simp only [comap_adj, top_adj, ne_eq]
      exact hj.symm
    have hzy : (completeMultipartiteGraph V).Adj z y := by
      simp only [comap_adj, top_adj, ne_eq]
      exact hxy ▸ hj
    exact hxz.reachable.trans hzy.reachable
  · exact (show (completeMultipartiteGraph V).Adj x y by simp [comap_adj, hxy]).reachable

/-- For a finite family `n : Fin ℓ → ℕ` with each `1 ≤ n i`,
`Υ(completeMultipartiteGraph fun i ↦ Fin (n i)) = (∑ i, n i) - ℓ`. -/
theorem completeMultipartiteGraph_fin_mcPhersonNum {ℓ : ℕ} (n : Fin ℓ → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    mcPhersonNum (completeMultipartiteGraph (fun i : Fin ℓ ↦ Fin (n i))) =
      (∑ i : Fin ℓ, n i) - ℓ := by
  have : ∀ i : Fin ℓ, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  rw [completeMultipartiteGraph_mcPhersonNum, Fintype.card_fin]
  simp only [Fintype.card_fin]

/-- For `2 ≤ ℓ` and `∀ i, 1 ≤ n i`, `K_{(n₁, ..., n_ℓ)}` is connected. -/
theorem completeMultipartiteGraph_fin_connected {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : Fin ℓ → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    (completeMultipartiteGraph (fun i : Fin ℓ ↦ Fin (n i))).Connected := by
  have : ∀ i : Fin ℓ, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  exact completeMultipartiteGraph_connected (by simpa)

/-- Completing a complete multipartite graph by exploding `vs` holds iff in every part `i`, at most
one vertex in `V i` is omitted from `vs` (exhibiting partwise explosion independence). -/
theorem completeMultipartiteGraph_explodeList_underlyingGraph_eq_top_iff {ι : Type*}
    (V : ι → Type*) (vs : List (Σ i, V i)) :
    (McPherson.explodeList (MixedGraph.ofSimpleGraph (completeMultipartiteGraph V))
      vs).underlyingGraph = ⊤ ↔
      ∀ i : ι, ∀ u v : V i, u ≠ v → (⟨i, u⟩ : Σ k, V k) ∈ vs ∨ ⟨i, v⟩ ∈ vs := by
  rw [eq_top_iff_forall_ne_adj]
  simp only [McPherson.explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
    comap_adj, top_adj]
  constructor
  · intro h i u v huv
    have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨i, v⟩ := fun heq ↦
      huv (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    rcases h ⟨i, u⟩ ⟨i, v⟩ hne with hij | ⟨_, hmem⟩
    · exact (hij rfl).elim
    · exact hmem
  · rintro h ⟨i, u⟩ ⟨j, v⟩ hne
    by_cases hij : i = j
    · subst hij
      exact .inr ⟨hne, h i u v fun heq ↦ hne (heq ▸ rfl)⟩
    · exact .inl hij

/-- Order-independence (commutativity) on complete multipartite graphs: every non-redundant
explosion sequence of `completeMultipartiteGraph V` (with nonempty finite parts) has length
`(∑ i, Fintype.card (V i)) - Fintype.card ι`. -/
theorem completeMultipartiteGraph_isNonRedundantExplosionSeq_length {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {vs : List (Σ i, V i)}
    (h : IsNonRedundantExplosionSeq (completeMultipartiteGraph V) vs) :
    vs.length = (∑ i : ι, Fintype.card (V i)) - Fintype.card ι := by
  classical
  refine le_antisymm ?_ ?_
  · have hex : ∀ i : ι, ∃ x : Σ k, V k, x.1 = i ∧ x ∉ vs := by
      intro i
      let emb : V i ↪ Σ k, V k := ⟨Sigma.mk i, sigma_mk_injective⟩
      let S : Finset (Σ k, V k) := Finset.univ.map emb
      have hSne : S.Nonempty := ⟨⟨i, Classical.arbitrary (V i)⟩, by simp [S, emb]⟩
      have hclosed : ∀ a ∈ S, ∀ b : Σ k, V k, a ≠ b →
          ¬ (MixedGraph.ofSimpleGraph (completeMultipartiteGraph V)).underlyingGraph.Adj a b →
          b ∈ S := by
        intro a ha b _ hnot
        rw [MixedGraph.underlyingGraph_ofSimpleGraph, comap_adj, top_adj, not_ne_iff] at hnot
        rcases Finset.mem_map.mp ha with ⟨u, _, rfl⟩
        rcases b with ⟨j, v⟩
        dsimp [emb] at hnot
        subst hnot
        exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
      obtain ⟨x, hxS, hxnot⟩ :=
        McPherson.exists_notMem_of_isNonRedundantExplosionSeq_of_closed h S hSne hclosed
      rcases Finset.mem_map.mp hxS with ⟨u, _, rfl⟩
      exact ⟨⟨i, u⟩, rfl, hxnot⟩
    choose f hf_fst hf_not using hex
    let fEmb : ι ↪ Σ k, V k :=
      ⟨f, fun i j hij ↦ by rw [← hf_fst i, ← hf_fst j, hij]⟩
    let U : Finset (Σ k, V k) := Finset.univ.map fEmb
    have hsub : vs.toFinset ⊆ Finset.univ \ U := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_map, fEmb]
      rintro ⟨i, _, rfl⟩
      exact hf_not i (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    have hnr :
        McPherson.IsNonRedundantExplosionSeq
          (MixedGraph.ofSimpleGraph (completeMultipartiteGraph V)) vs := h
    rwa [List.toFinset_card_of_nodup hnr.nodup,
      Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_sigma,
      Finset.card_map, Finset.card_univ] at hcard
  · rw [← completeMultipartiteGraph_mcPhersonNum]
    exact mcPhersonNum_le_length_of_underlyingGraph_eq_top
      (McPherson.IsNonRedundantExplosionSeq.underlyingGraph_eq_top h)

/-- Every complete multipartite graph on nonempty finite parts is McPherson stable. -/
theorem isMcPhersonStable_completeMultipartiteGraph {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    IsMcPhersonStable (completeMultipartiteGraph V) := by
  obtain ⟨vs, hvs, hlen⟩ :=
    exists_isNonRedundantExplosionSeq_maxMcPhersonNum (completeMultipartiteGraph V)
  rw [isMcPhersonStable_iff, ← hlen,
    completeMultipartiteGraph_isNonRedundantExplosionSeq_length hvs,
    completeMultipartiteGraph_mcPhersonNum]

end CompleteMultipartite

end SimpleGraph

end Papers.arxiv_1410_8637
