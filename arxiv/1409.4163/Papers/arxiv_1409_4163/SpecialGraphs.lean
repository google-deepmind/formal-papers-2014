module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Kok, "The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
Functions", arXiv:1409.4163 (v1), https://arxiv.org/abs/1409.4163. Original paper copyright (c)
2014 Johan Kok, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_1409_4163.LoopingNumber

/-!
# Looping Numbers of Special Graphs: Frucht, Folkman, and Platonic Octahedron

This module formalizes Section 2.3 of Johan Kok's preprint *The Derivative Degree Sequences of
Finite Simple Connected Graphs are Parking Functions* (`arXiv:1409.4163v1`,
`main.tex`), establishing general initial-round streaming and looping
number theorems for regular graphs and evaluating the exact looping numbers and recursive parking
histories of three benchmark graphs from Appendix III of Bondy and Murty: the 12-vertex asymmetric
cubic Frucht graph, the 20-vertex edge-transitive non-vertex-transitive 4-regular bipartite Folkman
graph, and the 6-vertex Platonic octahedron graph (`SimpleGraph.octahedronGraph`).

## Main declarations

* `SimpleGraph.parkRound_univ_of_isRegularOfDegree`,
  `SimpleGraph.loopingNumber_eq_one_of_isRegularOfDegree_three`,
  `SimpleGraph.one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two`,
  `SimpleGraph.loopingNumber_eq_one_of_isRegularOfDegree_four_of_cliqueFree_three`:
  initial-round greedy streaming formula for `d`-regular graphs, exact looping number `1` for all
  nonempty finite `3`-regular graphs, positive induced degree of non-hub vertices in any `3`-vertex
  induced subgraph with a degree-`2` vertex, and exact looping number `1` for all nonempty finite
  `4`-regular triangle-free graphs.
* `SimpleGraph.frucht12DirAdj`, `SimpleGraph.frucht12DirAdj_def`,
  `SimpleGraph.frucht12DirAdj_eq_true`, `SimpleGraph.fruchtGraph12`,
  `SimpleGraph.fruchtGraph12_def`, `SimpleGraph.instDecidableRelFruchtGraph12Adj`,
  `SimpleGraph.fruchtGraph12_adj`, `SimpleGraph.connected_fruchtGraph12`,
  `SimpleGraph.isRegularOfDegree_fruchtGraph12`, `SimpleGraph.fruchtGraph12_card_inTri`,
  `SimpleGraph.fruchtGraph12_aut_eq_one`, `SimpleGraph.instSubsingletonAutFruchtGraph12`,
  `SimpleGraph.fruchtGraph12_non_isolated_remainder_witness`,
  `SimpleGraph.loopingNumber_fruchtGraph12`:
  the classical 12-vertex Halin realization of the Frucht graph, connectedness, `3`-regularity,
  its `9` triangle vertices across `3` disjoint triangles, triviality of its automorphism group,
  adjacent remainder witness `{0, 1}`, and exact looping number `1`.
* `SimpleGraph.folkmanDirAdj`, `SimpleGraph.folkmanDirAdj_def`,
  `SimpleGraph.folkmanDirAdj_eq_true`, `SimpleGraph.folkmanGraph20`,
  `SimpleGraph.folkmanGraph20_def`, `SimpleGraph.instDecidableRelFolkmanGraph20Adj`,
  `SimpleGraph.folkmanGraph20_adj`, `SimpleGraph.connected_folkmanGraph20`,
  `SimpleGraph.isRegularOfDegree_folkmanGraph20`, `SimpleGraph.isBipartite_folkmanGraph20`,
  `SimpleGraph.isEdgeTransitive_folkmanGraph20`,
  `SimpleGraph.not_isVertexTransitive_folkmanGraph20`,
  `SimpleGraph.folkmanGraph20_path3_remainder_witness`,
  `SimpleGraph.loopingNumber_folkmanGraph20`:
  the classical 20-vertex Folkman graph, connectedness, `4`-regularity, bipartiteness,
  edge-transitivity, failure of vertex-transitivity, induced `P_3` remainder witness `{0, 1, 10}`,
  and exact looping number `1`.
* `SimpleGraph.octahedronGraph_c3_degreeSeqs_mem`,
  `SimpleGraph.octahedronGraph_p3_degreeSeqs_mem`,
  `SimpleGraph.loopingNumber_octahedronGraph`:
  explicit `C_3`-looping and `P_3`-looping degree-sequence histories in
  `recursiveParkingSet octahedronGraph` and exact looping number `2`.

## Source correspondence

* `main.tex` (`arXiv:1409.4163v1`), Section 2.3:
  * Section 2.3.1 (Frucht graph `F_1`, `\xi(F_1) = 1`): `SimpleGraph.fruchtGraph12`,
    `SimpleGraph.connected_fruchtGraph12`, `SimpleGraph.isRegularOfDegree_fruchtGraph12`,
    `SimpleGraph.fruchtGraph12_card_inTri`, `SimpleGraph.fruchtGraph12_aut_eq_one`,
    `SimpleGraph.instSubsingletonAutFruchtGraph12`,
    `SimpleGraph.fruchtGraph12_non_isolated_remainder_witness`,
    `SimpleGraph.loopingNumber_eq_one_of_isRegularOfDegree_three`,
    `SimpleGraph.loopingNumber_fruchtGraph12`.
  * Section 2.3.2 (Folkman graph `F_2`, `\xi(F_2) = 1`): `SimpleGraph.folkmanGraph20`,
    `SimpleGraph.connected_folkmanGraph20`, `SimpleGraph.isRegularOfDegree_folkmanGraph20`,
    `SimpleGraph.isBipartite_folkmanGraph20`, `SimpleGraph.isEdgeTransitive_folkmanGraph20`,
    `SimpleGraph.not_isVertexTransitive_folkmanGraph20`,
    `SimpleGraph.one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two`,
    `SimpleGraph.folkmanGraph20_path3_remainder_witness`,
    `SimpleGraph.loopingNumber_eq_one_of_isRegularOfDegree_four_of_cliqueFree_three`,
    `SimpleGraph.loopingNumber_folkmanGraph20`.
  * Section 2.3.3 (Platonic octahedron graph, `\xi = 2` and `\mathbb{R}_d` traces):
    `SimpleGraph.octahedronGraph`, `SimpleGraph.octahedronGraph_c3_degreeSeqs_mem`,
    `SimpleGraph.octahedronGraph_p3_degreeSeqs_mem`, `SimpleGraph.loopingNumber_octahedronGraph`.

## Formalization notes

* **Section 2.3.1** (`main.tex`, `arXiv:1409.4163v1`): states that on
  the first stream of the 12-vertex Frucht graph `F_1`, any 10 vertices streaming at random park
  and *always* leave two isolated (disjoint) vertices `v_i, v_j` with induced degrees
  `d(v_i) = d(v_j) = 0`. Because all initial degrees equal `3`, the two cliffing vertices are
  simply the last two vertices in the arrival order
  (`SimpleGraph.parkRound_univ_of_isRegularOfDegree`); whenever those two vertices are adjacent
  (for example `{0, 1}`), the induced remainder is `P_2` with induced degrees `(1, 1)` rather than
  `2 K_1` (`SimpleGraph.fruchtGraph12_non_isolated_remainder_witness`). Both vertices still park on
  loop one because `(1, 1)` parks on the remaining slots `{0, 1}`, so the headline conclusion
  `\xi(F_1) = 1` remains true (`SimpleGraph.loopingNumber_fruchtGraph12`).
* **Section 2.3.2** (`main.tex`, `arXiv:1409.4163v1`): states that in
  the 3-vertex remainder `F_2 - T` left after 17 vertices of the Folkman graph `F_2` park on the
  first stream, at most one vertex `v_i` has induced degree `d(v_i) = 2` "and the other two with
  degree `0`". In any 3-vertex induced subgraph of a simple graph, if one vertex has induced degree
  `2`, it is adjacent to both other vertices, so those two vertices necessarily have induced degree
  at least `1` and never `0`
  (`SimpleGraph.one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two`); in `folkmanGraph20`, the
  induced `P_3` remainder `{0, 1, 10}` occurs for a suitable arrival stream and has induced degrees
  `(2, 1, 1)` (`SimpleGraph.folkmanGraph20_path3_remainder_witness`). Since `folkmanGraph20` is
  bipartite and hence triangle-free, every 3-vertex remainder is `3 K_1`, `K_2 \cup K_1`, or `P_3`,
  all of whose induced degree sequences park on `{0, 1, 2}` in loop one, so `\xi(F_2) = 1` holds
  unconditionally (`SimpleGraph.loopingNumber_folkmanGraph20`).
-/

@[expose] public section

namespace Papers.arxiv_1409_4163

open _root_.SimpleGraph

namespace SimpleGraph

open _root_.Papers.arxiv_1409_4163.Combinatorics

/-! ### 1. General Regular-Graph Streaming and Looping Number Lemmas -/

section RegularHelpers

private lemma parkStep_of_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (st : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref st v =
      (st.1.erase ((st.1.filter fun s ↦ pref v ≤ s.1 + 1).min' h),
        insert v st.2.1, st.2.2) := by
  rw [parkStep_def]; dsimp only; split_ifs; rfl

private lemma parkStep_of_not_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (st : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : ¬ (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref st v = (st.1, st.2.1, insert v st.2.2) := by
  rw [parkStep_def]; dsimp only; split_ifs; rfl

private lemma foldl_parkStep_rem_subset {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (L : List V) (st : Finset (Fin n) × Finset V × Finset V) :
    (L.foldl (parkStep pref) st).1 ⊆ st.1 := by
  induction L generalizing st with
  | nil => exact Finset.Subset.rfl
  | cons v l ih =>
    refine (ih _).trans ?_
    by_cases h : (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
    · rw [parkStep_of_nonempty pref st v h]; exact Finset.erase_subset _ _
    · rw [parkStep_of_not_nonempty pref st v h]

private def constSlotTail (n k₀ t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ s.1 < k₀ ∨ t ≤ s.1

private lemma foldl_parkStep_const_park {V : Type*} [DecidableEq V] {n d : ℕ} (hd : 1 ≤ d) :
    ∀ (t : ℕ) (A : List V) (parked : Finset V),
      t + A.length = n → d - 1 ≤ t →
      (A.foldl (parkStep (fun _ : V ↦ d)) (constSlotTail n (d - 1) t, parked, ∅)).1 =
        (Finset.univ.filter fun s : Fin n ↦ s.1 < d - 1) ∧
      (A.foldl (parkStep (fun _ : V ↦ d)) (constSlotTail n (d - 1) t, parked, ∅)).2.2 = ∅ := by
  intro t A
  induction A generalizing t with
  | nil =>
    intro parked hlen _
    simp only [List.length_nil, add_zero] at hlen; subst hlen
    refine ⟨?_, rfl⟩
    ext s
    simp only [List.foldl_nil, constSlotTail, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_iff_left (not_le_of_gt s.isLt)
  | cons v l ih =>
    intro parked hlen hdt
    have htn : t < n := by simp only [List.length_cons] at hlen; omega
    let s₀ : Fin n := ⟨t, htn⟩
    have hs₀_mem : s₀ ∈ (constSlotTail n (d - 1) t).filter fun s ↦ d ≤ s.1 + 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr le_rfl⟩,
        by dsimp [s₀]; omega⟩
    have hav : ((constSlotTail n (d - 1) t).filter fun s ↦ d ≤ s.1 + 1).Nonempty := ⟨s₀, hs₀_mem⟩
    have hmin : ((constSlotTail n (d - 1) t).filter fun s ↦ d ≤ s.1 + 1).min' hav = s₀ := by
      refine le_antisymm (Finset.min'_le _ s₀ hs₀_mem) (Finset.le_min' _ _ _ fun s hs ↦ ?_)
      rw [Finset.mem_filter, constSlotTail, Finset.mem_filter] at hs
      rcases hs.1.2 with hlt | hle
      · omega
      · exact hle
    have herase : (constSlotTail n (d - 1) t).erase s₀ = constSlotTail n (d - 1) (t + 1) := by
      ext s
      simp only [Finset.mem_erase, Fin.ne_iff_vne, constSlotTail, Finset.mem_filter,
        Finset.mem_univ, true_and]
      change (s.1 ≠ t ∧ (s.1 < d - 1 ∨ t ≤ s.1)) ↔ (s.1 < d - 1 ∨ t + 1 ≤ s.1)
      omega
    rw [List.foldl_cons, parkStep_of_nonempty _ _ v hav, hmin, herase]
    exact ih (t + 1) (insert v parked) (by simp only [List.length_cons] at hlen; omega) (by omega)

private lemma foldl_parkStep_const_cliff {V : Type*} [DecidableEq V] {n d : ℕ}
    (B : List V) (st : Finset (Fin n) × Finset V × Finset V)
    (hrem : ∀ s ∈ st.1, s.1 < d - 1) :
    (B.foldl (parkStep (fun _ : V ↦ d)) st).1 = st.1 ∧
      (B.foldl (parkStep (fun _ : V ↦ d)) st).2.2 = st.2.2 ∪ B.toFinset := by
  induction B generalizing st with
  | nil => simp
  | cons w l ih =>
    have hnot : ¬ (st.1.filter fun s ↦ d ≤ s.1 + 1).Nonempty := by
      rintro ⟨s, hs⟩; rw [Finset.mem_filter] at hs; have := hrem s hs.1; omega
    rw [List.foldl_cons, parkStep_of_not_nonempty _ st w hnot]
    have hih := ih (st.1, st.2.1, insert w st.2.2) hrem
    refine ⟨hih.1, ?_⟩
    rw [hih.2, List.toFinset_cons]; ext x; simp

/-- In any nonempty finite `d`-regular graph (`1 ≤ d`), streaming all vertices along a permutation
`L` of `Finset.univ.toList` parks the first `|V| + 1 - d` vertices in slots `{d - 1, ..., |V| - 1}`,
leaving the prefix slots `{0, ..., d - 2}` vacant and the last `d - 1` vertices of `L` cliffed. -/
theorem parkRound_univ_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {L : List V} (hL : L.Perm Finset.univ.toList) :
    (parkRound G Finset.univ Finset.univ L).1 =
        (Finset.univ.filter fun s : Fin (Fintype.card V) ↦ s.1 < d - 1) ∧
      (parkRound G Finset.univ Finset.univ L).2.2 =
        (L.drop (Fintype.card V + 1 - d)).toFinset := by
  let n := Fintype.card V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdn : d < n := hreg v₀ ▸ G.degree_lt_card_verts v₀
  have hlen : L.length = n := by rw [hL.length_eq, Finset.length_toList, Finset.card_univ]
  have hpref : inducedDeg G Finset.univ = fun _ : V ↦ d := by
    funext v; rw [inducedDeg_univ, hreg v]
  let m := n + 1 - d
  have huniv_eq : (Finset.univ : Finset (Fin n)) = constSlotTail n (d - 1) (d - 1) := by
    ext s; simp only [constSlotTail, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true trivial (by omega)
  have hstream : parkRound G Finset.univ Finset.univ L =
      (L.drop m).foldl (parkStep (fun _ : V ↦ d))
        ((L.take m).foldl (parkStep (fun _ : V ↦ d))
          (constSlotTail n (d - 1) (d - 1), ∅, ∅)) := by
    rw [parkRound_def, hpref, parkStream_def, huniv_eq]
    conv_lhs => rw [← List.take_append_drop m L]
    rw [List.foldl_append]
  rw [hstream]
  have h1 := foldl_parkStep_const_park (V := V) (n := n) hd (d - 1) (L.take m) ∅
    (by rw [List.length_take_of_le (by omega)]; omega) le_rfl
  set st := (L.take m).foldl (parkStep (fun _ : V ↦ d)) (constSlotTail n (d - 1) (d - 1), ∅, ∅)
  have h2 := foldl_parkStep_const_cliff (L.drop m) st
    (fun s hs ↦ by rw [h1.1, Finset.mem_filter] at hs; exact hs.2)
  rw [h1.1, h1.2, Finset.empty_union] at h2
  exact h2

private lemma LoopingTrace.length_eq_zero_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (t : LoopingTrace G U S) : t.length = 0 ↔ U = ∅ := by
  cases t with
  | done => simp
  | step hU _ _ _ _ => simp [hU.ne_empty]

private lemma LoopingTrace.loops_le_of_step {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hUne : U.Nonempty) (t : LoopingTrace G U S) {m : ℕ}
    (hm : ∀ (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
      (t' : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1),
      (LoopingTrace.step hU hcard L hL t').loops ≤ m) :
    t.loops ≤ m := by
  cases t with
  | done => simp at hUne
  | step hU hcard L hL t' => exact hm hU hcard L hL t'

/-- Every nonempty finite `3`-regular simple graph `G` has `loopingNumber G = 1`. -/
theorem loopingNumber_eq_one_of_isRegularOfDegree_three {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    loopingNumber G = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdn : 3 < Fintype.card V := hreg v₀ ▸ G.degree_lt_card_verts v₀
  have hnot_pf : ¬ IsZeroParkingFunction (fun v ↦ G.degree v) := by
    intro hpf
    have h0 := hpf ⟨0, by omega⟩
    have he : (Finset.univ.filter fun v : V ↦ G.degree v ≤ 0 + 1) = ∅ := by
      ext v; simp [hreg v]
    rw [he, Finset.card_empty] at h0; omega
  have hge1 : 1 ≤ loopingNumber G := by
    by_contra hlt
    exact hnot_pf ((loopingNumber_eq_zero_iff G).mp (by omega))
  refine le_antisymm (loopingNumber_le_of_forall_trace fun t ↦ ?_) hge1
  refine LoopingTrace.loops_le_of_step Finset.univ_nonempty t fun hU hcard L hL t' ↦ ?_
  have hpr := (parkRound_univ_of_isRegularOfDegree (by omega) hreg hL).2
  have hnodup : (L.drop (Fintype.card V + 1 - 3)).Nodup :=
    (hL.nodup_iff.mpr (Finset.nodup_toList _)).drop
  have hlen : L.length = Fintype.card V := by
    rw [hL.length_eq, Finset.length_toList, Finset.card_univ]
  have hcard_u1 : (parkRound G Finset.univ Finset.univ L).2.2.card = 2 := by
    rw [hpr, List.toFinset_card_of_nodup hnodup, List.length_drop, hlen]; omega
  have hne : (parkRound G Finset.univ Finset.univ L).2.2.Nonempty :=
    Finset.card_pos.mp (by omega)
  have ht' : t'.loops ≤ 0 := by
    have hle := LoopingTrace.loops_le hne t'
    omega
  have ht'_len_ne : t'.length ≠ 0 :=
    fun h0 ↦ hne.ne_empty ((LoopingTrace.length_eq_zero_iff t').mp h0)
  dsimp only [LoopingTrace.loops_def, LoopingTrace.length_step] at ht' ⊢
  omega

/-- In any `3`-element vertex finset `U` of a simple graph `G`, if some vertex `v ∈ U` has
`inducedDeg G U v = 2`, then every other vertex `w ∈ U` (`w ≠ v`) is adjacent to `v` and therefore
satisfies `1 ≤ inducedDeg G U w` (so `inducedDeg G U w ≠ 0`). -/
theorem one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} (hcard : U.card = 3) {v w : V}
    (hv : v ∈ U) (hv_deg : inducedDeg G U v = 2) (hw : w ∈ U) (hwv : w ≠ v) :
    G.Adj w v ∧ 1 ≤ inducedDeg G U w := by
  classical
  have hsub : U.filter (fun z ↦ G.Adj v z) ⊆ U.erase v := fun z hz ↦ by
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨fun hzv ↦ G.loopless.irrefl v (hzv ▸ hz.2), hz.1⟩
  have heq : U.filter (fun z ↦ G.Adj v z) = U.erase v :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem hv, ← inducedDeg_def, hv_deg, hcard])
  have hadj_vw : G.Adj v w := by
    have hw_mem : w ∈ U.filter (fun z ↦ G.Adj v z) := heq ▸ Finset.mem_erase.mpr ⟨hwv, hw⟩
    exact (Finset.mem_filter.mp hw_mem).2
  refine ⟨hadj_vw.symm, ?_⟩
  rw [inducedDeg_def]
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hadj_vw.symm⟩⟩

private lemma foldl_zero_notMem_rem_of_le_one {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (L : List V) (st : Finset (Fin n) × Finset V × Finset V)
    {u₀ : V} (hu₀ : u₀ ∈ L) (hpref : pref u₀ ≤ 1) {s₀ : Fin n} (hs₀ : s₀.1 = 0) :
    s₀ ∉ (L.foldl (parkStep pref) st).1 := by
  induction L generalizing st with
  | nil => cases hu₀
  | cons u l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hu₀ with rfl | hu₀_l
    · intro hmem
      have hs₀_step : s₀ ∈ (parkStep pref st u₀).1 := foldl_parkStep_rem_subset pref l _ hmem
      have hs₀_st : s₀ ∈ st.1 := foldl_parkStep_rem_subset pref [u₀] st hs₀_step
      have hs₀_flt : s₀ ∈ st.1.filter fun s ↦ pref u₀ ≤ s.1 + 1 :=
        Finset.mem_filter.mpr ⟨hs₀_st, by omega⟩
      have hav : (st.1.filter fun s ↦ pref u₀ ≤ s.1 + 1).Nonempty := ⟨s₀, hs₀_flt⟩
      have hmin : (st.1.filter fun s ↦ pref u₀ ≤ s.1 + 1).min' hav = s₀ := by
        refine Fin.ext (le_antisymm ?_ (by omega))
        exact Finset.min'_le _ s₀ hs₀_flt
      rw [parkStep_of_nonempty pref st u₀ hav, hmin] at hs₀_step
      exact (Finset.mem_erase.mp hs₀_step).1 rfl
    · exact ih _ hu₀_l

/-- Every nonempty finite `4`-regular triangle-free (`CliqueFree 3`) simple graph `G` has
`loopingNumber G = 1`. -/
theorem loopingNumber_eq_one_of_isRegularOfDegree_four_of_cliqueFree_three {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) :
    loopingNumber G = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdn : 4 < Fintype.card V := hreg v₀ ▸ G.degree_lt_card_verts v₀
  have hnot_pf : ¬ IsZeroParkingFunction (fun v ↦ G.degree v) := by
    intro hpf
    have h0 := hpf ⟨0, by omega⟩
    have he : (Finset.univ.filter fun v : V ↦ G.degree v ≤ 0 + 1) = ∅ := by
      ext v; simp [hreg v]
    rw [he, Finset.card_empty] at h0; omega
  have hge1 : 1 ≤ loopingNumber G := by
    by_contra hlt
    exact hnot_pf ((loopingNumber_eq_zero_iff G).mp (by omega))
  refine le_antisymm (loopingNumber_le_of_forall_trace fun t ↦ ?_) hge1
  refine LoopingTrace.loops_le_of_step Finset.univ_nonempty t fun hU hcard L hL t' ↦ ?_
  have hpr := (parkRound_univ_of_isRegularOfDegree (by omega) hreg hL).2
  have hnodup : (L.drop (Fintype.card V + 1 - 4)).Nodup :=
    (hL.nodup_iff.mpr (Finset.nodup_toList _)).drop
  have hlen : L.length = Fintype.card V := by
    rw [hL.length_eq, Finset.length_toList, Finset.card_univ]
  have hcard_u1 : (parkRound G Finset.univ Finset.univ L).2.2.card = 3 := by
    rw [hpr, List.toFinset_card_of_nodup hnodup, List.length_drop, hlen]; omega
  have hU₁_ne : (parkRound G Finset.univ Finset.univ L).2.2.Nonempty :=
    Finset.card_pos.mp (by omega)
  have hex_le1 : ∃ u₀ ∈ (parkRound G Finset.univ Finset.univ L).2.2,
      inducedDeg G (parkRound G Finset.univ Finset.univ L).2.2 u₀ ≤ 1 := by
    by_contra hall
    push Not at hall
    have hdeg2 : ∀ u ∈ (parkRound G Finset.univ Finset.univ L).2.2,
        inducedDeg G (parkRound G Finset.univ Finset.univ L).2.2 u = 2 := fun u hu ↦ by
      have hlt := inducedDeg_lt_card G hu
      have hgt := hall u hu
      omega
    have hclq : G.IsNClique 3 (parkRound G Finset.univ Finset.univ L).2.2 :=
      ⟨fun u hu w hw huw ↦
        (one_le_inducedDeg_of_card_eq_three_of_inducedDeg_eq_two hcard_u1 hu (hdeg2 u hu) hw
          huw.symm).1.symm, hcard_u1⟩
    exact htri _ hclq
  obtain ⟨u₀, hu₀, hu₀_deg⟩ := hex_le1
  have ht'_loops : t'.loops ≤ 0 := by
    refine LoopingTrace.loops_le_of_step hU₁_ne t' fun hU₁ hcard₁ L₁ hL₁ t'' ↦ ?_
    have hu₀_L₁ : u₀ ∈ L₁ := by rwa [hL₁.mem_iff, Finset.mem_toList]
    let s₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have h0_not : s₀ ∉
        (parkRound G (parkRound G Finset.univ Finset.univ L).2.2
          (parkRound G Finset.univ Finset.univ L).1 L₁).1 :=
      foldl_zero_notMem_rem_of_le_one _ L₁ (_, ∅, ∅) hu₀_L₁ hu₀_deg rfl
    have he₂ : (parkRound G (parkRound G Finset.univ Finset.univ L).2.2
        (parkRound G Finset.univ Finset.univ L).1 L₁).2.2 = ∅ := by
      by_contra hne₂
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne₂
      have hrem_ne : (parkRound G (parkRound G Finset.univ Finset.univ L).2.2
          (parkRound G Finset.univ Finset.univ L).1 L₁).1.Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [parkRound_rem_card_eq_cliffed G hcard₁ hL₁]
        exact Finset.card_pos.mpr ⟨v, hv⟩
      obtain ⟨s, hs⟩ := hrem_ne
      have hs_pos : 1 ≤ s.1 := by
        by_contra hs0
        have hs_eq : s = s₀ := Fin.ext (by dsimp [s₀]; omega)
        exact h0_not (hs_eq ▸ hs)
      have hlt := parkStream_lt_of_mem_cliffed _ _ L₁ hv hs
      have hvU₁ : v ∈ (parkRound G Finset.univ Finset.univ L).2.2 :=
        parkRound_cliffed_subset G hL₁ hv
      have hv_lt : inducedDeg G (parkRound G Finset.univ Finset.univ L).2.2 v < 3 :=
        hcard_u1 ▸ inducedDeg_lt_card G hvU₁
      omega
    have ht''0 : t''.length = 0 := (LoopingTrace.length_eq_zero_iff t'').mpr he₂
    simp [LoopingTrace.loops_def, ht''0]
  have ht'_len_ne : t'.length ≠ 0 :=
    fun h0 ↦ hU₁_ne.ne_empty ((LoopingTrace.length_eq_zero_iff t').mp h0)
  dsimp only [LoopingTrace.loops_def, LoopingTrace.length_step] at ht'_loops ⊢
  omega

private lemma connected_of_parent {V : Type*} {G : SimpleGraph V} (r : V) (p : V → V) (d : V → ℕ)
    (h0 : ∀ x, d x = 0 → x = r) (hs : ∀ x, d x ≠ 0 → G.Adj x (p x) ∧ d (p x) < d x) :
    G.Connected := by
  have hr : ∀ n x, d x ≤ n → G.Reachable x r := fun n ↦ by
    induction n with
    | zero => intro x hx; rw [h0 x (Nat.eq_zero_of_le_zero hx)]
    | succ n ih =>
      intro x hx; by_cases hdx : d x = 0
      · rw [h0 x hdx]
      · obtain ⟨hadj, hlt⟩ := hs x hdx
        exact hadj.reachable.trans (ih (p x) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hx)))
  have : Nonempty V := ⟨r⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr (d u) u le_rfl).trans (hr (d v) v le_rfl).symm

private lemma adj_iter_of_adj {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) :
    ∀ m u v, G.Adj u v → G.Adj (f^[m] u) (f^[m] v)
  | 0, _, _, h => h
  | m + 1, u, v, h => by
      simpa only [Function.iterate_succ_apply'] using hm _ _ (adj_iter_of_adj hm m u v h)

private def autOfFiniteOrder {V : Type*} {G : SimpleGraph V} (f : V → V) (k : ℕ)
    (hiter : ∀ x, f^[k + 1] x = x) (hmap : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) : G ≃g G where
  toFun := f
  invFun := f^[k]
  left_inv x := by simpa only [Function.iterate_succ_apply] using hiter x
  right_inv x := by simpa only [Function.iterate_succ_apply'] using hiter x
  map_rel_iff' {u v} :=
    ⟨fun h ↦ by
      have h' := adj_iter_of_adj hmap k (f u) (f v) h
      rwa [show f^[k] (f u) = u by simpa only [Function.iterate_succ_apply] using hiter u,
        show f^[k] (f v) = v by simpa only [Function.iterate_succ_apply] using hiter v] at h',
     hmap u v⟩

private lemma perm_toList_of_nodup {V : Type*} [DecidableEq V] {L : List V} {U : Finset V}
    (hL : L.Nodup) (hmem : L.toFinset = U) : L.Perm U.toList := by
  refine (List.perm_ext_iff_of_nodup hL U.nodup_toList).mpr fun x ↦ ?_
  rw [← List.mem_toFinset, hmem, Finset.mem_toList]

end RegularHelpers

/-! ### 2. Classical 12-Vertex Frucht Graph (`fruchtGraph12`) -/

section FruchtGraph12

/-- Directed edge helper for the classical 12-vertex Halin realization of the Frucht graph on
`Fin 12`: outer 7-cycle `0-1-2-3-4-5-6-0` together with inner tree edges `0-7`, `1-7`, `2-8`,
`3-9`, `4-9`, `5-10`, `6-10`, `8-9`, `7-11`, `8-11`, and `10-11`. -/
def frucht12DirAdj (u v : Fin 12) : Bool :=
  (u.1 < 7 && v.1 < 7 && (u.1 + 1) % 7 == v.1) ||
  (u == 0 && v == 7) || (u == 1 && v == 7) || (u == 2 && v == 8) || (u == 3 && v == 9) ||
  (u == 4 && v == 9) || (u == 5 && v == 10) || (u == 6 && v == 10) || (u == 8 && v == 9) ||
  (u == 7 && v == 11) || (u == 8 && v == 11) || (u == 10 && v == 11)

/-- Definitional unfolding of `SimpleGraph.frucht12DirAdj`. -/
theorem frucht12DirAdj_def (u v : Fin 12) :
    frucht12DirAdj u v =
      ((u.1 < 7 && v.1 < 7 && (u.1 + 1) % 7 == v.1) ||
       (u == 0 && v == 7) || (u == 1 && v == 7) || (u == 2 && v == 8) || (u == 3 && v == 9) ||
       (u == 4 && v == 9) || (u == 5 && v == 10) || (u == 6 && v == 10) || (u == 8 && v == 9) ||
       (u == 7 && v == 11) || (u == 8 && v == 11) || (u == 10 && v == 11)) :=
  rfl

/-- Explicit propositional characterization of `frucht12DirAdj u v = true`. -/
@[grind =]
theorem frucht12DirAdj_eq_true (u v : Fin 12) :
    frucht12DirAdj u v = true ↔
      (u.1 < 7 ∧ v.1 < 7 ∧ (u.1 + 1) % 7 = v.1) ∨
      (u = 0 ∧ v = 7) ∨ (u = 1 ∧ v = 7) ∨ (u = 2 ∧ v = 8) ∨ (u = 3 ∧ v = 9) ∨
      (u = 4 ∧ v = 9) ∨ (u = 5 ∧ v = 10) ∨ (u = 6 ∧ v = 10) ∨
      (u = 8 ∧ v = 9) ∨ (u = 7 ∧ v = 11) ∨ (u = 8 ∧ v = 11) ∨ (u = 10 ∧ v = 11) := by
  simp only [frucht12DirAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc, or_assoc]

/-- The classical 12-vertex, 18-edge asymmetric cubic Frucht graph on `Fin 12`. -/
def fruchtGraph12 : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ (frucht12DirAdj u v = true ∨ frucht12DirAdj v u = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.fruchtGraph12`. -/
theorem fruchtGraph12_def :
    fruchtGraph12.Adj = fun u v : Fin 12 ↦
      u ≠ v ∧ (frucht12DirAdj u v = true ∨ frucht12DirAdj v u = true) :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.fruchtGraph12`. -/
scoped instance instDecidableRelFruchtGraph12Adj : DecidableRel fruchtGraph12.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (frucht12DirAdj u v = true ∨ frucht12DirAdj v u = true)))

@[simp, grind =]
theorem fruchtGraph12_adj (u v : Fin 12) :
    fruchtGraph12.Adj u v ↔
      u ≠ v ∧ (frucht12DirAdj u v = true ∨ frucht12DirAdj v u = true) :=
  Iff.rfl

/-- `SimpleGraph.fruchtGraph12` is connected. -/
theorem connected_fruchtGraph12 : fruchtGraph12.Connected :=
  connected_of_parent 0
    (fun x ↦
      if x.1 < 7 then ⟨x.1 - 1, by omega⟩
      else if x = 7 then 0
      else if x = 8 then 2
      else if x = 9 then 3
      else if x = 10 then 5
      else 7)
    (fun x ↦ x.1) (fun x hx ↦ Fin.ext hx) (by decide)

/-- `SimpleGraph.fruchtGraph12` is `3`-regular. -/
theorem isRegularOfDegree_fruchtGraph12 : fruchtGraph12.IsRegularOfDegree 3 :=
  show ∀ v : Fin 12, fruchtGraph12.degree v = 3 by decide

/-- Exact triangle-vertex count of `SimpleGraph.fruchtGraph12`, certifying its `3` vertex-disjoint
triangles `{0, 1, 7}`, `{3, 4, 9}`, and `{5, 6, 10}` (`9` vertices participating in a triangle). -/
theorem fruchtGraph12_card_inTri :
    (Finset.univ.filter fun x : Fin 12 ↦
      ∃ y z, fruchtGraph12.Adj x y ∧ fruchtGraph12.Adj y z ∧ fruchtGraph12.Adj x z).card = 9 := by
  decide

private def inTri12 (x : Fin 12) : Bool :=
  decide (∃ y z : Fin 12,
    fruchtGraph12.Adj x y ∧ fruchtGraph12.Adj y z ∧ fruchtGraph12.Adj x z)

private lemma inTri12_map (φ : fruchtGraph12 ≃g fruchtGraph12) (x : Fin 12) :
    inTri12 (φ x) = inTri12 x := by
  simp only [inTri12, decide_eq_decide]
  exact ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨φ.symm y, φ.symm z,
      by simpa using φ.symm.map_rel_iff.mpr h1, φ.symm.map_rel_iff.mpr h2,
      by simpa using φ.symm.map_rel_iff.mpr h3⟩,
    fun ⟨y, z, h1, h2, h3⟩ ↦
      ⟨φ y, φ z, φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2, φ.map_rel_iff.mpr h3⟩⟩

private def triNbrCount12 (x : Fin 12) : ℕ :=
  (Finset.univ.filter fun y : Fin 12 ↦ fruchtGraph12.Adj x y ∧ inTri12 y = true).card

private lemma triNbrCount12_map (φ : fruchtGraph12 ≃g fruchtGraph12) (x : Fin 12) :
    triNbrCount12 (φ x) = triNbrCount12 x := by
  simp only [triNbrCount12]
  refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨by simpa using φ.symm.map_rel_iff.mpr hy.1,
      by rw [← inTri12_map φ (φ.symm y)]; simpa using hy.2⟩
  · intro a _ b _ h; exact φ.symm.injective h
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨φ y, ⟨φ.map_rel_iff.mpr hy.1, by rw [inTri12_map]; exact hy.2⟩, φ.symm_apply_apply y⟩

/-- Every graph automorphism of `SimpleGraph.fruchtGraph12` is the identity. -/
theorem fruchtGraph12_aut_eq_one (φ : fruchtGraph12 ≃g fruchtGraph12) : φ = 1 := by
  have h8 : φ 8 = 8 :=
    (by decide : ∀ x : Fin 12, inTri12 x = inTri12 8 → triNbrCount12 x = triNbrCount12 8 → x = 8)
      (φ 8) (inTri12_map φ 8) (triNbrCount12_map φ 8)
  have h9 : φ 9 = 9 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 8 x → inTri12 x = inTri12 9 → x = 9) (φ 9)
      (h8 ▸ φ.map_rel_iff.mpr (by decide)) (inTri12_map φ 9)
  have h3 : φ 3 = 3 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 9 x → triNbrCount12 x = triNbrCount12 3 → x = 3)
      (φ 3) (h9 ▸ φ.map_rel_iff.mpr (by decide)) (triNbrCount12_map φ 3)
  have h4 : φ 4 = 4 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 9 x → triNbrCount12 x = triNbrCount12 4 → x = 4)
      (φ 4) (h9 ▸ φ.map_rel_iff.mpr (by decide)) (triNbrCount12_map φ 4)
  have h2 : φ 2 = 2 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 3 x → x ≠ 4 → x ≠ 9 → x = 2) (φ 2)
      (h3 ▸ φ.map_rel_iff.mpr (by decide))
      (h4 ▸ φ.injective.ne (by decide)) (h9 ▸ φ.injective.ne (by decide))
  have h11 : φ 11 = 11 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 8 x → x ≠ 2 → x ≠ 9 → x = 11) (φ 11)
      (h8 ▸ φ.map_rel_iff.mpr (by decide))
      (h2 ▸ φ.injective.ne (by decide)) (h9 ▸ φ.injective.ne (by decide))
  have h5 : φ 5 = 5 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 4 x → x ≠ 3 → x ≠ 9 → x = 5) (φ 5)
      (h4 ▸ φ.map_rel_iff.mpr (by decide))
      (h3 ▸ φ.injective.ne (by decide)) (h9 ▸ φ.injective.ne (by decide))
  have h1 : φ 1 = 1 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 2 x → x ≠ 3 → x ≠ 8 → x = 1) (φ 1)
      (h2 ▸ φ.map_rel_iff.mpr (by decide))
      (h3 ▸ φ.injective.ne (by decide)) (h8 ▸ φ.injective.ne (by decide))
  have h7 : φ 7 = 7 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 1 x → fruchtGraph12.Adj 11 x → x = 7) (φ 7)
      (h1 ▸ φ.map_rel_iff.mpr (by decide)) (h11 ▸ φ.map_rel_iff.mpr (by decide))
  have h0 : φ 0 = 0 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 1 x → x ≠ 2 → x ≠ 7 → x = 0) (φ 0)
      (h1 ▸ φ.map_rel_iff.mpr (by decide))
      (h2 ▸ φ.injective.ne (by decide)) (h7 ▸ φ.injective.ne (by decide))
  have h6 : φ 6 = 6 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 0 x → x ≠ 1 → x ≠ 7 → x = 6) (φ 6)
      (h0 ▸ φ.map_rel_iff.mpr (by decide))
      (h1 ▸ φ.injective.ne (by decide)) (h7 ▸ φ.injective.ne (by decide))
  have h10 : φ 10 = 10 :=
    (by decide : ∀ x : Fin 12, fruchtGraph12.Adj 11 x → x ≠ 7 → x ≠ 8 → x = 10) (φ 10)
      (h11 ▸ φ.map_rel_iff.mpr (by decide))
      (h7 ▸ φ.injective.ne (by decide)) (h8 ▸ φ.injective.ne (by decide))
  apply RelIso.ext; intro x; fin_cases x <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The automorphism group of `SimpleGraph.fruchtGraph12` is a subsingleton. -/
scoped instance instSubsingletonAutFruchtGraph12 : Subsingleton (fruchtGraph12 ≃g fruchtGraph12) :=
  ⟨fun a b ↦ (fruchtGraph12_aut_eq_one a).trans (fruchtGraph12_aut_eq_one b).symm⟩

/-- Explicit arrival permutation of `fruchtGraph12` whose initial greedy stream leaves the two
adjacent vertices `{0, 1}` (with induced degrees `(1, 1)`, rather than two isolated vertices). -/
theorem fruchtGraph12_non_isolated_remainder_witness :
    ∃ L : List (Fin 12),
      L.Perm Finset.univ.toList ∧
        (parkRound fruchtGraph12 Finset.univ Finset.univ L).2.2 = {0, 1} ∧
        fruchtGraph12.Adj 0 1 ∧
        inducedDeg fruchtGraph12 {0, 1} 0 = 1 ∧
        inducedDeg fruchtGraph12 {0, 1} 1 = 1 := by
  let L : List (Fin 12) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1]
  have hL : L.Perm Finset.univ.toList := perm_toList_of_nodup (by decide) (by decide)
  refine ⟨L, hL, ?_, by decide, by decide, by decide⟩
  rw [(parkRound_univ_of_isRegularOfDegree (by omega) isRegularOfDegree_fruchtGraph12 hL).2]
  decide

/-- The classical 12-vertex Frucht graph has looping number `1`. -/
theorem loopingNumber_fruchtGraph12 : loopingNumber fruchtGraph12 = 1 :=
  loopingNumber_eq_one_of_isRegularOfDegree_three isRegularOfDegree_fruchtGraph12

end FruchtGraph12

/-! ### 3. Classical 20-Vertex Folkman Graph (`folkmanGraph20`) -/

section FolkmanGraph20

/-- Directed bipartite adjacency helper from part `{0, ..., 9}` (two twin copies `(0, i)` and
`(1, i)` of each `i ∈ Fin 5`) to part `{10, ..., 19}` (the `10` unordered pairs `{j, (j + 1) % 5}`
and `{j, (j + 2) % 5}` of `K_5`) of `folkmanGraph20`. -/
def folkmanDirAdj (a b : Fin 20) : Bool :=
  (a.val < 10 && 10 ≤ b.val && b.val < 15 &&
    (a.val % 5 == b.val - 10 || a.val % 5 == (b.val - 10 + 1) % 5)) ||
  (a.val < 10 && 15 ≤ b.val &&
    (a.val % 5 == b.val - 15 || a.val % 5 == (b.val - 15 + 2) % 5))

/-- Definitional unfolding of `SimpleGraph.folkmanDirAdj`. -/
theorem folkmanDirAdj_def (a b : Fin 20) :
    folkmanDirAdj a b =
      ((a.val < 10 && 10 ≤ b.val && b.val < 15 &&
        (a.val % 5 == b.val - 10 || a.val % 5 == (b.val - 10 + 1) % 5)) ||
      (a.val < 10 && 15 ≤ b.val &&
        (a.val % 5 == b.val - 15 || a.val % 5 == (b.val - 15 + 2) % 5))) :=
  rfl

/-- Explicit arithmetic characterization of `folkmanDirAdj a b = true`. -/
@[grind =]
theorem folkmanDirAdj_eq_true (a b : Fin 20) :
    folkmanDirAdj a b = true ↔
      (a.val < 10 ∧ 10 ≤ b.val ∧ b.val < 15 ∧
        (a.val % 5 = b.val - 10 ∨ a.val % 5 = (b.val - 10 + 1) % 5)) ∨
      (a.val < 10 ∧ 15 ≤ b.val ∧
        (a.val % 5 = b.val - 15 ∨ a.val % 5 = (b.val - 15 + 2) % 5)) := by
  simp only [folkmanDirAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc]

/-- The classical 20-vertex, 40-edge 4-regular bipartite edge-transitive (semi-symmetric) Folkman
graph on `Fin 20`. -/
def folkmanGraph20 : SimpleGraph (Fin 20) where
  Adj u v := u ≠ v ∧ (folkmanDirAdj u v = true ∨ folkmanDirAdj v u = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.folkmanGraph20`. -/
theorem folkmanGraph20_def :
    folkmanGraph20.Adj = fun u v : Fin 20 ↦
      u ≠ v ∧ (folkmanDirAdj u v = true ∨ folkmanDirAdj v u = true) :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.folkmanGraph20`. -/
scoped instance instDecidableRelFolkmanGraph20Adj : DecidableRel folkmanGraph20.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (folkmanDirAdj u v = true ∨ folkmanDirAdj v u = true)))

@[simp, grind =]
theorem folkmanGraph20_adj (u v : Fin 20) :
    folkmanGraph20.Adj u v ↔
      u ≠ v ∧ (folkmanDirAdj u v = true ∨ folkmanDirAdj v u = true) :=
  Iff.rfl

/-- `SimpleGraph.folkmanGraph20` is connected. -/
theorem connected_folkmanGraph20 : folkmanGraph20.Connected :=
  connected_of_parent 0
    (fun x ↦
      if x = 10 ∨ x = 14 ∨ x = 15 ∨ x = 18 then 0
      else if x.val < 10 then
        if x.val % 5 = 0 ∨ x.val % 5 = 1 then 10
        else if x.val % 5 = 2 then 15
        else if x.val % 5 = 3 then 18
        else 14
      else if x.val < 15 then ⟨x.val - 10, by omega⟩
      else ⟨x.val - 15, by omega⟩)
    (fun x ↦
      if x = 0 then 0
      else if x = 10 ∨ x = 14 ∨ x = 15 ∨ x = 18 then 1
      else if x.val < 10 then 2
      else 3)
    (by decide) (by decide)

/-- `SimpleGraph.folkmanGraph20` is `4`-regular. -/
theorem isRegularOfDegree_folkmanGraph20 : folkmanGraph20.IsRegularOfDegree 4 :=
  show ∀ v : Fin 20, folkmanGraph20.degree v = 4 by decide

/-- `SimpleGraph.folkmanGraph20` is bipartite (with parts `{0, ..., 9}` and `{10, ..., 19}`). -/
theorem isBipartite_folkmanGraph20 : folkmanGraph20.IsBipartite := by
  refine ⟨Coloring.mk (fun u : Fin 20 ↦ if u.val < 10 then (0 : Fin 2) else 1) fun {u v} huv ↦ ?_⟩
  rcases huv.2 with h | h <;> rw [folkmanDirAdj_eq_true] at h
  · rcases h with ⟨hu, hv, _, _⟩ | ⟨hu, hv, _⟩ <;> simp [hu, show ¬ v.val < 10 by omega]
  · rcases h with ⟨hv, hu, _, _⟩ | ⟨hv, hu, _⟩ <;> simp [hv, show ¬ u.val < 10 by omega]

private def folkmanRho (u : Fin 20) : Fin 20 :=
  ⟨5 * (u.val / 5) + (u.val % 5 + 1) % 5, by omega⟩

private def folkmanDelta (u : Fin 20) : Fin 20 :=
  if u.val < 5 then ⟨(2 * (u.val % 5)) % 5, by omega⟩
  else if u.val < 10 then ⟨5 + (2 * (u.val % 5)) % 5, by omega⟩
  else if u.val < 15 then ⟨15 + (2 * (u.val % 5)) % 5, by omega⟩
  else ⟨10 + (2 * (u.val % 5) + 4) % 5, by omega⟩

private def folkmanMu (u : Fin 20) : Fin 20 :=
  if u.val < 5 then ⟨(6 - u.val) % 5, by omega⟩
  else if u.val < 10 then ⟨5 + (6 - (u.val - 5)) % 5, by omega⟩
  else if u.val < 15 then ⟨10 + (5 - (u.val - 10)) % 5, by omega⟩
  else ⟨15 + (4 - (u.val - 15)) % 5, by omega⟩

private def folkmanTwin0 (u : Fin 20) : Fin 20 :=
  if u = 0 then 5 else if u = 5 then 0 else u

private lemma folkman_preserves_adj (f : Fin 20 → Fin 20)
    (h : ∀ (i k : Fin 10),
      folkmanDirAdj ⟨i.val, by omega⟩ ⟨10 + k.val, by omega⟩ = true →
      folkmanGraph20.Adj (f ⟨i.val, by omega⟩) (f ⟨10 + k.val, by omega⟩)) :
    ∀ u v, folkmanGraph20.Adj u v → folkmanGraph20.Adj (f u) (f v) := by
  have hdir : ∀ u v : Fin 20, folkmanDirAdj u v = true → folkmanGraph20.Adj (f u) (f v) := by
    intro u v huv
    have hub : u.val < 10 ∧ 10 ≤ v.val := by
      rw [folkmanDirAdj_eq_true] at huv
      rcases huv with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;> exact ⟨hu, by omega⟩
    have h' := h ⟨u.val, hub.1⟩ ⟨v.val - 10, by omega⟩
    have hu_eq : (⟨u.val, by omega⟩ : Fin 20) = u := Fin.ext rfl
    have hv_eq : (⟨10 + (v.val - 10), by omega⟩ : Fin 20) = v := Fin.ext (by dsimp; omega)
    rw [hu_eq, hv_eq] at h'
    exact h' huv
  exact fun u v huv ↦ huv.2.elim (hdir u v) fun hv ↦ (hdir v u hv).symm

/-- `SimpleGraph.folkmanGraph20` is edge-transitive. -/
theorem isEdgeTransitive_folkmanGraph20 : folkmanGraph20.IsEdgeTransitive := by
  let ρ := autOfFiniteOrder folkmanRho 4 (by decide) (folkman_preserves_adj _ (by decide))
  let δ := autOfFiniteOrder folkmanDelta 3 (by decide) (folkman_preserves_adj _ (by decide))
  let μ := autOfFiniteOrder folkmanMu 1 (by decide) (folkman_preserves_adj _ (by decide))
  let τ := autOfFiniteOrder folkmanTwin0 1 (by decide) (folkman_preserves_adj _ (by decide))
  let ρ_pow : ℕ → (folkmanGraph20 ≃g folkmanGraph20) :=
    fun n ↦ Nat.rec .refl (fun _ acc ↦ acc.trans ρ) n
  have hr_v : ∀ k : Fin 10,
      folkmanRho^[(5 - k.val % 5) % 5] ⟨10 + k.val, by omega⟩ =
        if k.val < 5 then 10 else 15 := by decide
  have hρ_apply : ∀ n x, ρ_pow n x = folkmanRho^[n] x := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ n ih => change folkmanRho (ρ_pow n x) = _; rw [ih, Function.iterate_succ_apply']
  have hn10 : ∀ x : Fin 20, folkmanGraph20.Adj x 10 → x = 0 ∨ x = 5 ∨ x = 1 ∨ x = 6 := by decide
  have horbit_ik : ∀ (i k : Fin 10),
      folkmanDirAdj ⟨i.val, by omega⟩ ⟨10 + k.val, by omega⟩ = true →
      ∃ σ : folkmanGraph20 ≃g folkmanGraph20,
        s(σ ⟨i.val, by omega⟩, σ ⟨10 + k.val, by omega⟩) = s(0, 10) := by
    intro i k hik
    let r : ℕ := (5 - k.val % 5) % 5
    let σ₁ := if k.val < 5 then ρ_pow r else (ρ_pow r).trans δ.symm
    have hσ₁_v : σ₁ ⟨10 + k.val, by omega⟩ = 10 := by
      dsimp [σ₁, r]
      split_ifs with hk5
      · rw [hρ_apply, hr_v k, ite_eq_left_iff.mpr fun h ↦ absurd hk5 h]
      · change folkmanDelta^[3] (ρ_pow _ _) = 10
        rw [hρ_apply, hr_v k, ite_eq_right_iff.mpr fun h ↦ absurd h hk5]; decide
    have hne_ik : (⟨i.val, by omega⟩ : Fin 20) ≠ ⟨10 + k.val, by omega⟩ := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega
    have hadj₁ : folkmanGraph20.Adj (σ₁ ⟨i.val, by omega⟩) 10 := by
      rw [← hσ₁_v]; exact σ₁.map_rel_iff.mpr ⟨hne_ik, Or.inl hik⟩
    rcases hn10 _ hadj₁ with h0 | h5 | h1 | h6
    · exact ⟨σ₁, by rw [h0, hσ₁_v]⟩
    · refine ⟨σ₁.trans τ, ?_⟩
      change s(folkmanTwin0 (σ₁ _), folkmanTwin0 (σ₁ _)) = s(0, 10)
      rw [h5, hσ₁_v, show folkmanTwin0 5 = 0 by decide, show folkmanTwin0 10 = 10 by decide]
    · refine ⟨σ₁.trans μ, ?_⟩
      change s(folkmanMu (σ₁ _), folkmanMu (σ₁ _)) = s(0, 10)
      rw [h1, hσ₁_v, show folkmanMu 1 = 0 by decide, show folkmanMu 10 = 10 by decide]
    · refine ⟨(σ₁.trans μ).trans τ, ?_⟩
      change s(folkmanTwin0 (folkmanMu (σ₁ _)), folkmanTwin0 (folkmanMu (σ₁ _))) = s(0, 10)
      rw [h6, hσ₁_v, show folkmanTwin0 (folkmanMu 6) = 0 by decide,
        show folkmanTwin0 (folkmanMu 10) = 10 by decide]
  have hrep : ∀ u v : Fin 20, folkmanGraph20.Adj u v →
      ∃ σ : folkmanGraph20 ≃g folkmanGraph20, s(σ u, σ v) = s(0, 10) := by
    have hdir : ∀ u v : Fin 20, folkmanDirAdj u v = true →
        ∃ σ : folkmanGraph20 ≃g folkmanGraph20, s(σ u, σ v) = s(0, 10) := by
      intro u v huv
      have hub : u.val < 10 ∧ 10 ≤ v.val := by
        rw [folkmanDirAdj_eq_true] at huv
        rcases huv with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;> exact ⟨hu, by omega⟩
      have hu_eq : (⟨u.val, by omega⟩ : Fin 20) = u := Fin.ext rfl
      have hv_eq : (⟨10 + (v.val - 10), by omega⟩ : Fin 20) = v := Fin.ext (by dsimp; omega)
      have h := horbit_ik ⟨u.val, hub.1⟩ ⟨v.val - 10, by omega⟩
        (by rw [hu_eq, hv_eq]; exact huv)
      simpa [hu_eq, hv_eq] using h
    exact fun u v huv ↦ huv.2.elim (hdir u v) fun hv ↦
      let ⟨σ, hσ⟩ := hdir v u hv; ⟨σ, by rw [Sym2.eq_swap, hσ]⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, hσ₁⟩ := hrep u₁ v₁ h₁
  obtain ⟨σ₂, hσ₂⟩ := hrep u₂ v₂ h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  change Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = s(u₂, v₂)
  rw [hσ₁, ← hσ₂]; simp

/-- `SimpleGraph.folkmanGraph20` is not vertex-transitive: vertices `0` and `5` are distinct twins
sharing identical neighborhoods, whereas vertex `10` is the unique common neighbor of `0` and `1`
and therefore has no twin. -/
theorem not_isVertexTransitive_folkmanGraph20 :
    ¬ ∀ u v : Fin 20, ∃ φ : folkmanGraph20 ≃g folkmanGraph20, φ u = v := by
  intro hvt
  obtain ⟨φ, hφ0⟩ := hvt 0 10
  have htwin : ∀ z : Fin 20, folkmanGraph20.Adj 0 z ↔ folkmanGraph20.Adj 5 z := by decide
  have hw_adj : ∀ y : Fin 20, folkmanGraph20.Adj 10 y → folkmanGraph20.Adj (φ 5) y := fun y hy ↦ by
    have h1 : folkmanGraph20.Adj (φ 0) (φ (φ.symm y)) := by simpa [hφ0] using hy
    have h2 : folkmanGraph20.Adj 5 (φ.symm y) := (htwin _).mp (φ.map_rel_iff.mp h1)
    simpa using φ.map_rel_iff.mpr h2
  have hw0 : folkmanGraph20.Adj (φ 5) 0 := hw_adj 0 (by decide)
  have hw1 : folkmanGraph20.Adj (φ 5) 1 := hw_adj 1 (by decide)
  have huniq : ∀ w : Fin 20, folkmanGraph20.Adj w 0 → folkmanGraph20.Adj w 1 → w = 10 := by decide
  have h5_eq : φ 5 = φ 0 := (huniq (φ 5) hw0 hw1).trans hφ0.symm
  exact absurd (φ.injective h5_eq) (by decide)

/-- Explicit arrival permutation of `folkmanGraph20` whose initial greedy stream leaves the
`3`-vertex induced path `{0, 1, 10}`, where hub `10` has induced degree `2` and the other two
vertices `0` and `1` have induced degree `1` (rather than `0`). -/
theorem folkmanGraph20_path3_remainder_witness :
    ∃ L : List (Fin 20),
      L.Perm Finset.univ.toList ∧
        (parkRound folkmanGraph20 Finset.univ Finset.univ L).2.2 = {0, 1, 10} ∧
        ({0, 1, 10} : Finset (Fin 20)).card = 3 ∧
        inducedDeg folkmanGraph20 {0, 1, 10} 10 = 2 ∧
        inducedDeg folkmanGraph20 {0, 1, 10} 0 = 1 ∧
        inducedDeg folkmanGraph20 {0, 1, 10} 1 = 1 := by
  let L : List (Fin 20) :=
    [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 1, 10]
  have hL : L.Perm Finset.univ.toList := perm_toList_of_nodup (by decide) (by decide)
  refine ⟨L, hL, ?_, by decide, by decide, by decide, by decide⟩
  rw [(parkRound_univ_of_isRegularOfDegree (by omega) isRegularOfDegree_folkmanGraph20 hL).2]
  decide

/-- The classical 20-vertex Folkman graph has looping number `1`. -/
theorem loopingNumber_folkmanGraph20 : loopingNumber folkmanGraph20 = 1 :=
  loopingNumber_eq_one_of_isRegularOfDegree_four_of_cliqueFree_three
    isRegularOfDegree_folkmanGraph20 (isBipartite_folkmanGraph20.cliqueFree (by omega))

end FolkmanGraph20

/-! ### 4. Platonic Octahedron Graph (`octahedronGraph`) -/

section OctahedronGraph

private def loopingTraceCast {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U₁ U₂ : Finset V} {S₁ S₂ : Finset (Fin (Fintype.card V))}
    (hU : U₁ = U₂) (hS : S₁ = S₂) (t : LoopingTrace G U₁ S₁) : LoopingTrace G U₂ S₂ :=
  hU ▸ hS ▸ t

private lemma degreeSeqs_loopingTraceCast {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    {S₁ S₂ : Finset (Fin (Fintype.card V))} (hU : U₁ = U₂) (hS : S₁ = S₂)
    (t : LoopingTrace G U₁ S₁) :
    (loopingTraceCast hU hS t).degreeSeqs = t.degreeSeqs := by
  subst hU hS; rfl

private lemma length_loopingTraceCast {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    {S₁ S₂ : Finset (Fin (Fintype.card V))} (hU : U₁ = U₂) (hS : S₁ = S₂)
    (t : LoopingTrace G U₁ S₁) :
    (loopingTraceCast hU hS t).length = t.length := by
  subst hU hS; rfl

private def octTraceC3 : LoopingTrace octahedronGraph Finset.univ Finset.univ :=
  let S₁ : Finset (Fin (Fintype.card (Fin 6))) := Finset.univ.filter fun s ↦ s.1 < 3
  let S₂ : Finset (Fin (Fintype.card (Fin 6))) := Finset.univ.filter fun s ↦ s.1 < 1
  let L₀ : List (Fin 6) := [3, 4, 5, 0, 1, 2]
  let L₁ : List (Fin 6) := [0, 1, 2]
  let L₂ : List (Fin 6) := [2]
  have hr₀ : (parkRound octahedronGraph Finset.univ Finset.univ L₀).2.2 = {0, 1, 2} ∧
      (parkRound octahedronGraph Finset.univ Finset.univ L₀).1 = S₁ := by decide
  have hr₁ : (parkRound octahedronGraph {0, 1, 2} S₁ L₁).2.2 = {2} ∧
      (parkRound octahedronGraph {0, 1, 2} S₁ L₁).1 = S₂ := by decide
  have hr₂ : (parkRound octahedronGraph {2} S₂ L₂).2.2 = ∅ ∧
      (parkRound octahedronGraph {2} S₂ L₂).1 = ∅ := by decide
  let t₂ : LoopingTrace octahedronGraph {2} S₂ :=
    .step (by decide) (by decide) L₂ (perm_toList_of_nodup (by decide) (by decide))
      (loopingTraceCast hr₂.1.symm hr₂.2.symm .done)
  let t₁ : LoopingTrace octahedronGraph {0, 1, 2} S₁ :=
    .step (by decide) (by decide) L₁ (perm_toList_of_nodup (by decide) (by decide))
      (loopingTraceCast hr₁.1.symm hr₁.2.symm t₂)
  .step (by decide) (by decide) L₀ (perm_toList_of_nodup (by decide) (by decide))
    (loopingTraceCast hr₀.1.symm hr₀.2.symm t₁)

/-- The `C_3`-looping degree-sequence history `[[4, 4, 4, 4, 4, 4], [2, 2, 2], [0]]` belongs to
`recursiveParkingSet octahedronGraph`. -/
theorem octahedronGraph_c3_degreeSeqs_mem :
    [([4, 4, 4, 4, 4, 4] : List ℕ), [2, 2, 2], [0]] ∈ recursiveParkingSet octahedronGraph := by
  refine ⟨octTraceC3, ?_⟩
  simp only [octTraceC3, LoopingTrace.degreeSeqs_step, degreeSeqs_loopingTraceCast,
    LoopingTrace.degreeSeqs_done]
  decide

/-- The `P_3`-looping degree-sequence history `[[4, 4, 4, 4, 4, 4], [1, 2, 1]]` belongs to
`recursiveParkingSet octahedronGraph`. -/
theorem octahedronGraph_p3_degreeSeqs_mem :
    [([4, 4, 4, 4, 4, 4] : List ℕ), [1, 2, 1]] ∈ recursiveParkingSet octahedronGraph := by
  let S₁ : Finset (Fin (Fintype.card (Fin 6))) := Finset.univ.filter fun s ↦ s.1 < 3
  let L₀ : List (Fin 6) := [2, 3, 4, 0, 1, 5]
  let L₁ : List (Fin 6) := [0, 1, 5]
  have hr₀ : (parkRound octahedronGraph Finset.univ Finset.univ L₀).2.2 = {0, 1, 5} ∧
      (parkRound octahedronGraph Finset.univ Finset.univ L₀).1 = S₁ := by decide
  have hr₁ : (parkRound octahedronGraph {0, 1, 5} S₁ L₁).2.2 = ∅ ∧
      (parkRound octahedronGraph {0, 1, 5} S₁ L₁).1 = ∅ := by decide
  let t₁ : LoopingTrace octahedronGraph {0, 1, 5} S₁ :=
    .step (by decide) (by decide) L₁ (perm_toList_of_nodup (by decide) (by decide))
      (loopingTraceCast hr₁.1.symm hr₁.2.symm .done)
  let t₀ : LoopingTrace octahedronGraph Finset.univ Finset.univ :=
    .step (by decide) (by decide) L₀ (perm_toList_of_nodup (by decide) (by decide))
      (loopingTraceCast hr₀.1.symm hr₀.2.symm t₁)
  refine ⟨t₀, ?_⟩
  simp only [t₀, t₁, LoopingTrace.degreeSeqs_step, degreeSeqs_loopingTraceCast,
    LoopingTrace.degreeSeqs_done]
  decide

/-- The Platonic octahedron graph `SimpleGraph.octahedronGraph` has looping number `2`. -/
theorem loopingNumber_octahedronGraph : loopingNumber octahedronGraph = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using (loopingNumber_le octahedronGraph).2
  · have hloops : octTraceC3.loops = 2 := by
      simp [octTraceC3, LoopingTrace.loops_def, length_loopingTraceCast]
    exact hloops ▸ le_loopingNumber_of_trace octTraceC3

end OctahedronGraph

end SimpleGraph

end Papers.arxiv_1409_4163
