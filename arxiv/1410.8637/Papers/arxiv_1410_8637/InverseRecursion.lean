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

public import Papers.arxiv_1410_8637.Recursion

/-!
# Inverse McPherson Recursion and Counterexample (`arXiv:1410.8637`)

Formalization under standard Lean axioms of the inverse (maximum-degree non-universal) McPherson
recursion (`main.tex` lines 176–177) and the connected 9-vertex counterexample refuting the claim
that inverse-greedy vertex explosions always realize $\Upsilon^*(G)$, together with the valid
upper bound `SimpleGraph.IsInverseGreedyExplosionSeq.length_le_maxMcPhersonNum`, Case-2
refutations, and standing-hypothesis non-vacuity witnesses.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace McPherson

section InverseGreedy

/-- Every inverse-greedy explosion sequence from `M` is non-redundant. -/
theorem IsInverseGreedyExplosionSeq.isNonRedundantExplosionSeq {V : Type*} [Finite V]
    {M : MixedGraph V} {vs : List V} (h : IsInverseGreedyExplosionSeq M vs) :
    IsNonRedundantExplosionSeq M vs := by
  induction h with
  | nil htop => exact .nil htop
  | cons hnonuniv _ _ ih => exact .cons hnonuniv ih

/-- Any inverse-greedy explosion sequence from a finite mixed graph `M` completes
`M.underlyingGraph`. -/
theorem IsInverseGreedyExplosionSeq.underlyingGraph_eq_top {V : Type*} [Finite V]
    {M : MixedGraph V} {vs : List V} (h : IsInverseGreedyExplosionSeq M vs) :
    (explodeList M vs).underlyingGraph = ⊤ :=
  h.isNonRedundantExplosionSeq.underlyingGraph_eq_top

/-- Existence of an inverse-greedy explosion sequence starting from any finite mixed graph `M`. -/
theorem exists_isInverseGreedyExplosionSeq {V : Type*} [Finite V] (M : MixedGraph V) :
    ∃ vs : List V, IsInverseGreedyExplosionSeq M vs := by
  have := Fintype.ofFinite V
  classical
  have hwf : ∀ k (N : MixedGraph V),
      #(⊤ : _root_.SimpleGraph V).edgeFinset - #N.underlyingGraph.edgeFinset = k →
      ∃ vs : List V, IsInverseGreedyExplosionSeq N vs := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro N hk
      by_cases htop : N.underlyingGraph = ⊤
      · exact ⟨[], .nil htop⟩
      · obtain ⟨a, b, hab_ne, hab_not⟩ := _root_.SimpleGraph.ne_top_iff_exists_not_adj.mp htop
        let S : Finset V :=
          Finset.univ.filter fun w : V ↦ ∃ z : V, z ≠ w ∧ ¬ N.underlyingGraph.Adj w z
        have hSne : S.Nonempty :=
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hab_ne.symm, hab_not⟩⟩
        obtain ⟨v, hvS, hvmax⟩ :=
          Finset.exists_max_image S (fun w ↦ N.underlyingGraph.degree w) hSne
        obtain ⟨z, hzne, hznot⟩ := (Finset.mem_filter.mp hvS).2
        have hlt_edge :
            #N.underlyingGraph.edgeFinset < #(explode N v).underlyingGraph.edgeFinset := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨_root_.SimpleGraph.edgeFinset_mono (explode_underlyingGraph_le N v), fun heq ↦ ?_⟩)
          have hmem : s(v, z) ∈ (explode N v).underlyingGraph.edgeFinset := by
            rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet,
              explode_underlyingGraph_adj]
            exact .inr ⟨hzne.symm, .inl rfl⟩
          rw [← heq, _root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet] at hmem
          exact hznot hmem
        have htop_ge :
            #(explode N v).underlyingGraph.edgeFinset ≤ #(⊤ : _root_.SimpleGraph V).edgeFinset :=
          Finset.card_le_card (_root_.SimpleGraph.edgeFinset_mono le_top)
        have hlt_k :
            #(⊤ : _root_.SimpleGraph V).edgeFinset -
              #(explode N v).underlyingGraph.edgeFinset < k := by
          omega
        obtain ⟨vs, hvs⟩ := ih _ hlt_k (explode N v) (by convert rfl)
        have hmax_ncard : ∀ w : V, (∃ u : V, u ≠ w ∧ ¬ N.underlyingGraph.Adj w u) →
            (N.underlyingGraph.neighborSet w).ncard ≤ (N.underlyingGraph.neighborSet v).ncard := by
          intro w hw
          rw [← N.underlyingGraph.coe_neighborFinset w, ← N.underlyingGraph.coe_neighborFinset v,
            Set.ncard_coe_finset, Set.ncard_coe_finset,
            _root_.SimpleGraph.card_neighborFinset_eq_degree,
            _root_.SimpleGraph.card_neighborFinset_eq_degree]
          exact hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
        exact ⟨v :: vs, .cons ⟨z, hzne, hznot⟩ hmax_ncard hvs⟩
  exact hwf _ M rfl
end InverseGreedy

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph McPherson

section InverseGreedy

/-- On a finite vertex type with `2 ≤ Fintype.card V`, non-universality (`∃ z ≠ v, ¬ G.Adj v z`)
is equivalent to the degree bound `G.degree v ≤ Fintype.card V - 2`. -/
theorem nonuniv_iff_degree_le_card_sub_two {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∃ z : V, z ≠ v ∧ ¬ G.Adj v z) ↔ G.degree v ≤ Fintype.card V - 2 := by
  let s : Finset V := G.neighborFinset v
  have hs_card : G.degree v = #s := (card_neighborFinset_eq_degree G v).symm
  rw [hs_card]
  classical
  have hsub : s ⊆ Finset.univ \ {v} := fun w hw ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact fun h ↦ G.irrefl (h ▸ (mem_neighborFinset G v w).mp hw)
  have hcard_univ : #(Finset.univ \ ({v} : Finset V)) = Fintype.card V - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
  have hle : #s ≤ Fintype.card V - 1 := hcard_univ ▸ Finset.card_le_card hsub
  have heq_iff : #s = Fintype.card V - 1 ↔ ∀ z : V, z ≠ v → G.Adj v z := by
    constructor
    · intro hdeg z hzv
      have heq : s = Finset.univ \ {v} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_univ, hdeg])
      have hzmem : z ∈ Finset.univ \ ({v} : Finset V) := by simp [hzv]
      rw [← heq] at hzmem
      exact (mem_neighborFinset G v z).mp hzmem
    · intro hall
      have heq : s = Finset.univ \ {v} := by
        ext w
        simp only [s, mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and]
        exact ⟨fun hadj ↦ (G.ne_of_adj hadj).symm, hall w⟩
      rw [heq, hcard_univ]
  have hnot_iff : (∃ z : V, z ≠ v ∧ ¬ G.Adj v z) ↔ #s ≠ Fintype.card V - 1 := by
    rw [ne_eq, heq_iff.not]; push Not; rfl
  rw [hnot_iff]; omega

/-- Every inverse-greedy explosion sequence from `G` is non-redundant. -/
theorem IsInverseGreedyExplosionSeq.isNonRedundantExplosionSeq {V : Type*} [Finite V]
    {G : SimpleGraph V} {vs : List V} (h : IsInverseGreedyExplosionSeq G vs) :
    IsNonRedundantExplosionSeq G vs :=
  McPherson.IsInverseGreedyExplosionSeq.isNonRedundantExplosionSeq h

/-- Any inverse-greedy explosion sequence from `G` completes
`(McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph`. -/
theorem IsInverseGreedyExplosionSeq.underlyingGraph_eq_top {V : Type*} [Finite V]
    {G : SimpleGraph V} {vs : List V} (h : IsInverseGreedyExplosionSeq G vs) :
    (explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ :=
  McPherson.IsInverseGreedyExplosionSeq.underlyingGraph_eq_top h

/-- Every finite simple graph admits at least one inverse-greedy explosion sequence. -/
theorem exists_isInverseGreedyExplosionSeq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ vs : List V, IsInverseGreedyExplosionSeq G vs :=
  McPherson.exists_isInverseGreedyExplosionSeq (MixedGraph.ofSimpleGraph G)

/-- Any inverse-greedy explosion sequence from a finite simple graph `G` has length at most
`G.maxMcPhersonNum`. -/
theorem IsInverseGreedyExplosionSeq.length_le_maxMcPhersonNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {vs : List V} (h : IsInverseGreedyExplosionSeq G vs) :
    vs.length ≤ maxMcPhersonNum G :=
  SimpleGraph.length_le_maxMcPhersonNum h.isNonRedundantExplosionSeq

end InverseGreedy

end SimpleGraph

namespace McPherson

/-! ### 9-Vertex Counterexample to the Inverse McPherson Recursion Claim -/

/-- Boolean non-edge predicate for `McPherson.inverseGreedyCounterexampleGraph` on `Fin 9`:
the complement consists of two `K_4` cliques `{0, 1, 2, 3}` and `{5, 6, 7, 8}` joined by
bridge vertex `4` (`0-4` and `4-5`). -/
def inverseGreedyCounterexampleNonEdge (u v : Fin 9) : Bool :=
  u ≠ v &&
    ((u.1 < 4 && v.1 < 4) ||
      (5 ≤ u.1 && 5 ≤ v.1) ||
      (u = 4 && (v = 0 || v = 5)) ||
      ((u = 0 || u = 5) && v = 4))

/-- Definitional unfolding of `McPherson.inverseGreedyCounterexampleNonEdge`. -/
lemma inverseGreedyCounterexampleNonEdge_def (u v : Fin 9) :
    inverseGreedyCounterexampleNonEdge u v =
      (u ≠ v &&
        ((u.1 < 4 && v.1 < 4) ||
          (5 ≤ u.1 && 5 ≤ v.1) ||
          (u = 4 && (v = 0 || v = 5)) ||
          ((u = 0 || u = 5) && v = 4))) := rfl

private lemma inverseGreedyCounterexampleNonEdge_symm (u v : Fin 9) :
    inverseGreedyCounterexampleNonEdge u v = inverseGreedyCounterexampleNonEdge v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- A 9-vertex connected simple graph on `Fin 9` whose complement consists of two `K_4` cliques
`{0, 1, 2, 3}` and `{5, 6, 7, 8}` joined via bridge vertex `4` (`0-4` and `4-5`). -/
def inverseGreedyCounterexampleGraph : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ inverseGreedyCounterexampleNonEdge u v = false
  symm :=
    ⟨fun {u v} h ↦ ⟨h.1.symm, by simpa [inverseGreedyCounterexampleNonEdge_symm u v] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `McPherson.inverseGreedyCounterexampleGraph`. -/
lemma inverseGreedyCounterexampleGraph_def :
    inverseGreedyCounterexampleGraph =
      { Adj := fun u v ↦ u ≠ v ∧ inverseGreedyCounterexampleNonEdge u v = false
        symm := ⟨fun {u v} h ↦
          ⟨h.1.symm, by simpa [inverseGreedyCounterexampleNonEdge_symm u v] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `McPherson.inverseGreedyCounterexampleGraph`. -/
@[simp]
theorem inverseGreedyCounterexampleGraph_adj (u v : Fin 9) :
    inverseGreedyCounterexampleGraph.Adj u v ↔
      u ≠ v ∧ inverseGreedyCounterexampleNonEdge u v = false := .rfl

/-- Decidability of adjacency in `McPherson.inverseGreedyCounterexampleGraph`. -/
instance instDecidableRelInverseGreedyCounterexampleGraphAdj :
    DecidableRel inverseGreedyCounterexampleGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ inverseGreedyCounterexampleNonEdge u v = false)
    (inverseGreedyCounterexampleGraph_adj u v).symm

/-- `McPherson.inverseGreedyCounterexampleGraph` is connected. -/
theorem inverseGreedyCounterexampleGraph_connected :
    inverseGreedyCounterexampleGraph.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have hadj (a b : Fin 9) (h : a ≠ b ∧ inverseGreedyCounterexampleNonEdge a b = false) :
      inverseGreedyCounterexampleGraph.Reachable a b :=
    _root_.SimpleGraph.Adj.reachable ((inverseGreedyCounterexampleGraph_adj a b).mpr h)
  have reach0 (x : Fin 9) : inverseGreedyCounterexampleGraph.Reachable 0 x := by
    fin_cases x
    · exact .refl 0
    · exact (hadj 0 5 (by decide)).trans (hadj 5 1 (by decide))
    · exact (hadj 0 5 (by decide)).trans (hadj 5 2 (by decide))
    · exact (hadj 0 5 (by decide)).trans (hadj 5 3 (by decide))
    · exact (hadj 0 6 (by decide)).trans (hadj 6 4 (by decide))
    · exact hadj 0 5 (by decide)
    · exact hadj 0 6 (by decide)
    · exact hadj 0 7 (by decide)
    · exact hadj 0 8 (by decide)
  exact (reach0 u).symm.trans (reach0 v)

/-- `McPherson.inverseGreedyCounterexampleGraph` is not complete. -/
theorem inverseGreedyCounterexampleGraph_ne_top :
    inverseGreedyCounterexampleGraph ≠ ⊤ := by
  intro htop
  have h01 : inverseGreedyCounterexampleGraph.Adj 0 1 := by rw [htop]; decide
  rw [inverseGreedyCounterexampleGraph_adj] at h01
  exact (by decide :
    ¬ ((0 : Fin 9) ≠ 1 ∧ inverseGreedyCounterexampleNonEdge 0 1 = false)) h01

private lemma inverseGreedyCounterexampleGraph_degree_val (x : Fin 9) :
    inverseGreedyCounterexampleGraph.degree x =
      match x with
      | 0 => 4 | 1 => 5 | 2 => 5 | 3 => 5 | 4 => 6
      | 5 => 4 | 6 => 5 | 7 => 5 | 8 => 5 := by
  have heq : inverseGreedyCounterexampleGraph.degree x =
      #{y : Fin 9 | x ≠ y ∧ inverseGreedyCounterexampleNonEdge x y = false} := by
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [inverseGreedyCounterexampleGraph_adj]
  rw [heq]; fin_cases x <;> decide

/-- Vertex `4` is the unique maximum-degree vertex of `McPherson.inverseGreedyCounterexampleGraph`
(with degree `6 ≤ 9 - 2`, while every `v ≠ 4` has degree `4` or `5`). -/
theorem inverseGreedyCounterexampleGraph_maxDeg_unique (v : Fin 9) :
    (∀ w : Fin 9,
        inverseGreedyCounterexampleGraph.degree w ≤ inverseGreedyCounterexampleGraph.degree v) ↔
      v = 4 := by
  simp_rw [inverseGreedyCounterexampleGraph_degree_val]
  fin_cases v <;> decide

/-- The length-8 list `[1, 2, 3, 0, 6, 7, 8, 5]` is a non-redundant explosion sequence for
`McPherson.inverseGreedyCounterexampleGraph`. -/
theorem inverseGreedyCounterexampleGraph_seq8_isNonRedundant :
    SimpleGraph.IsNonRedundantExplosionSeq
      inverseGreedyCounterexampleGraph [1, 2, 3, 0, 6, 7, 8, 5] := by
  have hnu (vs : List (Fin 9)) (v w : Fin 9) (hne : w ≠ v)
      (h0 : v ≠ w ∧ inverseGreedyCounterexampleNonEdge v w = false → False)
      (hv : v ∉ vs) (hw : w ∉ vs) :
      ∃ z : Fin 9, z ≠ v ∧
        ¬ (explodeList (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph)
          vs).underlyingGraph.Adj v z := by
    refine ⟨w, hne, ?_⟩
    rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
      inverseGreedyCounterexampleGraph_adj]
    tauto
  refine .cons (hnu [] 1 0 (by decide) (by decide) (by decide) (by decide))
    (.cons (hnu [1] 2 0 (by decide) (by decide) (by decide) (by decide))
      (.cons (hnu [1, 2] 3 0 (by decide) (by decide) (by decide) (by decide))
        (.cons (hnu [1, 2, 3] 0 4 (by decide) (by decide) (by decide) (by decide))
          (.cons (hnu [1, 2, 3, 0] 6 5 (by decide) (by decide) (by decide) (by decide))
            (.cons (hnu [1, 2, 3, 0, 6] 7 5 (by decide) (by decide) (by decide) (by decide))
              (.cons (hnu [1, 2, 3, 0, 6, 7] 8 5 (by decide) (by decide) (by decide) (by decide))
                (.cons (hnu [1, 2, 3, 0, 6, 7,
                  8] 5 4 (by decide) (by decide) (by decide) (by decide))
                  (.nil ?_))))))))
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
  intro x y hxy
  change (explodeList (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph)
    [1, 2, 3, 0, 6, 7, 8, 5]).underlyingGraph.Adj x y
  rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
    inverseGreedyCounterexampleGraph_adj]
  fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide

/-- The maximum McPherson number of `McPherson.inverseGreedyCounterexampleGraph` is `8`. -/
theorem inverseGreedyCounterexampleGraph_maxMcPhersonNum :
    SimpleGraph.maxMcPhersonNum inverseGreedyCounterexampleGraph = 8 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨vs, hvs, hlen⟩ :=
      SimpleGraph.exists_isNonRedundantExplosionSeq_maxMcPhersonNum inverseGreedyCounterexampleGraph
    rw [← hlen]
    have hlt : vs.length < 9 := by simpa using IsNonRedundantExplosionSeq.length_lt_card hvs
    omega
  · simpa using SimpleGraph.length_le_maxMcPhersonNum
      inverseGreedyCounterexampleGraph_seq8_isNonRedundant

private def inverseGreedyCounterexampleStep1Graph : SimpleGraph (Fin 9) :=
  (explode (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph) 4).underlyingGraph

private lemma inverseGreedyCounterexampleStep1Graph_adj (u v : Fin 9) :
    inverseGreedyCounterexampleStep1Graph.Adj u v ↔
      (u ≠ v ∧ inverseGreedyCounterexampleNonEdge u v = false) ∨
        (u ≠ v ∧ (u = 4 ∨ v = 4)) := by
  rw [inverseGreedyCounterexampleStep1Graph, explode_underlyingGraph_adj,
    MixedGraph.underlyingGraph_ofSimpleGraph, inverseGreedyCounterexampleGraph_adj]

private instance instDecidableRelInverseGreedyCounterexampleStep1GraphAdj :
    DecidableRel inverseGreedyCounterexampleStep1Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (inverseGreedyCounterexampleStep1Graph_adj u v).symm

private lemma inverseGreedyCounterexampleStep1Graph_cliqueNum :
    inverseGreedyCounterexampleStep1Graph.cliqueNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := inverseGreedyCounterexampleStep1Graph.exists_isNClique_cliqueNum
    let f : Fin 9 → Fin 3 := ![0, 0, 0, 0, 1, 2, 2, 2, 2]
    have hinj : Set.InjOn f (s : Set (Fin 9)) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj := (inverseGreedyCounterexampleStep1Graph_adj x y).mp (hs.isClique hx hy hne)
      fin_cases x <;> fin_cases y <;> first
        | exact (hne rfl).elim
        | simp_all [f, inverseGreedyCounterexampleNonEdge]
    calc inverseGreedyCounterexampleStep1Graph.cliqueNum = s.card := hs.card_eq.symm
      _ ≤ (s.image f).card := (Finset.card_image_of_injOn hinj).ge
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := Fintype.card_fin 3
  · have h3 : inverseGreedyCounterexampleStep1Graph.IsClique ({0, 4, 5} : Finset (Fin 9)) := by
      decide
    simpa using h3.card_le_cliqueNum

/-- Every inverse-greedy explosion sequence of `McPherson.inverseGreedyCounterexampleGraph` has
length `7`, strictly less than `SimpleGraph.maxMcPhersonNum inverseGreedyCounterexampleGraph = 8`.
-/
theorem inverseGreedyCounterexample_inverseGreedy_length_eq_seven (vs : List (Fin 9))
    (h : SimpleGraph.IsInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph vs) :
    vs.length = 7 := by
  classical
  cases h with
  | nil htop =>
    exfalso
    rw [MixedGraph.underlyingGraph_ofSimpleGraph] at htop
    exact inverseGreedyCounterexampleGraph_ne_top htop
  | @cons _ v vs _ hmax hrest =>
    have hv4 : v = 4 := by
      refine (inverseGreedyCounterexampleGraph_maxDeg_unique v).mp (fun w ↦ ?_)
      have hw := hmax 4 ⟨0, by decide, by
        rw [MixedGraph.underlyingGraph_ofSimpleGraph, inverseGreedyCounterexampleGraph_adj]
        decide⟩
      rw [MixedGraph.underlyingGraph_ofSimpleGraph,
        ← inverseGreedyCounterexampleGraph.coe_neighborFinset 4,
        ← inverseGreedyCounterexampleGraph.coe_neighborFinset v,
        Set.ncard_coe_finset, Set.ncard_coe_finset,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,
        _root_.SimpleGraph.card_neighborFinset_eq_degree] at hw
      have hdeg4 : inverseGreedyCounterexampleGraph.degree 4 = 6 :=
        inverseGreedyCounterexampleGraph_degree_val 4
      have hdegw : inverseGreedyCounterexampleGraph.degree w ≤ 6 := by
        rw [inverseGreedyCounterexampleGraph_degree_val w]; fin_cases w <;> decide
      omega
    subst hv4
    have hnr := hrest.isNonRedundantExplosionSeq
    have hge : 6 ≤ vs.length := by
      have hmc := mcPhersonNum_le_length_of_underlyingGraph_eq_top hnr.underlyingGraph_eq_top
      have hmc_eq :
          mcPhersonNum (explode (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph) 4) =
            6 := by
        rw [mcPhersonNum_eq_card_sub_cliqueNum]
        change Fintype.card (Fin 9) - inverseGreedyCounterexampleStep1Graph.cliqueNum = 6
        rw [inverseGreedyCounterexampleStep1Graph_cliqueNum, Fintype.card_fin]
      omega
    have hle : vs.length ≤ 6 := by
      let S₁ : Finset (Fin 9) := {0, 1, 2, 3}
      let S₂ : Finset (Fin 9) := {5, 6, 7, 8}
      let S₃ : Finset (Fin 9) := {4}
      have hc1 : ∀ a ∈ S₁, ∀ b : Fin 9, a ≠ b →
          ¬ (explode (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph)
            4).underlyingGraph.Adj a b → b ∈ S₁ := by
        change ∀ a ∈ S₁, ∀ b : Fin 9, a ≠ b →
          ¬ inverseGreedyCounterexampleStep1Graph.Adj a b → b ∈ S₁
        decide
      have hc2 : ∀ a ∈ S₂, ∀ b : Fin 9, a ≠ b →
          ¬ (explode (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph)
            4).underlyingGraph.Adj a b → b ∈ S₂ := by
        change ∀ a ∈ S₂, ∀ b : Fin 9, a ≠ b →
          ¬ inverseGreedyCounterexampleStep1Graph.Adj a b → b ∈ S₂
        decide
      have hc3 : ∀ a ∈ S₃, ∀ b : Fin 9, a ≠ b →
          ¬ (explode (MixedGraph.ofSimpleGraph inverseGreedyCounterexampleGraph)
            4).underlyingGraph.Adj a b → b ∈ S₃ := by
        intro a ha b hab hnot
        change ¬ inverseGreedyCounterexampleStep1Graph.Adj a b at hnot
        rw [inverseGreedyCounterexampleStep1Graph_adj] at hnot
        simp only [S₃, Finset.mem_singleton] at ha
        exact (hnot (.inr ⟨hab, .inl ha⟩)).elim
      obtain ⟨a, haS, hanot⟩ :=
        exists_notMem_of_isNonRedundantExplosionSeq_of_closed hnr S₁ (by decide) hc1
      obtain ⟨b, hbS, hbnot⟩ :=
        exists_notMem_of_isNonRedundantExplosionSeq_of_closed hnr S₂ (by decide) hc2
      obtain ⟨c, hcS, hcnot⟩ :=
        exists_notMem_of_isNonRedundantExplosionSeq_of_closed hnr S₃ (by decide) hc3
      have hab : a ≠ b := fun heq ↦ (by decide : ∀ x ∈ S₁, x ∉ S₂) a haS (heq ▸ hbS)
      have hac : a ≠ c := fun heq ↦ (by decide : ∀ x ∈ S₁, x ∉ S₃) a haS (heq ▸ hcS)
      have hbc : b ≠ c := fun heq ↦ (by decide : ∀ x ∈ S₂, x ∉ S₃) b hbS (heq ▸ hcS)
      have hsub : vs.toFinset ⊆ Finset.univ \ {a, b, c} := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and]
        rintro (rfl | rfl | rfl)
        · exact hanot (List.mem_toFinset.mp hx)
        · exact hbnot (List.mem_toFinset.mp hx)
        · exact hcnot (List.mem_toFinset.mp hx)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnr.nodup,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        at hcard
      have h3 : ({a, b, c} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      omega
    rw [List.length_cons]
    omega

/-- There exists an inverse-greedy explosion sequence of
`McPherson.inverseGreedyCounterexampleGraph`, and every inverse-greedy explosion sequence has length
strictly less than `SimpleGraph.maxMcPhersonNum inverseGreedyCounterexampleGraph = 8`. -/
theorem inverseGreedyCounterexample_refutes_maxMcPhersonNum :
    (∃ vs : List (Fin 9),
        SimpleGraph.IsInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph vs) ∧
      (∀ ws : List (Fin 9),
        SimpleGraph.IsInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph ws →
        ws.length < SimpleGraph.maxMcPhersonNum inverseGreedyCounterexampleGraph) := by
  refine ⟨SimpleGraph.exists_isInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph,
    fun ws hws ↦ ?_⟩
  rw [inverseGreedyCounterexample_inverseGreedy_length_eq_seven ws hws,
    inverseGreedyCounterexampleGraph_maxMcPhersonNum]
  omega

/-- Non-vacuity witness for the standing hypotheses of the inverse McPherson recursion claim
(`main.tex` lines 176–177) on `McPherson.inverseGreedyCounterexampleGraph`. -/
theorem inverse_mcPherson_recursion_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) (vs : List (Fin n)),
      G.Connected ∧ G ≠ ⊤ ∧ SimpleGraph.IsInverseGreedyExplosionSeq G vs ∧
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) := by
  obtain ⟨vs, hvs⟩ :=
    SimpleGraph.exists_isInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph
  exact ⟨9, by decide, inverseGreedyCounterexampleGraph, vs,
    inverseGreedyCounterexampleGraph_connected, inverseGreedyCounterexampleGraph_ne_top,
    hvs, SimpleGraph.iso_top_fin_iff_eq_top.mpr hvs.underlyingGraph_eq_top⟩

/-- Case-2 refutation of the universal inverse McPherson recursion claim (`main.tex` lines
176–177): a connected non-complete graph `G` on `n ≥ 2` vertices can admit an inverse-greedy
explosion sequence completing `G` whose length does not equal `SimpleGraph.maxMcPhersonNum G`. -/
theorem not_inverse_mcPherson_recursion :
    ¬ (∀ (n : ℕ) (_hn : 2 ≤ n) (G : SimpleGraph (Fin n)),
      G.Connected → G ≠ ⊤ → ∀ (vs : List (Fin n)),
      SimpleGraph.IsInverseGreedyExplosionSeq G vs →
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) →
      SimpleGraph.maxMcPhersonNum G = vs.length) := by
  intro hall
  obtain ⟨vs, hvs⟩ :=
    SimpleGraph.exists_isInverseGreedyExplosionSeq inverseGreedyCounterexampleGraph
  have heq := hall 9 (by decide) inverseGreedyCounterexampleGraph
    inverseGreedyCounterexampleGraph_connected inverseGreedyCounterexampleGraph_ne_top vs
    hvs (SimpleGraph.iso_top_fin_iff_eq_top.mpr hvs.underlyingGraph_eq_top)
  rw [inverseGreedyCounterexampleGraph_maxMcPhersonNum,
    inverseGreedyCounterexample_inverseGreedy_length_eq_seven vs hvs] at heq
  omega

/-- Case-2 refutation of the existential inverse McPherson recursion claim (`main.tex` lines
176–177): a connected non-complete graph `G` on `n ≥ 2` vertices need not admit any inverse-greedy
explosion sequence completing `G` of length `SimpleGraph.maxMcPhersonNum G`. -/
theorem not_inverse_mcPherson_recursion_exists :
    ¬ (∀ (n : ℕ) (_hn : 2 ≤ n) (G : SimpleGraph (Fin n)),
      G.Connected → G ≠ ⊤ → ∃ (vs : List (Fin n)),
      SimpleGraph.IsInverseGreedyExplosionSeq G vs ∧
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) ∧
      SimpleGraph.maxMcPhersonNum G = vs.length) := by
  intro hall
  obtain ⟨vs, hvs, _, heq⟩ := hall 9 (by decide) inverseGreedyCounterexampleGraph
    inverseGreedyCounterexampleGraph_connected inverseGreedyCounterexampleGraph_ne_top
  rw [inverseGreedyCounterexampleGraph_maxMcPhersonNum,
    inverseGreedyCounterexample_inverseGreedy_length_eq_seven vs hvs] at heq
  omega

end McPherson

end Papers.arxiv_1410_8637
