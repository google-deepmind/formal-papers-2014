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
# 7-Vertex Counterexample and Case-2 Refutations of Lemmas 2.2 and 2.5

Formalization under standard Lean axioms of the 7-vertex connected counterexample
`McPherson.greedyCounterexampleGraph` (`main.tex` lines 60–68 and 130–136) from Johan Kok and
Susanth C, *"Introduction to the McPherson number, $\Upsilon(G)$ of a simple connected graph"*
(`arXiv:1410.8637v1`, 2014-10-31), together with standing-hypothesis non-vacuity witnesses and
explicit Case-2 refutations of Lemma 2.2 and Lemma 2.5.

## Mathematical overview

Let $G$ be the simple graph on `Fin 7` whose complement consists of the six edges
$\{01, 02, 03, 14, 25, 36\}$. Then:
- $G$ is connected and non-complete, with maximum clique $\{0, 4, 5, 6\}$ of size $\omega(G) = 4$
  (and proper 4-coloring `![0, 1, 2, 3, 1, 2, 3]`), so $\Upsilon(G) = 7 - 4 = 3$.
- Vertex $0$ has degree $3$, while vertices $1, 2, 3$ have degree $4$ and vertices $4, 5, 6$ have
  degree $5$; hence vertex $0$ is the unique minimum-degree vertex of $G$.
- Exploding vertex $0$ yields the intermediate underlying graph $H = (G'_1)^*$ whose complement is
  the 3-edge matching $\{14, 25, 36\}$. Thus $H$ is connected, $G \neq H$, $G \not\simeq H$,
  $\omega(H) = 4$, and $\Upsilon(H) = 3$.
- Consequently, every greedy minimum-degree explosion sequence of $G$ begins at $0$ and completes
  in exactly $1 + 3 = 4 > 3 = \Upsilon(G)$ steps, refuting Lemma 2.2 (`not_lemma_2_2` and
  `not_lemma_2_2_exists`). Moreover, after $t = 1$ greedy step $G^*_1 = H$, we have
  $\Upsilon(G) = 3 \neq 4 = \Upsilon(H) + 1$, refuting Lemma 2.5 (`not_lemma_2_5`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_1410_8637.McPherson`:

- **7-vertex counterexample graph and properties**:
  - `greedyCounterexampleNonEdge`, `greedyCounterexampleNonEdge_def`,
    `greedyCounterexampleGraph`, `greedyCounterexampleGraph_def`, `greedyCounterexampleGraph_adj`,
    `instDecidableRelGreedyCounterexampleGraphAdj`
  - `greedyCounterexampleGraph_connected`, `greedyCounterexampleGraph_ne_top`,
    `greedyCounterexampleGraph_cliqueNum`, `greedyCounterexampleGraph_mcPhersonNum`,
    `greedyCounterexampleGraph_minDeg_unique`, `greedyCounterexample_greedy_length_eq_four`
- **Lemma 2.2 non-vacuity and Case-2 refutations**:
  - `lemma_2_2_hypotheses_nonvacuous`, `not_lemma_2_2`, `not_lemma_2_2_exists`
- **Step-1 intermediate graph and Lemma 2.5 non-vacuity / Case-2 refutation**:
  - `stepReductionCounterexample_connected`, `stepReductionCounterexample_ne`,
    `stepReductionCounterexample_not_iso`, `stepReductionCounterexample_mcPhersonNum`
  - `lemma_2_5_hypotheses_nonvacuous`, `not_lemma_2_5`
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace McPherson

/-! ### 7-Vertex Counterexample Graph -/

/-- Boolean non-edge predicate for `McPherson.greedyCounterexampleGraph` on `Fin 7`:
the complement consists of the six edges `{01, 02, 03, 14, 25, 36}`. -/
def greedyCounterexampleNonEdge (u v : Fin 7) : Bool :=
  (u = 0 && (v = 1 || v = 2 || v = 3)) ||
  ((u = 1 || u = 2 || u = 3) && v = 0) ||
  (u = 1 && v = 4) || (u = 4 && v = 1) ||
  (u = 2 && v = 5) || (u = 5 && v = 2) ||
  (u = 3 && v = 6) || (u = 6 && v = 3)

/-- Definitional unfolding of `McPherson.greedyCounterexampleNonEdge`. -/
lemma greedyCounterexampleNonEdge_def (u v : Fin 7) :
    greedyCounterexampleNonEdge u v =
      ((u = 0 && (v = 1 || v = 2 || v = 3)) ||
      ((u = 1 || u = 2 || u = 3) && v = 0) ||
      (u = 1 && v = 4) || (u = 4 && v = 1) ||
      (u = 2 && v = 5) || (u = 5 && v = 2) ||
      (u = 3 && v = 6) || (u = 6 && v = 3)) := rfl

private lemma greedyCounterexampleNonEdge_symm (u v : Fin 7) :
    greedyCounterexampleNonEdge u v = greedyCounterexampleNonEdge v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- A 7-vertex connected simple graph on `Fin 7` whose complement consists of the six edges
`{01, 02, 03, 14, 25, 36}`. Vertex `0` is the unique minimum-degree vertex (degree `3`) yet
belongs to every maximum clique of size `4`. -/
def greedyCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ greedyCounterexampleNonEdge u v = false
  symm :=
    ⟨fun {u v} h ↦ ⟨h.1.symm, by simpa [greedyCounterexampleNonEdge_symm u v] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `McPherson.greedyCounterexampleGraph`. -/
lemma greedyCounterexampleGraph_def :
    greedyCounterexampleGraph =
      { Adj := fun u v ↦ u ≠ v ∧ greedyCounterexampleNonEdge u v = false
        symm := ⟨fun {u v} h ↦
          ⟨h.1.symm, by simpa [greedyCounterexampleNonEdge_symm u v] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `McPherson.greedyCounterexampleGraph`. -/
@[simp]
theorem greedyCounterexampleGraph_adj (u v : Fin 7) :
    greedyCounterexampleGraph.Adj u v ↔
      u ≠ v ∧ greedyCounterexampleNonEdge u v = false := .rfl

/-- Decidability of adjacency in `McPherson.greedyCounterexampleGraph`. -/
instance instDecidableRelGreedyCounterexampleGraphAdj :
    DecidableRel greedyCounterexampleGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ greedyCounterexampleNonEdge u v = false)
    (greedyCounterexampleGraph_adj u v).symm

/-- `McPherson.greedyCounterexampleGraph` is connected. -/
theorem greedyCounterexampleGraph_connected : greedyCounterexampleGraph.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have hadj (a b : Fin 7) (h : a ≠ b ∧ greedyCounterexampleNonEdge a b = false) :
      greedyCounterexampleGraph.Reachable a b :=
    _root_.SimpleGraph.Adj.reachable ((greedyCounterexampleGraph_adj a b).mpr h)
  have reach0 (x : Fin 7) : greedyCounterexampleGraph.Reachable 0 x := by
    fin_cases x
    · exact .refl 0
    · exact (hadj 0 5 (by decide)).trans (hadj 5 1 (by decide))
    · exact (hadj 0 4 (by decide)).trans (hadj 4 2 (by decide))
    · exact (hadj 0 4 (by decide)).trans (hadj 4 3 (by decide))
    · exact hadj 0 4 (by decide)
    · exact hadj 0 5 (by decide)
    · exact hadj 0 6 (by decide)
  exact (reach0 u).symm.trans (reach0 v)

/-- `McPherson.greedyCounterexampleGraph` is not complete. -/
theorem greedyCounterexampleGraph_ne_top : greedyCounterexampleGraph ≠ ⊤ := by
  intro htop
  have h01 : greedyCounterexampleGraph.Adj 0 1 := by rw [htop]; decide
  rw [greedyCounterexampleGraph_adj] at h01
  exact (by decide : ¬ ((0 : Fin 7) ≠ 1 ∧ greedyCounterexampleNonEdge 0 1 = false)) h01

private lemma greedyCounterexampleGraph_isClique_four :
    greedyCounterexampleGraph.IsClique ({0, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx y hy hne
  rw [greedyCounterexampleGraph_adj]
  have hdec : ∀ a b : Fin 7, a ∈ ({0, 4, 5, 6} : Finset (Fin 7)) →
      b ∈ ({0, 4, 5, 6} : Finset (Fin 7)) → a ≠ b →
      a ≠ b ∧ greedyCounterexampleNonEdge a b = false := by decide
  exact hdec x y hx hy hne

/-- The clique number of `McPherson.greedyCounterexampleGraph` is `4`. -/
theorem greedyCounterexampleGraph_cliqueNum : greedyCounterexampleGraph.cliqueNum = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := greedyCounterexampleGraph.exists_isNClique_cliqueNum
    let f : Fin 7 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3]
    have hinj : Set.InjOn f (s : Set (Fin 7)) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj := (greedyCounterexampleGraph_adj x y).mp (hs.isClique hx hy hne)
      fin_cases x <;> fin_cases y <;> first
        | exact (hne rfl).elim
        | simp_all [f, greedyCounterexampleNonEdge]
    calc greedyCounterexampleGraph.cliqueNum = s.card := hs.card_eq.symm
      _ ≤ (s.image f).card := (Finset.card_image_of_injOn hinj).ge
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := Fintype.card_fin 4
  · simpa using greedyCounterexampleGraph_isClique_four.card_le_cliqueNum

/-- The McPherson number of `McPherson.greedyCounterexampleGraph` is `3`. -/
theorem greedyCounterexampleGraph_mcPhersonNum :
    SimpleGraph.mcPhersonNum greedyCounterexampleGraph = 3 := by
  rw [SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum, greedyCounterexampleGraph_cliqueNum,
    Fintype.card_fin]

private lemma greedyCounterexampleGraph_degree_eq (x : Fin 7) :
    greedyCounterexampleGraph.degree x =
      #{y : Fin 7 | x ≠ y ∧ greedyCounterexampleNonEdge x y = false} := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [greedyCounterexampleGraph_adj]

private lemma greedyCounterexampleGraph_degree_val (x : Fin 7) :
    greedyCounterexampleGraph.degree x =
      match x with
      | 0 => 3
      | 1 => 4
      | 2 => 4
      | 3 => 4
      | 4 => 5
      | 5 => 5
      | 6 => 5 := by
  rw [greedyCounterexampleGraph_degree_eq]
  fin_cases x <;> decide

/-- Vertex `0` is the unique minimum-degree vertex of `McPherson.greedyCounterexampleGraph`
(with degree `3`, while vertices `1, 2, 3` have degree `4` and vertices `4, 5, 6` have degree `5`).
-/
theorem greedyCounterexampleGraph_minDeg_unique (v : Fin 7) :
    (∀ w : Fin 7, greedyCounterexampleGraph.degree v ≤ greedyCounterexampleGraph.degree w) ↔
      v = 0 := by
  simp_rw [greedyCounterexampleGraph_degree_val]
  fin_cases v <;> decide

/-! ### Step-1 Intermediate Graph and Greedy Sequence Analysis -/

private def greedyCounterexampleStep1Graph : SimpleGraph (Fin 7) :=
  (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph

private lemma greedyCounterexampleStep1Graph_adj (u v : Fin 7) :
    greedyCounterexampleStep1Graph.Adj u v ↔
      (u ≠ v ∧ greedyCounterexampleNonEdge u v = false) ∨
        (u ≠ v ∧ (u = 0 ∨ v = 0)) := by
  rw [greedyCounterexampleStep1Graph, explode_underlyingGraph_adj,
    MixedGraph.underlyingGraph_ofSimpleGraph, greedyCounterexampleGraph_adj]

private instance instDecidableRelGreedyCounterexampleStep1GraphAdj :
    DecidableRel greedyCounterexampleStep1Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (greedyCounterexampleStep1Graph_adj u v).symm

private lemma greedyCounterexampleStep1Graph_cliqueNum :
    greedyCounterexampleStep1Graph.cliqueNum = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := greedyCounterexampleStep1Graph.exists_isNClique_cliqueNum
    let f : Fin 7 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3]
    have hinj : Set.InjOn f (s : Set (Fin 7)) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj := (greedyCounterexampleStep1Graph_adj x y).mp (hs.isClique hx hy hne)
      fin_cases x <;> fin_cases y <;> first
        | exact (hne rfl).elim
        | simp_all [f, greedyCounterexampleNonEdge]
    calc greedyCounterexampleStep1Graph.cliqueNum = s.card := hs.card_eq.symm
      _ ≤ (s.image f).card := (Finset.card_image_of_injOn hinj).ge
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := Fintype.card_fin 4
  · have hle : greedyCounterexampleGraph ≤ greedyCounterexampleStep1Graph := by
      simpa only [greedyCounterexampleStep1Graph, MixedGraph.underlyingGraph_ofSimpleGraph] using
        explode_underlyingGraph_le (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0
    have hcl : greedyCounterexampleStep1Graph.IsClique ({0, 4, 5, 6} : Finset (Fin 7)) :=
      greedyCounterexampleGraph_isClique_four.mono hle
    simpa using hcl.card_le_cliqueNum

private lemma greedyCounterexampleStep1Graph_degree_eq (x : Fin 7) :
    greedyCounterexampleStep1Graph.degree x =
      #{y : Fin 7 |
          (x ≠ y ∧ greedyCounterexampleNonEdge x y = false) ∨ (x ≠ y ∧ (x = 0 ∨ y = 0))} := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [greedyCounterexampleStep1Graph_adj]

private lemma greedyCounterexampleStep1Graph_degree_val (x : Fin 7) :
    greedyCounterexampleStep1Graph.degree x = if x = 0 then 6 else 5 := by
  rw [greedyCounterexampleStep1Graph_degree_eq]
  fin_cases x <;> decide

private lemma greedyCounterexampleStep1Graph_card_edgeSet :
    Nat.card greedyCounterexampleStep1Graph.edgeSet = 18 := by
  have hsum := _root_.SimpleGraph.sum_degrees_eq_twice_card_edges greedyCounterexampleStep1Graph
  simp_rw [greedyCounterexampleStep1Graph_degree_val] at hsum
  have h36 : ∑ x : Fin 7, (if x = 0 then 6 else 5) = 36 := by decide
  rw [h36] at hsum
  rw [Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
  omega

private lemma isGreedyExplosionSeq_length_le_missing_edges {V : Type*} [Fintype V]
    {M : _root_.MixedGraph V} {vs : List V} (h : IsGreedyExplosionSeq M vs) :
    vs.length ≤ (Fintype.card V).choose 2 - Nat.card M.underlyingGraph.edgeSet := by
  classical
  induction h with
  | nil => simp
  | @cons M v ws hne hmin _ ih =>
    obtain ⟨w, hwne, hwnot⟩ := exists_non_adj_of_min_ncard hne hmin
    have hlt_edge :
        #M.underlyingGraph.edgeFinset < #(explode M v).underlyingGraph.edgeFinset := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨_root_.SimpleGraph.edgeFinset_mono (explode_underlyingGraph_le M v), fun heq ↦ ?_⟩)
      have hmem : s(v, w) ∈ (explode M v).underlyingGraph.edgeFinset := by
        rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet,
          explode_underlyingGraph_adj]
        exact .inr ⟨hwne.symm, .inl rfl⟩
      rw [← heq, _root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet] at hmem
      exact hwnot hmem
    have hle_top : #(explode M v).underlyingGraph.edgeFinset ≤ (Fintype.card V).choose 2 := by
      rw [← _root_.SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      exact Finset.card_le_card (_root_.SimpleGraph.edgeFinset_mono le_top)
    have hcardM : Nat.card M.underlyingGraph.edgeSet = #M.underlyingGraph.edgeFinset := by
      rw [Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
    have hcardE :
        Nat.card (explode M v).underlyingGraph.edgeSet =
          #(explode M v).underlyingGraph.edgeFinset := by
      rw [Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
    rw [hcardE] at ih
    rw [hcardM, List.length_cons]
    omega

private lemma greedyCounterexample_greedy_cons_zero {vs : List (Fin 7)}
    (h : SimpleGraph.IsGreedyExplosionSeq greedyCounterexampleGraph vs) :
    ∃ ws : List (Fin 7), vs = 0 :: ws ∧
      IsGreedyExplosionSeq (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0) ws := by
  cases h with
  | nil htop =>
    exfalso
    rw [MixedGraph.underlyingGraph_ofSimpleGraph] at htop
    exact greedyCounterexampleGraph_ne_top htop
  | @cons _ v ws _ hmin hrest =>
    have hv0 : v = 0 := by
      refine (greedyCounterexampleGraph_minDeg_unique v).mp (fun w ↦ ?_)
      have hw := hmin w
      rw [MixedGraph.underlyingGraph_ofSimpleGraph,
        ← greedyCounterexampleGraph.coe_neighborFinset v,
        ← greedyCounterexampleGraph.coe_neighborFinset w,
        Set.ncard_coe_finset, Set.ncard_coe_finset,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,
        _root_.SimpleGraph.card_neighborFinset_eq_degree] at hw
      exact hw
    subst hv0
    exact ⟨ws, rfl, hrest⟩

/-- Every greedy minimum-degree explosion sequence of `McPherson.greedyCounterexampleGraph` has
length `4`, strictly greater than `SimpleGraph.mcPhersonNum greedyCounterexampleGraph = 3`. -/
theorem greedyCounterexample_greedy_length_eq_four (vs : List (Fin 7))
    (h : SimpleGraph.IsGreedyExplosionSeq greedyCounterexampleGraph vs) :
    vs.length = 4 := by
  obtain ⟨ws, rfl, hrest⟩ := greedyCounterexample_greedy_cons_zero h
  have hge : 3 ≤ ws.length := by
    have hle := IsGreedyExplosionSeq.mcPhersonNum_le_length hrest
    have hmc :
        mcPhersonNum (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0) = 3 := by
      rw [mcPhersonNum_eq_card_sub_cliqueNum]
      change Fintype.card (Fin 7) - greedyCounterexampleStep1Graph.cliqueNum = 3
      rw [greedyCounterexampleStep1Graph_cliqueNum, Fintype.card_fin]
    omega
  have hle : ws.length ≤ 3 := by
    have hmiss := isGreedyExplosionSeq_length_le_missing_edges hrest
    change ws.length ≤ (Fintype.card (Fin 7)).choose 2 -
      Nat.card greedyCounterexampleStep1Graph.edgeSet at hmiss
    rw [Fintype.card_fin, greedyCounterexampleStep1Graph_card_edgeSet] at hmiss
    exact hmiss
  rw [List.length_cons]
  omega

/-! ### Case-2 Refutation and Non-Vacuity of Lemma 2.2 -/

/-- Non-vacuity witness for the standing hypotheses of Lemma 2.2 (`main.tex` lines 60–68) on
`McPherson.greedyCounterexampleGraph`. -/
theorem lemma_2_2_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)) (vs : List (Fin n)),
      G.Connected ∧ G ≠ ⊤ ∧ SimpleGraph.IsGreedyExplosionSeq G vs ∧
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) := by
  obtain ⟨vs, hvs⟩ := SimpleGraph.exists_isGreedyExplosionSeq greedyCounterexampleGraph
  exact ⟨7, by decide, greedyCounterexampleGraph, vs,
    greedyCounterexampleGraph_connected, greedyCounterexampleGraph_ne_top,
    hvs, SimpleGraph.iso_top_fin_iff_eq_top.mpr hvs.underlyingGraph_eq_top⟩

/-- Case-2 refutation of the universal form of Lemma 2.2 (`main.tex` lines 60–68): a connected
non-complete simple graph `G` on `n ≥ 1` vertices can admit a greedy minimum-degree explosion
sequence completing `G` whose length does not equal `SimpleGraph.mcPhersonNum G`. -/
theorem not_lemma_2_2 :
    ¬ (∀ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
      G.Connected → G ≠ ⊤ → ∀ (vs : List (Fin n)),
      SimpleGraph.IsGreedyExplosionSeq G vs →
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) →
      SimpleGraph.mcPhersonNum G = vs.length) := by
  intro hall
  obtain ⟨vs, hvs⟩ := SimpleGraph.exists_isGreedyExplosionSeq greedyCounterexampleGraph
  have heq := hall 7 (by decide) greedyCounterexampleGraph
    greedyCounterexampleGraph_connected greedyCounterexampleGraph_ne_top vs
    hvs (SimpleGraph.iso_top_fin_iff_eq_top.mpr hvs.underlyingGraph_eq_top)
  rw [greedyCounterexampleGraph_mcPhersonNum,
    greedyCounterexample_greedy_length_eq_four vs hvs] at heq
  omega

/-- Case-2 refutation of the existential form of Lemma 2.2 (`main.tex` lines 60–68): a connected
non-complete simple graph `G` on `n ≥ 1` vertices need not admit any greedy minimum-degree
explosion sequence completing `G` of length `SimpleGraph.mcPhersonNum G`. -/
theorem not_lemma_2_2_exists :
    ¬ (∀ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
      G.Connected → G ≠ ⊤ → ∃ (vs : List (Fin n)),
      SimpleGraph.IsGreedyExplosionSeq G vs ∧
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g
        (⊤ : SimpleGraph (Fin n))) ∧
      SimpleGraph.mcPhersonNum G = vs.length) := by
  intro hall
  obtain ⟨vs, hvs, _, heq⟩ := hall 7 (by decide) greedyCounterexampleGraph
    greedyCounterexampleGraph_connected greedyCounterexampleGraph_ne_top
  rw [greedyCounterexampleGraph_mcPhersonNum,
    greedyCounterexample_greedy_length_eq_four vs hvs] at heq
  omega

/-! ### Step-1 Intermediate Graph Properties and Case-2 Refutation of Lemma 2.5 -/

/-- After exploding the unique minimum-degree vertex `0` of `McPherson.greedyCounterexampleGraph`,
the resulting underlying graph is connected. -/
theorem stepReductionCounterexample_connected :
    (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have reach0 (x : Fin 7) :
      (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph.Reachable
        0 x := by
    by_cases hx : x = 0
    · subst hx
      exact .refl 0
    · exact _root_.SimpleGraph.Adj.reachable
        ((explode_underlyingGraph_adj _ 0 0 x).mpr (.inr ⟨Ne.symm hx, .inl rfl⟩))
  exact (reach0 u).symm.trans (reach0 v)

/-- Exploding the unique minimum-degree vertex `0` of `McPherson.greedyCounterexampleGraph` produces
a strictly different underlying graph (`G ≠ H`). -/
theorem stepReductionCounterexample_ne :
    greedyCounterexampleGraph ≠
      (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph := by
  intro heq
  have hadj :
      (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph.Adj 0 1 :=
    (explode_underlyingGraph_adj _ 0 0 1).mpr (.inr ⟨by decide, .inl rfl⟩)
  rw [← heq, greedyCounterexampleGraph_adj] at hadj
  exact (by decide : ¬ ((0 : Fin 7) ≠ 1 ∧ greedyCounterexampleNonEdge 0 1 = false)) hadj

/-- `McPherson.greedyCounterexampleGraph` is not isomorphic to its step-1 greedy explosion
underlying graph (which has a universal vertex `0`, whereas every vertex of `G` has a non-neighbor).
-/
theorem stepReductionCounterexample_not_iso :
    IsEmpty
      (greedyCounterexampleGraph ≃g
        (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hnonadj : ∀ u : Fin 7, ∃ w : Fin 7, w ≠ u ∧ ¬ greedyCounterexampleGraph.Adj u w := by
    intro u
    have hdec : ∀ a : Fin 7, ∃ b : Fin 7,
        b ≠ a ∧ ¬ (a ≠ b ∧ greedyCounterexampleNonEdge a b = false) := by decide
    obtain ⟨w, hne, hnot⟩ := hdec u
    exact ⟨w, hne, fun hadj ↦ hnot ((greedyCounterexampleGraph_adj u w).mp hadj)⟩
  obtain ⟨w, hne, hnot⟩ := hnonadj (e.symm 0)
  have hew_ne : e w ≠ 0 := by
    intro hew
    exact hne (e.injective (by simpa using hew))
  have hadjH :
      (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph.Adj
        (e (e.symm 0)) (e w) := by
    rw [e.apply_symm_apply, explode_underlyingGraph_adj]
    exact .inr ⟨hew_ne.symm, .inl rfl⟩
  exact hnot (e.map_rel_iff.mp hadjH)

/-- Both `McPherson.greedyCounterexampleGraph` and its step-1 greedy explosion underlying graph have
McPherson number `3`, so `Υ(G) = 3 ≠ 4 = Υ(H) + 1`. -/
theorem stepReductionCounterexample_mcPhersonNum :
    SimpleGraph.mcPhersonNum greedyCounterexampleGraph = 3 ∧
      SimpleGraph.mcPhersonNum
        (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph = 3 ∧
      SimpleGraph.mcPhersonNum greedyCounterexampleGraph ≠
        SimpleGraph.mcPhersonNum
          (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph + 1 := by
  have hH :
      SimpleGraph.mcPhersonNum
        (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph = 3 := by
    rw [SimpleGraph.mcPhersonNum_eq_card_sub_cliqueNum]
    change Fintype.card (Fin 7) - greedyCounterexampleStep1Graph.cliqueNum = 3
    rw [greedyCounterexampleStep1Graph_cliqueNum, Fintype.card_fin]
  refine ⟨greedyCounterexampleGraph_mcPhersonNum, hH, ?_⟩
  rw [greedyCounterexampleGraph_mcPhersonNum, hH]
  decide

/-- Non-vacuity witness for the standing hypotheses of Lemma 2.5 (`main.tex` lines 130–136) on
`McPherson.greedyCounterexampleGraph` with `vs = [0]`. -/
theorem lemma_2_5_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (G H : SimpleGraph (Fin n)) (vs : List (Fin n)),
      G.Connected ∧ H.Connected ∧ G ≠ H ∧ IsEmpty (G ≃g H) ∧ 1 ≤ vs.length ∧
      (∃ ws : List (Fin n), SimpleGraph.IsGreedyExplosionSeq G (vs ++ ws)) ∧
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g H) := by
  obtain ⟨vs, hvs⟩ := SimpleGraph.exists_isGreedyExplosionSeq greedyCounterexampleGraph
  obtain ⟨ws, rfl, _⟩ := greedyCounterexample_greedy_cons_zero hvs
  exact ⟨7, by decide, greedyCounterexampleGraph,
    (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph, [0],
    greedyCounterexampleGraph_connected, stepReductionCounterexample_connected,
    stepReductionCounterexample_ne, stepReductionCounterexample_not_iso, by simp,
    ⟨ws, by simpa using hvs⟩, ⟨_root_.SimpleGraph.Iso.refl⟩⟩

/-- Case-2 refutation of Lemma 2.5 (`main.tex` lines 130–136): after `t ≥ 1` steps of a greedy
minimum-degree explosion sequence transforming a connected graph `G` into a non-isomorphic connected
graph `H` (`G^*_t ≃ H`), the identity `Υ(G) = Υ(H) + t` can fail. -/
theorem not_lemma_2_5 :
    ¬ (∀ (n : ℕ) (_ : 1 ≤ n) (G H : SimpleGraph (Fin n)),
      G.Connected → H.Connected → G ≠ H → IsEmpty (G ≃g H) →
      ∀ (vs : List (Fin n)), 1 ≤ vs.length →
      (∃ ws : List (Fin n), SimpleGraph.IsGreedyExplosionSeq G (vs ++ ws)) →
      Nonempty ((explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph ≃g H) →
      SimpleGraph.mcPhersonNum G = SimpleGraph.mcPhersonNum H + vs.length) := by
  intro hall
  obtain ⟨vs, hvs⟩ := SimpleGraph.exists_isGreedyExplosionSeq greedyCounterexampleGraph
  obtain ⟨ws, rfl, _⟩ := greedyCounterexample_greedy_cons_zero hvs
  have heq := hall 7 (by decide) greedyCounterexampleGraph
    (explode (MixedGraph.ofSimpleGraph greedyCounterexampleGraph) 0).underlyingGraph
    greedyCounterexampleGraph_connected stepReductionCounterexample_connected
    stepReductionCounterexample_ne stepReductionCounterexample_not_iso
    [0] (by simp) ⟨ws, by simpa using hvs⟩ ⟨_root_.SimpleGraph.Iso.refl⟩
  exact stepReductionCounterexample_mcPhersonNum.2.2 (by simpa using heq)

end McPherson

end Papers.arxiv_1410_8637
