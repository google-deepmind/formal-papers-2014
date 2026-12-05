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

public import Papers.arxiv_1410_8637.Defs

/-!
# Example 1: Non-Commutativity of Vertex Explosions

Formalization under standard Lean axioms of Section 1, Example 1 (`main.tex` lines 49–51) from
Johan Kok and Susanth C, *"Introduction to the McPherson number, $\Upsilon(G)$ of a simple
connected graph"* (`arXiv:1410.8637v1`, 2014-10-31), illustrating non-commutativity of iterative
vertex explosions on a 6-vertex connected graph `McPherson.example1Graph` using canonical
`MixedGraph` explosions (`McPherson.explode`, `McPherson.explodeList`).
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset McPherson

namespace McPherson

/-- Boolean adjacency predicate for `McPherson.example1Graph` on `Fin 6`. -/
def example1Adj (u v : Fin 6) : Bool :=
  (u = 0 && v = 1) || (u = 1 && v = 0) ||
  (u = 0 && v = 2) || (u = 2 && v = 0) ||
  (u = 0 && v = 3) || (u = 3 && v = 0) ||
  (u = 0 && v = 4) || (u = 4 && v = 0) ||
  (u = 1 && v = 4) || (u = 4 && v = 1) ||
  (u = 1 && v = 5) || (u = 5 && v = 1) ||
  (u = 2 && v = 3) || (u = 3 && v = 2) ||
  (u = 2 && v = 4) || (u = 4 && v = 2)

/-- Definitional unfolding of `McPherson.example1Adj`. -/
lemma example1Adj_def (u v : Fin 6) :
    example1Adj u v =
      ((u = 0 && v = 1) || (u = 1 && v = 0) ||
      (u = 0 && v = 2) || (u = 2 && v = 0) ||
      (u = 0 && v = 3) || (u = 3 && v = 0) ||
      (u = 0 && v = 4) || (u = 4 && v = 0) ||
      (u = 1 && v = 4) || (u = 4 && v = 1) ||
      (u = 1 && v = 5) || (u = 5 && v = 1) ||
      (u = 2 && v = 3) || (u = 3 && v = 2) ||
      (u = 2 && v = 4) || (u = 4 && v = 2)) := rfl

private lemma example1Adj_symm (u v : Fin 6) : example1Adj u v = example1Adj v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma example1Adj_irrefl (u : Fin 6) : example1Adj u u = false := by
  fin_cases u <;> rfl

/-- A 6-vertex connected simple graph on vertices `0..5` with edges
`{01, 02, 03, 04, 14, 15, 23, 24}` illustrating non-commutativity of vertex explosions. -/
def example1Graph : SimpleGraph (Fin 6) where
  Adj u v := example1Adj u v = true
  symm := ⟨fun {u v} h ↦ by simpa [example1Adj_symm u v] using h⟩
  loopless := ⟨fun u h ↦ by simp [example1Adj_irrefl u] at h⟩

/-- Definitional unfolding of `McPherson.example1Graph`. -/
lemma example1Graph_def :
    example1Graph =
      { Adj := fun u v ↦ example1Adj u v = true
        symm := ⟨fun {u v} h ↦ by simpa [example1Adj_symm u v] using h⟩
        loopless := ⟨fun u h ↦ by simp [example1Adj_irrefl u] at h⟩ } := rfl

/-- Adjacency characterization for `McPherson.example1Graph`. -/
@[simp]
theorem example1Graph_adj (u v : Fin 6) :
    example1Graph.Adj u v ↔ example1Adj u v = true := .rfl

/-- Decidability of adjacency in `McPherson.example1Graph`. -/
instance instDecidableRelExample1GraphAdj : DecidableRel example1Graph.Adj :=
  fun u v ↦ decidable_of_iff (example1Adj u v = true) (example1Graph_adj u v).symm

/-- `McPherson.example1Graph` is connected. -/
theorem example1Graph_connected : example1Graph.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have reach0 (x : Fin 6) : example1Graph.Reachable 0 x := by
    fin_cases x
    · exact .refl 0
    · exact _root_.SimpleGraph.Adj.reachable (by rw [example1Graph_adj]; rfl)
    · exact _root_.SimpleGraph.Adj.reachable (by rw [example1Graph_adj]; rfl)
    · exact _root_.SimpleGraph.Adj.reachable (by rw [example1Graph_adj]; rfl)
    · exact _root_.SimpleGraph.Adj.reachable (by rw [example1Graph_adj]; rfl)
    · exact (_root_.SimpleGraph.Adj.reachable
          (by rw [example1Graph_adj]; rfl : example1Graph.Adj 0 1)).trans
        (_root_.SimpleGraph.Adj.reachable
          (by rw [example1Graph_adj]; rfl : example1Graph.Adj 1 5))
  exact (reach0 u).symm.trans (reach0 v)

private lemma example1_isClique_triangle :
    example1Graph.IsClique ({0, 2, 4} : Finset (Fin 6)) := by
  intro x hx y hy hne
  rw [example1Graph_adj]
  have hdec : ∀ a b : Fin 6, a ∈ ({0, 2, 4} : Finset (Fin 6)) →
      b ∈ ({0, 2, 4} : Finset (Fin 6)) → a ≠ b → example1Adj a b = true := by decide
  exact hdec x y hx hy hne

/-- The clique number of `McPherson.example1Graph` is `3`. -/
theorem example1Graph_cliqueNum : example1Graph.cliqueNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := example1Graph.exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨t, ht_sub, ht⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ hgt)
    have h4 : ∀ u : Finset (Fin 6), u.card = 4 →
        ¬ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → example1Adj x y = true := by decide
    exact h4 t ht fun x hx y hy hne ↦
      (example1Graph_adj x y).mp (hs.isClique (ht_sub hx) (ht_sub hy) hne)
  · simpa using example1_isClique_triangle.card_le_cliqueNum

/-- `{0, 2, 4}` (`{v₁, v₃, v₅}`) is a maximum clique of `McPherson.example1Graph`. -/
theorem example1_maxClique :
    example1Graph.IsNClique example1Graph.cliqueNum ({0, 2, 4} : Finset (Fin 6)) :=
  ⟨example1_isClique_triangle, by rw [example1Graph_cliqueNum]; decide⟩

/-- Step 1 of the length-3 explosion sequence on `example1Graph` (`5` explodes): creates arcs
`(5, 0), (5, 2), (5, 3), (5, 4)` and no others. -/
theorem example1_seq1_step1 (x y : Fin 6) :
    (explode (MixedGraph.ofSimpleGraph example1Graph) 5).arc x y ↔
      x = 5 ∧ (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4) := by
  rw [explode_arc, MixedGraph.ofSimpleGraph_arc, MixedGraph.underlyingGraph_ofSimpleGraph,
    example1Graph_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- Step 2 of the length-3 explosion sequence on `example1Graph` (`1` explodes after `5`): adds
arcs `(1, 2), (1, 3)` on top of the step-1 arcs. -/
theorem example1_seq1_step2 (x y : Fin 6) :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1]).arc x y ↔
      (x = 5 ∧ (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4)) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) := by
  rw [explodeList_cons, explodeList_cons, explodeList_nil, explode_arc, example1_seq1_step1,
    explode_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph, example1Graph_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- Step 3 of the length-3 explosion sequence on `example1Graph` (`3` explodes after `[5, 1]`): adds
arc `(3, 4)`. -/
theorem example1_seq1_step3 (x y : Fin 6) :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1, 3]).arc x y ↔
      (x = 5 ∧ (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4)) ∨
        (x = 1 ∧ (y = 2 ∨ y = 3)) ∨ (x = 3 ∧ y = 4) := by
  have h123 : explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1, 3] =
      explode (explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1]) 3 := rfl
  rw [h123, explode_arc, example1_seq1_step2, explodeList_underlyingGraph_adj,
    MixedGraph.underlyingGraph_ofSimpleGraph, example1Graph_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- The length-3 explosion sequence `[5, 1, 3]` (`v₆, v₂, v₄`) completes `example1Graph`. -/
theorem example1_seq1_complete :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [5, 1, 3]).underlyingGraph = ⊤ := by
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
  intro x y hxy
  rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
    example1Graph_adj]
  fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide

/-- Every proper prefix of `[0, 2, 1, 4, 3]` (`v₁, v₃, v₂, v₅, v₄`) leaves `example1Graph`
incomplete. -/
theorem example1_seq2_prefix_not_top :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) []).underlyingGraph ≠ ⊤ ∧
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0]).underlyingGraph ≠ ⊤ ∧
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2]).underlyingGraph ≠ ⊤ ∧
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1]).underlyingGraph ≠ ⊤ ∧
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1, 4]).underlyingGraph ≠ ⊤ := by
  have notTop (vs : List (Fin 6)) (h3 : (3 : Fin 6) ∉ vs) (h5 : (5 : Fin 6) ∉ vs) :
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs).underlyingGraph ≠ ⊤ := by
    intro h
    have hadj :
        (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs).underlyingGraph.Adj 3 5 := by
      rw [h]; decide
    rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
      example1Graph_adj] at hadj
    rcases hadj with h0 | ⟨_, hmem | hmem⟩
    · exact (by decide : ¬ example1Adj 3 5 = true) h0
    · exact h3 hmem
    · exact h5 hmem
  exact ⟨notTop [] (by decide) (by decide), notTop [0] (by decide) (by decide),
    notTop [0, 2] (by decide) (by decide), notTop [0, 2, 1] (by decide) (by decide),
    notTop [0, 2, 1, 4] (by decide) (by decide)⟩

/-- The length-5 explosion sequence `[0, 2, 1, 4, 3]` (`v₁, v₃, v₂, v₅, v₄`) completes
`example1Graph`. -/
theorem example1_seq2_complete :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph)
      [0, 2, 1, 4, 3]).underlyingGraph = ⊤ := by
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
  intro x y hxy
  rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
    example1Graph_adj]
  fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide

/-- Exact directed arcs created by `[0, 2, 1, 4, 3]` (`v₁, v₃, v₂, v₅, v₄`) on `example1Graph`:
`(0, 5)`, `(2, 1), (2, 5)`, `(1, 3)`, `(4, 3), (4, 5)`, and `(3, 5)`. -/
theorem example1_seq2_arcs (x y : Fin 6) :
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1, 4, 3]).arc x y ↔
      (x = 0 ∧ y = 5) ∨ (x = 2 ∧ (y = 1 ∨ y = 5)) ∨ (x = 1 ∧ y = 3) ∨
        (x = 4 ∧ (y = 3 ∨ y = 5)) ∨ (x = 3 ∧ y = 5) := by
  have s1 (a b : Fin 6) :
      (explode (MixedGraph.ofSimpleGraph example1Graph) 0).arc a b ↔ a = 0 ∧ b = 5 := by
    rw [explode_arc, MixedGraph.ofSimpleGraph_arc, MixedGraph.underlyingGraph_ofSimpleGraph,
      example1Graph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have s2 (a b : Fin 6) :
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2]).arc a b ↔
        (a = 0 ∧ b = 5) ∨ (a = 2 ∧ (b = 1 ∨ b = 5)) := by
    change (explode (explode (MixedGraph.ofSimpleGraph example1Graph) 0) 2).arc a b ↔ _
    rw [explode_arc, s1, explode_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph,
      example1Graph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have s3 (a b : Fin 6) :
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1]).arc a b ↔
        (a = 0 ∧ b = 5) ∨ (a = 2 ∧ (b = 1 ∨ b = 5)) ∨ (a = 1 ∧ b = 3) := by
    change (explode (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2]) 1).arc a b ↔ _
    rw [explode_arc, s2, explodeList_underlyingGraph_adj,
      MixedGraph.underlyingGraph_ofSimpleGraph, example1Graph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have s4 (a b : Fin 6) :
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1, 4]).arc a b ↔
        (a = 0 ∧ b = 5) ∨ (a = 2 ∧ (b = 1 ∨ b = 5)) ∨ (a = 1 ∧ b = 3) ∨
          (a = 4 ∧ (b = 3 ∨ b = 5)) := by
    change (explode
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1]) 4).arc a b ↔ _
    rw [explode_arc, s3, explodeList_underlyingGraph_adj,
      MixedGraph.underlyingGraph_ofSimpleGraph, example1Graph_adj]
    fin_cases a <;> fin_cases b <;> decide
  change (explode
    (explodeList (MixedGraph.ofSimpleGraph example1Graph) [0, 2, 1, 4]) 3).arc x y ↔ _
  rw [explode_arc, s4, explodeList_underlyingGraph_adj,
    MixedGraph.underlyingGraph_ofSimpleGraph, example1Graph_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- For `example1Graph`, `[5, 1, 3]` is a non-redundant explosion sequence of length `3`. -/
theorem example1_seq1_isNonRedundant :
    SimpleGraph.IsNonRedundantExplosionSeq example1Graph [5, 1, 3] := by
  have hnu (vs : List (Fin 6)) (v w : Fin 6) (hne : w ≠ v) (h0 : ¬ example1Graph.Adj v w)
      (hv : v ∉ vs) (hw : w ∉ vs) :
      ∃ z, z ≠ v ∧
        ¬ (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs).underlyingGraph.Adj v z := by
    refine ⟨w, hne, ?_⟩
    rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph]
    tauto
  exact .cons (hnu [] 5 0 (by decide) (by decide) (by decide) (by decide))
    (.cons (hnu [5] 1 2 (by decide) (by decide) (by decide) (by decide))
      (.cons (hnu [5, 1] 3 4 (by decide) (by decide) (by decide) (by decide))
        (.nil example1_seq1_complete)))

/-- Non-commutativity of vertex explosions on `example1Graph`: both `[5, 1, 3]` and
`[0, 2, 1, 4, 3]` are non-redundant completing sequences, with `[5, 1, 3]` completing in 3 steps
whereas `[0, 2, 1, 4, 3]` requires 5 steps (every proper prefix leaves a non-edge). -/
theorem example1_noncommutative :
    ∃ vs₁ vs₂ : List (Fin 6),
      SimpleGraph.IsNonRedundantExplosionSeq example1Graph vs₁ ∧
      SimpleGraph.IsNonRedundantExplosionSeq example1Graph vs₂ ∧
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs₁).underlyingGraph = ⊤ ∧
      (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs₂).underlyingGraph = ⊤ ∧
      (∀ k < vs₂.length,
        (explodeList (MixedGraph.ofSimpleGraph example1Graph)
          (vs₂.take k)).underlyingGraph ≠ ⊤) ∧
      vs₁.length < vs₂.length := by
  have hnu (vs : List (Fin 6)) (v w : Fin 6) (hne : w ≠ v) (h0 : ¬ example1Graph.Adj v w)
      (hv : v ∉ vs) (hw : w ∉ vs) :
      ∃ z, z ≠ v ∧
        ¬ (explodeList (MixedGraph.ofSimpleGraph example1Graph) vs).underlyingGraph.Adj v z := by
    refine ⟨w, hne, ?_⟩
    rw [explodeList_underlyingGraph_adj, MixedGraph.underlyingGraph_ofSimpleGraph]
    tauto
  have hnr2 : SimpleGraph.IsNonRedundantExplosionSeq example1Graph [0, 2, 1, 4, 3] :=
    .cons (hnu [] 0 5 (by decide) (by decide) (by decide) (by decide))
      (.cons (hnu [0] 2 5 (by decide) (by decide) (by decide) (by decide))
        (.cons (hnu [0, 2] 1 3 (by decide) (by decide) (by decide) (by decide))
          (.cons (hnu [0, 2, 1] 4 5 (by decide) (by decide) (by decide) (by decide))
            (.cons (hnu [0, 2, 1, 4] 3 5 (by decide) (by decide) (by decide) (by decide))
              (.nil example1_seq2_complete)))))
  refine ⟨[5, 1, 3], [0, 2, 1, 4, 3], example1_seq1_isNonRedundant, hnr2,
    example1_seq1_complete, example1_seq2_complete, ?_, by decide⟩
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  have hpre := example1_seq2_prefix_not_top
  interval_cases k <;> simp only [List.take]
  · exact hpre.1
  · exact hpre.2.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2.1
  · exact hpre.2.2.2.2

end McPherson

end Papers.arxiv_1410_8637
