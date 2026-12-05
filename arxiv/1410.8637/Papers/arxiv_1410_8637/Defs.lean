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

public import PaperLib.Combinatorics.MixedGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Core Definitions for the McPherson Recursion and McPherson Number

Foundational definitions and basic structural lemmas for vertex explosions on canonical mixed graphs
(`MixedGraph` from `PaperLib.Combinatorics.MixedGraph.Basic`), the McPherson number $\Upsilon$,
greedy and non-redundant explosion sequences, maximum McPherson number $\Upsilon^*$, McPherson
discrepancy $\Upsilon_d$, McPherson stability, inverse McPherson recursion, and McPherson digraphs.

## Source correspondence

All references are to `main.tex` (`arXiv:1410.8637v1`, 2014-10-31):
- Section 1 (lines 46–48): `McPherson.explode`, `McPherson.explodeList`, `McPherson.mcPhersonNum`,
  `SimpleGraph.mcPhersonNum`.
- Section 2.1 (line 71): `Digraph.mcPhersonNum`.
- Section 2, Lemma 2.2 (lines 60–68): `McPherson.IsGreedyExplosionSeq`,
  `SimpleGraph.IsGreedyExplosionSeq`.
- Section 2, Open problems (lines 174, 176–178): `SimpleGraph.IsMcPhersonDigraph`,
  `McPherson.IsNonRedundantExplosionSeq`, `SimpleGraph.IsNonRedundantExplosionSeq`,
  `SimpleGraph.maxMcPhersonNum`, `SimpleGraph.mcPhersonDiscrepancy`,
  `SimpleGraph.IsMcPhersonStable`, `McPherson.IsInverseGreedyExplosionSeq`,
  `SimpleGraph.IsInverseGreedyExplosionSeq`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

namespace McPherson

section Explosion
variable {V : Type*}

/-- One step of vertex explosion at `v` in a canonical mixed graph `M`: keeps `M.digon` unchanged
and adds directed arcs `(v, y)` for all `y ≠ v` not already adjacent to `v` in
`M.underlyingGraph`. -/
def explode (M : MixedGraph V) (v : V) : MixedGraph V where
  digon := M.digon
  arc x y := M.arc x y ∨ (x = v ∧ y ≠ v ∧ ¬ M.underlyingGraph.Adj x y)
  arc_asymm := by
    rintro x y (hxy | ⟨rfl, hne, hnadj⟩) (hyx | ⟨rfl, _, hnadj'⟩)
    · exact M.arc_asymm hxy hyx
    · exact hnadj' (M.adj_underlyingGraph_of_arc_symm hxy)
    · exact hnadj (M.adj_underlyingGraph_of_arc_symm hyx)
    · exact hne rfl
  disjoint_digon_arc := by
    rintro x y hd (ha | ⟨_, _, hnadj⟩)
    · exact M.disjoint_digon_arc hd ha
    · exact hnadj (M.adj_underlyingGraph_of_digon hd)

/-- Definitional unfolding of `McPherson.explode`. -/
lemma explode_def (M : MixedGraph V) (v : V) :
    (explode M v).digon = M.digon ∧
      ∀ x y, (explode M v).arc x y ↔
        M.arc x y ∨ (x = v ∧ y ≠ v ∧ ¬ M.underlyingGraph.Adj x y) :=
  ⟨rfl, fun _ _ ↦ .rfl⟩

/-- Vertex explosion leaves the undirected edge graph `M.digon` unchanged. -/
@[simp]
theorem explode_digon (M : MixedGraph V) (v : V) : (explode M v).digon = M.digon := rfl

/-- Adjacency in the arc relation after exploding `v`. -/
@[simp, grind =]
theorem explode_arc (M : MixedGraph V) (v x y : V) :
    (explode M v).arc x y ↔ M.arc x y ∨ (x = v ∧ y ≠ v ∧ ¬ M.underlyingGraph.Adj x y) := .rfl

/-- Vertex explosion preserves all existing directed arcs of `M`. -/
theorem explode_arc_le (M : MixedGraph V) (v : V) {x y : V} (h : M.arc x y) :
    (explode M v).arc x y :=
  .inl h

/-- Vertex explosion preserves all existing edges of `M.underlyingGraph`. -/
theorem explode_underlyingGraph_le (M : MixedGraph V) (v : V) :
    M.underlyingGraph ≤ (explode M v).underlyingGraph := by
  intro x y h
  rw [MixedGraph.underlyingGraph_adj] at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl h))

/-- Adjacency in `M.underlyingGraph` after exploding `v`: `v` becomes adjacent to every other
vertex while existing adjacencies are preserved. -/
@[grind =]
theorem explode_underlyingGraph_adj (M : MixedGraph V) (v x y : V) :
    (explode M v).underlyingGraph.Adj x y ↔
      M.underlyingGraph.Adj x y ∨ (x ≠ y ∧ (x = v ∨ y = v)) := by
  rw [MixedGraph.underlyingGraph_adj, explode_digon, explode_arc, explode_arc,
    MixedGraph.underlyingGraph_adj]
  constructor
  · rintro (h | (h | ⟨rfl, hne, _⟩) | (h | ⟨rfl, hne, _⟩))
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr ⟨hne.symm, .inl rfl⟩
    · exact .inl (.inr (.inr h))
    · exact .inr ⟨hne, .inr rfl⟩
  · rintro ((h | h | h) | ⟨hne, rfl | rfl⟩)
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
    · by_cases hu : M.underlyingGraph.Adj x y
      · rw [MixedGraph.underlyingGraph_adj] at hu
        rcases hu with h | h | h
        · exact .inl h
        · exact .inr (.inl (.inl h))
        · exact .inr (.inr (.inl h))
      · exact .inr (.inl (.inr ⟨rfl, hne.symm, hu⟩))
    · by_cases hu : M.underlyingGraph.Adj x y
      · rw [MixedGraph.underlyingGraph_adj] at hu
        rcases hu with h | h | h
        · exact .inl h
        · exact .inr (.inl (.inl h))
        · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨rfl, hne, fun hyx ↦ hu hyx.symm⟩))

/-- Iterated vertex explosion along a list of vertices `vs` from left to right. -/
def explodeList (M : MixedGraph V) (vs : List V) : MixedGraph V := vs.foldl explode M

/-- Definitional unfolding of `McPherson.explodeList`. -/
lemma explodeList_def (M : MixedGraph V) (vs : List V) :
    explodeList M vs = vs.foldl explode M := rfl

/-- Exploding the empty list leaves a mixed graph unchanged. -/
@[simp]
theorem explodeList_nil (M : MixedGraph V) : explodeList M [] = M := rfl

/-- Exploding `v :: vs` explodes `v` first and then explodes `vs`. -/
@[simp]
theorem explodeList_cons (M : MixedGraph V) (v : V) (vs : List V) :
    explodeList M (v :: vs) = explodeList (explode M v) vs := rfl

/-- Exploding a concatenation `vs₁ ++ vs₂` explodes `vs₁` and then `vs₂`. -/
@[simp]
theorem explodeList_append (M : MixedGraph V) (vs₁ vs₂ : List V) :
    explodeList M (vs₁ ++ vs₂) = explodeList (explodeList M vs₁) vs₂ := by
  simp [explodeList_def, List.foldl_append]

/-- Iterated vertex explosion leaves the undirected edge graph `M.digon` unchanged. -/
@[simp]
theorem explodeList_digon (M : MixedGraph V) (vs : List V) :
    (explodeList M vs).digon = M.digon := by
  induction vs generalizing M with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- Iterated vertex explosion preserves all existing directed arcs of `M`. -/
theorem explodeList_arc_le (M : MixedGraph V) (vs : List V) {x y : V} (h : M.arc x y) :
    (explodeList M vs).arc x y := by
  induction vs generalizing M with
  | nil => exact h
  | cons v vs ih => exact ih (explode M v) (explode_arc_le M v h)

/-- Iterated vertex explosion preserves all existing edges of `M.underlyingGraph`. -/
theorem explodeList_underlyingGraph_le (M : MixedGraph V) (vs : List V) :
    M.underlyingGraph ≤ (explodeList M vs).underlyingGraph := by
  induction vs generalizing M with
  | nil => exact le_rfl
  | cons v vs ih => exact (explode_underlyingGraph_le M v).trans (ih (explode M v))

/-- Adjacency in `M.underlyingGraph` after exploding a vertex list `vs`: two distinct vertices are
adjacent iff they were already adjacent in `M.underlyingGraph` or at least one belongs to `vs`. -/
@[grind =]
theorem explodeList_underlyingGraph_adj (M : MixedGraph V) (vs : List V) (x y : V) :
    (explodeList M vs).underlyingGraph.Adj x y ↔
      M.underlyingGraph.Adj x y ∨ (x ≠ y ∧ (x ∈ vs ∨ y ∈ vs)) := by
  induction vs generalizing M with
  | nil => simp
  | cons v vs ih =>
    rw [explodeList_cons, ih, explode_underlyingGraph_adj]
    simp only [List.mem_cons]
    tauto

/-- Decidability of the directed arc relation after exploding one vertex `v`. -/
scoped instance instDecidableRelExplodeArc (M : MixedGraph V) [DecidableEq V]
    [DecidableRel M.digon.Adj] [DecidableRel M.arc] (v : V) :
    DecidableRel (explode M v).arc :=
  fun x y ↦ decidable_of_iff
    (M.arc x y ∨ (x = v ∧ y ≠ v ∧ ¬ M.underlyingGraph.Adj x y))
    (explode_arc M v x y).symm

/-- Decidability of the directed arc relation after exploding a list of vertices `vs`. -/
scoped instance instDecidableRelExplodeListArc (M : MixedGraph V) [DecidableEq V]
    [DecidableRel M.digon.Adj] [DecidableRel M.arc] (vs : List V) :
    DecidableRel (explodeList M vs).arc := by
  induction vs generalizing M with
  | nil => simpa using inferInstanceAs (DecidableRel M.arc)
  | cons v vs ih =>
    rw [explodeList_cons]
    let : DecidableRel (explode M v).digon.Adj := inferInstanceAs (DecidableRel M.digon.Adj)
    exact ih (explode M v)

end Explosion

/-- Every finite mixed graph has a finite vertex-explosion sequence whose underlying simple graph
is complete. -/
theorem exists_explodeList_underlyingGraph_eq_top {V : Type*} [Finite V] (M : MixedGraph V) :
    ∃ n : ℕ, ∃ vs : List V, vs.length = n ∧ (explodeList M vs).underlyingGraph = ⊤ := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, (Finset.univ : Finset V).toList, by simp, ?_⟩
  rw [_root_.SimpleGraph.eq_top_iff_forall_ne_adj]
  intro x _ hne
  exact (explodeList_underlyingGraph_adj M _ x _).mpr (.inr ⟨hne, .inl (by simp)⟩)

/-- The McPherson number `Υ(M)` of a finite mixed graph `M`: the minimum number of iterative
vertex explosions required to make `M.underlyingGraph` complete. -/
noncomputable def mcPhersonNum {V : Type*} [Fintype V] (M : MixedGraph V) : ℕ := by
  classical exact Nat.find (exists_explodeList_underlyingGraph_eq_top M)

/-- Definitional unfolding of `McPherson.mcPhersonNum`. -/
lemma mcPhersonNum_def {V : Type*} [Fintype V] (M : MixedGraph V) :
    mcPhersonNum M =
      by classical exact Nat.find (exists_explodeList_underlyingGraph_eq_top M) := rfl

/-- A greedy minimum-degree explosion sequence from a finite mixed graph `M`: stops at `[]` iff
`M.underlyingGraph = ⊤`, and otherwise repeatedly explodes a vertex of minimum degree in
`M.underlyingGraph` (measured by `(M.underlyingGraph.neighborSet v).ncard`). -/
inductive IsGreedyExplosionSeq {V : Type*} [Finite V] : MixedGraph V → List V → Prop
  | nil {M : MixedGraph V} (h : M.underlyingGraph = ⊤) : IsGreedyExplosionSeq M []
  | cons {M : MixedGraph V} {v : V} {vs : List V} (hne : M.underlyingGraph ≠ ⊤)
      (hmin : ∀ w : V,
        (M.underlyingGraph.neighborSet v).ncard ≤ (M.underlyingGraph.neighborSet w).ncard)
      (hrest : IsGreedyExplosionSeq (explode M v) vs) :
      IsGreedyExplosionSeq M (v :: vs)

/-- A non-redundant vertex-explosion sequence from `M`: stops at `[]` iff `M.underlyingGraph = ⊤`,
and otherwise each step explodes a non-universal vertex (`∃ w ≠ v, ¬ M.underlyingGraph.Adj v w`).
-/
inductive IsNonRedundantExplosionSeq {V : Type*} : MixedGraph V → List V → Prop
  | nil {M : MixedGraph V} (h : M.underlyingGraph = ⊤) : IsNonRedundantExplosionSeq M []
  | cons {M : MixedGraph V} {v : V} {vs : List V}
      (hnonuniv : ∃ w : V, w ≠ v ∧ ¬ M.underlyingGraph.Adj v w)
      (hrest : IsNonRedundantExplosionSeq (explode M v) vs) :
      IsNonRedundantExplosionSeq M (v :: vs)

/-- An inverse-greedy (maximum-degree non-universal) explosion sequence from a finite mixed graph
`M`: stops at `[]` iff `M.underlyingGraph = ⊤`, and otherwise repeatedly explodes a non-universal
vertex of maximum degree among all non-universal vertices. -/
inductive IsInverseGreedyExplosionSeq {V : Type*} [Finite V] : MixedGraph V → List V → Prop
  | nil {M : MixedGraph V} (h : M.underlyingGraph = ⊤) : IsInverseGreedyExplosionSeq M []
  | cons {M : MixedGraph V} {v : V} {vs : List V}
      (hnonuniv : ∃ z : V, z ≠ v ∧ ¬ M.underlyingGraph.Adj v z)
      (hmax : ∀ w : V, (∃ z : V, z ≠ w ∧ ¬ M.underlyingGraph.Adj w z) →
        (M.underlyingGraph.neighborSet w).ncard ≤ (M.underlyingGraph.neighborSet v).ncard)
      (hrest : IsInverseGreedyExplosionSeq (explode M v) vs) :
      IsInverseGreedyExplosionSeq M (v :: vs)

end McPherson

namespace SimpleGraph
open _root_.SimpleGraph

section McPhersonDefs

/-- The McPherson number `Υ(G)` of a finite simple graph `G`. -/
noncomputable def mcPhersonNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  McPherson.mcPhersonNum (MixedGraph.ofSimpleGraph G)

/-- Definitional unfolding of `SimpleGraph.mcPhersonNum`. -/
lemma mcPhersonNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    mcPhersonNum G = McPherson.mcPhersonNum (MixedGraph.ofSimpleGraph G) := rfl

/-- A directed graph `D` is a McPherson graph of a finite simple graph `G` (`main.tex` line 174)
if `D` is the directed arc subgraph obtained from a minimal vertex-explosion sequence completing
`G`. -/
def IsMcPhersonDigraph {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Digraph V) : Prop :=
  ∃ vs : List V, vs.length = mcPhersonNum G ∧
    (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ ∧
    D = ⟨(McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).arc⟩

/-- Definitional unfolding of `SimpleGraph.IsMcPhersonDigraph`. -/
lemma isMcPhersonDigraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Digraph V) :
    IsMcPhersonDigraph G D =
      (∃ vs : List V, vs.length = mcPhersonNum G ∧
        (McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).underlyingGraph = ⊤ ∧
        D = ⟨(McPherson.explodeList (MixedGraph.ofSimpleGraph G) vs).arc⟩) := rfl

/-- A greedy minimum-degree explosion sequence from a finite simple graph `G`. -/
def IsGreedyExplosionSeq {V : Type*} [Finite V] (G : SimpleGraph V) (vs : List V) : Prop :=
  McPherson.IsGreedyExplosionSeq (MixedGraph.ofSimpleGraph G) vs

/-- Definitional unfolding of `SimpleGraph.IsGreedyExplosionSeq`. -/
lemma isGreedyExplosionSeq_def {V : Type*} [Finite V] (G : SimpleGraph V) (vs : List V) :
    IsGreedyExplosionSeq G vs =
      McPherson.IsGreedyExplosionSeq (MixedGraph.ofSimpleGraph G) vs := rfl

/-- A non-redundant vertex-explosion sequence from a simple graph `G`. -/
def IsNonRedundantExplosionSeq {V : Type*} (G : SimpleGraph V) (vs : List V) : Prop :=
  McPherson.IsNonRedundantExplosionSeq (MixedGraph.ofSimpleGraph G) vs

/-- Definitional unfolding of `SimpleGraph.IsNonRedundantExplosionSeq`. -/
lemma isNonRedundantExplosionSeq_def {V : Type*} (G : SimpleGraph V) (vs : List V) :
    IsNonRedundantExplosionSeq G vs =
      McPherson.IsNonRedundantExplosionSeq (MixedGraph.ofSimpleGraph G) vs := rfl

/-- The maximum McPherson number `Υ*(G)`: the largest length of a non-redundant vertex-explosion
sequence completing a finite simple graph `G`. -/
noncomputable def maxMcPhersonNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k ↦ ∃ vs : List V, IsNonRedundantExplosionSeq G vs ∧ vs.length = k) (Fintype.card V)

/-- Definitional unfolding of `SimpleGraph.maxMcPhersonNum`. -/
lemma maxMcPhersonNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxMcPhersonNum G = by
      classical
      exact Nat.findGreatest
        (fun k ↦ ∃ vs : List V, IsNonRedundantExplosionSeq G vs ∧ vs.length = k)
        (Fintype.card V) := rfl

/-- The McPherson discrepancy `Υ_d(G) := Υ*(G) - Υ(G)` of a finite simple graph `G`. -/
noncomputable def mcPhersonDiscrepancy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  maxMcPhersonNum G - mcPhersonNum G

/-- Definitional unfolding of `SimpleGraph.mcPhersonDiscrepancy`. -/
lemma mcPhersonDiscrepancy_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    mcPhersonDiscrepancy G = maxMcPhersonNum G - mcPhersonNum G := rfl

/-- A finite simple graph `G` is McPherson stable if `Υ_d(G) = 0` (equivalently
`Υ*(G) = Υ(G)`). -/
def IsMcPhersonStable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  mcPhersonDiscrepancy G = 0

/-- Definitional unfolding of `SimpleGraph.IsMcPhersonStable`. -/
lemma isMcPhersonStable_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsMcPhersonStable G = (mcPhersonDiscrepancy G = 0) := rfl

/-- An inverse-greedy (maximum-degree non-universal) explosion sequence from a finite simple graph
`G`. -/
def IsInverseGreedyExplosionSeq {V : Type*} [Finite V] (G : SimpleGraph V) (vs : List V) :
    Prop :=
  McPherson.IsInverseGreedyExplosionSeq (MixedGraph.ofSimpleGraph G) vs

/-- Definitional unfolding of `SimpleGraph.IsInverseGreedyExplosionSeq`. -/
lemma isInverseGreedyExplosionSeq_def {V : Type*} [Finite V] (G : SimpleGraph V) (vs : List V) :
    IsInverseGreedyExplosionSeq G vs =
      McPherson.IsInverseGreedyExplosionSeq (MixedGraph.ofSimpleGraph G) vs := rfl

end McPhersonDefs

end SimpleGraph

namespace Digraph
open _root_.Digraph

/-- The McPherson number `Υ(D)` of a finite digraph `D` via its canonical mixed-graph embedding. -/
noncomputable def mcPhersonNum {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  McPherson.mcPhersonNum (MixedGraph.ofLooplessDigraph D.loopless (isLoopless_loopless D))

/-- Definitional unfolding of `Digraph.mcPhersonNum`. -/
lemma mcPhersonNum_def {V : Type*} [Fintype V] (D : Digraph V) :
    mcPhersonNum D =
      McPherson.mcPhersonNum
        (MixedGraph.ofLooplessDigraph D.loopless (isLoopless_loopless D)) := rfl

end Digraph

end Papers.arxiv_1410_8637
