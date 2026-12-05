module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan, "Sequential
   edge-coloring on the subset of vertices of almost regular graphs", arXiv:1401.0836v1,
   https://arxiv.org/abs/1401.0836v1. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Definitions for Sequential Edge-Colorings and Edge-Chromatic Sums

This module defines the basic combinatorial concepts from Petrosyan's note (`arXiv:1401.0836v1`,
Section 1) on top of Mathlib's `SimpleGraph`, `SimpleGraph.EdgeLabeling`, and
`SimpleGraph.IsBipartiteWith`, together with `PaperLib`'s `SimpleGraph.IsProperEdgeColoring`
and `SimpleGraph.EdgeLabeling.incidentColorSet`.

## Main declarations

- `Papers.arxiv_1401_0836.IsBiregularBipartite`: predicate that a locally finite simple graph
  admits a vertex bipartition `(X, Y)` whose degrees are constant `a` on `X` and constant `b` on
  `Y`.
- `Papers.arxiv_1401_0836.IsSequentialEdgeColoring`: predicate that `C : G.EdgeLabeling ℕ` is a
  proper edge coloring using colors `1, …, t` such that every vertex `v ∈ R` has incident color
  set `Set.Icc 1 (G.degree v)`.
- `Papers.arxiv_1401_0836.edgeColoringSum`, `Papers.arxiv_1401_0836.edgeChromaticSum`: the
  color sum `Σ'(G, C)` of an edge coloring and the edge-chromatic sum `Σ'(G)` minimized over all
  proper positive-integer edge colorings (`ℕ`-valued labelings with `1 ≤ C e`), together with
  attainment, upper bound, and double-counting lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.0836v1`), Section 1 (lines
43--66): `(a,b)`-biregular bipartite graphs, proper edge-colorings with positive integer colors,
`Σ'(G, α)`, `Σ'(G)`, and `R`-sequential `t`-colorings.
-/

public section

open Finset

namespace Papers.arxiv_1401_0836

/-! ### Biregular bipartite graphs -/

section Biregular

variable {V : Type*}

/-- A locally finite simple graph `G` is `(a, b)`-biregular bipartite if there exists a bipartition
`(X, Y)` covering `V` such that every vertex in `X` has degree `a` and every vertex in `Y` has
degree `b`. -/
def IsBiregularBipartite (G : SimpleGraph V) [G.LocallyFinite] (a b : ℕ) : Prop :=
  ∃ X Y : Set V,
    G.IsBipartiteWith X Y ∧
    X ∪ Y = Set.univ ∧
    (∀ x ∈ X, G.degree x = a) ∧
    (∀ y ∈ Y, G.degree y = b)

/-- Definitional expansion of `IsBiregularBipartite`. -/
lemma isBiregularBipartite_def (G : SimpleGraph V) [G.LocallyFinite] (a b : ℕ) :
    IsBiregularBipartite G a b =
      (∃ X Y : Set V,
        G.IsBipartiteWith X Y ∧
        X ∪ Y = Set.univ ∧
        (∀ x ∈ X, G.degree x = a) ∧
        (∀ y ∈ Y, G.degree y = b)) := by
  rfl

@[simp, grind =]
theorem isBiregularBipartite_iff {G : SimpleGraph V} [G.LocallyFinite] {a b : ℕ} :
    IsBiregularBipartite G a b ↔
      ∃ X Y : Set V,
        G.IsBipartiteWith X Y ∧
        X ∪ Y = Set.univ ∧
        (∀ x ∈ X, G.degree x = a) ∧
        (∀ y ∈ Y, G.degree y = b) := by
  rw [isBiregularBipartite_def]

/-- Symmetry of `(a, b)`-biregularity with respect to swapping the two parts. -/
theorem IsBiregularBipartite.symm {G : SimpleGraph V} [G.LocallyFinite] {a b : ℕ}
    (h : IsBiregularBipartite G a b) : IsBiregularBipartite G b a := by
  rw [isBiregularBipartite_iff] at h ⊢
  obtain ⟨X, Y, hXY, huniv, hX, hY⟩ := h
  exact ⟨Y, X, hXY.symm, Set.union_comm X Y ▸ huniv, hY, hX⟩

/-- Every `(a, b)`-biregular bipartite graph is bipartite. -/
theorem IsBiregularBipartite.isBipartite {G : SimpleGraph V} [G.LocallyFinite] {a b : ℕ}
    (h : IsBiregularBipartite G a b) : G.IsBipartite := by
  rw [isBiregularBipartite_iff] at h
  obtain ⟨X, Y, hXY, _⟩ := h
  exact hXY.isBipartite

end Biregular

/-! ### `R`-sequential `t`-colorings -/

section SequentialColoring

variable {V : Type*}

/-- A proper edge coloring `C : G.EdgeLabeling ℕ` is an **`R`-sequential `t`-coloring** of `G`
if its global color range is `{1, …, t}` and the colors on the edges incident to every vertex
`v ∈ R` are `{1, …, G.degree v}`. -/
def IsSequentialEdgeColoring (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (R : Set V)
    (C : G.EdgeLabeling ℕ) : Prop :=
  G.IsProperEdgeColoring C ∧
    Set.range C = Set.Icc 1 t ∧
    ∀ v ∈ R, C.incidentColorSet v = Set.Icc 1 (G.degree v)

/-- Definitional expansion of `IsSequentialEdgeColoring`. -/
lemma isSequentialEdgeColoring_def (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (R : Set V)
    (C : G.EdgeLabeling ℕ) :
    IsSequentialEdgeColoring G t R C =
      (G.IsProperEdgeColoring C ∧
        Set.range C = Set.Icc 1 t ∧
        ∀ v ∈ R, C.incidentColorSet v = Set.Icc 1 (G.degree v)) := by
  rfl

@[simp, grind =]
theorem isSequentialEdgeColoring_iff {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ} {R : Set V}
    {C : G.EdgeLabeling ℕ} :
    IsSequentialEdgeColoring G t R C ↔
      G.IsProperEdgeColoring C ∧
        Set.range C = Set.Icc 1 t ∧
        ∀ v ∈ R, C.incidentColorSet v = Set.Icc 1 (G.degree v) := by
  rw [isSequentialEdgeColoring_def]

/-- An `R`-sequential `t`-coloring is a proper edge coloring. -/
theorem IsSequentialEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} [G.LocallyFinite]
    {t : ℕ} {R : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C) :
    G.IsProperEdgeColoring C :=
  (isSequentialEdgeColoring_iff.mp hC).1

/-- An `R`-sequential `t`-coloring uses the exact color set `Set.Icc 1 t`. -/
theorem IsSequentialEdgeColoring.range_eq {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ}
    {R : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C) :
    Set.range C = Set.Icc 1 t :=
  (isSequentialEdgeColoring_iff.mp hC).2.1

/-- Every edge receives a color `≥ 1` under an `R`-sequential `t`-coloring. -/
theorem IsSequentialEdgeColoring.one_le_apply {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ}
    {R : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C) (e : G.edgeSet) :
    1 ≤ C e :=
  (hC.range_eq ▸ Set.mem_range_self e).1

/-- Every edge receives a color `≤ t` under an `R`-sequential `t`-coloring. -/
theorem IsSequentialEdgeColoring.apply_le {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ}
    {R : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C) (e : G.edgeSet) :
    C e ≤ t :=
  (hC.range_eq ▸ Set.mem_range_self e).2

/-- At any vertex `v ∈ R`, the incident color set equals `Set.Icc 1 (G.degree v)`. -/
theorem IsSequentialEdgeColoring.incidentColorSet_eq {G : SimpleGraph V} [G.LocallyFinite]
    {t : ℕ} {R : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C)
    {v : V} (hv : v ∈ R) :
    C.incidentColorSet v = Set.Icc 1 (G.degree v) :=
  (isSequentialEdgeColoring_iff.mp hC).2.2 v hv

/-- Shrinking the sequential vertex subset `R' ⊆ R` preserves `IsSequentialEdgeColoring`. -/
theorem IsSequentialEdgeColoring.mono_set {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ}
    {R R' : Set V} {C : G.EdgeLabeling ℕ} (hC : IsSequentialEdgeColoring G t R C)
    (hsub : R' ⊆ R) : IsSequentialEdgeColoring G t R' C :=
  isSequentialEdgeColoring_iff.mpr
    ⟨hC.isProperEdgeColoring, hC.range_eq, fun _ hv ↦ hC.incidentColorSet_eq (hsub hv)⟩

/-- Every `Set.univ`-sequential `t`-coloring is a normalized interval `t`-coloring. -/
theorem IsSequentialEdgeColoring.isNormalizedIntervalEdgeColoring_of_univ {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : IsSequentialEdgeColoring G t Set.univ C) :
    G.IsNormalizedIntervalEdgeColoring t C := by
  refine ⟨hC.isProperEdgeColoring, ?_, ?_⟩
  · rw [hC.range_eq]
    ext c
    simp only [Set.mem_Icc, Set.mem_Ico]
    omega
  · intro v
    rw [hC.incidentColorSet_eq (Set.mem_univ v)]
    exact Set.ordConnected_Icc

end SequentialColoring

/-! ### Edge-coloring sum and edge-chromatic sum -/

section ChromaticSum

variable {V : Type*}

/-- Sum `Σ'(G, C)` of colors assigned to all edges of a finite graph `G` by an edge labeling
`C : G.EdgeLabeling ℕ`. -/
noncomputable def edgeColoringSum [Finite V] (G : SimpleGraph V) (C : G.EdgeLabeling ℕ) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  ∑ e : G.edgeSet, C e

/-- Definitional expansion of `edgeColoringSum`. -/
lemma edgeColoringSum_def [Finite V] (G : SimpleGraph V) (C : G.EdgeLabeling ℕ)
    [Fintype G.edgeSet] :
    edgeColoringSum G C = ∑ e : G.edgeSet, C e := by
  rw [edgeColoringSum]
  congr!

/-- The **edge-chromatic sum** `Σ'(G)` of a finite graph `G`, defined as the minimum of
`edgeColoringSum G C` over all proper positive-integer edge colorings `C : G.EdgeLabeling ℕ`
satisfying `1 ≤ C e` on every edge `e`. -/
noncomputable def edgeChromaticSum [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | ∃ C : G.EdgeLabeling ℕ,
    G.IsProperEdgeColoring C ∧ (∀ e : G.edgeSet, 1 ≤ C e) ∧ edgeColoringSum G C = s}

/-- Definitional expansion of `edgeChromaticSum`. -/
lemma edgeChromaticSum_def [Finite V] (G : SimpleGraph V) :
    edgeChromaticSum G =
      sInf {s : ℕ | ∃ C : G.EdgeLabeling ℕ,
        G.IsProperEdgeColoring C ∧ (∀ e : G.edgeSet, 1 ≤ C e) ∧ edgeColoringSum G C = s} := by
  rfl

/-- Every finite graph admits a proper positive-integer edge coloring (injectively coloring each
edge by `1, …, |E(G)|`), so the candidate set in `edgeChromaticSum` is nonempty. -/
theorem exists_isProperEdgeColoring_one_le [Finite V] (G : SimpleGraph V) :
    ∃ C : G.EdgeLabeling ℕ, G.IsProperEdgeColoring C ∧ ∀ e : G.edgeSet, 1 ≤ C e := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let eqv := Fintype.equivFin G.edgeSet
  refine ⟨fun e ↦ (eqv e).val + 1, ?_, fun _ ↦ Nat.le_add_left 1 _⟩
  intro e₁ e₂ hadj heq
  have hne : e₁ ≠ e₂ := G.lineGraph.ne_of_adj hadj
  exact hne (eqv.injective (Fin.ext (Nat.add_right_cancel heq)))

/-- For any proper positive-integer edge coloring `C`, `edgeChromaticSum G ≤ edgeColoringSum G C`.
-/
theorem edgeChromaticSum_le_edgeColoringSum [Finite V] {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} (hprop : G.IsProperEdgeColoring C)
    (hpos : ∀ e : G.edgeSet, 1 ≤ C e) :
    edgeChromaticSum G ≤ edgeColoringSum G C := by
  rw [edgeChromaticSum_def]
  exact Nat.sInf_le ⟨C, hprop, hpos, rfl⟩

/-- An `R`-sequential `t`-coloring is a valid witness for the upper bound on `edgeChromaticSum`. -/
theorem edgeChromaticSum_le_of_isSequentialEdgeColoring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {R : Set V} {C : G.EdgeLabeling ℕ}
    (hC : IsSequentialEdgeColoring G t R C) :
    edgeChromaticSum G ≤ edgeColoringSum G C :=
  edgeChromaticSum_le_edgeColoringSum hC.isProperEdgeColoring hC.one_le_apply

/-- Every finite graph attains its edge-chromatic sum at some proper positive-integer edge
coloring. -/
theorem exists_edgeChromaticSum_eq [Finite V] (G : SimpleGraph V) :
    ∃ C : G.EdgeLabeling ℕ,
      G.IsProperEdgeColoring C ∧
      (∀ e : G.edgeSet, 1 ≤ C e) ∧
      edgeColoringSum G C = edgeChromaticSum G := by
  obtain ⟨C₀, hprop₀, hpos₀⟩ := exists_isProperEdgeColoring_one_le G
  rw [edgeChromaticSum_def]
  exact Nat.sInf_mem
    (s := {s : ℕ | ∃ C : G.EdgeLabeling ℕ,
      G.IsProperEdgeColoring C ∧ (∀ e : G.edgeSet, 1 ≤ C e) ∧ edgeColoringSum G C = s})
    ⟨edgeColoringSum G C₀, C₀, hprop₀, hpos₀, rfl⟩

/-- On the edgeless graph `⊥`, the edge-chromatic sum vanishes. -/
@[simp]
theorem edgeChromaticSum_bot [Finite V] : edgeChromaticSum (⊥ : SimpleGraph V) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  let C : (⊥ : SimpleGraph V).EdgeLabeling ℕ := fun e ↦ False.elim (by simpa using e.2)
  have hsum : edgeColoringSum (⊥ : SimpleGraph V) C = 0 := by
    classical
    let _ : Fintype (⊥ : SimpleGraph V).edgeSet := Fintype.ofFinite _
    rw [edgeColoringSum_def]
    refine Finset.sum_eq_zero fun e _ ↦ False.elim (by simpa using e.2)
  have hle := edgeChromaticSum_le_edgeColoringSum (SimpleGraph.isProperEdgeColoring_bot C)
    (fun e ↦ False.elim (by simpa using e.2))
  simpa [hsum] using hle

/-- Double-counting edge colors via vertices: under any edge labeling `C`, twice
`edgeColoringSum G C` equals the vertex-wise sum of incident edge colors. -/
theorem two_mul_edgeColoringSum_eq_sum_neighborFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.EdgeLabeling ℕ) :
    2 * edgeColoringSum G C =
      ∑ v : V, ∑ w ∈ (G.neighborFinset v).attach,
        C.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeColoringSum_def]
  have h_dart_edge : ∑ d : G.Dart, C ⟨d.edge, d.edge_mem⟩ = 2 * ∑ e : G.edgeSet, C e := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset G.edgeSet))
      (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (fun _ _ ↦ Finset.mem_univ _) (fun d ↦ C ⟨d.edge, d.edge_mem⟩)
    rw [← hfib]
    have hmul : 2 * ∑ e : G.edgeSet, (C e : ℕ) = ∑ e : G.edgeSet, 2 * (C e : ℕ) :=
      Finset.mul_sum _ _ _
    rw [hmul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
            (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e), C ⟨d.edge, d.edge_mem⟩ =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦
            (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e), C e :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilter :
        Finset.univ.filter (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e) =
          Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.1) := by
      ext d
      simp [Subtype.ext_iff]
    rw [hfilter]
    exact G.dart_edge_fiber_card e.1 e.2
  have h_dart_fst :
      ∑ d : G.Dart, C ⟨d.edge, d.edge_mem⟩ =
        ∑ v : V, ∑ w ∈ (G.neighborFinset v).attach,
          C.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset V)) (g := fun d : G.Dart ↦ d.fst)
      (fun _ _ ↦ Finset.mem_univ _) (fun d ↦ C ⟨d.edge, d.edge_mem⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.sum_bij
      (fun d hd ↦ ⟨d.snd, (G.mem_neighborFinset v d.snd).mpr
        ((Finset.mem_filter.mp hd).2 ▸ d.adj)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ h
      have hfst : d₁.fst = d₂.fst :=
        (Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm
      have hsnd : d₁.snd = d₂.snd := congrArg Subtype.val h
      ext <;> assumption
    · intro w _
      refine ⟨⟨(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      ext1; rfl
    · intro d hd
      rcases d with ⟨⟨u, w⟩, hadj⟩
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hd
      rfl
  exact h_dart_edge.symm.trans h_dart_fst

/-- Under a proper edge coloring `C` of a finite graph `G`, twice `edgeColoringSum G C` equals
the vertex-wise sum of the incident color sets. -/
theorem two_mul_edgeColoringSum_eq_sum_incidentColorSet [Fintype V] {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} (hC : G.IsProperEdgeColoring C) :
    2 * edgeColoringSum G C =
      ∑ v : V, ∑ c ∈ (C.finite_incidentColorSet_of_finite v).toFinset, c := by
  classical
  rw [two_mul_edgeColoringSum_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_bij
    (fun w _ ↦ C.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2)) ?_ ?_ ?_ ?_
  · intro w _
    rw [Set.Finite.mem_toFinset]
    exact C.mem_incidentColorSet_of_adj ((G.mem_neighborFinset v w.1).mp w.2)
  · intro w₁ _ w₂ _ h
    ext1
    exact SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hC v w₁.1 w₂.1
      ((G.mem_neighborFinset v w₁.1).mp w₁.2)
      ((G.mem_neighborFinset v w₂.1).mp w₂.2) h
  · intro c hc
    rw [Set.Finite.mem_toFinset, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    exact ⟨⟨w, (G.mem_neighborFinset v w).mpr hw⟩, Finset.mem_attach _ _, rfl⟩
  · intro _ _
    rfl

end ChromaticSum

end Papers.arxiv_1401_0836
