module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_3263.MainTheorem
public import Papers.arxiv_1406_3263.GraphDirectedGeneral

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment

/-!
# Algorithmic Graph-Directed Presentation and Dimension Formulas for Univoque Sets

This module formalizes the constructive reduction from any block-avoidance subshift of finite type
$\mathrm{blockAvoidSet}\,L\,F \subseteq \mathrm{uniqueCodingSet}\,r\,a$ (and in particular from
$\widetilde{U} = \mathrm{blockAvoidSet}\,L\,F$) to a graph-directed self-similar set $K^*$,
yielding algorithmic Hausdorff dimension formulas for `simProj r a '' blockAvoidSet L F` and
`univoqueSet r a`, proved under standard Lean axioms:
1. **Unpruned and sink-pruned $(L - 1)$-block SFT directed graph**: `sftRawVertices`, `sftRawEdges`,
   `sftPruneStep`, `sftEssentialVertices`, `SFTVertex`, and `sftGraphEdges`. Proves explicitly
   that iterating `sftPruneStep` $m^{L - 1}$ times from `sftRawVertices` stabilizes at
   `sftEssentialVertices`, which is the largest sink-free subset of `sftRawVertices`.
2. **Shift space $X_G$ and block-avoidance identification**: `sftGraphShiftSet`,
   `blockAvoidSet_eq_sftGraphShiftSet`, and `uniqueCodingSet_eq_sftGraphShiftSet`.
3. **Vertex compact sets $K_u$, convex hulls $J_u$, separation, and $U = K^*$**: `sftCodingPiece`,
   `sftHullPiece`, `isCompact_sftCodingPiece`, `nonempty_sftCodingPiece`,
   `sftHullPiece_eq_Icc_endpoints`, `disjoint_sftHullPiece`, `sftEdgeRatio`, `sftEdgeTrans`,
   `iUnion_gdEdgeMap_sftHullPiece_subset`, `pairwise_disjoint_gdEdgeMap_sftHullPiece`,
   `isGraphDirectedConstruction_sft`, `sftCodingPiece_eq_biUnion`, `sftCodingPiece_eq_gdVertexSet`,
   `image_simProj_blockAvoidSet_eq_gdAttractor`, and `univoqueSet_eq_gdAttractor`.
4. **Master Hausdorff dimension formulas**:
   `dimH_image_simProj_blockAvoidSet_of_isStronglyConnected`,
   `dimH_image_simProj_blockAvoidSet_eq_sup_scc`,
   `dimH_image_simProj_blockAvoidSet_homogeneous`, their specializations to `univoqueSet r a`,
   and end-to-end dimension theorems from endpoint escape and closedness of $U$.

## Main declarations

- `Papers.arxiv_1406_3263.sftRawVertices`, `Papers.arxiv_1406_3263.sftRawEdges`,
  `Papers.arxiv_1406_3263.sftPruneStep`, `Papers.arxiv_1406_3263.sftEssentialVertices`,
  `Papers.arxiv_1406_3263.SFTVertex`, `Papers.arxiv_1406_3263.sftGraphEdges`,
  `Papers.arxiv_1406_3263.iterate_sftPruneStep_eq_sftEssentialVertices`:
  $(L - 1)$-block directed graph construction and finite-step sink pruning.
- `Papers.arxiv_1406_3263.sftGraphShiftSet`,
  `Papers.arxiv_1406_3263.blockAvoidSet_eq_sftGraphShiftSet`,
  `Papers.arxiv_1406_3263.uniqueCodingSet_eq_sftGraphShiftSet`:
  equivalence $\mathrm{blockAvoidSet}\,L\,F = X_G$ and $\widetilde{U} = X_G$.
- `Papers.arxiv_1406_3263.sftCodingPiece`, `Papers.arxiv_1406_3263.sftHullPiece`,
  `Papers.arxiv_1406_3263.disjoint_sftHullPiece`,
  `Papers.arxiv_1406_3263.isGraphDirectedConstruction_sft`,
  `Papers.arxiv_1406_3263.sftCodingPiece_eq_biUnion`,
  `Papers.arxiv_1406_3263.image_simProj_blockAvoidSet_eq_gdAttractor`,
  `Papers.arxiv_1406_3263.univoqueSet_eq_gdAttractor`:
  strong separation, graph-directed construction axioms, and identification of the attractor.
- `Papers.arxiv_1406_3263.dimH_univoqueSet_eq_sup_scc`,
  `Papers.arxiv_1406_3263.dimH_univoqueSet_homogeneous`,
  `Papers.arxiv_1406_3263.exists_blockAvoid_dimH_univoqueSet_of_switch_endpoints`,
  `Papers.arxiv_1406_3263.exists_blockAvoid_dimH_univoqueSet_of_isClosed`:
  algorithmic Hausdorff dimension formulas for `univoqueSet r a`.

## Source correspondence

Corresponds to Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar
sets*, `arXiv:1406.3263v2` (Section 5.2, lines 471–549):
- $(L - 1)$-block directed graph and sink pruning (lines 476–487): `sftRawVertices`,
  `sftRawEdges`, `sftPruneStep`, `sftEssentialVertices`,
  `iterate_sftPruneStep_eq_sftEssentialVertices`, `SFTVertex`, `sftGraphEdges`.
- Subshift presentation $X_G$ and Theorem 5.4 (`\label{LM theorem}`, lines 489–500):
  `sftGraphShiftSet`, `blockAvoidSet_eq_sftGraphShiftSet`, `uniqueCodingSet_eq_sftGraphShiftSet`.
- Pieces $K_u$, convex hulls $J_u$, and Lemma 5.5 (`\label{part 1 lemma}`, lines 504–521):
  `sftCodingPiece`, `sftHullPiece`, `disjoint_sftHullPiece`.
- Similitudes $f_{u,v}$, Lemma 5.6 (`\label{part 2 lemma}`, lines 523–536): `sftEdgeRatio`,
  `sftEdgeTrans`, `iUnion_gdEdgeMap_sftHullPiece_subset`,
  `pairwise_disjoint_gdEdgeMap_sftHullPiece`, `isGraphDirectedConstruction_sft`.
- Lemma 5.7 (`\label{Graph}`, lines 537–549): `sftCodingPiece_eq_biUnion`,
  `sftCodingPiece_eq_gdVertexSet`, `image_simProj_blockAvoidSet_eq_gdAttractor`,
  `univoqueSet_eq_gdAttractor`, and dimension formulas.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### 1. Unpruned & sink-pruned $(L - 1)$-block SFT directed graph -/

section SFTDirectedGraph

variable {m : ℕ}

/-- Extend a length-$(L - 1)$ block `u : Fin (L - 1) → Fin m` by a trailing digit `d : Fin m`
to form a length-$L$ block `Fin L → Fin m` (for `L ≥ 1`). -/
def sftExtendBlock {L : ℕ} (u : Fin (L - 1) → Fin m) (d : Fin m) : Fin L → Fin m :=
  fun i ↦ if h : i.1 < L - 1 then u ⟨i.1, h⟩ else d

lemma sftExtendBlock_def {L : ℕ} (u : Fin (L - 1) → Fin m) (d : Fin m) :
    sftExtendBlock u d = fun i ↦ if h : i.1 < L - 1 then u ⟨i.1, h⟩ else d := rfl

@[simp, grind =]
lemma sftExtendBlock_castSucc {L : ℕ} (u : Fin (L - 1) → Fin m) (d : Fin m) (i : Fin (L - 1)) :
    sftExtendBlock u d ⟨i.1, by omega⟩ = u i := by
  simp [sftExtendBlock, i.isLt]

@[simp, grind =]
lemma sftExtendBlock_last {L : ℕ} (hL : 1 ≤ L) (u : Fin (L - 1) → Fin m) (d : Fin m) :
    sftExtendBlock u d ⟨L - 1, by omega⟩ = d := by
  simp [sftExtendBlock]

/-- Unpruned $(L - 1)$-block vertices: all `(L - 1)`-blocks `(a₁, ..., a_{L-1})` extensible by at
least one trailing symbol `a_L` outside `F`. -/
def sftRawVertices (L : ℕ) (F : Set (Fin L → Fin m)) : Set (Fin (L - 1) → Fin m) :=
  {u : Fin (L - 1) → Fin m | ∃ d : Fin m, sftExtendBlock u d ∉ F}

lemma sftRawVertices_def (L : ℕ) (F : Set (Fin L → Fin m)) :
    sftRawVertices L F = {u : Fin (L - 1) → Fin m | ∃ d : Fin m, sftExtendBlock u d ∉ F} := rfl

@[simp, grind =]
lemma mem_sftRawVertices_iff {L : ℕ} {F : Set (Fin L → Fin m)} {u : Fin (L - 1) → Fin m} :
    u ∈ sftRawVertices L F ↔ ∃ d : Fin m, sftExtendBlock u d ∉ F := Iff.rfl

/-- Unpruned directed edge relation between `(L - 1)`-blocks: `(u, v) ∈ sftRawEdges L F` holds
when `u, v ∈ sftRawVertices L F`, their `(L - 2)` overlap matches (`u (i + 1) = v i`), and
appending the last digit of `v` to `u` yields an allowed length-`L` block outside `F`. -/
def sftRawEdges (L : ℕ) (F : Set (Fin L → Fin m)) :
    Set ((Fin (L - 1) → Fin m) × (Fin (L - 1) → Fin m)) :=
  {p | p.1 ∈ sftRawVertices L F ∧ p.2 ∈ sftRawVertices L F ∧
    (∀ i : Fin (L - 2), p.1 ⟨i.1 + 1, by omega⟩ = p.2 ⟨i.1, by omega⟩) ∧
    (∀ hL : 2 ≤ L, sftExtendBlock p.1 (p.2 ⟨L - 2, by omega⟩) ∉ F)}

lemma sftRawEdges_def (L : ℕ) (F : Set (Fin L → Fin m)) :
    sftRawEdges L F =
      {p | p.1 ∈ sftRawVertices L F ∧ p.2 ∈ sftRawVertices L F ∧
        (∀ i : Fin (L - 2), p.1 ⟨i.1 + 1, by omega⟩ = p.2 ⟨i.1, by omega⟩) ∧
        (∀ hL : 2 ≤ L, sftExtendBlock p.1 (p.2 ⟨L - 2, by omega⟩) ∉ F)} := rfl

@[simp, grind =]
lemma mem_sftRawEdges_iff {L : ℕ} {F : Set (Fin L → Fin m)} {u v : Fin (L - 1) → Fin m} :
    (u, v) ∈ sftRawEdges L F ↔
      u ∈ sftRawVertices L F ∧ v ∈ sftRawVertices L F ∧
        (∀ i : Fin (L - 2), u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩) ∧
        (∀ hL : 2 ≤ L, sftExtendBlock u (v ⟨L - 2, by omega⟩) ∉ F) := Iff.rfl

/-- One step of iterative sink removal: keeps those vertices in `S` that have at least one
outgoing edge in `sftRawEdges L F` ending inside `S`. -/
def sftPruneStep (L : ℕ) (F : Set (Fin L → Fin m)) (S : Set (Fin (L - 1) → Fin m)) :
    Set (Fin (L - 1) → Fin m) :=
  {u ∈ S | ∃ v ∈ S, (u, v) ∈ sftRawEdges L F}

lemma sftPruneStep_def (L : ℕ) (F : Set (Fin L → Fin m)) (S : Set (Fin (L - 1) → Fin m)) :
    sftPruneStep L F S = {u ∈ S | ∃ v ∈ S, (u, v) ∈ sftRawEdges L F} := rfl

@[simp, grind =]
lemma mem_sftPruneStep_iff {L : ℕ} {F : Set (Fin L → Fin m)}
    {S : Set (Fin (L - 1) → Fin m)} {u : Fin (L - 1) → Fin m} :
    u ∈ sftPruneStep L F S ↔ u ∈ S ∧ ∃ v ∈ S, (u, v) ∈ sftRawEdges L F := Iff.rfl

/-- The essential `(L - 1)`-block vertices: those blocks that occur as the length-`(L - 1)` prefix
of at least one infinite sequence avoiding `F`. -/
def sftEssentialVertices (L : ℕ) (F : Set (Fin L → Fin m)) : Set (Fin (L - 1) → Fin m) :=
  {u | ∃ d ∈ blockAvoidSet L F, ∀ i : Fin (L - 1), d i.1 = u i}

lemma sftEssentialVertices_def (L : ℕ) (F : Set (Fin L → Fin m)) :
    sftEssentialVertices L F = {u | ∃ d ∈ blockAvoidSet L F, ∀ i : Fin (L - 1), d i.1 = u i} := rfl

@[simp, grind =]
lemma mem_sftEssentialVertices_iff {L : ℕ} {F : Set (Fin L → Fin m)}
    {u : Fin (L - 1) → Fin m} :
    u ∈ sftEssentialVertices L F ↔
      ∃ d ∈ blockAvoidSet L F, ∀ i : Fin (L - 1), d i.1 = u i := Iff.rfl

private lemma sftExtendBlock_prefix_eq {L : ℕ} (hL : 1 ≤ L) (d : ℕ → Fin m) (k : ℕ) :
    (fun i : Fin L ↦ d (k + i.1)) =
      sftExtendBlock (fun i : Fin (L - 1) ↦ d (k + i.1)) (d (k + (L - 1))) := by
  funext ⟨i, hi⟩
  dsimp only [sftExtendBlock]
  split_ifs with hlt
  · rfl
  · have heq : i = L - 1 := by omega
    subst heq; rfl

private lemma sftExtendBlock_zero_eq {L : ℕ} (hL : 1 ≤ L) {d : ℕ → Fin m}
    {u : Fin (L - 1) → Fin m} (hu : ∀ i : Fin (L - 1), d i.1 = u i) :
    (fun i : Fin L ↦ d i.1) = sftExtendBlock u (d (L - 1)) := by
  funext ⟨i, hi⟩
  dsimp only [sftExtendBlock]
  split_ifs with hlt
  · exact hu ⟨i, hlt⟩
  · have heq : i = L - 1 := by omega
    subst heq; rfl

/-- Every essential vertex belongs to `sftRawVertices L F`. -/
theorem sftEssentialVertices_subset_sftRawVertices {L : ℕ} (hL : 1 ≤ L)
    (F : Set (Fin L → Fin m)) :
    sftEssentialVertices L F ⊆ sftRawVertices L F := by
  intro u ⟨d, hd, hu⟩
  refine ⟨d (L - 1), ?_⟩
  rw [← sftExtendBlock_zero_eq hL hu]
  simpa using hd 0

private lemma sftPruneStep_mono {L : ℕ} {F : Set (Fin L → Fin m)}
    {S₁ S₂ : Set (Fin (L - 1) → Fin m)} (h : S₁ ⊆ S₂) :
    sftPruneStep L F S₁ ⊆ sftPruneStep L F S₂ := fun _ ⟨hu, v, hv, he⟩ ↦
  ⟨h hu, v, h hv, he⟩

private lemma sftPruneStep_subset {L : ℕ} (F : Set (Fin L → Fin m))
    (S : Set (Fin (L - 1) → Fin m)) :
    sftPruneStep L F S ⊆ S := fun _ hu ↦ hu.1

private lemma sftEssentialVertices_subset_sftPruneStep {L : ℕ} (hL : 2 ≤ L)
    (F : Set (Fin L → Fin m)) :
    sftEssentialVertices L F ⊆ sftPruneStep L F (sftEssentialVertices L F) := by
  intro u ⟨d, hd, hu⟩
  have h1 : 1 ≤ L := by omega
  let v : Fin (L - 1) → Fin m := fun i ↦ d (i.1 + 1)
  have hd_shift : Dynamics.seqShift d ∈ blockAvoidSet L F := mapsTo_seqShift_blockAvoidSet F hd
  have hv_ess : v ∈ sftEssentialVertices L F := ⟨Dynamics.seqShift d, hd_shift, fun i ↦ by
    simp [v, Dynamics.seqShift_apply]⟩
  refine ⟨⟨d, hd, hu⟩, v, hv_ess,
    sftEssentialVertices_subset_sftRawVertices h1 F ⟨d, hd, hu⟩,
    sftEssentialVertices_subset_sftRawVertices h1 F hv_ess,
    fun i ↦ ?_, fun _ ↦ ?_⟩
  · dsimp only [v]
    rw [hu ⟨i.1 + 1, by omega⟩]
  · have hblk : sftExtendBlock u (v ⟨L - 2, by omega⟩) = fun i : Fin L ↦ d i.1 := by
      funext ⟨i, hi⟩
      dsimp only [sftExtendBlock, v]
      split_ifs with hlt
      · exact (hu ⟨i, hlt⟩).symm
      · have heq : i = L - 1 := by omega
        subst heq
        congr 1; omega
    rw [hblk]
    simpa using hd 0

private lemma sftEssentialVertices_subset_iterate_sftPruneStep {L : ℕ} (hL : 2 ≤ L)
    (F : Set (Fin L → Fin m)) :
    ∀ k : ℕ, sftEssentialVertices L F ⊆ (sftPruneStep L F)^[k] (sftRawVertices L F)
  | 0 => sftEssentialVertices_subset_sftRawVertices (by omega) F
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (sftEssentialVertices_subset_sftPruneStep hL F).trans
      (sftPruneStep_mono (sftEssentialVertices_subset_iterate_sftPruneStep hL F k))

private lemma iterate_sftPruneStep_antitone {L : ℕ} (F : Set (Fin L → Fin m))
    (S : Set (Fin (L - 1) → Fin m)) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (sftPruneStep L F)^[k₂] S ⊆ (sftPruneStep L F)^[k₁] S := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact (sftPruneStep_subset F _).trans ih

/-- Any sink-free subset `S ⊆ sftRawVertices L F` is contained in `sftEssentialVertices L F`
(provided `2 ≤ L`). -/
theorem subset_sftEssentialVertices_of_no_sinks {L : ℕ} (hL : 2 ≤ L)
    (F : Set (Fin L → Fin m)) {S : Set (Fin (L - 1) → Fin m)}
    (hno_sink : ∀ u ∈ S, ∃ v ∈ S, (u, v) ∈ sftRawEdges L F) :
    S ⊆ sftEssentialVertices L F := by
  intro u hu
  have hno_sub : ∀ v : ↥S, ∃ w : ↥S, (v.1, w.1) ∈ sftRawEdges L F := fun v ↦ by
    obtain ⟨w, hw, he⟩ := hno_sink v.1 v.2
    exact ⟨⟨w, hw⟩, he⟩
  choose next hnext_edge using hno_sub
  let seqV : ℕ → ↥S := fun n ↦ next^[n] ⟨u, hu⟩
  let d : ℕ → Fin m := fun n ↦ (seqV n).1 ⟨0, by omega⟩
  have hcoord : ∀ (k : ℕ) (i : Fin (L - 1)), d (k + i.1) = (seqV k).1 i := by
    intro k i
    obtain ⟨j, hj⟩ := i
    induction j generalizing k with
    | zero =>
      simp only [Nat.add_zero, d]
    | succ j ih =>
      have hj1 : j < L - 1 := by omega
      have hj2 : j < L - 2 := by omega
      have hed := hnext_edge (seqV k)
      have hov := hed.2.2.1 ⟨j, hj2⟩
      have hsucc_seq : seqV (k + 1) = next (seqV k) := by
        dsimp only [seqV]
        rw [Function.iterate_succ_apply']
      have heq_idx : k + (j + 1) = (k + 1) + j := by omega
      rw [heq_idx, ih (k + 1) hj1, hsucc_seq]
      exact hov.symm
  have hd_avoid : d ∈ blockAvoidSet L F := by
    intro k
    have hed := hnext_edge (seqV k)
    have hnotF := hed.2.2.2 hL
    have hblk : (fun i : Fin L ↦ d (k + i.1)) =
        sftExtendBlock (seqV k).1 ((next (seqV k)).1 ⟨L - 2, by omega⟩) := by
      funext ⟨i, hi⟩
      dsimp only [sftExtendBlock]
      split_ifs with hlt
      · exact hcoord k ⟨i, hlt⟩
      · have heq : i = L - 1 := by omega
        subst heq
        have heq_idx : k + (L - 1) = (k + 1) + (L - 2) := by omega
        rw [heq_idx, hcoord (k + 1) ⟨L - 2, by omega⟩]
        dsimp only [seqV]
        rw [Function.iterate_succ_apply']
    simpa [hblk] using hnotF
  refine ⟨d, hd_avoid, fun i ↦ ?_⟩
  simpa [seqV] using hcoord 0 i

private lemma iterate_sftPruneStep_stabilizes {L : ℕ} (F : Set (Fin L → Fin m)) :
    ∃ k ≤ m ^ (L - 1),
      sftPruneStep L F ((sftPruneStep L F)^[k] (sftRawVertices L F)) =
        (sftPruneStep L F)^[k] (sftRawVertices L F) := by
  classical
  let N : ℕ := m ^ (L - 1)
  have hcard_univ : Fintype.card (Fin (L - 1) → Fin m) = N := by
    simp [N]
  let f : ℕ → Finset (Fin (L - 1) → Fin m) :=
    fun k ↦ @Set.toFinset _ ((sftPruneStep L F)^[k] (sftRawVertices L F)) (Fintype.ofFinite _)
  by_contra hno
  push Not at hno
  have hstrict : ∀ k ≤ N, (f (k + 1)).card < (f k).card := fun k hk ↦ by
    have hsub : f (k + 1) ⊂ f k := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ hno k hk ?_⟩
      · simp only [f, Set.mem_toFinset] at hx ⊢
        rw [Function.iterate_succ_apply'] at hx
        exact sftPruneStep_subset F _ hx
      · ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [f, Set.mem_toFinset, Function.iterate_succ_apply'] at hx
        exact hx
    exact Finset.card_lt_card hsub
  have hdrop : ∀ k ≤ N + 1, (f k).card + k ≤ (f 0).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := by omega
      have h1 := hstrict k hk_le
      have h2 := ih (by omega)
      omega
  have hN1 := hdrop (N + 1) le_rfl
  have hf0 : (f 0).card ≤ N := by
    rw [← hcard_univ]
    exact Finset.card_le_univ _
  omega

/-- Finite-step sink pruning stabilization (line 486): iterating `sftPruneStep L F` $m^{L-1}$
times from `sftRawVertices L F` yields `sftEssentialVertices L F` (for $L \ge 2$). -/
theorem iterate_sftPruneStep_eq_sftEssentialVertices {L : ℕ} (hL : 2 ≤ L)
    (F : Set (Fin L → Fin m)) :
    (sftPruneStep L F)^[m ^ (L - 1)] (sftRawVertices L F) = sftEssentialVertices L F := by
  obtain ⟨k, hk_le, hfix⟩ := iterate_sftPruneStep_stabilizes F
  have hstab : ∀ j : ℕ,
      (sftPruneStep L F)^[k + j] (sftRawVertices L F) =
        (sftPruneStep L F)^[k] (sftRawVertices L F) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih, hfix]
  have hN_eq : (sftPruneStep L F)^[m ^ (L - 1)] (sftRawVertices L F) =
      (sftPruneStep L F)^[k] (sftRawVertices L F) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk_le
    rw [hj]
    exact hstab j
  rw [hN_eq]
  refine Subset.antisymm ?_ (sftEssentialVertices_subset_iterate_sftPruneStep hL F k)
  refine subset_sftEssentialVertices_of_no_sinks hL F fun u hu ↦ ?_
  rw [← hfix] at hu
  exact hu.2

/-- The pruned vertex type `SFTVertex L F` consisting of all essential `(L - 1)`-blocks. -/
abbrev SFTVertex {m : ℕ} (L : ℕ) (F : Set (Fin L → Fin m)) : Type :=
  ↥(sftEssentialVertices L F)

/-- Noncomputable finite-type instance for `SFTVertex L F` via `Fintype.ofFinite`. -/
noncomputable instance instFintypeSFTVertex {L : ℕ} (F : Set (Fin L → Fin m)) :
    Fintype (SFTVertex L F) :=
  Fintype.ofFinite (SFTVertex L F)

/-- Induced directed edge set on `SFTVertex L F`. -/
def sftGraphEdges (L : ℕ) (F : Set (Fin L → Fin m)) :
    Set (SFTVertex L F × SFTVertex L F) :=
  {p | (p.1.1, p.2.1) ∈ sftRawEdges L F}

lemma sftGraphEdges_def (L : ℕ) (F : Set (Fin L → Fin m)) :
    sftGraphEdges L F = {p | (p.1.1, p.2.1) ∈ sftRawEdges L F} := rfl

@[simp, grind =]
lemma mem_sftGraphEdges_iff {L : ℕ} {F : Set (Fin L → Fin m)} {u v : SFTVertex L F} :
    (u, v) ∈ sftGraphEdges L F ↔ (u.1, v.1) ∈ sftRawEdges L F := Iff.rfl

/-- Characterization of directed edges `(u, v) ∈ sftGraphEdges L F` when `2 ≤ L`: overlap of the
trailing `L - 2` digits of `u` with the leading `L - 2` digits of `v`, plus admissibility of the
combined length-`L` block outside `F`. -/
theorem mem_sftGraphEdges_iff_of_two_le {L : ℕ} (hL : 2 ≤ L) {F : Set (Fin L → Fin m)}
    {u v : SFTVertex L F} :
    (u, v) ∈ sftGraphEdges L F ↔
      (∀ i : Fin (L - 2), u.1 ⟨i.1 + 1, by omega⟩ = v.1 ⟨i.1, by omega⟩) ∧
        sftExtendBlock u.1 (v.1 ⟨L - 2, by omega⟩) ∉ F := by
  have h1 : 1 ≤ L := by omega
  rw [mem_sftGraphEdges_iff, mem_sftRawEdges_iff]
  constructor
  · rintro ⟨_, _, hov, hF⟩
    exact ⟨hov, hF hL⟩
  · rintro ⟨hov, hF⟩
    exact ⟨sftEssentialVertices_subset_sftRawVertices h1 F u.2,
      sftEssentialVertices_subset_sftRawVertices h1 F v.2, hov, fun _ ↦ hF⟩

/-- Every vertex in `SFTVertex L F` has at least one outgoing edge in `sftGraphEdges L F`
(when `2 ≤ L`). -/
theorem exists_outgoing_sftGraphEdges {L : ℕ} (hL : 2 ≤ L) (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) :
    ∃ v : SFTVertex L F, (u, v) ∈ sftGraphEdges L F := by
  obtain ⟨_, v_raw, hv_mem, huv⟩ := sftEssentialVertices_subset_sftPruneStep hL F u.2
  exact ⟨⟨v_raw, hv_mem⟩, huv⟩

/-- Nonemptiness of `SFTVertex L F` is equivalent to nonemptiness of `blockAvoidSet L F`. -/
theorem nonempty_sftVertex_iff {L : ℕ} (F : Set (Fin L → Fin m)) :
    Nonempty (SFTVertex L F) ↔ (blockAvoidSet L F).Nonempty := by
  constructor
  · rintro ⟨⟨_, d, hd, _⟩⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨⟨fun i ↦ d i.1, d, hd, fun _ ↦ rfl⟩⟩

end SFTDirectedGraph

/-! ### 2. Shift space $X_G$ and Lind–Marcus equivalence (Theorem 5.4) -/

section ShiftSpaceEquivalence

variable {m : ℕ}

/-- The vertex-projected shift space $X_G \subseteq \mathbb{N} \to \mathrm{Fin}\,m$ of first
coordinates of infinite paths in `(SFTVertex L F, sftGraphEdges L F)` (for `L ≥ 2`). -/
def sftGraphShiftSet (L : ℕ) (F : Set (Fin L → Fin m)) (hL : 2 ≤ L) : Set (ℕ → Fin m) :=
  {y : ℕ → Fin m | ∃ γ : ℕ → SFTVertex L F,
    IsGDPath (sftGraphEdges L F) γ ∧ ∀ n : ℕ, y n = (γ n).1 ⟨0, by omega⟩}

lemma sftGraphShiftSet_def (L : ℕ) (F : Set (Fin L → Fin m)) (hL : 2 ≤ L) :
    sftGraphShiftSet L F hL =
      {y : ℕ → Fin m | ∃ γ : ℕ → SFTVertex L F,
        IsGDPath (sftGraphEdges L F) γ ∧ ∀ n : ℕ, y n = (γ n).1 ⟨0, by omega⟩} := rfl

@[simp, grind =]
lemma mem_sftGraphShiftSet_iff {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    {y : ℕ → Fin m} :
    y ∈ sftGraphShiftSet L F hL ↔
      ∃ γ : ℕ → SFTVertex L F,
        IsGDPath (sftGraphEdges L F) γ ∧ ∀ n : ℕ, y n = (γ n).1 ⟨0, by omega⟩ := Iff.rfl

/-- Lind–Marcus edge-shift block-avoidance identity: for $L \ge 2$ and any forbidden set
$F \subseteq \mathrm{Fin}\,L \to \mathrm{Fin}\,m$, `blockAvoidSet L F = sftGraphShiftSet L F hL`. -/
theorem blockAvoidSet_eq_sftGraphShiftSet {L : ℕ} (hL : 2 ≤ L) (F : Set (Fin L → Fin m)) :
    blockAvoidSet L F = sftGraphShiftSet L F hL := by
  have h1 : 1 ≤ L := by omega
  ext y
  rw [mem_sftGraphShiftSet_iff]
  constructor
  · intro hy
    have hv : ∀ n : ℕ, (fun i : Fin (L - 1) ↦ y (n + i.1)) ∈ sftEssentialVertices L F :=
      fun n ↦ ⟨Dynamics.seqShift^[n] y,
        (mapsTo_seqShift_blockAvoidSet F).iterate n hy,
        fun i ↦ by simp [Dynamics.seqShift_iterate, Nat.add_comm]⟩
    let γ : ℕ → SFTVertex L F := fun n ↦ ⟨fun i ↦ y (n + i.1), hv n⟩
    refine ⟨γ, fun n ↦ ?_, fun n ↦ by simp [γ]⟩
    rw [mem_sftGraphEdges_iff_of_two_le hL]
    refine ⟨fun i ↦ by dsimp [γ]; congr 1; omega, ?_⟩
    have hblk : sftExtendBlock (γ n).1 ((γ (n + 1)).1 ⟨L - 2, by omega⟩) =
        fun i : Fin L ↦ y (n + i.1) := by
      funext ⟨i, hi⟩
      dsimp only [sftExtendBlock, γ]
      split_ifs with hlt
      · rfl
      · have heq : i = L - 1 := by omega
        subst heq; congr 1; omega
    simpa [hblk] using hy n
  · rintro ⟨γ, hγ, hy_eq⟩ k
    have hcoord : ∀ (n : ℕ) (i : Fin (L - 1)), y (n + i.1) = (γ n).1 i := by
      intro n i
      obtain ⟨j, hj⟩ := i
      induction j generalizing n with
      | zero => exact hy_eq n
      | succ j ih =>
        have hj1 : j < L - 1 := by omega
        have hj2 : j < L - 2 := by omega
        have hed := (mem_sftGraphEdges_iff_of_two_le hL).mp (hγ n)
        have hov := hed.1 ⟨j, hj2⟩
        have heq_idx : n + (j + 1) = (n + 1) + j := by omega
        rw [heq_idx, ih (n + 1) hj1]
        exact hov.symm
    have hed := (mem_sftGraphEdges_iff_of_two_le hL).mp (hγ k)
    have hblk : (fun i : Fin L ↦ y (k + i.1)) =
        sftExtendBlock (γ k).1 ((γ (k + 1)).1 ⟨L - 2, by omega⟩) := by
      funext ⟨i, hi⟩
      dsimp only [sftExtendBlock]
      split_ifs with hlt
      · exact hcoord k ⟨i, hlt⟩
      · have heq : i = L - 1 := by omega
        subst heq
        have heq_idx : k + (L - 1) = (k + 1) + (L - 2) := by omega
        rw [heq_idx, hcoord (k + 1) ⟨L - 2, by omega⟩]
    simpa [hblk] using hed.2

/-- Specialization to $\widetilde{U}$ when `uniqueCodingSet r a = blockAvoidSet L F`. -/
theorem uniqueCodingSet_eq_sftGraphShiftSet {r a : Fin m → ℝ} {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F) :
    uniqueCodingSet r a = sftGraphShiftSet L F hL :=
  hU.trans (blockAvoidSet_eq_sftGraphShiftSet hL F)

end ShiftSpaceEquivalence

/-! ### 3. Pieces $K_u$, convex hulls $J_u$, and strong separation (Lemmas 5.5–5.7) -/

section GraphDirectedEmbedding

variable {m : ℕ}

/-- The vertex subset $K_u$ consisting of projections of sequences in `blockAvoidSet L F`
starting with the $(L - 1)$-block `u`. -/
def sftCodingPiece (r a : Fin m → ℝ) {L : ℕ} (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) : Set ℝ :=
  {x : ℝ | ∃ d ∈ blockAvoidSet L F, (∀ i : Fin (L - 1), d i.1 = u.1 i) ∧ simProj r a d = x}

lemma sftCodingPiece_def (r a : Fin m → ℝ) {L : ℕ} (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) :
    sftCodingPiece r a F u =
      {x : ℝ | ∃ d ∈ blockAvoidSet L F, (∀ i : Fin (L - 1), d i.1 = u.1 i) ∧ simProj r a d = x} :=
  rfl

@[simp, grind =]
lemma mem_sftCodingPiece_iff {r a : Fin m → ℝ} {L : ℕ} {F : Set (Fin L → Fin m)}
    {u : SFTVertex L F} {x : ℝ} :
    x ∈ sftCodingPiece r a F u ↔
      ∃ d ∈ blockAvoidSet L F, (∀ i : Fin (L - 1), d i.1 = u.1 i) ∧ simProj r a d = x :=
  Iff.rfl

/-- When `uniqueCodingSet r a = blockAvoidSet L F`, `sftCodingPiece r a F u` is the set of
univoque points whose unique coding begins with `u`. -/
theorem sftCodingPiece_eq_unique {r a : Fin m → ℝ} {L : ℕ} {F : Set (Fin L → Fin m)}
    (hU : uniqueCodingSet r a = blockAvoidSet L F) (u : SFTVertex L F) :
    sftCodingPiece r a F u =
      {x : ℝ | ∃ d ∈ uniqueCodingSet r a, (∀ i : Fin (L - 1), d i.1 = u.1 i) ∧ simProj r a d = x} :=
  by simp [sftCodingPiece_def, hU]

/-- The union of `sftCodingPiece r a F u` over all `u : SFTVertex L F` equals
`simProj r a '' blockAvoidSet L F`. -/
theorem iUnion_sftCodingPiece_eq (r a : Fin m → ℝ) {L : ℕ} (F : Set (Fin L → Fin m)) :
    (⋃ u : SFTVertex L F, sftCodingPiece r a F u) = simProj r a '' blockAvoidSet L F := by
  ext x
  simp only [mem_iUnion, mem_sftCodingPiece_iff, mem_image]
  constructor
  · rintro ⟨u, d, hd, _, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨fun i ↦ d i.1, d, hd, fun _ ↦ rfl⟩, d, hd, fun _ ↦ rfl, rfl⟩

/-- When `uniqueCodingSet r a = blockAvoidSet L F`, the union of `sftCodingPiece r a F u` over
all `u : SFTVertex L F` equals `univoqueSet r a`. -/
theorem iUnion_sftCodingPiece_eq_univoqueSet {r a : Fin m → ℝ} {L : ℕ}
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F) :
    (⋃ u : SFTVertex L F, sftCodingPiece r a F u) = univoqueSet r a := by
  rw [iUnion_sftCodingPiece_eq, ← hU, image_simProj_uniqueCodingSet]

/-- The convex hull $J_u = \mathrm{conv}(K_u)$ associated with vertex `u : SFTVertex L F`. -/
def sftHullPiece (r a : Fin m → ℝ) {L : ℕ} (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) : Set ℝ :=
  convexHull ℝ (sftCodingPiece r a F u)

lemma sftHullPiece_def (r a : Fin m → ℝ) {L : ℕ} (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) :
    sftHullPiece r a F u = convexHull ℝ (sftCodingPiece r a F u) := rfl

section PieceProperties

/-- Every `sftCodingPiece r a F u` is nonempty. -/
theorem nonempty_sftCodingPiece {r a : Fin m → ℝ} {L : ℕ} (F : Set (Fin L → Fin m))
    (u : SFTVertex L F) :
    (sftCodingPiece r a F u).Nonempty := by
  obtain ⟨d, hd, hu⟩ := u.2
  exact ⟨simProj r a d, d, hd, hu, rfl⟩

/-- Every `sftCodingPiece r a F u` is compact when $0 < r_j < 1$. -/
theorem isCompact_sftCodingPiece [NeZero m] {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) {L : ℕ} (F : Set (Fin L → Fin m)) (u : SFTVertex L F) :
    IsCompact (sftCodingPiece r a F u) := by
  let S : Set (ℕ → Fin m) := blockAvoidSet L F ∩ {d : ℕ → Fin m | ∀ i : Fin (L - 1), d i.1 = u.1 i}
  have hS_closed : IsClosed S := by
    refine (isClosed_blockAvoidSet L F).inter ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i.1) continuous_const
  have hS_comp : IsCompact S := hS_closed.isCompact
  have himg : sftCodingPiece r a F u = simProj r a '' S := by
    ext x
    simp [S, sftCodingPiece_def, and_assoc]
  rw [himg]
  exact hS_comp.image (continuous_simProj hr0 hr1)

/-- Each convex hull $J_u = \mathrm{conv}(K_u)$ is a bounded closed interval $[c_u, d_u]$ whose
endpoints $c_u, d_u$ belong to $K_u$. -/
theorem sftHullPiece_eq_Icc_endpoints [NeZero m] {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) {L : ℕ} (F : Set (Fin L → Fin m)) (u : SFTVertex L F) :
    ∃ c d : ℝ, c ≤ d ∧ c ∈ sftCodingPiece r a F u ∧ d ∈ sftCodingPiece r a F u ∧
      sftHullPiece r a F u = Set.Icc c d := by
  have hcomp := isCompact_sftCodingPiece (a := a) hr0 hr1 F u
  have hne := nonempty_sftCodingPiece (r := r) (a := a) F u
  obtain ⟨c, hc_mem, hc_min⟩ := hcomp.exists_isLeast hne
  obtain ⟨d, hd_mem, hd_max⟩ := hcomp.exists_isGreatest hne
  have hcd : c ≤ d := hc_min hd_mem
  refine ⟨c, d, hcd, hc_mem, hd_mem, ?_⟩
  rw [sftHullPiece_def]
  apply Subset.antisymm
  · refine convexHull_min (fun x hx ↦ ⟨hc_min hx, hd_max hx⟩) (convex_Icc c d)
  · rw [← segment_eq_Icc hcd]
    exact segment_subset_convexHull hc_mem hd_mem

private lemma exists_first_diff_fin {k : ℕ} {u v : Fin k → Fin m} (hne : u ≠ v) :
    ∃ i : Fin k, (∀ j : Fin k, j.1 < i.1 → u j = v j) ∧ u i ≠ v i := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < k, u ⟨n, hn⟩ ≠ v ⟨n, hn⟩ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ hall i.1 i.2)
  let N := Nat.find hex
  obtain ⟨hN_lt, hN_ne⟩ := Nat.find_spec hex
  refine ⟨⟨N, hN_lt⟩, fun ⟨j, hj_lt⟩ hlt ↦ ?_, hN_ne⟩
  by_contra hne_j
  exact Nat.find_min hex hlt ⟨hj_lt, hne_j⟩

private lemma invWordMap_prefix_eq_of_eq {w₁ w₂ : List (Fin m)} {n : ℕ}
    (h1 : n ≤ w₁.length) (h2 : n ≤ w₂.length) (heq : ∀ i < n, w₁[i]? = w₂[i]?) :
    w₁.take n = w₂.take n := by
  refine List.ext_getElem (by simp [h1, h2]) fun i hi1 hi2 ↦ ?_
  have hi_n : i < n := by simpa [List.length_take, h1] using hi1
  have hget := heq i hi_n
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.some.injEq] at hget
  simpa [List.getElem_take] using hget

/-- Lemma 5.5: when `attractorSet r a = Set.Icc c d` and
`blockAvoidSet L F ⊆ uniqueCodingSet r a`, distinct essential vertices $u \ne v$ have disjoint
convex hulls $J_u \cap J_v = \emptyset$. -/
theorem disjoint_sftHullPiece [NeZero m] {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ}
    (_hL : 2 ≤ L) {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    Pairwise fun u v : SFTVertex L F ↦ Disjoint (sftHullPiece r a F u) (sftHullPiece r a F v) := by
  intro u v huv
  obtain ⟨c_u, d_u, _, hcu_mem, hdu_mem, hJu⟩ :=
    sftHullPiece_eq_Icc_endpoints (a := a) hr0 hr1 F u
  obtain ⟨c_v, d_v, _, hcv_mem, hdv_mem, hJv⟩ :=
    sftHullPiece_eq_Icc_endpoints (a := a) hr0 hr1 F v
  rw [hJu, hJv, Set.disjoint_left]
  intro x hxu hxv
  have hnot_eq : ∀ {y : ℝ} {w₁ w₂ : SFTVertex L F},
      y ∈ sftCodingPiece r a F w₁ → y ∈ sftCodingPiece r a F w₂ → w₁ = w₂ := by
    intro y w₁ w₂ ⟨d₁, hd₁, hu₁, hy₁⟩ ⟨d₂, hd₂, hu₂, hy₂⟩
    have hd₂_uniq : d₂ ∈ uniqueCodingSet r a := hsub hd₂
    have hd₁_eq_d₂ : d₁ = d₂ := (mem_uniqueCodingSet_iff.mp hd₂_uniq) d₁ (hy₁.trans hy₂.symm)
    ext i
    rw [← hu₁ i, ← hu₂ i, hd₁_eq_d₂]
  have hhelper : ∀ {p q : SFTVertex L F} {c_p d_p x_q : ℝ},
      p ≠ q → c_p < x_q → x_q < d_p →
      c_p ∈ sftCodingPiece r a F p → d_p ∈ sftCodingPiece r a F p →
      x_q ∈ sftCodingPiece r a F q → False := by
    intro p q c_p d_p x_q hpq hcx hxd hcp hdp hxq
    obtain ⟨dc, _, huc, rfl⟩ := hcp
    obtain ⟨dd, _, hud, rfl⟩ := hdp
    obtain ⟨dx, hdx_avoid, hux, rfl⟩ := hxq
    have hxU : simProj r a dx ∈ univoqueSet r a := hsub hdx_avoid
    have hprefix_mem : ∀ {y : ℕ → Fin m} {w : SFTVertex L F},
        (∀ i : Fin (L - 1), y i.1 = w.1 i) →
        invWordMap r a (List.ofFn w.1) (simProj r a y) ∈ Set.Icc c d := by
      intro y w hyw
      have hres : Dynamics.seqRestrict y (L - 1) = List.ofFn w.1 := by
        refine List.ext_getElem (by simp) fun n hn1 _ ↦ ?_
        have hn_lt : n < L - 1 := by simpa using hn1
        rw [Dynamics.seqRestrict_getElem hn_lt, List.getElem_ofFn]
        exact hyw ⟨n, hn_lt⟩
      rw [← hres, invWordMap_seqRestrict_eq_simProj_seqShift hr0 hr1, ← hK]
      exact simProj_mem_attractorSet r a _
    have hinv_c : invWordMap r a (List.ofFn p.1) (simProj r a dc) ∈ Set.Icc c d :=
      hprefix_mem huc
    have hinv_d : invWordMap r a (List.ofFn p.1) (simProj r a dd) ∈ Set.Icc c d :=
      hprefix_mem hud
    have hmono := strictMono_invWordMap (a := a) hr0 (List.ofFn p.1)
    have hinv_x_Icc : invWordMap r a (List.ofFn p.1) (simProj r a dx) ∈ Set.Icc c d :=
      ⟨hinv_c.1.trans (hmono hcx).le, (hmono hxd).le.trans hinv_d.2⟩
    have hinv_x_q : invWordMap r a (List.ofFn q.1) (simProj r a dx) ∈ Set.Icc c d :=
      hprefix_mem hux
    have hpq_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    obtain ⟨k₀, hlt_eq, hk₀_ne⟩ := exists_first_diff_fin hpq_val
    have htake_p := invWordMap_take_mem_of_mem hr0 hr1 hK hinv_x_Icc (k₀.1 + 1)
    have htake_q := invWordMap_take_mem_of_mem hr0 hr1 hK hinv_x_q (k₀.1 + 1)
    have htake_eq : (List.ofFn p.1).take k₀.1 = (List.ofFn q.1).take k₀.1 :=
      invWordMap_prefix_eq_of_eq (by simp) (by simp) fun i hi ↦ by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
          List.getElem_ofFn, List.getElem_ofFn, hlt_eq ⟨i, by omega⟩ hi]
    have htake_p_split : (List.ofFn p.1).take (k₀.1 + 1) =
        (List.ofFn p.1).take k₀.1 ++ [p.1 k₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]
      simp
    have htake_q_split : (List.ofFn q.1).take (k₀.1 + 1) =
        (List.ofFn p.1).take k₀.1 ++ [q.1 k₀] := by
      rw [htake_eq, List.take_add_one, List.getElem?_eq_getElem (by simp)]
      simp
    rw [htake_p_split, ← hK] at htake_p
    rw [htake_q_split, ← hK] at htake_q
    exact not_mem_univoqueSet_of_invWordMap_mem hr0 hr1 hk₀_ne htake_p htake_q hxU
  rcases eq_or_lt_of_le hxu.1 with rfl | hcu_lt_x
  · rcases eq_or_lt_of_le hxv.1 with heq | hcv_lt_x
    · exact huv (hnot_eq hcu_mem (heq ▸ hcv_mem))
    · rcases eq_or_lt_of_le hxv.2 with rfl | hx_lt_dv
      · exact huv (hnot_eq hcu_mem hdv_mem)
      · exact hhelper huv.symm hcv_lt_x hx_lt_dv hcv_mem hdv_mem hcu_mem
  · rcases eq_or_lt_of_le hxu.2 with rfl | hx_lt_du
    · rcases eq_or_lt_of_le hxv.1 with heq | hcv_lt_x
      · exact huv (hnot_eq hdu_mem (heq ▸ hcv_mem))
      · rcases eq_or_lt_of_le hxv.2 with rfl | hx_lt_dv
        · exact huv (hnot_eq hdu_mem hdv_mem)
        · exact hhelper huv.symm hcv_lt_x hx_lt_dv hcv_mem hdv_mem hdu_mem
    · rcases lt_trichotomy c_v x with hcv_lt | rfl | hx_lt_cv
      · rcases lt_trichotomy x d_v with hx_lt_dv | rfl | hdv_lt
        · rcases lt_trichotomy c_u c_v with hcu_lt_cv | rfl | hcv_lt_cu
          · exact hhelper huv hcu_lt_cv (hcv_lt.trans hx_lt_du) hcu_mem hdu_mem hcv_mem
          · exact huv (hnot_eq hcu_mem hcv_mem)
          · exact hhelper huv.symm hcv_lt_cu (hcu_lt_x.trans hx_lt_dv)
              hcv_mem hdv_mem hcu_mem
        · exact hhelper huv hcu_lt_x hx_lt_du hcu_mem hdu_mem hdv_mem
        · exact (hdv_lt.not_ge hxv.2).elim
      · exact hhelper huv hcu_lt_x hx_lt_du hcu_mem hdu_mem hcv_mem
      · exact (hx_lt_cv.not_ge hxv.1).elim

/-- Edge contraction ratio $r_{u,v} = r_{u_0}$ along an SFT graph edge `(u, v)`. -/
def sftEdgeRatio (r : Fin m → ℝ) {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    (u _v : SFTVertex L F) : ℝ :=
  r (u.1 ⟨0, by omega⟩)

/-- Edge translation $a_{u,v} = a_{u_0}$ along an SFT graph edge `(u, v)`. -/
def sftEdgeTrans (a : Fin m → ℝ) {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    (u _v : SFTVertex L F) : ℝ :=
  a (u.1 ⟨0, by omega⟩)

@[simp, grind =]
lemma sftEdgeRatio_apply (r : Fin m → ℝ) {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    (u v : SFTVertex L F) :
    sftEdgeRatio r hL u v = r (u.1 ⟨0, by omega⟩) := rfl

@[simp, grind =]
lemma sftEdgeTrans_apply (a : Fin m → ℝ) {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    (u v : SFTVertex L F) :
    sftEdgeTrans a hL u v = a (u.1 ⟨0, by omega⟩) := rfl

@[simp, grind =]
lemma gdEdgeMap_sft_apply (r a : Fin m → ℝ) {L : ℕ} {F : Set (Fin L → Fin m)} (hL : 2 ≤ L)
    (u v : SFTVertex L F) (x : ℝ) :
    gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v x =
      simMap r a (u.1 ⟨0, by omega⟩) x := rfl

/-- Forward invariance of the coding pieces $K_u$: for every edge `(u, v) ∈ sftGraphEdges L F`,
$f_{u,v}(K_v) \subseteq K_u$. -/
theorem gdEdgeMap_sftCodingPiece_subset [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {L : ℕ} (hL : 2 ≤ L) (F : Set (Fin L → Fin m)) {u v : SFTVertex L F}
    (huv : (u, v) ∈ sftGraphEdges L F) :
    gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v '' sftCodingPiece r a F v ⊆
      sftCodingPiece r a F u := by
  rintro x ⟨y, ⟨dy, hdy_avoid, hdy_v, rfl⟩, rfl⟩
  let dx : ℕ → Fin m := Dynamics.seqPrepend (u.1 ⟨0, by omega⟩) dy
  have hdx_pref : ∀ i : Fin (L - 1), dx i.1 = u.1 i := fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => rfl
    | succ i =>
      change dy i = u.1 ⟨i + 1, hi⟩
      rw [hdy_v ⟨i, by omega⟩]
      exact (((mem_sftGraphEdges_iff_of_two_le hL).mp huv).1 ⟨i, by omega⟩).symm
  have hdx_avoid : dx ∈ blockAvoidSet L F := fun k ↦ by
    cases k with
    | zero =>
      have hed := ((mem_sftGraphEdges_iff_of_two_le hL).mp huv).2
      have hblk : (fun i : Fin L ↦ dx (0 + i.1)) =
          sftExtendBlock u.1 (v.1 ⟨L - 2, by omega⟩) := by
        funext ⟨i, hi⟩
        dsimp only [sftExtendBlock]
        split_ifs with hlt
        · simpa using hdx_pref ⟨i, hlt⟩
        · have heq : i = L - 1 := by omega
          subst heq
          have hidx : 0 + (L - 1) = (L - 2) + 1 := by omega
          have hval : dx (0 + (L - 1)) = dy (L - 2) := by rw [hidx]; rfl
          rw [hval]
          exact hdy_v ⟨L - 2, by omega⟩
      rw [hblk]
      exact hed
    | succ k =>
      have hblk : (fun i : Fin L ↦ dx (k + 1 + i.1)) = fun i : Fin L ↦ dy (k + i.1) := by
        funext i
        have hidx : k + 1 + i.1 = (k + i.1) + 1 := by omega
        rw [hidx]
        rfl
      rw [hblk]
      exact hdy_avoid k
  refine ⟨dx, hdx_avoid, hdx_pref, ?_⟩
  rw [gdEdgeMap_sft_apply, ← simProj_seqPrepend hr0 hr1]

/-- Lemma 5.6, first assertion: $\bigcup_{(u,v) \in E} f_{u,v}(J_v)
\subseteq J_u$. -/
theorem iUnion_gdEdgeMap_sftHullPiece_subset [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {L : ℕ} (hL : 2 ≤ L) (F : Set (Fin L → Fin m)) (u : SFTVertex L F) :
    (⋃ (v : SFTVertex L F) (_ : (u, v) ∈ sftGraphEdges L F),
      gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v '' sftHullPiece r a F v) ⊆
      sftHullPiece r a F u := by
  refine iUnion₂_subset fun v huv ↦ ?_
  let f : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v
      linear := (r (u.1 ⟨0, by omega⟩)) • LinearMap.id
      map_vadd' := fun p t ↦ by
        simp only [vadd_eq_add, gdEdgeMap_sft_apply, simMap_apply, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul]
        ring }
  have himg_conv : gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v '' sftHullPiece r a F v =
      convexHull ℝ (gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v ''
        sftCodingPiece r a F v) := by
    change f '' convexHull ℝ (sftCodingPiece r a F v) =
      convexHull ℝ (f '' sftCodingPiece r a F v)
    exact AffineMap.image_convexHull f _
  rw [himg_conv]
  exact convexHull_mono (gdEdgeMap_sftCodingPiece_subset hr0 hr1 hL F huv)

/-- Lemma 5.6, second assertion: outgoing edge images
$f_{u,v_1}(J_{v_1})$ and $f_{u,v_2}(J_{v_2})$ for $v_1 \ne v_2$ are disjoint. -/
theorem pairwise_disjoint_gdEdgeMap_sftHullPiece [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a)
    (u : SFTVertex L F) :
    Pairwise fun v₁ v₂ : {v : SFTVertex L F // (u, v) ∈ sftGraphEdges L F} ↦
      Disjoint
        (gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v₁.1 '' sftHullPiece r a F v₁.1)
        (gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v₂.1 '' sftHullPiece r a F v₂.1) := by
  intro v₁ v₂ hv_ne
  have hne : v₁.1 ≠ v₂.1 := fun h ↦ hv_ne (Subtype.ext h)
  have hdisj := disjoint_sftHullPiece hr0 hr1 hK hL hsub hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, hx_eq⟩ := hy₂
  rw [gdEdgeMap_sft_apply, gdEdgeMap_sft_apply, simMap_apply, simMap_apply] at hx_eq
  have hr_ne : r (u.1 ⟨0, by omega⟩) ≠ 0 := (hr0 _).ne'
  have hx₁₂ : x₁ = x₂ := by
    have hmul : r (u.1 ⟨0, by omega⟩) * x₂ = r (u.1 ⟨0, by omega⟩) * x₁ := by linarith
    exact (mul_left_cancel₀ hr_ne hmul).symm
  exact Set.disjoint_left.mp hdisj hx₁ (hx₁₂ ▸ hx₂)

/-- The SFT graph `(SFTVertex L F, sftGraphEdges L F)` together with intervals `sftHullPiece`,
contraction ratios `sftEdgeRatio`, and translations `sftEdgeTrans` satisfies
`IsGraphDirectedConstruction`. -/
theorem isGraphDirectedConstruction_sft [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    IsGraphDirectedConstruction (sftHullPiece r a F) (sftGraphEdges L F)
      (sftEdgeRatio r hL) (sftEdgeTrans a hL) := by
  refine ⟨fun u ↦ ?_, disjoint_sftHullPiece hr0 hr1 hK hL hsub,
    exists_outgoing_sftGraphEdges hL F, fun u _ _ ↦ ⟨hr0 _, hr1 _⟩,
    fun u v huv ↦ (Set.subset_iUnion₂ v huv).trans
      (iUnion_gdEdgeMap_sftHullPiece_subset hr0 hr1 hL F u),
    pairwise_disjoint_gdEdgeMap_sftHullPiece hr0 hr1 hK hL hsub⟩
  obtain ⟨c_u, d_u, hcd_u, _, _, hJu⟩ := sftHullPiece_eq_Icc_endpoints (a := a) hr0 hr1 F u
  exact ⟨c_u, d_u, hcd_u, hJu⟩

/-- Lemma 5.7: the coding pieces satisfy the graph-directed self-similarity
equation $K_u = \bigcup_{(u,v) \in E} f_{u,v}(K_v)$. -/
theorem sftCodingPiece_eq_biUnion [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {L : ℕ} (hL : 2 ≤ L) (F : Set (Fin L → Fin m)) (u : SFTVertex L F) :
    sftCodingPiece r a F u =
      ⋃ (v : SFTVertex L F) (_ : (u, v) ∈ sftGraphEdges L F),
        gdEdgeMap (sftEdgeRatio r hL) (sftEdgeTrans a hL) u v '' sftCodingPiece r a F v := by
  apply Subset.antisymm
  · rintro x ⟨dx, hdx_avoid, hdx_u, rfl⟩
    let dy : ℕ → Fin m := Dynamics.seqShift dx
    have hdy_avoid : dy ∈ blockAvoidSet L F := mapsTo_seqShift_blockAvoidSet F hdx_avoid
    let v_raw : Fin (L - 1) → Fin m := fun i ↦ dy i.1
    have hv_ess : v_raw ∈ sftEssentialVertices L F := ⟨dy, hdy_avoid, fun _ ↦ rfl⟩
    let v : SFTVertex L F := ⟨v_raw, hv_ess⟩
    have huv : (u, v) ∈ sftGraphEdges L F := by
      rw [mem_sftGraphEdges_iff_of_two_le hL]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [v, v_raw, dy]
        rw [← hdx_u ⟨i.1 + 1, by omega⟩]
        simp [Dynamics.seqShift_apply]
      · have hblk : sftExtendBlock u.1 (v.1 ⟨L - 2, by omega⟩) = fun i : Fin L ↦ dx i.1 := by
          funext ⟨i, hi⟩
          dsimp only [sftExtendBlock, v, v_raw, dy]
          split_ifs with hlt
          · exact (hdx_u ⟨i, hlt⟩).symm
          · have heq : i = L - 1 := by omega
            subst heq
            simp [Dynamics.seqShift_apply]; congr 1; omega
        rw [hblk]
        simpa using hdx_avoid 0
    refine Set.mem_iUnion₂.mpr ⟨v, huv, simProj r a dy, ⟨dy, hdy_avoid, fun _ ↦ rfl, rfl⟩, ?_⟩
    rw [gdEdgeMap_sft_apply, ← simProj_seqPrepend hr0 hr1]
    congr 1
    ext n
    cases n with
    | zero => exact congrArg Fin.val (hdx_u ⟨0, by omega⟩).symm
    | succ n => rfl
  · exact iUnion₂_subset fun _ huv ↦ gdEdgeMap_sftCodingPiece_subset hr0 hr1 hL F huv

/-- Identification of the coding pieces $K_u$ with the canonical graph-directed vertex sets
`gdVertexSet`: `sftCodingPiece r a F = gdVertexSet (sftGraphEdges L F) ...`. -/
theorem sftCodingPiece_eq_gdVertexSet [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    sftCodingPiece r a F =
      gdVertexSet (sftGraphEdges L F) (sftEdgeRatio r hL) (sftEdgeTrans a hL) := by
  refine eq_gdVertexSet_of_eq_biUnion (isGraphDirectedConstruction_sft hr0 hr1 hK hL hsub)
    (fun u ↦ ⟨isCompact_sftCodingPiece hr0 hr1 F u, nonempty_sftCodingPiece F u⟩)
    (sftCodingPiece_eq_biUnion hr0 hr1 hL F)

/-- Identification of `simProj r a '' blockAvoidSet L F` with the graph-directed attractor $K^*$. -/
theorem image_simProj_blockAvoidSet_eq_gdAttractor [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    simProj r a '' blockAvoidSet L F =
      gdAttractor (sftGraphEdges L F) (sftEdgeRatio r hL) (sftEdgeTrans a hL) := by
  rw [← iUnion_sftCodingPiece_eq r a F, sftCodingPiece_eq_gdVertexSet hr0 hr1 hK hL hsub]
  rfl

/-- Identification $U = K^*$: when `uniqueCodingSet r a = blockAvoidSet L F`, the univoque set
`univoqueSet r a` coincides with the graph-directed self-similar set $K^*$. -/
theorem univoqueSet_eq_gdAttractor [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F) :
    univoqueSet r a =
      gdAttractor (sftGraphEdges L F) (sftEdgeRatio r hL) (sftEdgeTrans a hL) := by
  rw [← image_simProj_uniqueCodingSet, hU]
  exact image_simProj_blockAvoidSet_eq_gdAttractor hr0 hr1 hK hL hU.symm.subset

end PieceProperties

end GraphDirectedEmbedding

/-! ### 4. Master Hausdorff dimension formulas for `simProj '' blockAvoidSet` and `univoqueSet` -/

section MasterDimensionFormulas

variable {m : ℕ} [NeZero m] {r a : Fin m → ℝ}

/-- Strongly connected Mauldin–Williams dimension formula for `simProj r a '' blockAvoidSet L F`
whenever `blockAvoidSet L F ⊆ uniqueCodingSet r a` and `(blockAvoidSet L F).Nonempty`. -/
theorem dimH_image_simProj_blockAvoidSet_of_isStronglyConnected
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a)
    (hne : (blockAvoidSet L F).Nonempty)
    (hsc : IsStronglyConnectedGraph (sftGraphEdges L F))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hphi : gdPhi (sftGraphEdges L F) (sftEdgeRatio r hL) t₀ = 1) :
    dimH (simProj r a '' blockAvoidSet L F) = ENNReal.ofReal t₀ := by
  have _ : Nonempty (SFTVertex L F) := (nonempty_sftVertex_iff F).mpr hne
  rw [image_simProj_blockAvoidSet_eq_gdAttractor hr0 hr1 hK hL hsub]
  exact dimH_gdAttractor_of_isStronglyConnected
    (isGraphDirectedConstruction_sft hr0 hr1 hK hL hsub) hsc ht₀ hphi

/-- General (possibly non-strongly-connected) Mauldin–Williams dimension formula for
`simProj r a '' blockAvoidSet L F`: the Hausdorff dimension equals the maximum of component
dimensions `gdComponentDim` over all strongly connected components $C \in SC(G)$. -/
theorem dimH_image_simProj_blockAvoidSet_eq_sup_scc
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    dimH (simProj r a '' blockAvoidSet L F) =
      ⨆ C ∈ gdSCCSet (sftGraphEdges L F),
        ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  rw [image_simProj_blockAvoidSet_eq_gdAttractor hr0 hr1 hK hL hsub]
  exact dimH_gdAttractor_eq_sup_scc (isGraphDirectedConstruction_sft hr0 hr1 hK hL hsub)

/-- Finite-supremum formulation over `gdSCCFinset (sftGraphEdges L F)`. -/
theorem dimH_image_simProj_blockAvoidSet_eq_finsetSup_scc
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a) :
    dimH (simProj r a '' blockAvoidSet L F) =
      (gdSCCFinset (sftGraphEdges L F)).sup fun C ↦
        ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  rw [image_simProj_blockAvoidSet_eq_gdAttractor hr0 hr1 hK hL hsub]
  exact dimH_gdAttractor_eq_finsetSup_scc (isGraphDirectedConstruction_sft hr0 hr1 hK hL hsub)

/-- Homogeneous specialization for `simProj r a '' blockAvoidSet L F`: when $r_j = 1 / \beta$
($\beta > 1$) for all $j$ and `(blockAvoidSet L F).Nonempty`,
$\dim_H(\pi(\mathrm{blockAvoidSet}\,L\,F)) = \log \lambda / \log \beta$, where
$\lambda = \mathrm{perronRoot}(A_G)$ is the Perron root of the 0–1 adjacency matrix of
`(SFTVertex L F, sftGraphEdges L F)`. -/
theorem dimH_image_simProj_blockAvoidSet_homogeneous
    {β : ℝ} (hβ : 1 < β) (hr : ∀ j : Fin m, r j = 1 / β)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hsub : blockAvoidSet L F ⊆ uniqueCodingSet r a)
    (hne : (blockAvoidSet L F).Nonempty) :
    dimH (simProj r a '' blockAvoidSet L F) =
      ENNReal.ofReal
        (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F))) / Real.log β) := by
  have hr0 : ∀ j, 0 < r j := fun j ↦ by rw [hr j]; positivity
  have hr1 : ∀ j, r j < 1 := fun j ↦ by rw [hr j]; exact (div_lt_one (by linarith)).mpr hβ
  have _ : Nonempty (SFTVertex L F) := (nonempty_sftVertex_iff F).mpr hne
  rw [image_simProj_blockAvoidSet_eq_gdAttractor hr0 hr1 hK hL hsub]
  exact dimH_gdAttractor_homogeneous (isGraphDirectedConstruction_sft hr0 hr1 hK hL hsub)
    hβ (fun u _ _ ↦ hr _)

/-- Strongly connected Mauldin–Williams dimension formula for `univoqueSet r a` when
`uniqueCodingSet r a = blockAvoidSet L F` and `(univoqueSet r a).Nonempty`. -/
theorem dimH_univoqueSet_of_isStronglyConnected
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F)
    (hne : (univoqueSet r a).Nonempty)
    (hsc : IsStronglyConnectedGraph (sftGraphEdges L F))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hphi : gdPhi (sftGraphEdges L F) (sftEdgeRatio r hL) t₀ = 1) :
    dimH (univoqueSet r a) = ENNReal.ofReal t₀ := by
  have hne_blk : (blockAvoidSet L F).Nonempty := by
    rw [← hU]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ω, hω, _⟩ := mem_univoqueSet_iff.mp hx
    exact ⟨ω, by rw [uniqueCodingSet_def, mem_preimage, hω]; exact hx⟩
  rw [← image_simProj_uniqueCodingSet, hU]
  exact dimH_image_simProj_blockAvoidSet_of_isStronglyConnected hr0 hr1 hK hL hU.symm.subset
    hne_blk hsc ht₀ hphi

/-- General (possibly non-strongly-connected) Mauldin–Williams dimension formula for
`univoqueSet r a` when `uniqueCodingSet r a = blockAvoidSet L F`. -/
theorem dimH_univoqueSet_eq_sup_scc
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F) :
    dimH (univoqueSet r a) =
      ⨆ C ∈ gdSCCSet (sftGraphEdges L F),
        ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  rw [← image_simProj_uniqueCodingSet, hU]
  exact dimH_image_simProj_blockAvoidSet_eq_sup_scc hr0 hr1 hK hL hU.symm.subset

/-- Finite-supremum formulation of `dimH (univoqueSet r a)` over
`gdSCCFinset (sftGraphEdges L F)`. -/
theorem dimH_univoqueSet_eq_finsetSup_scc
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F) :
    dimH (univoqueSet r a) =
      (gdSCCFinset (sftGraphEdges L F)).sup fun C ↦
        ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  rw [← image_simProj_uniqueCodingSet, hU]
  exact dimH_image_simProj_blockAvoidSet_eq_finsetSup_scc hr0 hr1 hK hL hU.symm.subset

/-- Homogeneous dimension formula $\dim_H(U) = \log \lambda / \log \beta$ when $r_j = 1 / \beta$
($\beta > 1$), `uniqueCodingSet r a = blockAvoidSet L F`, and `(univoqueSet r a).Nonempty`. -/
theorem dimH_univoqueSet_homogeneous
    {β : ℝ} (hβ : 1 < β) (hr : ∀ j : Fin m, r j = 1 / β)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) {L : ℕ} (hL : 2 ≤ L)
    {F : Set (Fin L → Fin m)} (hU : uniqueCodingSet r a = blockAvoidSet L F)
    (hne : (univoqueSet r a).Nonempty) :
    dimH (univoqueSet r a) =
      ENNReal.ofReal
        (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F))) / Real.log β) := by
  have hne_blk : (blockAvoidSet L F).Nonempty := by
    rw [← hU]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ω, hω, _⟩ := mem_univoqueSet_iff.mp hx
    exact ⟨ω, by rw [uniqueCodingSet_def, mem_preimage, hω]; exact hx⟩
  rw [← image_simProj_uniqueCodingSet, hU]
  exact dimH_image_simProj_blockAvoidSet_homogeneous hβ hr hK hL hU.symm.subset hne_blk

/-- End-to-end algorithmic dimension theorem combining Theorem 2.4 (endpoint escape into the
switch interior) with Theorems 5.2–5.3 and Lemmas 5.5–5.7: under interior switch intervals and
finite-step endpoint escape, there exist $L \ge 2$ and forbidden block set $F$ such that
$U = K^*$ and $\dim_H(U) = \max_{C \in SC(G)} t_C$. -/
theorem exists_blockAvoid_dimH_univoqueSet_of_switch_endpoints
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (haSw : ∀ k : Fin s, c < aSw k)
    (habSw : ∀ k : Fin s, aSw k < bSw k)
    (hbSw : ∀ k : Fin s, bSw k < d)
    (hLeft : ∀ k : Fin s, ∃ η : List (Fin m),
      invWordMap r a η (aSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i))
    (hRight : ∀ k : Fin s, ∃ ω : List (Fin m),
      invWordMap r a ω (bSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i)) :
    ∃ (L : ℕ) (hL : 2 ≤ L),
      let F := ifsForbiddenBlocks r a (switchLocus r a) L
      univoqueSet r a =
        gdAttractor (sftGraphEdges L F) (sftEdgeRatio r hL) (sftEdgeTrans a hL) ∧
      dimH (univoqueSet r a) =
        (gdSCCFinset (sftGraphEdges L F)).sup fun C ↦
          ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  obtain ⟨L, hL, hU⟩ :=
    exists_blockAvoidSet_uniqueCodingSet_of_switch_endpoints
      hr0 hr1 hK hSw haSw habSw hbSw hLeft hRight
  exact ⟨L, hL,
    univoqueSet_eq_gdAttractor hr0 hr1 hK hL hU,
    dimH_univoqueSet_eq_finsetSup_scc hr0 hr1 hK hL hU⟩

/-- End-to-end algorithmic dimension theorem combining Theorem 3.5 (closedness of $U$) with
Theorems 5.2–5.3 and Lemmas 5.5–5.7: whenever $K = [c, d]$ and `univoqueSet r a` is closed,
there exist $L \ge 2$ and $F$ such that $U = K^*$ and $\dim_H(U) = \max_{C \in SC(G)} t_C$. -/
theorem exists_blockAvoid_dimH_univoqueSet_of_isClosed
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) (hcl : IsClosed (univoqueSet r a)) :
    ∃ (L : ℕ) (hL : 2 ≤ L),
      let F := ifsForbiddenBlocks r a (switchLocus r a) L
      univoqueSet r a =
        gdAttractor (sftGraphEdges L F) (sftEdgeRatio r hL) (sftEdgeTrans a hL) ∧
      dimH (univoqueSet r a) =
        (gdSCCFinset (sftGraphEdges L F)).sup fun C ↦
          ENNReal.ofReal (gdComponentDim (sftGraphEdges L F) (sftEdgeRatio r hL) C) := by
  obtain ⟨L, hL, hU⟩ :=
    exists_blockAvoidSet_uniqueCodingSet_of_isClosed_univoqueSet hr0 hr1 hcl
  exact ⟨L, hL,
    univoqueSet_eq_gdAttractor hr0 hr1 hK hL hU,
    dimH_univoqueSet_eq_finsetSup_scc hr0 hr1 hK hL hU⟩

end MasterDimensionFormulas

end Papers.arxiv_1406_3263
