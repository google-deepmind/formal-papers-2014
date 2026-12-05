module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.Components
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# The Labeled Orbit Tree, Liftability, and General Orbit Tree Structure

This module formalizes Section 4 and Section 5.1 of Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`):
vertices, edges, relative labels, outgoing-label sums, finite and infinite paths, branches, word
and stream representatives, edge and path liftability, connection-degree lower bounds, infinite
connection degree consequences, `Λ(A)`, `j`-blocks, `3^d 2^ω` / `3^d 2^N` path existence and
uniqueness, and finiteness when all edges exiting `Λ(A)` have label `1`.

## Main declarations

* `Papers.«arxiv-1409.6142».Mealy.OrbitVertex`, `orbitRoot`, `OrbitEdge`, `OrbitEdge.label`,
  `outgoingFinset`, `IsReversible.sum_outgoing_labels_eq_card`
* `Papers.«arxiv-1409.6142».Mealy.OrbitFinPath`, `OrbitInfPath`, `pathOfWord`, `branchOfStream`
* `Papers.«arxiv-1409.6142».Mealy.OrbitEdge.IsLiftableTo`,
  `IsReversible.label_le_of_isLiftableTo`, `IsReversible.exists_finPath_isLiftableTo_at_level`,
  `IsReversible.exists_infPath_isLiftableTo_at_level`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.add_one_le_connectionDegree_of_not_splitsUp`,
  `IsReversible.not_isOfFinOrder_of_connectionDegree_eq_top`, `splitVertex`, `splitOrbitVertex`,
  `IsJBlockFin`, `IsJBlockInf`, `twoBlockSup`,
  `exists_branch_three_two_omega_of_twoBlockSup_eq_top`,
  `exists_initialPath_three_two_of_twoBlockSup_eq_coe`,
  `finite_generatedGroup_of_splitVertex_labels_eq_one`

## Source correspondence

* `arXiv:1409.6142v1`, Section 2.2: rooted tree terminology, paths, branches.
* `arXiv:1409.6142v1`, Section 4: labeled orbit tree `𝔱(A)` (Figure 3), word/stream paths,
  liftability (Definitions 8 and 10), Lemma 9, and Lemma 11.
* `arXiv:1409.6142v1`, Section 5.1: Proposition 12, infinite connection degree consequence,
  `Λ(A)`, `j`-blocks (Definition 13), Lemma 14, and Proposition 15.

## Formalization notes

None. All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1409_6142
namespace Mealy

variable {Q X : Type*}

/-! ### 1. Vertices, Root, Descendants, Edges, and Labels of `𝔱(A)` -/

/-- Connected components of `A^n` over a finite stateset `Q` form a finite type. -/
instance instFinitePowComponent [Finite Q] (A : Mealy Q X) (n : ℕ) :
    Finite (A.pow n).Component :=
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  Finite.of_surjective (A.pow n).componentOf fun C ↦
    let ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C; ⟨u, (A.pow n).componentOf_eq_of_mem_supp hu⟩

/-- A vertex of the orbit tree `𝔱(A)`, pairing a level `n : ℕ` with a component of `A^n`. -/
@[ext] structure OrbitVertex (A : Mealy Q X) where
  /-- Distance of the vertex from the root of `𝔱(A)`. -/
  level : ℕ
  /-- Connected component of `A^level` represented by this vertex. -/
  comp : (A.pow level).Component

/-- The root vertex of `𝔱(A)`, given by the connected component of `[]` at level `0`. -/
def orbitRoot (A : Mealy Q X) : A.OrbitVertex := ⟨0, A.wordComponent []⟩
/-- Unfolding equation for `orbitRoot`. -/
theorem orbitRoot_def (A : Mealy Q X) : A.orbitRoot = ⟨0, A.wordComponent []⟩ := by rfl
/-- The root vertex `A.orbitRoot` sits at level `0`. -/
@[simp, grind =] theorem orbitRoot_level (A : Mealy Q X) : A.orbitRoot.level = 0 := by rfl
/-- The connected component at the root of `𝔱(A)` has cardinality `1`. -/
@[grind =] theorem natCard_orbitRoot_supp (A : Mealy Q X) :
    Nat.card A.orbitRoot.comp.supp = 1 := by
  rw [orbitRoot_def]; simpa [wordComponentSize_apply] using A.wordComponentSize_nil
/-- Every vertex at level `0` of `𝔱(A)` coincides with `A.orbitRoot`. -/
theorem OrbitVertex.eq_orbitRoot_of_level_eq_zero {A : Mealy Q X} {V : A.OrbitVertex}
    (h : V.level = 0) : V = A.orbitRoot := by
  rcases V with ⟨lvl, C⟩; dsimp only at h; subst h
  obtain ⟨u, hu⟩ := (A.pow 0).component_supp_nonempty C
  rw [orbitRoot_def, OrbitVertex.mk.injEq]; refine ⟨rfl, heq_of_eq ?_⟩
  rw [← (A.pow 0).componentOf_eq_of_mem_supp hu, wordComponent_def]
  exact congrArg _ (List.Vector.eq_of_length_zero rfl u (vecOfList []))
/-- A vertex of `𝔱(A)` has level `0` if and only if it equals `A.orbitRoot`. -/
theorem OrbitVertex.level_eq_zero_iff {A : Mealy Q X} {V : A.OrbitVertex} :
    V.level = 0 ↔ V = A.orbitRoot :=
  ⟨OrbitVertex.eq_orbitRoot_of_level_eq_zero, fun h ↦ h ▸ A.orbitRoot_level⟩
/-- Vertex `W` is a descendant of `V` in `𝔱(A)` (`𝔱(A)|_V`) if `V.level ≤ W.level` and every word
in `W.comp.supp` has its length-`V.level` prefix in `V.comp.supp`. -/
def OrbitVertex.IsDescendantOf {A : Mealy Q X} (W V : A.OrbitVertex) : Prop :=
  ∃ h : V.level ≤ W.level, ∀ w ∈ W.comp.supp,
    (⟨w.toList.take V.level, by simp [w.toList_length, h]⟩ : List.Vector Q V.level) ∈ V.comp.supp
/-- Characterization of `OrbitVertex.IsDescendantOf`. -/
@[grind =] theorem OrbitVertex.isDescendantOf_iff {A : Mealy Q X} (W V : A.OrbitVertex) :
    W.IsDescendantOf V ↔ ∃ h : V.level ≤ W.level, ∀ w ∈ W.comp.supp,
      (⟨w.toList.take V.level, by simp [w.toList_length, h]⟩ : List.Vector Q V.level) ∈
        V.comp.supp := by rfl
/-- Descendance on `OrbitVertex` is reflexive. -/
theorem OrbitVertex.IsDescendantOf.refl {A : Mealy Q X} (V : A.OrbitVertex) :
    V.IsDescendantOf V := ⟨le_refl _, fun w hw ↦ by
  rwa [show (⟨w.toList.take V.level, _⟩ : List.Vector Q V.level) = w from
    List.Vector.eq _ _ (by simp [w.toList_length])]⟩
/-- Descendance on `OrbitVertex` is transitive. -/
theorem OrbitVertex.IsDescendantOf.trans {A : Mealy Q X} {U V W : A.OrbitVertex}
    (hUV : U.IsDescendantOf V) (hVW : V.IsDescendantOf W) : U.IsDescendantOf W := by
  obtain ⟨h₁, hf₁⟩ := hUV; obtain ⟨h₂, hf₂⟩ := hVW; refine ⟨h₂.trans h₁, fun u hu ↦ ?_⟩
  let v : List.Vector Q V.level := ⟨u.toList.take V.level, by simp [u.toList_length, h₁]⟩
  rw [show (⟨u.toList.take W.level, _⟩ : List.Vector Q W.level) =
    ⟨v.toList.take W.level, by simp [v.toList_length, h₂]⟩ from
    List.Vector.eq _ _ (by simp [v, List.take_take, Nat.min_eq_left h₂])]
  exact hf₂ v (hf₁ u hu)
/-- Every vertex of `𝔱(A)` is a descendant of `A.orbitRoot`. -/
theorem OrbitVertex.isDescendantOf_orbitRoot {A : Mealy Q X} (W : A.OrbitVertex) :
    W.IsDescendantOf A.orbitRoot := by
  rw [orbitRoot_def]; refine ⟨Nat.zero_le _, fun w _ ↦ ?_⟩
  let z : List.Vector Q 0 := ⟨w.toList.take 0, by simp⟩
  change z ∈ (A.wordComponent []).supp
  rw [wordComponent_def, List.Vector.eq_of_length_zero rfl z (vecOfList [])]
  exact (A.pow 0).self_mem_supp_componentOf _

/-- Directed edge of `𝔱(A)` from component `src` at `level` to child `dst` at `level + 1`. -/
@[ext] structure OrbitEdge (A : Mealy Q X) where
  /-- Distance of the edge's initial vertex from the root of `𝔱(A)`. -/
  level : ℕ
  /-- Connected component of `A^level` forming the initial vertex `⊤(e)`. -/
  src : (A.pow level).Component
  /-- Connected component of `A^(level + 1)` forming the terminal vertex `⊥(e)`. -/
  dst : (A.pow (level + 1)).Component
  /-- Compatibility witness identifying `src` as the prefix parent of `dst`. -/
  parent_eq : A.componentParent dst = src

/-- Canonical orbit-tree edge ending at component `D` of `A^(n + 1)`. -/
def OrbitEdge.mkOfDst (A : Mealy Q X) {n : ℕ} (D : (A.pow (n + 1)).Component) : A.OrbitEdge :=
  ⟨n, A.componentParent D, D, rfl⟩
/-- Unfolding equation for `OrbitEdge.mkOfDst`. -/
theorem OrbitEdge.mkOfDst_def (A : Mealy Q X) {n : ℕ} (D : (A.pow (n + 1)).Component) :
    OrbitEdge.mkOfDst A D = ⟨n, A.componentParent D, D, rfl⟩ := by rfl
/-- Level of `OrbitEdge.mkOfDst A D`. -/
@[simp, grind =] theorem OrbitEdge.mkOfDst_level (A : Mealy Q X) {n : ℕ}
    (D : (A.pow (n + 1)).Component) : (OrbitEdge.mkOfDst A D).level = n := by rfl
/-- Reconstructing an edge from its terminal component `e.dst` yields `e`. -/
@[simp, grind =] theorem OrbitEdge.mkOfDst_self {A : Mealy Q X} (e : A.OrbitEdge) :
    OrbitEdge.mkOfDst A e.dst = e := by rcases e with ⟨_, _, _, hp⟩; subst hp; rfl
/-- Initial vertex `⊤(e)` of an orbit-tree edge `e`. -/
def OrbitEdge.initVertex {A : Mealy Q X} (e : A.OrbitEdge) : A.OrbitVertex := ⟨e.level, e.src⟩
/-- Terminal vertex `⊥(e)` of an orbit-tree edge `e`. -/
def OrbitEdge.termVertex {A : Mealy Q X} (e : A.OrbitEdge) : A.OrbitVertex := ⟨e.level + 1, e.dst⟩
/-- Unfolding equation for `OrbitEdge.initVertex`. -/
theorem OrbitEdge.initVertex_def {A : Mealy Q X} (e : A.OrbitEdge) :
    e.initVertex = ⟨e.level, e.src⟩ := by rfl
/-- Unfolding equation for `OrbitEdge.termVertex`. -/
theorem OrbitEdge.termVertex_def {A : Mealy Q X} (e : A.OrbitEdge) :
    e.termVertex = ⟨e.level + 1, e.dst⟩ := by rfl
/-- Level of `e.initVertex`. -/
@[simp, grind =] theorem OrbitEdge.initVertex_level {A : Mealy Q X} (e : A.OrbitEdge) :
    e.initVertex.level = e.level := by rfl
/-- Level of `e.termVertex`. -/
@[simp, grind =] theorem OrbitEdge.termVertex_level {A : Mealy Q X} (e : A.OrbitEdge) :
    e.termVertex.level = e.level + 1 := by rfl
/-- Initial vertex of `OrbitEdge.mkOfDst A D`. -/
@[simp, grind =] theorem OrbitEdge.initVertex_mkOfDst (A : Mealy Q X) {n : ℕ}
    (D : (A.pow (n + 1)).Component) :
    (OrbitEdge.mkOfDst A D).initVertex = ⟨n, A.componentParent D⟩ := by rfl
/-- Terminal vertex of `OrbitEdge.mkOfDst A D`. -/
@[simp, grind =] theorem OrbitEdge.termVertex_mkOfDst (A : Mealy Q X) {n : ℕ}
    (D : (A.pow (n + 1)).Component) : (OrbitEdge.mkOfDst A D).termVertex = ⟨n + 1, D⟩ := by rfl
private theorem OrbitEdge.eq_of_termVertex_eq {A : Mealy Q X} {e₁ e₂ : A.OrbitEdge}
    (h : e₁.termVertex = e₂.termVertex) : e₁ = e₂ := by
  rcases e₁ with ⟨n₁, s₁, d₁, p₁⟩; rcases e₂ with ⟨n₂, s₂, d₂, p₂⟩
  rw [OrbitEdge.termVertex_def, OrbitEdge.termVertex_def] at h
  injection h with hn hd; cases Nat.succ.inj hn; cases hd; subst p₁ p₂; rfl
/-- The terminal vertex of an orbit-tree edge is a descendant of its initial vertex. -/
theorem OrbitEdge.termVertex_isDescendantOf_initVertex {A : Mealy Q X} (e : A.OrbitEdge) :
    e.termVertex.IsDescendantOf e.initVertex := by
  rw [e.initVertex_def, e.termVertex_def]; refine ⟨Nat.le_succ e.level, fun w hw ↦ ?_⟩
  dsimp only; rw [show (⟨w.toList.take e.level, _⟩ : List.Vector Q e.level) = vecInit w from
    Subtype.ext (toList_vecInit w).symm, ← e.parent_eq]
  exact A.vecInit_mem_supp_componentParent hw
/-- Relative cardinality label `#⊥(e) / #⊤(e)` of an edge `e` in `𝔱(A)`. -/
noncomputable def OrbitEdge.label {A : Mealy Q X} (e : A.OrbitEdge) : ℕ :=
  Nat.card e.dst.supp / Nat.card e.src.supp
/-- Unfolding equation for `OrbitEdge.label`. -/
theorem OrbitEdge.label_def {A : Mealy Q X} (e : A.OrbitEdge) :
    e.label = Nat.card e.dst.supp / Nat.card e.src.supp := by rfl
/-- Outgoing edges from vertex `V` form a finite subtype when `Q` is finite. -/
instance instFiniteOutgoingEdges [Finite Q] (A : Mealy Q X) (V : A.OrbitVertex) :
    Finite {e : A.OrbitEdge // e.initVertex = V} := by
  refine Finite.of_injective (fun x : {e : A.OrbitEdge // e.initVertex = V} ↦
    ((congrArg OrbitVertex.level x.2) ▸ x.1.dst : (A.pow (V.level + 1)).Component))
    fun ⟨⟨_, _, _, _⟩, h₁⟩ ⟨⟨_, _, _, _⟩, h₂⟩ heq ↦ Subtype.ext ?_
  rcases V with ⟨_, _⟩; rw [OrbitEdge.initVertex_def] at h₁ h₂
  cases h₁; cases h₂; dsimp only at heq; cases heq; rfl
/-- Finite set of all outgoing orbit-tree edges starting at vertex `V`. -/
noncomputable def outgoingFinset [Finite Q] (A : Mealy Q X) (V : A.OrbitVertex) :
    Finset A.OrbitEdge :=
  ((@Set.finite_coe_iff A.OrbitEdge {e : A.OrbitEdge | e.initVertex = V}).mp
    (instFiniteOutgoingEdges A V)).toFinset
/-- Membership in `A.outgoingFinset V` is characterized by `e.initVertex = V`. -/
@[simp, grind =] theorem mem_outgoingFinset [Finite Q] (A : Mealy Q X) (V : A.OrbitVertex)
    (e : A.OrbitEdge) : e ∈ A.outgoingFinset V ↔ e.initVertex = V := by simp [outgoingFinset]
/-- For reversible `A` over finite `Q`, `e.label` equals the fiber size over any `u ∈ e.src.supp`.
-/
theorem IsReversible.label_eq_natCard_fiber [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (e : A.OrbitEdge) {u : List.Vector Q e.level} (hu : u ∈ e.src.supp) :
    e.label = Nat.card {x : Q | vecSnoc u x ∈ e.dst.supp} := by
  have _ : Finite (List.Vector Q e.level) := Finite.of_equiv _ (Equiv.vectorEquivFin Q _).symm
  have _ : Nonempty e.src.supp := ⟨⟨u, hu⟩⟩
  rw [OrbitEdge.label_def, hRev.natCard_supp_eq_mul_fiber e.parent_eq hu,
    Nat.mul_div_cancel_left _ Nat.card_pos]
/-- For reversible `A` over finite `Q`, `Nat.card e.dst.supp = Nat.card e.src.supp * e.label`. -/
theorem IsReversible.natCard_dst_eq_mul_label [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (e : A.OrbitEdge) : Nat.card e.dst.supp = Nat.card e.src.supp * e.label := by
  obtain ⟨u, hu⟩ := (A.pow e.level).component_supp_nonempty e.src
  rw [hRev.label_eq_natCard_fiber e hu, hRev.natCard_supp_eq_mul_fiber e.parent_eq hu]
/-- Every orbit-tree edge of a reversible automaton over finite `Q` has label at least `1`. -/
theorem IsReversible.one_le_label [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (e : A.OrbitEdge) : 1 ≤ e.label := e.label_def ▸ hRev.one_le_div_natCard_supp e.parent_eq
/-- Every orbit-tree edge of a reversible automaton over finite `Q` has label `≤ Nat.card Q`. -/
theorem IsReversible.label_le_card [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (e : A.OrbitEdge) : e.label ≤ Nat.card Q := by
  obtain ⟨u, hu⟩ := (A.pow e.level).component_supp_nonempty e.src
  rw [hRev.label_eq_natCard_fiber e hu]; exact IsReversible.natCard_fiber_le_card e.dst u
/-- At every vertex `V` of `𝔱(A)`, the sum of outgoing edge labels equals `Nat.card Q`. -/
theorem IsReversible.sum_outgoing_labels_eq_card [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (V : A.OrbitVertex) :
    ∑ e ∈ A.outgoingFinset V, e.label = Nat.card Q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  rcases V with ⟨n, C⟩; obtain ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C
  let edgeOf : Q → A.OrbitEdge := fun x ↦ ⟨n, C, (A.pow (n + 1)).componentOf (vecSnoc u x), by
    rw [componentParent_componentOf, vecInit_vecSnoc, (A.pow n).componentOf_eq_of_mem_supp hu]⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (t := A.outgoingFinset ⟨n, C⟩)
    (f := edgeOf) (s := Finset.univ) fun x _ ↦ by rw [Finset.mem_coe, A.mem_outgoingFinset]; rfl
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hpart; rw [hpart]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hinit : e.initVertex = ⟨n, C⟩ := (A.mem_outgoingFinset ⟨n, C⟩ e).mp he
  rcases e with ⟨m, src, D, hp⟩; rw [OrbitEdge.initVertex_def] at hinit; cases hinit
  rw [hRev.label_eq_natCard_fiber ⟨m, src, D, hp⟩ hu]
  have hiff : ∀ x : Q, edgeOf x = ⟨m, src, D, hp⟩ ↔ vecSnoc u x ∈ D.supp := fun x ↦ by
    simp only [edgeOf, OrbitEdge.mk.injEq, heq_eq_eq, true_and]
    rw [componentOf_apply, SimpleGraph.ConnectedComponent.mem_supp_iff]
  let F : Finset Q := Finset.univ.filter fun x ↦ edgeOf x = ⟨m, src, D, hp⟩
  exact (Nat.card_congr
    { toFun := fun x : {x : Q | vecSnoc u x ∈ D.supp} ↦
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x.1).mpr x.2⟩⟩
      invFun := fun x : {x // x ∈ F} ↦ ⟨x.1, (hiff x.1).mp (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }).trans
    (Nat.card_eq_finsetCard F)
/-- In a 3-state reversible automaton, each vertex has at most one outgoing edge labeled by `2`. -/
theorem IsReversible.outgoing_edge_eq_of_label_eq_two [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {e₁ e₂ : A.OrbitEdge}
    (hinit : e₁.initVertex = e₂.initVertex) (h₁ : e₁.label = 2) (h₂ : e₂.label = 2) :
    e₁ = e₂ := by
  classical
  by_contra hne
  have hsub : ({e₁, e₂} : Finset A.OrbitEdge) ⊆ A.outgoingFinset e₁.initVertex := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp
    · rw [Finset.mem_singleton.mp he']; simp [hinit.symm]
  have hle := Finset.sum_le_sum_of_subset hsub (f := OrbitEdge.label)
  rw [Finset.sum_pair hne, h₁, h₂, hRev.sum_outgoing_labels_eq_card, hCard] at hle; omega

/-! ### 2. Finite Paths, Infinite Paths, Branches, and Word/Stream Representatives -/

/-- A finite directed path in `𝔱(A)`, starting at `start` and following adjacent `edges`. -/
@[ext] structure OrbitFinPath (A : Mealy Q X) where
  /-- Initial vertex `⊤(p)` of the finite path. -/
  start : A.OrbitVertex
  /-- Ordered list of edges traversed along the path from top to bottom. -/
  edges : List A.OrbitEdge
  /-- Adjacency condition `⊥(e_i) = ⊤(e_{i+1})` between consecutive edges. -/
  valid_chain : List.IsChain (fun e₁ e₂ ↦ e₁.termVertex = e₂.initVertex) edges
  /-- Compatibility of the first edge's initial vertex with `start` when `edges ≠ []`. -/
  valid_head : ∀ h : edges ≠ [], (edges.head h).initVertex = start

/-- Level of a finite path `p` in `𝔱(A)`, equal to `p.start.level`. -/
abbrev OrbitFinPath.level {A : Mealy Q X} (p : A.OrbitFinPath) : ℕ := p.start.level
/-- Number of edges in a finite orbit-tree path `p`. -/
abbrev OrbitFinPath.length {A : Mealy Q X} (p : A.OrbitFinPath) : ℕ := p.edges.length
/-- Terminal vertex `⊥(p)` of a finite orbit-tree path `p`. -/
def OrbitFinPath.termVertex {A : Mealy Q X} (p : A.OrbitFinPath) : A.OrbitVertex :=
  (p.edges.getLast?).elim p.start OrbitEdge.termVertex
/-- Unfolding equation for `OrbitFinPath.termVertex`. -/
theorem OrbitFinPath.termVertex_def {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.termVertex = (p.edges.getLast?).elim p.start OrbitEdge.termVertex := by rfl
/-- A finite orbit-tree path is *initial* if it starts at `A.orbitRoot`. -/
def OrbitFinPath.IsInitial {A : Mealy Q X} (p : A.OrbitFinPath) : Prop := p.start = A.orbitRoot
/-- Characterization of `OrbitFinPath.IsInitial`. -/
@[grind =] theorem OrbitFinPath.isInitial_iff {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.IsInitial ↔ p.start = A.orbitRoot := by rfl
/-- A finite path is initial if and only if its level is `0`. -/
theorem OrbitFinPath.isInitial_iff_level_eq_zero {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.IsInitial ↔ p.level = 0 := p.isInitial_iff.trans OrbitVertex.level_eq_zero_iff.symm
/-- Ordered sequence of edge labels along a finite orbit-tree path `p`. -/
noncomputable def OrbitFinPath.labels {A : Mealy Q X} (p : A.OrbitFinPath) : List ℕ :=
  p.edges.map OrbitEdge.label
/-- Unfolding equation for `OrbitFinPath.labels`. -/
theorem OrbitFinPath.labels_def {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.labels = p.edges.map OrbitEdge.label := by rfl
/-- Length of `p.labels` equals `p.length`. -/
@[simp, grind =] theorem OrbitFinPath.length_labels {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.labels.length = p.length := by simp [OrbitFinPath.labels_def]

private def OrbitFinPath.nil {A : Mealy Q X} (V : A.OrbitVertex) : A.OrbitFinPath :=
  ⟨V, [], List.IsChain.nil, fun h ↦ (h rfl).elim⟩

private def OrbitFinPath.append {A : Mealy Q X} (p q : A.OrbitFinPath)
    (hpq : q.start = p.termVertex) : A.OrbitFinPath where
  start := p.start
  edges := p.edges ++ q.edges
  valid_chain := p.valid_chain.append q.valid_chain fun x hx y hy ↦ by
    have hlast : p.termVertex = x.termVertex := by rw [OrbitFinPath.termVertex_def, hx]; rfl
    have hne : q.edges ≠ [] := List.ne_nil_of_mem (List.mem_of_mem_head? hy)
    rw [List.head?_eq_some_head hne] at hy
    rw [← hlast, ← hpq, ← q.valid_head hne, Option.some.inj hy]
  valid_head h := by
    rcases eq_or_ne p.edges [] with hp0 | hpne
    · have hpt : p.termVertex = p.start := by simp [OrbitFinPath.termVertex_def, hp0]
      simpa [hp0, hpq, hpt] using q.valid_head (by simpa [hp0] using h)
    · simpa [List.head_append_of_ne_nil hpne] using p.valid_head hpne

/-- The `i`-th edge of a finite path `p` sits at level `p.level + i`. -/
theorem OrbitFinPath.getElem_level {A : Mealy Q X} (p : A.OrbitFinPath) (i : ℕ)
    (hi : i < p.edges.length) : p.edges[i].level = p.level + i := by
  induction i with
  | zero =>
    rw [List.getElem_zero hi, ← OrbitEdge.initVertex_level,
      p.valid_head (List.ne_nil_of_length_pos hi), add_zero]
  | succ i ih =>
    have hl := congrArg OrbitVertex.level (List.isChain_iff_getElem.mp p.valid_chain i (by omega))
    rw [OrbitEdge.termVertex_level, OrbitEdge.initVertex_level] at hl
    rw [← hl, ih (by omega), Nat.add_assoc]

/-- The terminal vertex of a finite path `p` sits at level `p.level + p.length`. -/
theorem OrbitFinPath.termVertex_level {A : Mealy Q X} (p : A.OrbitFinPath) :
    p.termVertex.level = p.level + p.length := by
  rcases eq_or_ne p.edges [] with he | hne
  · simp [OrbitFinPath.termVertex_def, he]
  · have hpos : 0 < p.edges.length := List.length_pos_iff.mpr hne
    rw [OrbitFinPath.termVertex_def, List.getLast?_eq_some_getLast hne, Option.elim_some,
      OrbitEdge.termVertex_level, List.getLast_eq_getElem hne,
      p.getElem_level (p.edges.length - 1) (by omega)]; dsimp only [OrbitFinPath.length]; omega

/-- An infinite directed path in the orbit tree `𝔱(A)`. -/
@[ext] structure OrbitInfPath (A : Mealy Q X) where
  /-- Sequence of edges traversed by the infinite path. -/
  edges : ℕ → A.OrbitEdge
  /-- Adjacency condition `⊥(edges n) = ⊤(edges (n + 1))` for all `n : ℕ`. -/
  adj : ∀ n : ℕ, (edges n).termVertex = (edges (n + 1)).initVertex

/-- Initial vertex `⊤(p)` of an infinite orbit-tree path `p`. -/
def OrbitInfPath.start {A : Mealy Q X} (p : A.OrbitInfPath) : A.OrbitVertex :=
  (p.edges 0).initVertex
/-- Unfolding equation for `OrbitInfPath.start`. -/
theorem OrbitInfPath.start_def {A : Mealy Q X} (p : A.OrbitInfPath) :
    p.start = (p.edges 0).initVertex := by rfl
/-- Level of an infinite orbit-tree path `p`. -/
abbrev OrbitInfPath.level {A : Mealy Q X} (p : A.OrbitInfPath) : ℕ := p.start.level
/-- An infinite orbit-tree path is a *branch* if it starts at `A.orbitRoot`. -/
def OrbitInfPath.IsBranch {A : Mealy Q X} (p : A.OrbitInfPath) : Prop := p.start = A.orbitRoot
/-- Characterization of `OrbitInfPath.IsBranch`. -/
@[grind =] theorem OrbitInfPath.isBranch_iff {A : Mealy Q X} (p : A.OrbitInfPath) :
    p.IsBranch ↔ p.start = A.orbitRoot := by rfl
/-- An infinite path is a branch if and only if its level is `0`. -/
theorem OrbitInfPath.isBranch_iff_level_eq_zero {A : Mealy Q X} (p : A.OrbitInfPath) :
    p.IsBranch ↔ p.level = 0 := p.isBranch_iff.trans OrbitVertex.level_eq_zero_iff.symm
/-- Sequence of edge labels `(edges n).label` along an infinite orbit-tree path `p`. -/
noncomputable def OrbitInfPath.labels {A : Mealy Q X} (p : A.OrbitInfPath) (n : ℕ) : ℕ :=
  (p.edges n).label
/-- Evaluation of `OrbitInfPath.labels`. -/
@[simp, grind =] theorem OrbitInfPath.labels_apply {A : Mealy Q X} (p : A.OrbitInfPath) (n : ℕ) :
    p.labels n = (p.edges n).label := by rfl
/-- The `n`-th edge of an infinite orbit-tree path `p` has level `p.level + n`. -/
theorem OrbitInfPath.edges_level {A : Mealy Q X} (p : A.OrbitInfPath) (n : ℕ) :
    (p.edges n).level = p.level + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl := congrArg OrbitVertex.level (p.adj n)
    rw [OrbitEdge.termVertex_level, OrbitEdge.initVertex_level] at hl; rw [← hl, ih, Nat.add_assoc]

/-- Shifted infinite orbit-tree path obtained by erasing the first `k` edges. -/
def OrbitInfPath.drop {A : Mealy Q X} (p : A.OrbitInfPath) (k : ℕ) : A.OrbitInfPath :=
  ⟨fun n ↦ p.edges (k + n), fun n ↦ by simpa [Nat.add_assoc] using p.adj (k + n)⟩
/-- Tail of an infinite orbit-tree path obtained by erasing its first edge. -/
def OrbitInfPath.tail {A : Mealy Q X} (p : A.OrbitInfPath) : A.OrbitInfPath := p.drop 1
/-- Edges of `p.drop k`. -/
@[simp, grind =] theorem OrbitInfPath.drop_edges {A : Mealy Q X} (p : A.OrbitInfPath) (k n : ℕ) :
    (p.drop k).edges n = p.edges (k + n) := by rfl
/-- Edges of `p.tail`. -/
@[simp, grind =] theorem OrbitInfPath.tail_edges {A : Mealy Q X} (p : A.OrbitInfPath) (n : ℕ) :
    p.tail.edges n = p.edges (n + 1) := by simp [OrbitInfPath.tail, Nat.add_comm]
/-- Level of `p.tail` equals `p.level + 1`. -/
@[simp, grind =] theorem OrbitInfPath.tail_level {A : Mealy Q X} (p : A.OrbitInfPath) :
    p.tail.level = p.level + 1 := by
  change (p.tail.edges 0).level = _; rw [p.tail_edges 0, p.edges_level 1]

/-- Finite prefix path of length `m` of an infinite orbit-tree path `p`. -/
def OrbitInfPath.prefixPath {A : Mealy Q X} (p : A.OrbitInfPath) (m : ℕ) : A.OrbitFinPath where
  start := p.start
  edges := List.ofFn fun i : Fin m ↦ p.edges i.1
  valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by simpa using p.adj i
  valid_head h := by
    have hm : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
    rw [← List.getElem_zero (by simpa using hm)]; simp [OrbitInfPath.start]
/-- Initial vertex of `p.prefixPath m`. -/
@[simp, grind =] theorem OrbitInfPath.prefixPath_start {A : Mealy Q X} (p : A.OrbitInfPath)
    (m : ℕ) : (p.prefixPath m).start = p.start := by rfl
/-- Edges of `p.prefixPath m`. -/
@[simp, grind =] theorem OrbitInfPath.prefixPath_edges {A : Mealy Q X} (p : A.OrbitInfPath)
    (m : ℕ) : (p.prefixPath m).edges = List.ofFn fun i : Fin m ↦ p.edges i.1 := by rfl
/-- Labels of `p.prefixPath m`. -/
theorem OrbitInfPath.labels_prefixPath {A : Mealy Q X} (p : A.OrbitInfPath) (m : ℕ) :
    (p.prefixPath m).labels = List.ofFn fun i : Fin m ↦ p.labels i.1 := by
  simp [OrbitFinPath.labels_def, List.map_ofFn, Function.comp_def]

/-- Length-`n` prefix `[u 0, ..., u (n - 1)]` of an infinite word `u : ℕ → Q`. -/
def streamPrefix {Q : Type*} (u : ℕ → Q) (n : ℕ) : List Q := List.ofFn fun i : Fin n ↦ u i.1
/-- Unfolding equation for `streamPrefix`. -/
theorem streamPrefix_def {Q : Type*} (u : ℕ → Q) (n : ℕ) :
    streamPrefix u n = List.ofFn fun i : Fin n ↦ u i.1 := by rfl
/-- Empty prefix of `u` at length `0`. -/
@[simp, grind =] theorem streamPrefix_zero {Q : Type*} (u : ℕ → Q) : streamPrefix u 0 = [] := by
  simp [streamPrefix_def]
/-- Length of `streamPrefix u n` is `n`. -/
@[simp, grind =] theorem length_streamPrefix {Q : Type*} (u : ℕ → Q) (n : ℕ) :
    (streamPrefix u n).length = n := by simp [streamPrefix_def]
/-- Stepwise snoc recurrence for `streamPrefix`. -/
@[simp, grind =] theorem streamPrefix_succ {Q : Type*} (u : ℕ → Q) (n : ℕ) :
    streamPrefix u (n + 1) = streamPrefix u n ++ [u n] := by
  simpa [streamPrefix_def, List.concat_eq_append] using List.ofFn_succ' fun i : Fin (n + 1) ↦ u i.1

@[simp] private theorem take_streamPrefix {Q : Type*} (u : ℕ → Q) {m n : ℕ} (hmn : m ≤ n) :
    (streamPrefix u n).take m = streamPrefix u m := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hmn; simp
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · rw [streamPrefix_succ, List.take_append_of_le_length (by simp [hle]), ih hle]
    · simp

private theorem getElem_streamPrefix {Q : Type*} (u : ℕ → Q) (n i : ℕ)
    (hi : i < (streamPrefix u n).length) : (streamPrefix u n)[i] = u i := by
  change (List.ofFn fun j : Fin n ↦ u j.1)[i]'(by simpa [streamPrefix_def] using hi) = u i
  rw [List.getElem_ofFn]

private theorem orbitVertex_componentOf_eq {A : Mealy Q X} {m n : ℕ} (h : m = n)
    (u : List.Vector Q m) (v : List.Vector Q n) (huv : u.toList = v.toList) :
    (⟨m, (A.pow m).componentOf u⟩ : A.OrbitVertex) = ⟨n, (A.pow n).componentOf v⟩ := by
  subst h; exact congrArg (OrbitVertex.mk m) (congrArg _ (Subtype.ext huv))

private def finEdgeAt (A : Mealy Q X) (w : List Q) (i : Fin w.length) : A.OrbitEdge :=
  let v : List.Vector Q (i.1 + 1) := ⟨w.take (i.1 + 1), by simp [i.2]⟩
  ⟨i.1, (A.pow i.1).componentOf ⟨w.take i.1, by simp [i.2.le]⟩,
    (A.pow (i.1 + 1)).componentOf v, by
      rw [componentParent_componentOf (A := A) v]; congr 1; apply List.Vector.eq
      rw [toList_vecInit]; dsimp only [v]; simp [List.take_take]⟩

/-- The initial path in `𝔱(A)` represented by a finite word `w : List Q`. -/
def pathOfWord (A : Mealy Q X) (w : List Q) : A.OrbitFinPath where
  start := A.orbitRoot
  edges := List.ofFn (A.finEdgeAt w)
  valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [List.length_ofFn] at hi
    simp [List.getElem_ofFn, finEdgeAt, OrbitEdge.termVertex_def, OrbitEdge.initVertex_def]
  valid_head h := by
    have hw : 0 < w.length := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
    rw [← List.getElem_zero (by simpa using hw), List.getElem_ofFn]
    exact OrbitVertex.eq_orbitRoot_of_level_eq_zero rfl
/-- `A.pathOfWord w` is an initial path in `𝔱(A)`. -/
theorem isInitial_pathOfWord (A : Mealy Q X) (w : List Q) : (A.pathOfWord w).IsInitial := by rfl
/-- Length of `A.pathOfWord w` equals `w.length`. -/
@[simp, grind =] theorem length_pathOfWord (A : Mealy Q X) (w : List Q) :
    (A.pathOfWord w).length = w.length := by
  dsimp only [OrbitFinPath.length]; simp [pathOfWord]

/-- The `i`-th edge of `A.pathOfWord w` ends at the component of `w.take (i + 1)`. -/
theorem getElem_edges_pathOfWord (A : Mealy Q X) (w : List Q) (i : ℕ)
    (hi : i < (A.pathOfWord w).edges.length) :
    (A.pathOfWord w).edges[i] = OrbitEdge.mkOfDst A
      ((A.pow (i + 1)).componentOf ⟨w.take (i + 1), by
        have hw : i < w.length := by simpa [pathOfWord] using hi
        simp [Nat.succ_le_of_lt hw]⟩) := by
  apply OrbitEdge.eq_of_termVertex_eq; rw [OrbitEdge.termVertex_mkOfDst]
  change ((List.ofFn (A.finEdgeAt w))[i]'(by simpa [pathOfWord] using hi)).termVertex = _
  rw [List.getElem_ofFn]; rfl

/-- Terminal vertex of `A.pathOfWord w` equals `(w.length, A.wordComponent w)`. -/
@[simp, grind =] theorem termVertex_pathOfWord (A : Mealy Q X) (w : List Q) :
    (A.pathOfWord w).termVertex = ⟨w.length, A.wordComponent w⟩ := by
  rcases eq_or_ne w [] with rfl | hne
  · simp [OrbitFinPath.termVertex_def, pathOfWord, orbitRoot_def]
  · have hpos : 0 < w.length := List.length_pos_iff.mpr hne
    have hne' : (A.pathOfWord w).edges ≠ [] := List.ne_nil_of_length_pos (by simpa)
    have hlen : (A.pathOfWord w).edges.length = w.length := A.length_pathOfWord w
    rw [OrbitFinPath.termVertex_def, List.getLast?_eq_some_getLast hne', Option.elim_some,
      List.getLast_eq_getElem hne']
    simp_rw [hlen]
    rw [A.getElem_edges_pathOfWord w (w.length - 1) (by simp [hpos]),
      OrbitEdge.termVertex_mkOfDst, wordComponent_def]
    refine orbitVertex_componentOf_eq (by omega) _ _ ?_
    change List.take (w.length - 1 + 1) w = (vecOfList w).toList
    rw [toList_vecOfList, Nat.sub_add_cancel hpos, List.take_length]

/-- The branch of `𝔱(A)` represented by an infinite word `u : ℕ → Q`. -/
def branchOfStream (A : Mealy Q X) (u : ℕ → Q) : A.OrbitInfPath where
  edges n :=
    let v : List.Vector Q (n + 1) := ⟨streamPrefix u (n + 1), length_streamPrefix u (n + 1)⟩
    ⟨n, (A.pow n).componentOf ⟨streamPrefix u n, length_streamPrefix u n⟩,
      (A.pow (n + 1)).componentOf v, by
      rw [componentParent_componentOf (A := A) v]; congr 1; apply List.Vector.eq
      rw [toList_vecInit]; dsimp only [v]; exact take_streamPrefix u (Nat.le_succ n)⟩
  adj _ := rfl
/-- `A.branchOfStream u` is a branch of `𝔱(A)` starting at `A.orbitRoot`. -/
theorem isBranch_branchOfStream (A : Mealy Q X) (u : ℕ → Q) : (A.branchOfStream u).IsBranch :=
  OrbitVertex.eq_orbitRoot_of_level_eq_zero rfl
/-- The `n`-th edge of `A.branchOfStream u` ends at the component of `streamPrefix u (n + 1)`. -/
theorem edges_branchOfStream (A : Mealy Q X) (u : ℕ → Q) (n : ℕ) :
    (A.branchOfStream u).edges n = OrbitEdge.mkOfDst A
      ((A.pow (n + 1)).componentOf ⟨streamPrefix u (n + 1), length_streamPrefix u (n + 1)⟩) :=
  (OrbitEdge.mkOfDst_self _).symm

/-- Every length-`m` prefix path of `A.branchOfStream u` equals `A.pathOfWord (streamPrefix u m)`.
-/
@[simp, grind =] theorem prefixPath_branchOfStream (A : Mealy Q X) (u : ℕ → Q) (m : ℕ) :
    (A.branchOfStream u).prefixPath m = A.pathOfWord (streamPrefix u m) := by
  refine OrbitFinPath.ext (A.isBranch_branchOfStream u)
    (List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_)
  have hi : i < m := by simpa using h₁
  have h1 : ((A.branchOfStream u).prefixPath m).edges[i] = (A.branchOfStream u).edges i := by
    simp [OrbitInfPath.prefixPath_edges]
  rw [h1, A.edges_branchOfStream u i, A.getElem_edges_pathOfWord (streamPrefix u m) i h₂]
  congr 2; apply Subtype.ext; simp [take_streamPrefix u (Nat.succ_le_of_lt hi)]

private theorem IsReversible.exists_finWord_from_supp {A : Mealy Q X} (hRev : A.IsReversible)
    (p : A.OrbitFinPath) {u : List.Vector Q p.level} (hu : u ∈ p.start.comp.supp) :
    ∃ v : List Q, v.length = p.length ∧
      ∀ (i : ℕ) (hi : i < p.edges.length)
        (hw : p.level + i < (A.pathOfWord (u.toList ++ v)).edges.length),
        p.edges[i] = (A.pathOfWord (u.toList ++ v)).edges[p.level + i] := by
  revert u; rcases p with ⟨⟨k, C⟩, es, hchain, hhead⟩; intro u hu
  induction es generalizing k C with
  | nil => exact ⟨[], rfl, fun i hi _ ↦ by simp at hi⟩
  | cons e es ih =>
    have hhead_e : e.initVertex = ⟨k, C⟩ := hhead (List.cons_ne_nil e es)
    rcases e with ⟨el, esrc, edst, ep⟩; rw [OrbitEdge.initVertex_def] at hhead_e; cases hhead_e
    obtain ⟨x, hx⟩ := hRev.exists_vecSnoc_mem_supp ep hu
    obtain ⟨v, hvlen, hveq⟩ := ih (k := el + 1) (C := edst) (List.isChain_cons.mp hchain).2
      (fun h ↦ ((List.isChain_cons.mp hchain).1 (es.head h) (List.head?_eq_some_head h)).symm) hx
    refine ⟨x :: v, congrArg Nat.succ hvlen, fun i hi hw ↦ ?_⟩
    rw [A.getElem_edges_pathOfWord (u.toList ++ x :: v) (el + i) hw]
    apply OrbitEdge.eq_of_termVertex_eq; rw [OrbitEdge.termVertex_mkOfDst]
    rcases i with _ | i
    · change (⟨el + 1, edst⟩ : A.OrbitVertex) = _
      have hedst : edst = (A.pow (el + 1)).componentOf (vecSnoc u x) :=
        ((A.pow (el + 1)).componentOf_eq_of_mem_supp hx).symm
      refine (congrArg (OrbitVertex.mk (el + 1)) hedst).trans
        (orbitVertex_componentOf_eq rfl _ _ ?_)
      have happ : u.toList ++ x :: v = (u.toList ++ [x]) ++ v := by simp
      rw [toList_vecSnoc]
      change u.toList ++ [x] = List.take (el + 0 + 1) (u.toList ++ x :: v)
      rw [happ, List.take_left' (by simp [u.toList_length])]
    · have hw' : (el + 1) + i < (A.pathOfWord ((vecSnoc u x).toList ++ v)).edges.length := by
        have hlen_w : (A.pathOfWord (u.toList ++ x :: v)).edges.length =
            (u.toList ++ x :: v).length := A.length_pathOfWord _
        have hlen_w' : (A.pathOfWord ((vecSnoc u x).toList ++ v)).edges.length =
            ((vecSnoc u x).toList ++ v).length := A.length_pathOfWord _
        rw [hlen_w] at hw; rw [hlen_w']
        have hul : u.toList.length = el := u.toList_length
        dsimp only [OrbitFinPath.level] at hw ⊢
        simp only [List.length_append, List.length_cons, toList_vecSnoc, hul] at hw ⊢; omega
      have this := congrArg OrbitEdge.termVertex (hveq i (by simpa using hi) hw')
      rw [A.getElem_edges_pathOfWord ((vecSnoc u x).toList ++ v) (el + 1 + i) hw',
        OrbitEdge.termVertex_mkOfDst] at this
      have hlen_eq : el + 1 + i + 1 = el + (i + 1) + 1 := by omega
      exact this.trans (orbitVertex_componentOf_eq (by omega) _ _
        (by simp [toList_vecSnoc, List.append_assoc, hlen_eq]))

/-- Every finite path `p` in `𝔱(A)` for reversible `A` is represented by some word `w` of length
`p.level + p.length` whose `i`-th step matches `p.edges[i]`. -/
theorem IsReversible.exists_word_representing_finPath {A : Mealy Q X} (hRev : A.IsReversible)
    (p : A.OrbitFinPath) :
    ∃ w : List Q, w.length = p.level + p.length ∧
      ∀ (i : ℕ) (hi : i < p.edges.length) (hw : p.level + i < (A.pathOfWord w).edges.length),
        p.edges[i] = (A.pathOfWord w).edges[p.level + i] := by
  obtain ⟨u, hu⟩ := (A.pow p.level).component_supp_nonempty p.start.comp
  obtain ⟨v, hvlen, hveq⟩ := hRev.exists_finWord_from_supp p hu
  exact ⟨u.toList ++ v, by simp [u.toList_length, hvlen], hveq⟩

/-- Every initial finite path in `𝔱(A)` for reversible `A` equals `A.pathOfWord w` for some `w`. -/
theorem IsReversible.exists_pathOfWord_eq_of_isInitial {A : Mealy Q X} (hRev : A.IsReversible)
    {p : A.OrbitFinPath} (hp : p.IsInitial) : ∃ w : List Q, A.pathOfWord w = p := by
  obtain ⟨w, hwlen, hweq⟩ := hRev.exists_word_representing_finPath p
  rw [p.isInitial_iff_level_eq_zero.mp hp, zero_add] at hwlen
  refine ⟨w, OrbitFinPath.ext hp.symm (List.ext_getElem (by simp [hwlen]) fun i h₁ h₂ ↦ ?_)⟩
  have hpi := hweq i h₂ (by simpa [p.isInitial_iff_level_eq_zero.mp hp] using h₁)
  simpa [p.isInitial_iff_level_eq_zero.mp hp] using hpi.symm

private theorem IsReversible.exists_stream_from_supp {A : Mealy Q X} (hRev : A.IsReversible)
    (p : A.OrbitInfPath) {u₀ : List.Vector Q p.level} (hu₀ : u₀ ∈ p.start.comp.supp) :
    ∃ u : ℕ → Q, (streamPrefix u p.level = u₀.toList) ∧
      ∀ n : ℕ, ((A.branchOfStream u).drop p.level).edges n = p.edges n := by
  obtain ⟨w₀, _⟩ := (A.pow ((p.edges 0).level + 1)).component_supp_nonempty (p.edges 0).dst
  have hstep : ∀ (m : ℕ) (w : List.Vector Q (p.level + m)),
      (⟨p.level + m, (A.pow (p.level + m)).componentOf w⟩ : A.OrbitVertex) =
        (p.edges m).initVertex →
      ∃ x : Q, (⟨p.level + (m + 1), (A.pow (p.level + (m + 1))).componentOf (vecSnoc w x)⟩ :
        A.OrbitVertex) = (p.edges (m + 1)).initVertex := fun m w hw ↦ by
    rcases he : p.edges m with ⟨el, esrc, edst, ep⟩
    have hel : el = p.level + m := by have h := p.edges_level m; rw [he] at h; exact h
    subst hel; rw [he, OrbitEdge.initVertex_def, OrbitVertex.mk.injEq] at hw
    obtain ⟨_, hsrc⟩ := hw; rw [heq_eq_eq] at hsrc
    obtain ⟨x, hx⟩ := hRev.exists_vecSnoc_mem_supp ep
      (hsrc ▸ (A.pow (p.level + m)).self_mem_supp_componentOf w)
    refine ⟨x, (orbitVertex_componentOf_eq (by omega) _ (vecSnoc w x) rfl).trans ?_⟩
    rw [← p.adj m, he, OrbitEdge.termVertex_def,
      (A.pow (p.level + m + 1)).componentOf_eq_of_mem_supp hx]
  classical
  let nextQ : ∀ m : ℕ, List.Vector Q (p.level + m) → Q := fun m w ↦
    if h : (⟨p.level + m, (A.pow (p.level + m)).componentOf w⟩ : A.OrbitVertex) =
        (p.edges m).initVertex then Classical.choose (hstep m w h) else vecLast w₀
  let chain : ∀ m : ℕ, List.Vector Q (p.level + m) :=
    Nat.rec u₀ fun m prev ↦ vecSnoc prev (nextQ m prev)
  let f : ℕ → Q := fun m ↦ nextQ m (chain m)
  have hinv : ∀ m : ℕ, (⟨p.level + m, (A.pow (p.level + m)).componentOf (chain m)⟩ :
      A.OrbitVertex) = (p.edges m).initVertex := fun m ↦ by
    induction m with
    | zero =>
      change (⟨p.start.level, (A.pow p.start.level).componentOf u₀⟩ : A.OrbitVertex) = p.start
      rw [(A.pow p.start.level).componentOf_eq_of_mem_supp hu₀]
    | succ m ih =>
      have hfn : nextQ m (chain m) = Classical.choose (hstep m (chain m) ih) := by simp [nextQ, ih]
      change (⟨p.level + (m + 1), (A.pow (p.level + (m + 1))).componentOf
        (vecSnoc (chain m) (nextQ m (chain m)))⟩ : A.OrbitVertex) = _
      rw [hfn]; exact Classical.choose_spec (hstep m (chain m) ih)
  let u : ℕ → Q := fun n ↦
    if hn : n < p.level then u₀.toList[n]'(by rw [u₀.toList_length]; exact hn) else f (n - p.level)
  have hsp_eq : ∀ m : ℕ, streamPrefix u (p.level + m) = (chain m).toList := fun m ↦ by
    induction m with
    | zero =>
      refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
      have hi : i < p.level := by simpa using h₁
      have hsp : (streamPrefix u (p.level + 0))[i]'h₁ = u i := by simp [streamPrefix_def]
      rw [hsp]; simp [u, hi, chain]
    | succ m ih =>
      conv_lhs => rw [← Nat.add_assoc, streamPrefix_succ, ih]
      change _ = (vecSnoc (chain m) (f m)).toList
      rw [toList_vecSnoc]; congr 1; simp [u]
  refine ⟨u, by simpa [chain] using hsp_eq 0, fun n ↦ OrbitEdge.eq_of_termVertex_eq ?_⟩
  rw [OrbitInfPath.drop_edges, A.edges_branchOfStream u (p.level + n), OrbitEdge.termVertex_mkOfDst,
    p.adj n, ← hinv (n + 1)]
  exact orbitVertex_componentOf_eq (by omega) _ _ (hsp_eq (n + 1))

/-- Every infinite path `p` in `𝔱(A)` for reversible `A` equals `(A.branchOfStream u).drop p.level`
for some stream `u : ℕ → Q`. -/
theorem IsReversible.exists_drop_branchOfStream_eq {A : Mealy Q X} (hRev : A.IsReversible)
    (p : A.OrbitInfPath) : ∃ u : ℕ → Q, (A.branchOfStream u).drop p.level = p := by
  obtain ⟨u₀, hu₀⟩ := (A.pow p.level).component_supp_nonempty p.start.comp
  obtain ⟨u, _, hu⟩ := hRev.exists_stream_from_supp p hu₀
  exact ⟨u, OrbitInfPath.ext (funext hu)⟩

/-- Every branch in `𝔱(A)` for reversible `A` equals `A.branchOfStream u` for some `u : ℕ → Q`. -/
theorem IsReversible.exists_branchOfStream_eq_of_isBranch {A : Mealy Q X} (hRev : A.IsReversible)
    {p : A.OrbitInfPath} (hp : p.IsBranch) : ∃ u : ℕ → Q, A.branchOfStream u = p := by
  obtain ⟨u, hu⟩ := hRev.exists_drop_branchOfStream_eq p
  rw [p.isBranch_iff_level_eq_zero.mp hp] at hu
  exact ⟨u, (OrbitInfPath.ext (funext fun _ ↦ by simp)).symm.trans hu⟩

/-! ### 3. Edge and Path Liftability -/

/-- Edge `e` is *liftable to* `f` if every word in `⊥(e)` admits a suffix in `⊥(f)`. -/
def OrbitEdge.IsLiftableTo {A : Mealy Q X} (e f : A.OrbitEdge) : Prop :=
  ∀ w ∈ e.dst.supp, ∃ v ∈ f.dst.supp, v.toList <:+ w.toList
/-- Unfolding equation for `OrbitEdge.IsLiftableTo`. -/
theorem OrbitEdge.isLiftableTo_def {A : Mealy Q X} (e f : A.OrbitEdge) :
    e.IsLiftableTo f = ∀ w ∈ e.dst.supp, ∃ v ∈ f.dst.supp, v.toList <:+ w.toList := by rfl
/-- Characterization of `OrbitEdge.IsLiftableTo`. -/
@[grind =] theorem OrbitEdge.isLiftableTo_iff {A : Mealy Q X} (e f : A.OrbitEdge) :
    e.IsLiftableTo f ↔ ∀ w ∈ e.dst.supp, ∃ v ∈ f.dst.supp, v.toList <:+ w.toList := by rfl
/-- Edge liftability is reflexive. -/
theorem OrbitEdge.IsLiftableTo.refl {A : Mealy Q X} (e : A.OrbitEdge) : e.IsLiftableTo e :=
  fun w hw ↦ ⟨w, hw, List.suffix_refl _⟩
/-- Edge liftability is transitive. -/
theorem OrbitEdge.IsLiftableTo.trans {A : Mealy Q X} {e f g : A.OrbitEdge}
    (hef : e.IsLiftableTo f) (hfg : f.IsLiftableTo g) : e.IsLiftableTo g :=
  fun w hw ↦ let ⟨v, hv, hvw⟩ := hef w hw; let ⟨u, hu, huv⟩ := hfg v hv; ⟨u, hu, huv.trans hvw⟩
/-- If edge `e` is liftable to edge `f`, then `f.level ≤ e.level`. -/
theorem OrbitEdge.level_le_of_isLiftableTo {A : Mealy Q X} {e f : A.OrbitEdge}
    (h : e.IsLiftableTo f) : f.level ≤ e.level := by
  obtain ⟨w, hw⟩ := (A.pow (e.level + 1)).component_supp_nonempty e.dst
  obtain ⟨v, _, hvw⟩ := h w hw
  have hlen := hvw.length_le; rw [v.toList_length, w.toList_length] at hlen; omega

private theorem IsReversible.pow_reachable_suffix {A : Mealy Q X} (hRev : A.IsReversible)
    {m n : ℕ} {pfx qfx : List Q} (hlen : qfx.length = pfx.length)
    {u₁ u₂ : List.Vector Q n} {w₁ w₂ : List.Vector Q m}
    (h₁ : pfx ++ u₁.toList = w₁.toList) (h₂ : qfx ++ u₂.toList = w₂.toList)
    (hr : (A.pow m).underlyingGraph.Reachable w₁ w₂) :
    (A.pow n).underlyingGraph.Reachable u₁ u₂ := by
  obtain ⟨g, hg, hgw⟩ := (hRev.pow_reachable_iff_mem_orbit_dual m w₁ w₂).mp hr
  have hg_rest : g.restrict pfx ∈ A.dual.generatedGroup hRev.dual_isInvertible :=
    TreeAut.isSelfSimilar_iff.mp (A.dual.isSelfSimilar_generatedGroup _) g hg pfx
  have hlist : g (pfx ++ u₁.toList) = qfx ++ u₂.toList := by
    have hl := congrArg List.Vector.toList hgw; rwa [TreeAut.levelHom_toList, ← h₁, ← h₂] at hl
  rw [TreeAut.apply_append] at hlist
  have hdrop : (g.restrict pfx) u₁.toList = u₂.toList := by
    have hd := congrArg (List.drop pfx.length) hlist
    rwa [List.drop_left' (g.length_apply pfx), List.drop_left' hlen] at hd
  exact (hRev.pow_reachable_iff_mem_orbit_dual n u₁ u₂).mpr
    ⟨g.restrict pfx, hg_rest, List.Vector.eq _ _ (by rw [TreeAut.levelHom_toList, hdrop])⟩

/-- If `e` is liftable to `f` in `𝔱(A)` for reversible `A` over finite `Q`, `e.label ≤ f.label`. -/
theorem IsReversible.label_le_of_isLiftableTo [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    {e f : A.OrbitEdge} (h : e.IsLiftableTo f) : e.label ≤ f.label := by
  obtain ⟨w₀, hw₀⟩ := (A.pow (e.level + 1)).component_supp_nonempty e.dst
  obtain ⟨v₀, hv₀, pfx, hpfx⟩ := h w₀ hw₀
  let u := vecInit w₀; let u' := vecInit v₀; let x := vecLast w₀
  have hu : u ∈ e.src.supp := e.parent_eq ▸ A.vecInit_mem_supp_componentParent hw₀
  have hu' : u' ∈ f.src.supp := f.parent_eq ▸ A.vecInit_mem_supp_componentParent hv₀
  have hw_eq : u.toList ++ [x] = w₀.toList := by
    rw [← toList_vecSnoc]; exact congrArg List.Vector.toList (vecSnoc_vecInit_vecLast w₀)
  have hv_eq : u'.toList ++ [vecLast v₀] = v₀.toList := by
    rw [← toList_vecSnoc]; exact congrArg List.Vector.toList (vecSnoc_vecInit_vecLast v₀)
  have hcat : (pfx ++ u'.toList) ++ [vecLast v₀] = u.toList ++ [x] := by
    rw [List.append_assoc]; exact (congrArg (pfx ++ ·) hv_eq).trans (hpfx.trans hw_eq.symm)
  have hpfx_u : pfx ++ u'.toList = u.toList := List.append_inj_left' hcat rfl
  have hv₀x : vecSnoc u' x ∈ f.dst.supp := by
    rwa [← List.singleton_inj.mp (List.append_inj_right' hcat rfl), vecSnoc_vecInit_vecLast]
  have hw₀x : vecSnoc u x ∈ e.dst.supp := by rwa [vecSnoc_vecInit_vecLast]
  have hsub : ∀ y : Q, vecSnoc u y ∈ e.dst.supp → vecSnoc u' y ∈ f.dst.supp := fun y hy ↦ by
    have hre : (A.pow (e.level + 1)).underlyingGraph.Reachable (vecSnoc u x) (vecSnoc u y) := by
      rw [← (A.pow (e.level + 1)).componentOf_eq_iff,
        (A.pow (e.level + 1)).componentOf_eq_of_mem_supp hw₀x,
        (A.pow (e.level + 1)).componentOf_eq_of_mem_supp hy]
    rw [← (A.pow (f.level + 1)).componentOf_eq_of_mem_supp hv₀x,
      (A.pow (f.level + 1)).mem_supp_componentOf_iff]
    exact hRev.pow_reachable_suffix rfl
      (by rw [toList_vecSnoc, toList_vecSnoc, ← List.append_assoc, hpfx_u])
      (by rw [toList_vecSnoc, toList_vecSnoc, ← List.append_assoc, hpfx_u]) hre
  rw [hRev.label_eq_natCard_fiber e hu, hRev.label_eq_natCard_fiber f hu']
  let emb : {y : Q | vecSnoc u y ∈ e.dst.supp} → {y : Q | vecSnoc u' y ∈ f.dst.supp} :=
    fun y ↦ ⟨y.1, hsub y.1 y.2⟩
  exact Nat.card_le_card_of_injective emb fun _ _ heq ↦
    Subtype.ext (congrArg (fun z : {y : Q | vecSnoc u' y ∈ f.dst.supp} ↦ z.1) heq)

/-- Finite path `p` is *liftable to* `q` if `List.Forall₂ OrbitEdge.IsLiftableTo p.edges q.edges`.
-/
def OrbitFinPath.IsLiftableTo {A : Mealy Q X} (p q : A.OrbitFinPath) : Prop :=
  List.Forall₂ OrbitEdge.IsLiftableTo p.edges q.edges
/-- Characterization of `OrbitFinPath.IsLiftableTo`. -/
@[grind =] theorem OrbitFinPath.isLiftableTo_iff {A : Mealy Q X} (p q : A.OrbitFinPath) :
    p.IsLiftableTo q ↔ List.Forall₂ OrbitEdge.IsLiftableTo p.edges q.edges := by rfl
/-- Finite-path liftability is reflexive. -/
theorem OrbitFinPath.IsLiftableTo.refl {A : Mealy Q X} (p : A.OrbitFinPath) : p.IsLiftableTo p := by
  rw [OrbitFinPath.isLiftableTo_iff]
  exact List.forall₂_same.mpr fun e _ ↦ OrbitEdge.IsLiftableTo.refl e
/-- Finite-path liftability is transitive. -/
theorem OrbitFinPath.IsLiftableTo.trans {A : Mealy Q X} {p q r : A.OrbitFinPath}
    (hpq : p.IsLiftableTo q) (hqr : q.IsLiftableTo r) : p.IsLiftableTo r := by
  rw [OrbitFinPath.isLiftableTo_iff] at hpq hqr ⊢
  generalize p.edges = l₁ at hpq; generalize q.edges = l₂ at hpq hqr
  generalize r.edges = l₃ at hqr
  induction hpq generalizing l₃ with
  | nil => cases hqr; exact List.Forall₂.nil
  | cons hef _ ih =>
    cases hqr with | cons hfg h₂ => exact List.Forall₂.cons (hef.trans hfg) (ih _ h₂)
/-- Finite paths related by liftability have equal length. -/
theorem OrbitFinPath.IsLiftableTo.length_eq {A : Mealy Q X} {p q : A.OrbitFinPath}
    (h : p.IsLiftableTo q) : p.length = q.length := List.Forall₂.length_eq h
/-- Coordinatewise label inequality `p.labels ≤ q.labels` when `p` is liftable to `q`. -/
theorem IsReversible.labels_forall₂_le_of_isLiftableTo [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {p q : A.OrbitFinPath} (h : p.IsLiftableTo q) :
    List.Forall₂ (· ≤ ·) p.labels q.labels := by
  rw [OrbitFinPath.labels_def, OrbitFinPath.labels_def, List.forall₂_map_right_iff,
    List.forall₂_map_left_iff]; exact h.imp fun _ _ hef ↦ hRev.label_le_of_isLiftableTo hef

/-- Infinite path `p` is *liftable to* `q` if `(p.edges n).IsLiftableTo (q.edges n)` for all `n`. -/
def OrbitInfPath.IsLiftableTo {A : Mealy Q X} (p q : A.OrbitInfPath) : Prop :=
  ∀ n : ℕ, (p.edges n).IsLiftableTo (q.edges n)
/-- Characterization of `OrbitInfPath.IsLiftableTo`. -/
@[grind =] theorem OrbitInfPath.isLiftableTo_iff {A : Mealy Q X} (p q : A.OrbitInfPath) :
    p.IsLiftableTo q ↔ ∀ n : ℕ, (p.edges n).IsLiftableTo (q.edges n) := by rfl
/-- Infinite-path liftability is reflexive. -/
theorem OrbitInfPath.IsLiftableTo.refl {A : Mealy Q X} (p : A.OrbitInfPath) : p.IsLiftableTo p :=
  fun n ↦ OrbitEdge.IsLiftableTo.refl (p.edges n)
/-- Infinite-path liftability is transitive. -/
theorem OrbitInfPath.IsLiftableTo.trans {A : Mealy Q X} {p q r : A.OrbitInfPath}
    (hpq : p.IsLiftableTo q) (hqr : q.IsLiftableTo r) : p.IsLiftableTo r :=
  fun n ↦ (hpq n).trans (hqr n)
/-- Coordinatewise label inequality `p.labels n ≤ q.labels n` for liftable infinite paths. -/
theorem IsReversible.labels_le_of_isLiftableTo [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {p q : A.OrbitInfPath} (h : p.IsLiftableTo q) (n : ℕ) :
    p.labels n ≤ q.labels n := hRev.label_le_of_isLiftableTo (h n)

private theorem IsReversible.isLiftableTo_componentOf_suffix {A : Mealy Q X}
    (hRev : A.IsReversible) {m n : ℕ} (pfx : List Q) (v : List.Vector Q (n + 1))
    (w : List.Vector Q (m + 1)) (hw : pfx ++ v.toList = w.toList) :
    (OrbitEdge.mkOfDst A ((A.pow (m + 1)).componentOf w)).IsLiftableTo
      (OrbitEdge.mkOfDst A ((A.pow (n + 1)).componentOf v)) := fun z hz ↦ by
  have hlen_m : pfx.length + (n + 1) = m + 1 := by
    have hl := congrArg List.length hw; simpa [v.toList_length, w.toList_length] using hl
  let z' : List.Vector Q (n + 1) := ⟨z.toList.drop pfx.length, by simp [z.toList_length]; omega⟩
  exact ⟨z', ((A.pow (n + 1)).mem_supp_componentOf_iff).mpr (hRev.pow_reachable_suffix
    (qfx := z.toList.take pfx.length) (by simp [z.toList_length]; omega) hw
    (List.take_append_drop pfx.length z.toList) (((A.pow (m + 1)).mem_supp_componentOf_iff).mp hz)),
    List.drop_suffix _ _⟩

private def sliceEdgeAt (A : Mealy Q X) (w : List Q) (ℓ : ℕ) (hℓ : ℓ ≤ w.length)
    (i : Fin (w.drop ℓ).length) : A.OrbitEdge :=
  have hi_lt : i.1 < w.length - ℓ := Nat.lt_of_lt_of_eq i.2 List.length_drop
  let v : List.Vector Q (ℓ + i.1 + 1) := ⟨w.take (ℓ + i.1 + 1), by simp; omega⟩
  ⟨ℓ + i.1, (A.pow (ℓ + i.1)).componentOf ⟨w.take (ℓ + i.1), by simp; omega⟩,
    (A.pow (ℓ + i.1 + 1)).componentOf v, by
      rw [componentParent_componentOf (A := A) v]; congr 1; apply List.Vector.eq
      rw [toList_vecInit]; dsimp only [v]; simp [List.take_take]⟩

private def sliceFinPath (A : Mealy Q X) (w : List Q) (ℓ : ℕ) (hℓ : ℓ ≤ w.length) :
    A.OrbitFinPath where
  start := ⟨ℓ, (A.pow ℓ).componentOf ⟨w.take ℓ, by simp [hℓ]⟩⟩
  edges := List.ofFn (A.sliceEdgeAt w ℓ hℓ)
  valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, sliceEdgeAt, OrbitEdge.termVertex_def, OrbitEdge.initVertex_def]
    exact orbitVertex_componentOf_eq (by omega) _ _ (by simp [Nat.add_assoc])
  valid_head h := by
    have hv : 0 < (w.drop ℓ).length := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
    rw [← List.getElem_zero (by simpa using hv), List.getElem_ofFn]
    rfl

private theorem list_forall₂_of_getElem {α β : Type*} (R : α → β → Prop)
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    rcases l₂ with _ | ⟨b, l₂⟩
    · simp at hlen
    · exact List.Forall₂.cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i h₁ h₂ ↦
          h (i + 1) (by simpa using h₁) (by simpa using h₂))

/-- Every finite path `p` in `𝔱(A)` for reversible `A` is liftable to a path at any `ℓ ≤ p.level`.
-/
theorem IsReversible.exists_finPath_isLiftableTo_at_level {A : Mealy Q X}
    (hRev : A.IsReversible) (p : A.OrbitFinPath) {ℓ : ℕ} (hℓ : ℓ ≤ p.level) :
    ∃ q : A.OrbitFinPath, q.level = ℓ ∧ p.IsLiftableTo q := by
  obtain ⟨w, hwlen, hweq⟩ := hRev.exists_word_representing_finPath p
  let k := p.level - ℓ
  have hkl : k + ℓ = p.level := by omega
  have hkw : k ≤ w.length := by omega
  let q := A.sliceFinPath (w.drop k) ℓ (by simp [hwlen]; omega)
  have hqlen : p.edges.length = q.edges.length := by
    dsimp only [q, sliceFinPath]
    rw [List.length_ofFn, List.length_drop, List.length_drop, hwlen]
    dsimp only [OrbitFinPath.length]; omega
  refine ⟨q, rfl, (OrbitFinPath.isLiftableTo_iff p q).mpr
    (list_forall₂_of_getElem _ hqlen fun i h₁ h₂ ↦ ?_)⟩
  have hi_w : p.level + i < (A.pathOfWord w).edges.length := by
    change p.level + i < (A.pathOfWord w).length
    rw [A.length_pathOfWord, hwlen]; dsimp only [OrbitFinPath.length]; omega
  have hpe : p.edges[i] = OrbitEdge.mkOfDst A ((A.pow (p.level + i + 1)).componentOf
      ⟨w.take (p.level + i + 1), by simp [hwlen]; dsimp only [OrbitFinPath.length] at *; omega⟩) :=
    (hweq i h₁ hi_w).trans (A.getElem_edges_pathOfWord w (p.level + i) hi_w)
  have hqe : q.edges[i] = OrbitEdge.mkOfDst A ((A.pow (ℓ + i + 1)).componentOf
      ⟨(w.drop k).take (ℓ + i + 1), by
        simp only [List.length_take, List.length_drop, hwlen]
        dsimp only [OrbitFinPath.length] at *; omega⟩) := by
    apply OrbitEdge.eq_of_termVertex_eq; rw [OrbitEdge.termVertex_mkOfDst]
    change ((List.ofFn (A.sliceEdgeAt (w.drop k) ℓ (by simp [hwlen]; omega)))[i]'(by
      simpa [q, sliceFinPath] using h₂)).termVertex = _
    rw [List.getElem_ofFn]; rfl
  rw [hpe, hqe]
  refine hRev.isLiftableTo_componentOf_suffix (w.take k) _ _ ?_
  have htake : w.take k ++ (w.drop k).take (ℓ + i + 1) = w.take (p.level + i + 1) := by
    rw [show p.level + i + 1 = k + (ℓ + i + 1) by omega]
    conv_rhs =>
      rw [← List.take_append_drop k w, List.take_append,
        List.take_of_length_le (show (w.take k).length ≤ k + (ℓ + i + 1) by simp),
        List.length_take_of_le hkw, Nat.add_sub_cancel_left]
  simpa using htake

/-- Every finite path in `𝔱(A)` for reversible `A` is liftable to some initial finite path. -/
theorem IsReversible.exists_initial_finPath_isLiftableTo {A : Mealy Q X}
    (hRev : A.IsReversible) (p : A.OrbitFinPath) :
    ∃ q : A.OrbitFinPath, q.IsInitial ∧ p.IsLiftableTo q := by
  obtain ⟨q, hq, hl⟩ := hRev.exists_finPath_isLiftableTo_at_level p (Nat.zero_le p.level)
  exact ⟨q, q.isInitial_iff_level_eq_zero.mpr hq, hl⟩

/-- Every edge `e` in `𝔱(A)` for reversible `A` is liftable to some edge at any `ℓ ≤ e.level`. -/
theorem IsReversible.exists_edge_isLiftableTo_at_level {A : Mealy Q X}
    (hRev : A.IsReversible) (e : A.OrbitEdge) {ℓ : ℕ} (hℓ : ℓ ≤ e.level) :
    ∃ f : A.OrbitEdge, f.level = ℓ ∧ e.IsLiftableTo f := by
  obtain ⟨q, hql, hpq⟩ := hRev.exists_finPath_isLiftableTo_at_level
    ⟨e.initVertex, [e], List.isChain_singleton e, fun _ ↦ rfl⟩ hℓ
  obtain ⟨f, _, hrel, hnil, hqe⟩ := List.forall₂_cons_left_iff.mp hpq
  rw [List.forall₂_nil_left_iff.mp hnil] at hqe
  exact ⟨f, by simpa [hqe, hql] using q.getElem_level 0 (by simp [hqe]), hrel⟩

/-- Every infinite path `p` in `𝔱(A)` for reversible `A` lifts to a path at any `ℓ ≤ p.level`. -/
theorem IsReversible.exists_infPath_isLiftableTo_at_level {A : Mealy Q X}
    (hRev : A.IsReversible) (p : A.OrbitInfPath) {ℓ : ℕ} (hℓ : ℓ ≤ p.level) :
    ∃ q : A.OrbitInfPath, q.level = ℓ ∧ p.IsLiftableTo q := by
  obtain ⟨u, hu⟩ := (A.pow p.level).component_supp_nonempty p.start.comp
  obtain ⟨u_str, _, hu_eq⟩ := hRev.exists_stream_from_supp p hu
  let k := p.level - ℓ
  let q := (A.branchOfStream (fun n ↦ u_str (k + n))).drop ℓ
  have hql : q.level = ℓ := by
    change ((A.branchOfStream fun n ↦ u_str (k + n)).edges (ℓ + 0)).level = ℓ
    rw [(A.branchOfStream _).edges_level (ℓ + 0),
      (A.branchOfStream _).isBranch_iff_level_eq_zero.mp (A.isBranch_branchOfStream _)]
    omega
  refine ⟨q, hql, fun n ↦ ?_⟩
  rw [← hu_eq n, OrbitInfPath.drop_edges, OrbitInfPath.drop_edges,
    A.edges_branchOfStream _ (p.level + n), A.edges_branchOfStream _ (ℓ + n)]
  refine hRev.isLiftableTo_componentOf_suffix (streamPrefix u_str k) _ _ ?_
  change streamPrefix u_str k ++ streamPrefix (fun j ↦ u_str (k + j)) (ℓ + n + 1) =
    streamPrefix u_str (p.level + n + 1)
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_append]
  split_ifs with hlt
  · rw [getElem_streamPrefix, getElem_streamPrefix]
  · rw [getElem_streamPrefix, getElem_streamPrefix]; congr 1
    rw [length_streamPrefix] at hlt ⊢; omega

/-- Every infinite path in `𝔱(A)` for reversible `A` is liftable to some branch of `𝔱(A)`. -/
theorem IsReversible.exists_branch_isLiftableTo {A : Mealy Q X}
    (hRev : A.IsReversible) (p : A.OrbitInfPath) :
    ∃ q : A.OrbitInfPath, q.IsBranch ∧ p.IsLiftableTo q := by
  obtain ⟨q, hq, hl⟩ := hRev.exists_infPath_isLiftableTo_at_level p (Nat.zero_le p.level)
  exact ⟨q, q.isBranch_iff_level_eq_zero.mpr hq, hl⟩

/-! ### 4. Connection Degree Bounds, `Λ(A)`, `j`-Blocks, and Orbit Tree Structure -/

private theorem isConnected_of_exists_component_card_eq [Nonempty Q] [Finite Q]
    (A : Mealy Q X) {k : ℕ} {C : (A.pow k).Component}
    (hcard : Nat.card C.supp = Nat.card Q ^ k) : (A.pow k).IsConnected := by
  classical
  have _ : Finite (List.Vector Q k) := Finite.of_equiv _ (Equiv.vectorEquivFin Q k).symm
  let _ : Fintype (List.Vector Q k) := Fintype.ofFinite (List.Vector Q k)
  let S : Finset (List.Vector Q k) := Finset.univ.filter (· ∈ C.supp)
  have hScard : S.card = Fintype.card (List.Vector Q k) := by
    rw [← Nat.card_eq_finsetCard, Nat.card_congr
      { toFun := fun w : {w // w ∈ S} ↦ (⟨w.1, (Finset.mem_filter.mp w.2).2⟩ : C.supp)
        invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl },
      hcard, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.vectorEquivFin Q k),
      Nat.card_fun, Nat.card_fin]
  have hall : ∀ w : List.Vector Q k, w ∈ C.supp := fun w ↦
    (Finset.mem_filter.mp (Finset.eq_univ_of_card S hScard ▸ Finset.mem_univ w)).2
  rw [isConnected_iff, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨List.Vector.replicate k (Classical.arbitrary Q)⟩⟩
  rw [← (A.pow k).componentOf_eq_iff, (A.pow k).componentOf_eq_of_mem_supp (hall u),
    (A.pow k).componentOf_eq_of_mem_supp (hall v)]

/-- If some component of `A^n` does not split up in reversible `A` over finite nonempty `Q`, then
`((n + 1 : ℕ) : ℕ∞) ≤ A.connectionDegree`. -/
theorem IsReversible.add_one_le_connectionDegree_of_not_splitsUp [Nonempty Q] [Finite Q]
    {A : Mealy Q X} (hRev : A.IsReversible) {n : ℕ} (C : (A.pow n).Component)
    (hns : ¬ A.SplitsUp C) : ((n + 1 : ℕ) : ℕ∞) ≤ A.connectionDegree := by
  rw [A.le_connectionDegree_iff]
  obtain ⟨D, hCD, hDcard⟩ := (hRev.not_splitsUp_iff_exists_child_natCard_eq_mul C).mp hns
  let e₀ : A.OrbitEdge := ⟨n, C, D, hCD⟩
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  obtain ⟨u₀, hu₀⟩ := (A.pow n).component_supp_nonempty C
  have _ : Nonempty C.supp := ⟨⟨u₀, hu₀⟩⟩
  have he₀ : e₀.label = Nat.card Q := by
    rw [OrbitEdge.label_def, hDcard, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hex_lvl : ∀ ℓ ≤ n, ∃ f : A.OrbitEdge, f.level = ℓ ∧ f.label = Nat.card Q := fun ℓ hℓ ↦ by
    obtain ⟨f, hfl, hef⟩ := hRev.exists_edge_isLiftableTo_at_level e₀ hℓ
    exact ⟨f, hfl, le_antisymm (hRev.label_le_card f) (he₀ ▸ hRev.label_le_of_isLiftableTo hef)⟩
  have hstep : ∀ k ≤ n + 1, ∃ Ck : (A.pow k).Component, Nat.card Ck.supp = Nat.card Q ^ k := by
    intro k hk; induction k with
    | zero =>
      exact ⟨A.wordComponent [], by simpa [wordComponentSize_apply] using A.wordComponentSize_nil⟩
    | succ k ih =>
      obtain ⟨Ck, hCk⟩ := ih (by omega)
      have hconn_k := A.isConnected_of_exists_component_card_eq hCk
      obtain ⟨⟨fl, fsrc, fdst, fp⟩, hfl, hflab⟩ := hex_lvl k (by omega); dsimp only at hfl; subst fl
      obtain ⟨u₁, hu₁⟩ := (A.pow k).component_supp_nonempty fsrc
      obtain ⟨u₂, hu₂⟩ := (A.pow k).component_supp_nonempty Ck
      have hsrc_eq : fsrc = Ck := by
        rw [← (A.pow k).componentOf_eq_of_mem_supp hu₁, ← (A.pow k).componentOf_eq_of_mem_supp hu₂]
        exact (A.pow k).componentOf_eq_iff.mpr (hconn_k.reachable u₁ u₂)
      have hd := hRev.natCard_dst_eq_mul_label ⟨k, fsrc, fdst, fp⟩; dsimp only at hd
      exact ⟨fdst, by rw [hd, hflab, hsrc_eq, hCk, pow_succ]⟩
  obtain ⟨Cn1, hCn1⟩ := hstep (n + 1) (le_refl _)
  exact A.isConnected_of_exists_component_card_eq hCn1

/-- A connected Mealy automaton has at most one connected component. -/
theorem subsingleton_component_of_isConnected {A : Mealy Q X} (h : A.IsConnected) :
    Subsingleton A.Component := ⟨fun C₁ C₂ ↦ by
  obtain ⟨x₁, hx₁⟩ := A.component_supp_nonempty C₁; obtain ⟨x₂, hx₂⟩ := A.component_supp_nonempty C₂
  rw [← A.componentOf_eq_of_mem_supp hx₁, ← A.componentOf_eq_of_mem_supp hx₂]
  exact A.componentOf_eq_iff.mpr (h.reachable x₁ x₂)⟩

/-- Unique connected component of `A^d` when `(A.pow d).IsConnected`. -/
noncomputable def splitVertex (A : Mealy Q X) {d : ℕ} (hd : (A.pow d).IsConnected) :
    (A.pow d).Component := (A.pow d).componentOf (Classical.choice hd.nonempty)
/-- Every connected component of `A^d` equals `A.splitVertex hd` when `A^d` is connected. -/
theorem component_eq_splitVertex (A : Mealy Q X) {d : ℕ} (hd : (A.pow d).IsConnected)
    (C : (A.pow d).Component) : C = A.splitVertex hd :=
  @Subsingleton.elim _ (subsingleton_component_of_isConnected hd) C (A.splitVertex hd)
/-- The support of `A.splitVertex hd` is the entire stateset `Q^d`. -/
@[simp, grind =] theorem supp_splitVertex (A : Mealy Q X) {d : ℕ} (hd : (A.pow d).IsConnected) :
    (A.splitVertex hd).supp = Set.univ := by
  ext w; simp only [Set.mem_univ, iff_true, splitVertex, mem_supp_componentOf_iff]
  exact hd.reachable _ w
/-- The support of `A.splitVertex hd` has cardinality `Nat.card Q ^ d`. -/
@[grind =] theorem natCard_supp_splitVertex (A : Mealy Q X) {d : ℕ}
    (hd : (A.pow d).IsConnected) : Nat.card (A.splitVertex hd).supp = Nat.card Q ^ d := by
  rw [A.supp_splitVertex hd, Nat.card_univ, Nat.card_congr (Equiv.vectorEquivFin Q d),
    Nat.card_fun, Nat.card_fin]

/-- The unique orbit-tree vertex `Λ(A)` at a connected level `d`. -/
noncomputable def splitOrbitVertex (A : Mealy Q X) {d : ℕ} (hd : (A.pow d).IsConnected) :
    A.OrbitVertex := ⟨d, A.splitVertex hd⟩
/-- Unfolding equation for `splitOrbitVertex`. -/
theorem splitOrbitVertex_def (A : Mealy Q X) {d : ℕ} (hd : (A.pow d).IsConnected) :
    A.splitOrbitVertex hd = ⟨d, A.splitVertex hd⟩ := by rfl
/-- Level of `A.splitOrbitVertex hd` equals `d`. -/
@[simp, grind =] theorem splitOrbitVertex_level (A : Mealy Q X) {d : ℕ}
    (hd : (A.pow d).IsConnected) : (A.splitOrbitVertex hd).level = d := by rfl
/-- Any orbit-tree vertex at level `d` equals `A.splitOrbitVertex hd` when `A^d` is connected. -/
theorem orbitVertex_eq_splitOrbitVertex_of_level_eq (A : Mealy Q X) {d : ℕ}
    (hd : (A.pow d).IsConnected) {V : A.OrbitVertex} (hV : V.level = d) :
    V = A.splitOrbitVertex hd := by
  rcases V with ⟨lvl, C⟩; dsimp only at hV; subst hV
  rw [splitOrbitVertex_def, OrbitVertex.mk.injEq]
  exact ⟨rfl, heq_of_eq (A.component_eq_splitVertex hd C)⟩

/-- If `A` is invertible-reversible with `2 ≤ Nat.card Q` and `A.connectionDegree = ⊤`, then every
non-empty word `u` induces an element of infinite order in `⟨A⟩`. -/
theorem IsReversible.not_isOfFinOrder_of_connectionDegree_eq_top [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : 2 ≤ Nat.card Q)
    (hTop : A.connectionDegree = ⊤) {u : List Q} (hu : u ≠ []) :
    ¬ IsOfFinOrder (A.wordToTreeAut hInv u) := by
  rw [A.isOfFinOrder_wordToTreeAut_iff_bounded_wordComponentSize hInv hRev u]; rintro ⟨B, hB⟩
  have hconn := A.connectionDegree_eq_top_iff.mp hTop ((wordPow u (B + 1)).length)
  have hsz : A.wordComponentSize (wordPow u (B + 1)) =
      Nat.card Q ^ (wordPow u (B + 1)).length := by
    rw [wordComponentSize_apply, A.component_eq_splitVertex hconn (A.wordComponent _),
      A.natCard_supp_splitVertex]
  have hlen : B + 1 ≤ (wordPow u (B + 1)).length :=
    length_wordPow u (B + 1) ▸ Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hu)
  have hpow : B + 1 < Nat.card Q ^ (wordPow u (B + 1)).length :=
    lt_of_lt_of_le (B + 1).lt_two_pow_self
      ((Nat.pow_le_pow_left hCard _).trans (Nat.pow_le_pow_right (by omega) hlen))
  have hle := hB (B + 1); omega

/-- Every orbit-tree edge at level `< d` has label `Nat.card Q` when `(A.pow d).IsConnected`. -/
theorem label_eq_card_of_level_lt [Finite Q] (A : Mealy Q X) {d : ℕ}
    (hd : (A.pow d).IsConnected) {e : A.OrbitEdge} (he : e.level < d) :
    e.label = Nat.card Q := by
  have hc1 : (A.pow (e.level + 1)).IsConnected := A.pow_isConnected_of_le (by omega) hd
  have hc0 : (A.pow e.level).IsConnected := A.pow_isConnected_of_succ hc1
  obtain ⟨w⟩ := hc1.nonempty; have _ : Nonempty Q := ⟨vecLast w⟩
  rw [OrbitEdge.label_def, A.component_eq_splitVertex hc1 e.dst,
    A.component_eq_splitVertex hc0 e.src, A.natCard_supp_splitVertex hc1,
    A.natCard_supp_splitVertex hc0, pow_succ, Nat.mul_div_cancel_left _ (pow_pos Nat.card_pos _)]

/-- At every level `k < d` below a connected level `d`, there exists a unique orbit-tree edge. -/
theorem existsUnique_edge_of_lt_isConnected (A : Mealy Q X) {d : ℕ}
    (hd : (A.pow d).IsConnected) {k : ℕ} (hk : k < d) : ∃! e : A.OrbitEdge, e.level = k := by
  have hc1 : (A.pow (k + 1)).IsConnected := A.pow_isConnected_of_le (by omega) hd
  refine ⟨OrbitEdge.mkOfDst A (A.splitVertex hc1), rfl, fun e he ↦ OrbitEdge.eq_of_termVertex_eq ?_⟩
  exact (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hc1 (by simp [he])).trans
    (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hc1 (by simp)).symm

/-- When `A.connectionDegree = (d : ℕ∞)` over finite nonempty `Q`, `A.splitVertex` splits up. -/
theorem IsReversible.splitsUp_splitVertex_of_connectionDegree_eq_coe [Nonempty Q] [Finite Q]
    {A : Mealy Q X} (hRev : A.IsReversible) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) :
    A.SplitsUp (A.splitVertex (A.connectionDegree_eq_coe_iff.mp hd).1) := by
  by_contra hns; have hle := hRev.add_one_le_connectionDegree_of_not_splitsUp _ hns
  rw [hd] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)

/-- When `A.connectionDegree = (d : ℕ∞)`, every edge at level `≥ d` has label `< Nat.card Q`. -/
theorem IsReversible.label_lt_card_of_connectionDegree_le [Nonempty Q] [Finite Q]
    {A : Mealy Q X} (hRev : A.IsReversible) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    {e : A.OrbitEdge} (he : d ≤ e.level) : e.label < Nat.card Q :=
  lt_of_le_of_ne (hRev.label_le_card e) fun heq ↦ by
    have hle := hRev.add_one_le_connectionDegree_of_not_splitsUp e.src
      ((hRev.not_splitsUp_iff_exists_child_natCard_eq_mul e.src).mpr
        ⟨e.dst, e.parent_eq, by rw [hRev.natCard_dst_eq_mul_label e, heq]⟩)
    rw [hd] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)

/-- A finite word `w : List F` contains a `j`-block (maximal factor in `j*`) of length `m : ℕ`. -/
def IsJBlockFin {F : Type*} (j : F) (w : List F) (m : ℕ) : Prop :=
  ∃ k b l : List F, w = k ++ b ++ l ∧ b = List.replicate m j ∧
    k.getLast? ≠ some j ∧ l.head? ≠ some j
/-- Characterization of `IsJBlockFin`. -/
@[grind =] theorem isJBlockFin_iff {F : Type*} (j : F) (w : List F) (m : ℕ) :
    IsJBlockFin j w m ↔ ∃ k b l : List F, w = k ++ b ++ l ∧ b = List.replicate m j ∧
      k.getLast? ≠ some j ∧ l.head? ≠ some j := by rfl

/-- An infinite word `u : ℕ → F` contains a `j`-block (maximal factor in `j* ∪ {j^ω}`) of length
`L : ℕ∞`. -/
def IsJBlockInf {F : Type*} (j : F) (u : ℕ → F) (L : ℕ∞) : Prop :=
  (∃ a m : ℕ, L = (m : ℕ∞) ∧ (∀ k < m, u (a + k) = j) ∧
      (∀ p : ℕ, a = p + 1 → u p ≠ j) ∧ u (a + m) ≠ j) ∨
    (L = ⊤ ∧ ∃ a : ℕ, (∀ k ≥ a, u k = j) ∧ (∀ p : ℕ, a = p + 1 → u p ≠ j))
/-- Characterization of `IsJBlockInf`. -/
@[grind =] theorem isJBlockInf_iff {F : Type*} (j : F) (u : ℕ → F) (L : ℕ∞) :
    IsJBlockInf j u L ↔
      (∃ a m : ℕ, L = (m : ℕ∞) ∧ (∀ k < m, u (a + k) = j) ∧
          (∀ p : ℕ, a = p + 1 → u p ≠ j) ∧ u (a + m) ≠ j) ∨
        (L = ⊤ ∧ ∃ a : ℕ, (∀ k ≥ a, u k = j) ∧ (∀ p : ℕ, a = p + 1 → u p ≠ j)) := by rfl

/-- Set of lengths in `ℕ∞` of all `2`-blocks appearing along branches of `𝔱(A)`. -/
def twoBlockLengths (A : Mealy Q X) : Set ℕ∞ :=
  {L : ℕ∞ | ∃ b : A.OrbitInfPath, b.IsBranch ∧ IsJBlockInf 2 b.labels L}
/-- The set `A.twoBlockLengths` is nonempty whenever `Q` is nonempty. -/
theorem twoBlockLengths_nonempty [Nonempty Q] (A : Mealy Q X) : A.twoBlockLengths.Nonempty := by
  classical
  let b := A.branchOfStream fun _ ↦ Classical.arbitrary Q
  by_cases hall : ∀ k : ℕ, b.labels k = 2
  · exact ⟨⊤, b, A.isBranch_branchOfStream _, Or.inr ⟨rfl, 0, fun k _ ↦ hall k, by simp⟩⟩
  · have hex : ∃ k : ℕ, b.labels k ≠ 2 := by push Not at hall; exact hall
    exact ⟨(Nat.find hex : ℕ∞), b, A.isBranch_branchOfStream _, Or.inl ⟨0, Nat.find hex, rfl,
      fun k hk ↦ by_contra fun hne ↦ Nat.find_min hex hk (by simpa using hne),
      by simp, by simpa using Nat.find_spec hex⟩⟩
/-- Supremum in `ℕ∞` of the lengths of all `2`-blocks in branches of `𝔱(A)`. -/
noncomputable def twoBlockSup (A : Mealy Q X) : ℕ∞ := sSup A.twoBlockLengths
/-- Unfolding equation for `twoBlockSup`. -/
theorem twoBlockSup_def (A : Mealy Q X) : A.twoBlockSup = sSup A.twoBlockLengths := by rfl

private theorem initialPath_three_two_unique [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d m : ℕ} (hd : (A.pow d).IsConnected)
    {p₁ p₂ : A.OrbitFinPath} (hi₁ : p₁.IsInitial) (hi₂ : p₂.IsInitial)
    (hl₁ : p₁.labels = List.replicate d 3 ++ List.replicate m 2)
    (hl₂ : p₂.labels = List.replicate d 3 ++ List.replicate m 2) : p₁ = p₂ := by
  have hlen₁ : p₁.edges.length = d + m := by
    simpa [OrbitFinPath.labels_def] using congrArg List.length hl₁
  have hlen₂ : p₂.edges.length = d + m := by
    simpa [OrbitFinPath.labels_def] using congrArg List.length hl₂
  refine OrbitFinPath.ext (hi₁.trans hi₂.symm) (List.ext_getElem (hlen₁.trans hlen₂.symm) ?_)
  have hp1l := p₁.isInitial_iff_level_eq_zero.mp hi₁
  have hp2l := p₂.isInitial_iff_level_eq_zero.mp hi₂
  have hlab : ∀ {p : A.OrbitFinPath}, p.labels = List.replicate d 3 ++ List.replicate m 2 →
      ∀ j (hj : j < p.edges.length), d ≤ j → p.edges[j].label = 2 := fun {p} hl j hj hdj ↦ by
    have hplen : p.edges.length = d + m := by
      simpa [OrbitFinPath.labels_def] using congrArg List.length hl
    have h := congrArg (fun l : List ℕ ↦ l[j]?) hl
    rw [OrbitFinPath.labels_def, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_append_right (by simp; omega)] at h
    simpa [show j - d < m by omega] using h
  intro i h₁ h₂; induction i with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · refine hRev.outgoing_edge_eq_of_label_eq_two hCard ?_ (hlab hl₁ 0 h₁ (by omega))
        (hlab hl₂ 0 h₂ (by omega))
      rw [List.getElem_zero h₁, List.getElem_zero h₂, p₁.valid_head (List.ne_nil_of_length_pos h₁),
        p₂.valid_head (List.ne_nil_of_length_pos h₂), hi₁, hi₂]
    · obtain ⟨_, _, huniq⟩ := A.existsUnique_edge_of_lt_isConnected hd hdpos
      exact (huniq _ (by simpa [hp1l] using p₁.getElem_level 0 h₁)).trans
        (huniq _ (by simpa [hp2l] using p₂.getElem_level 0 h₂)).symm
  | succ i ih =>
    by_cases hlt : i + 1 < d
    · obtain ⟨_, _, huniq⟩ := A.existsUnique_edge_of_lt_isConnected hd hlt
      exact (huniq _ (by simpa [hp1l] using p₁.getElem_level (i + 1) h₁)).trans
        (huniq _ (by simpa [hp2l] using p₂.getElem_level (i + 1) h₂)).symm
    · have hc₁ := List.isChain_iff_getElem.mp p₁.valid_chain i (by omega)
      have hc₂ := List.isChain_iff_getElem.mp p₂.valid_chain i (by omega)
      exact hRev.outgoing_edge_eq_of_label_eq_two hCard (by rw [← hc₁, ← hc₂, ih (by omega)
        (by omega)]) (hlab hl₁ (i + 1) h₁ (by omega)) (hlab hl₂ (i + 1) h₂ (by omega))

private theorem coe_le_twoBlockSup_iff_exists_initialPath [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d m : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) :
    (m : ℕ∞) ≤ A.twoBlockSup ↔ ∃ p : A.OrbitFinPath,
      p.IsInitial ∧ p.labels = List.replicate d 3 ++ List.replicate m 2 := by
  have hQpos : 0 < Nat.card Q := by omega
  have _ : Nonempty Q := (Nat.card_pos_iff.mp hQpos).1
  have hd_conn : (A.pow d).IsConnected := (A.connectionDegree_eq_coe_iff.mp hd).1
  let pfxPath := A.pathOfWord (List.replicate d (Classical.arbitrary Q))
  have hpfx_labels : pfxPath.labels = List.replicate d 3 := by
    rw [OrbitFinPath.labels_def]; refine List.ext_getElem (by simp [pfxPath]) fun i h₁ _ ↦ ?_
    rw [List.length_map] at h₁; have hi : i < d := by simpa [pfxPath] using h₁
    have hl : pfxPath.edges[i].level = i := by
      simpa [show pfxPath.level = 0 from A.orbitRoot_level] using pfxPath.getElem_level i h₁
    rw [List.getElem_map, A.label_eq_card_of_level_lt hd_conn (by omega), hCard,
      List.getElem_replicate]
  constructor
  · intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact ⟨pfxPath, A.isInitial_pathOfWord _, by simpa using hpfx_labels⟩
    · obtain ⟨L, ⟨b, _, hL⟩, hmL⟩ :=
        lt_sSup_iff.mp (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt hmpos Nat.one_pos)) hm)
      have hex_two : ∃ p : A.OrbitFinPath, p.labels = List.replicate m 2 := by
        rcases hL with ⟨a, t, rfl, hrun, _, _⟩ | ⟨rfl, a, hrun, _⟩
        · have hmt : m ≤ t := by have := Nat.cast_lt.mp hmL; omega
          exact ⟨(b.drop a).prefixPath m, OrbitInfPath.labels_prefixPath _ _ ▸
            List.ext_getElem (by simp) fun i _ h₂ ↦ by
              simpa using hrun i (lt_of_lt_of_le (by simpa using h₂) hmt)⟩
        · exact ⟨(b.drop a).prefixPath m, OrbitInfPath.labels_prefixPath _ _ ▸
            List.ext_getElem (by simp) fun i _ _ ↦ by simpa using hrun (a + i) (by omega)⟩
      obtain ⟨p, hp⟩ := hex_two
      have hplen : p.edges.length = m := by
        simpa [OrbitFinPath.labels_def] using congrArg List.length hp
      have hp0_lab : p.edges[0].label = 2 := by
        have h := congrArg (fun l : List ℕ ↦ l[0]?) hp
        simpa [OrbitFinPath.labels_def, hplen, hmpos] using h
      have hd_le : d ≤ p.level := by
        by_contra hlt
        have h0l : p.edges[0].level = p.level := by simpa using p.getElem_level 0 (by omega)
        have h3 := A.label_eq_card_of_level_lt hd_conn (e := p.edges[0]) (by omega); omega
      obtain ⟨q, hql, hpq⟩ := hRev.exists_finPath_isLiftableTo_at_level p hd_le
      have hqlen : q.edges.length = m := hpq.length_eq.symm.trans hplen
      have hq_labels : q.labels = List.replicate m 2 := by
        have hle := hRev.labels_forall₂_le_of_isLiftableTo hpq; rw [hp] at hle
        rw [OrbitFinPath.labels_def]; refine List.ext_getElem (by simp [hqlen]) fun i h₁ h₂ ↦ ?_
        rw [List.length_map] at h₁; have hi : i < m := by simpa using h₂
        have hlo : 2 ≤ q.edges[i].label := by
          simpa [OrbitFinPath.labels_def] using hle.get (i := i) (by simp [hi])
            (by simpa [OrbitFinPath.labels_def] using h₁)
        have hhi : q.edges[i].label < 3 := hCard ▸ hRev.label_lt_card_of_connectionDegree_le hd
          (by rw [q.getElem_level i h₁, hql]; omega)
        rw [List.getElem_map, List.getElem_replicate]; omega
      have hq_start : q.start = pfxPath.termVertex :=
        (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn hql).trans
          (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp [pfxPath])).symm
      refine ⟨pfxPath.append q hq_start,
        A.isInitial_pathOfWord (List.replicate d (Classical.arbitrary Q)), ?_⟩
      change (pfxPath.edges ++ q.edges).map OrbitEdge.label = _
      rw [List.map_append, ← OrbitFinPath.labels_def, ← OrbitFinPath.labels_def, hpfx_labels,
        hq_labels]
  · rintro ⟨p, hpi, hpl⟩; classical
    obtain ⟨w, rfl⟩ := hRev.exists_pathOfWord_eq_of_isInitial hpi
    have hwlen : w.length = d + m := by simpa using congrArg List.length hpl
    let u : ℕ → Q := fun n ↦ if hn : n < w.length then w[n] else Classical.arbitrary Q
    have hpre : streamPrefix u w.length = w :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [streamPrefix_def, u]
    let b := A.branchOfStream u
    have hb_pre : (b.prefixPath w.length).labels = List.replicate d 3 ++ List.replicate m 2 := by
      rw [prefixPath_branchOfStream, hpre, hpl]
    have hb_lt : ∀ k < d, b.labels k = 3 := fun k hk ↦ by
      have h := congrArg (fun l : List ℕ ↦ l[k]?) hb_pre
      rw [OrbitInfPath.labels_prefixPath, List.getElem?_eq_getElem (by simp; omega),
        List.getElem_ofFn, List.getElem?_append_left (by simp [hk])] at h; simpa [hk] using h
    have hb_mid : ∀ k < m, b.labels (d + k) = 2 := fun k hk ↦ by
      have h := congrArg (fun l : List ℕ ↦ l[d + k]?) hb_pre
      rw [OrbitInfPath.labels_prefixPath, List.getElem?_eq_getElem (by simp; omega),
        List.getElem_ofFn, List.getElem?_append_right (by simp)] at h; simpa [hk] using h
    have hprev_ne : ∀ r : ℕ, d = r + 1 → b.labels r ≠ 2 := fun r hr ↦ by
      rw [hb_lt r (by omega)]; decide
    by_cases hall : ∀ t : ℕ, b.labels (d + t) = 2
    · exact le_top.trans (le_sSup ⟨b, A.isBranch_branchOfStream u, Or.inr ⟨rfl, d,
        fun k hk ↦ let ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk; ht ▸ hall t, hprev_ne⟩⟩)
    · have hex : ∃ t : ℕ, b.labels (d + t) ≠ 2 := by push Not at hall; exact hall
      have hmt : m ≤ Nat.find hex := by_contra fun hlt ↦
        Nat.find_spec hex (hb_mid (Nat.find hex) (Nat.lt_of_not_ge hlt))
      exact (Nat.cast_le.mpr hmt).trans (le_sSup ⟨b, A.isBranch_branchOfStream u,
        Or.inl ⟨d, Nat.find hex, rfl, fun k hk ↦ by_contra fun hne ↦ Nat.find_min hex hk hne,
          hprev_ne, Nat.find_spec hex⟩⟩)

/-- In a 3-state reversible automaton with `A.connectionDegree = (d : ℕ∞)`, if `A.twoBlockSup = ⊤`,
then `𝔱(A)` admits a unique branch labeled by `3^d 2^ω`. -/
theorem exists_branch_three_two_omega_of_twoBlockSup_eq_top [Finite Q] {A : Mealy Q X}
    (hCard : Nat.card Q = 3) (hRev : A.IsReversible) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hUnb : A.twoBlockSup = ⊤) :
    ∃! b : A.OrbitInfPath, b.IsBranch ∧ ∀ n : ℕ, b.labels n = if n < d then 3 else 2 := by
  have hd_conn : (A.pow d).IsConnected := (A.connectionDegree_eq_coe_iff.mp hd).1
  have hex_m : ∀ m : ℕ, ∃ p : A.OrbitFinPath,
      p.IsInitial ∧ p.labels = List.replicate d 3 ++ List.replicate m 2 := fun m ↦
    (coe_le_twoBlockSup_iff_exists_initialPath hRev hCard hd).mp (hUnb ▸ le_top)
  let pathAt : ℕ → A.OrbitFinPath := fun m ↦ Classical.choose (hex_m m)
  have hpathAt : ∀ m : ℕ, (pathAt m).IsInitial ∧
      (pathAt m).labels = List.replicate d 3 ++ List.replicate m 2 :=
    fun m ↦ Classical.choose_spec (hex_m m)
  have hlenAt : ∀ m : ℕ, (pathAt m).edges.length = d + m := fun m ↦ by
    have h := congrArg List.length (hpathAt m).2
    simpa [OrbitFinPath.labels_def] using h
  have hcompat : ∀ (m₁ m₂ n : ℕ) (h₁ : n < d + m₁) (h₂ : n < d + m₂),
      (pathAt m₁).edges[n]'(by rw [hlenAt]; exact h₁) =
        (pathAt m₂).edges[n]'(by rw [hlenAt]; exact h₂) := by
    suffices hle : ∀ {a b : ℕ} (hab : a ≤ b) (n : ℕ) (hna : n < d + a),
        (pathAt a).edges[n]'(by rw [hlenAt]; exact hna) =
          (pathAt b).edges[n]'(by rw [hlenAt]; omega) by
      exact fun m₁ m₂ n h₁ h₂ ↦
        (le_total m₁ m₂).elim (fun h ↦ hle h n h₁) fun h ↦ (hle h n h₂).symm
    intro a b hab n hna
    let sub : A.OrbitFinPath :=
      { start := (pathAt b).start, edges := (pathAt b).edges.take (d + a)
        valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by
          simp only [List.length_take] at hi
          simpa using List.isChain_iff_getElem.mp (pathAt b).valid_chain i (by rw [hlenAt]; omega)
        valid_head := fun hne ↦ by
          have hpos : 0 < d + a := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hne
          rw [← List.getElem_zero (by rw [List.length_take, hlenAt]; omega), List.getElem_take,
            List.getElem_zero (by rw [hlenAt]; omega)]
          exact (pathAt b).valid_head (List.ne_nil_of_length_pos (by rw [hlenAt]; omega)) }
    have hsub_eq : pathAt a = sub :=
      initialPath_three_two_unique hRev hCard hd_conn (hpathAt a).1 (hpathAt b).1 (hpathAt a).2
        (by
          rw [OrbitFinPath.labels_def, List.map_take, ← OrbitFinPath.labels_def, (hpathAt b).2,
            List.take_append, List.length_replicate, Nat.add_sub_cancel_left,
            List.take_of_length_le (by simp), List.take_replicate, Nat.min_eq_left hab])
    have hedges : (pathAt a).edges = (pathAt b).edges.take (d + a) :=
      congrArg OrbitFinPath.edges hsub_eq
    exact (show (pathAt a).edges[n]'(by rw [hlenAt]; exact hna) =
      ((pathAt b).edges.take (d + a))[n]'(by rw [List.length_take, hlenAt]; omega) by
      simp only [hedges]).trans List.getElem_take
  let b₀ : A.OrbitInfPath :=
    { edges := fun n ↦ (pathAt (n + 1)).edges[n]'(by rw [hlenAt]; omega)
      adj := fun n ↦ by
        have hc := List.isChain_iff_getElem.mp (pathAt (n + 2)).valid_chain n
          (by rw [hlenAt]; omega)
        rwa [← hcompat (n + 1) (n + 2) n (by omega) (by omega)] at hc }
  have hb₀_branch : b₀.IsBranch := by
    rw [OrbitInfPath.isBranch_iff]; dsimp only [OrbitInfPath.start, b₀]
    rw [List.getElem_zero (by rw [hlenAt]; omega),
      (pathAt 1).valid_head (List.ne_nil_of_length_pos (by rw [hlenAt]; omega))]
    exact (hpathAt 1).1
  have hb₀_lab : ∀ n : ℕ, b₀.labels n = if n < d then 3 else 2 := fun n ↦ by
    dsimp only [OrbitInfPath.labels, b₀]
    have h := congrArg (fun l : List ℕ ↦ l[n]?) (hpathAt (n + 1)).2
    rw [OrbitFinPath.labels_def, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hlenAt]; omega), Option.map_some] at h
    split_ifs with hlt
    · rw [List.getElem?_append_left (by simp [hlt])] at h; simpa [hlt] using h
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simpa [show n - d < n + 1 by omega] using h
  refine ⟨b₀, ⟨hb₀_branch, hb₀_lab⟩, fun b ⟨hbb, hbl⟩ ↦ OrbitInfPath.ext (funext fun n ↦ ?_)⟩
  have hedges : (b.prefixPath (d + (n + 1))).edges = (pathAt (n + 1)).edges :=
    congrArg OrbitFinPath.edges <| initialPath_three_two_unique hRev hCard hd_conn hbb
      (hpathAt (n + 1)).1 (by
        rw [OrbitInfPath.labels_prefixPath]
        refine List.ext_getElem (by simp [Nat.add_assoc]) fun i _ _ ↦ ?_
        simp only [List.getElem_ofFn, hbl i]; split_ifs with hlt
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate])
      (hpathAt (n + 1)).2
  have hbn : (b.prefixPath (d + (n + 1))).edges[n]'(by
      rw [OrbitInfPath.prefixPath_edges, List.length_ofFn]; omega) = b.edges n := by
    simp only [OrbitInfPath.prefixPath_edges, List.getElem_ofFn]
  have hpn : (b.prefixPath (d + (n + 1))).edges[n]'(by
      rw [OrbitInfPath.prefixPath_edges, List.length_ofFn]; omega) = b₀.edges n := by
    dsimp only [b₀]; simp only [hedges]
  exact hbn.symm.trans hpn

/-- In a 3-state reversible automaton with `A.connectionDegree = (d : ℕ∞)` and
`A.twoBlockSup = (N : ℕ∞)`, `𝔱(A)` admits a unique initial path labeled `3^d 2^N` and none labeled
`3^d 2^(N + 1)`. -/
theorem exists_initialPath_three_two_of_twoBlockSup_eq_coe [Finite Q] {A : Mealy Q X}
    (hCard : Nat.card Q = 3) (hRev : A.IsReversible) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hSup : A.twoBlockSup = (N : ℕ∞)) :
    (∃! p : A.OrbitFinPath,
        p.IsInitial ∧ p.labels = List.replicate d 3 ++ List.replicate N 2) ∧
      ¬ ∃ p : A.OrbitFinPath,
        p.IsInitial ∧ p.labels = List.replicate d 3 ++ List.replicate (N + 1) 2 := by
  have hd_conn : (A.pow d).IsConnected := (A.connectionDegree_eq_coe_iff.mp hd).1
  obtain ⟨p₀, hp₀⟩ :=
    (coe_le_twoBlockSup_iff_exists_initialPath hRev hCard hd).mp (le_of_eq hSup.symm)
  refine ⟨⟨p₀, hp₀, fun p hp ↦
    initialPath_three_two_unique hRev hCard hd_conn hp.1 hp₀.1 hp.2 hp₀.2⟩, fun hex ↦ ?_⟩
  have hle := (coe_le_twoBlockSup_iff_exists_initialPath hRev hCard hd).mpr hex
  rw [hSup] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)

/-- If `A` is invertible-reversible over finite `Q, X`, `(A.pow d).IsConnected`, and every edge
exiting `A.splitOrbitVertex hd` has label `1`, then `A` generates a finite group. -/
theorem finite_generatedGroup_of_splitVertex_labels_eq_one [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) {d : ℕ}
    (hd : (A.pow d).IsConnected)
    (hOne : ∀ e : A.OrbitEdge, e.initVertex = A.splitOrbitVertex hd → e.label = 1) :
    Finite (A.generatedGroup hInv) := by
  rw [A.finite_generatedGroup_iff_bounded_components hInv hRev]
  have hlabel_one : ∀ e : A.OrbitEdge, d ≤ e.level → e.label = 1 := fun e he ↦ by
    obtain ⟨f, hfl, hef⟩ := hRev.exists_edge_isLiftableTo_at_level e he
    exact le_antisymm ((hRev.label_le_of_isLiftableTo hef).trans
      (hOne f (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd hfl)).le) (hRev.one_le_label e)
  have hge : ∀ (k : ℕ) (C : (A.pow (d + k)).Component), Nat.card C.supp ≤ Nat.card Q ^ d := by
    intro k; induction k with
    | zero =>
      intro C; simpa [A.component_eq_splitVertex hd C] using (A.natCard_supp_splitVertex hd).le
    | succ k ih =>
      intro D; let e := OrbitEdge.mkOfDst A D
      have hd_card := hRev.natCard_dst_eq_mul_label e
      rw [hlabel_one e (by simp [e]), mul_one] at hd_card; dsimp only [e] at hd_card
      rw [OrbitEdge.mkOfDst_def] at hd_card; dsimp only at hd_card
      exact hd_card.le.trans (ih (A.componentParent D))
  refine ⟨Nat.card Q ^ d, fun n C ↦ ?_⟩
  by_cases hle : d ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hge k C
  · have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
    have hcard_le : Nat.card C.supp ≤ Nat.card Q ^ n :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (by rw [Nat.card_congr (Equiv.vectorEquivFin Q n), Nat.card_fun, Nat.card_fin])
    obtain ⟨w₀⟩ := hd.nonempty
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have _ : Nonempty Q := ⟨vecLast w₀⟩
    exact hcard_le.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))

end Mealy
end Papers.arxiv_1409_6142

end
