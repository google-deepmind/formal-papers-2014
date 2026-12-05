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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1404_0931.Defs

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hanging Trees and Branch-Transformation (`Section 2`)

Formalization of Section 2 (lines 156--261) of Yingxue Zhu, Lihua You, and Jieshan Yang,
*The Minimal Total Irregularity of Graphs* (`main.tex`,
`arXiv:1404.0931v1`, dated 2014-04-03):

* Hanging trees (`IsHangingTreeAt`, `IsHangingTreeConnectingTo`, `IsHangingTree`) and their
  disjointness from induced subgraphs of minimum degree at least `2`.
* Branch-transformation (`branchTransform`, `IsBranchTransformation`) and preservation of vertex
  degrees outside `{u, v}`, edge count, connectedness, and pendant count (`pendantCount G - 1`).
* **Lemma 2** (`\label{lem2}`): strict decrease of total irregularity under branch-transformation,
  together with the exact difference identity $\mathrm{irr}_t(G) - \mathrm{irr}_t(G') = 2 r + 2$.
* **Remark 3** (`\label{rem3}`) and the general existence characterization for branch-transformation
  (`exists_isBranchTransformation_from_same_iff`, `exists_isBranchTransformation_iff`), iterated
  multi-step termination (`exists_iterated_branchTransformation_from_same`,
  `exists_iterated_branchTransformation`), and hanging-path existence
  (`exists_hangingPath_of_reachable_branch`, `exists_isBranchTransformation_of_connected`).

## Main declarations

* `Papers.«arxiv-1404.0931».IsHangingTreeAt`,
  `Papers.«arxiv-1404.0931».IsHangingTreeConnectingTo`,
  `Papers.«arxiv-1404.0931».IsHangingTree`
* `Papers.«arxiv-1404.0931».branchTransform`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation`
* `Papers.«arxiv-1404.0931».totalIrregularity_add_eq_of_isBranchTransformation`,
  `Papers.«arxiv-1404.0931».totalIrregularity_lt_of_isBranchTransformation`
* `Papers.«arxiv-1404.0931».IsBranchTransformation.pendantCount_eq`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.card_edgeFinset_eq`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.connected`
* `Papers.«arxiv-1404.0931».exists_hangingPath_of_reachable_branch`,
  `Papers.«arxiv-1404.0931».exists_isBranchTransformation_from_same_iff`,
  `Papers.«arxiv-1404.0931».exists_iterated_branchTransformation_from_same`,
  `Papers.«arxiv-1404.0931».exists_isBranchTransformation_iff`,
  `Papers.«arxiv-1404.0931».exists_iterated_branchTransformation`,
  `Papers.«arxiv-1404.0931».exists_isBranchTransformation_of_connected`

## Source correspondence

* Section 2, line 159: `IsHangingTreeAt`, `IsHangingTreeConnectingTo`, `IsHangingTree`.
* Section 2, lines 161--163 & Figure 1: `branchTransform`, `IsBranchTransformation`.
* Section 2, Lemma 2 (`\label{lem2}`, lines 201--244):
  `totalIrregularity_add_eq_of_isBranchTransformation`,
  `totalIrregularity_lt_of_isBranchTransformation`.
* Section 2, Remark 3 (`\label{rem3}`, lines 246--252):
  `IsBranchTransformation.ncard_neighborSet_u`,
  `IsBranchTransformation.ncard_neighborSet_v`,
  `IsBranchTransformation.pendantCount_eq`,
  `exists_isBranchTransformation_from_same_iff`,
  `exists_iterated_branchTransformation_from_same`.
* Section 2, lines 254--261: `exists_isBranchTransformation_iff`,
  `exists_iterated_branchTransformation`.

## Formalization notes

* In Remark 3 (`\label{rem3}`, lines 247--252 of `arXiv:1404.0931v1`), repeating
  branch-transformation on $G'$ *from the same vertex $u$* requires that some hanging tree of $G'$
  connecting to $u$ omits at least one pendent vertex of $G'$
  (`exists_isBranchTransformation_from_same_iff`,
  `exists_iterated_branchTransformation_from_same`); if one allows re-selecting the source vertex,
  the paper's three conditions in lines 254--261 are necessary and sufficient without restriction
  (`exists_isBranchTransformation_iff`, `exists_iterated_branchTransformation`). A minimal 7-vertex
  connected unicyclic pair `(G, G')` witnessing Remark 3's premise `IsBranchTransformation G G' u v`
  where same-vertex repetition stops early is provided in `Papers.«arxiv-1404.0931».Errata`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Hanging Trees -/

section HangingTree

/-- `IsHangingTreeAt G S u w` means that `S` induces a tree in `G`, `u ∉ S`, `w ∈ S`, `G.Adj u w`,
and `s(u, w)` is the unique edge of `G` between `Sᶜ` and `S`. -/
def IsHangingTreeAt {V : Type*} (G : SimpleGraph V) (S : Set V) (u w : V) : Prop :=
  (G.induce S).IsTree ∧ u ∉ S ∧ w ∈ S ∧ G.Adj u w ∧
    ∀ x ∉ S, ∀ y ∈ S, G.Adj x y → x = u ∧ y = w

theorem isHangingTreeAt_def {V : Type*} (G : SimpleGraph V) (S : Set V) (u w : V) :
    IsHangingTreeAt G S u w ↔
      (G.induce S).IsTree ∧ u ∉ S ∧ w ∈ S ∧ G.Adj u w ∧
        ∀ x ∉ S, ∀ y ∈ S, G.Adj x y → x = u ∧ y = w :=
  Iff.rfl

@[simp, grind =]
theorem isHangingTreeAt_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {u w : V} :
    IsHangingTreeAt G S u w ↔
      (G.induce S).IsTree ∧ u ∉ S ∧ w ∈ S ∧ G.Adj u w ∧
        ∀ x ∉ S, ∀ y ∈ S, G.Adj x y → x = u ∧ y = w :=
  Iff.rfl

/-- `IsHangingTreeConnectingTo G S u` means `S` is a hanging tree of `G` attached to vertex `u`. -/
def IsHangingTreeConnectingTo {V : Type*} (G : SimpleGraph V) (S : Set V) (u : V) : Prop :=
  ∃ w : V, IsHangingTreeAt G S u w

theorem isHangingTreeConnectingTo_def {V : Type*} (G : SimpleGraph V) (S : Set V) (u : V) :
    IsHangingTreeConnectingTo G S u ↔ ∃ w : V, IsHangingTreeAt G S u w :=
  Iff.rfl

@[simp, grind =]
theorem isHangingTreeConnectingTo_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {u : V} :
    IsHangingTreeConnectingTo G S u ↔ ∃ w : V, IsHangingTreeAt G S u w :=
  Iff.rfl

/-- `IsHangingTree G S` means `S` is a hanging tree of `G` attached to some vertex outside `S`. -/
def IsHangingTree {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u w : V, IsHangingTreeAt G S u w

theorem isHangingTree_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsHangingTree G S ↔ ∃ u w : V, IsHangingTreeAt G S u w :=
  Iff.rfl

@[simp, grind =]
theorem isHangingTree_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsHangingTree G S ↔ ∃ u w : V, IsHangingTreeAt G S u w :=
  Iff.rfl

/-- Every hanging tree of `G` is disjoint from any induced subgraph of minimum degree at least
`2`. -/
theorem disjoint_of_isHangingTreeAt_of_minDegree_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {S K : Set V} {u w : V}
    (hHT : IsHangingTreeAt G S u w)
    (hMin2 : ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard) :
    Disjoint K S := by
  classical
  cases nonempty_fintype V
  rw [Set.disjoint_left]
  intro z₀ hzK hzS
  let KS : Set V := K ∩ S
  have : Nonempty KS := ⟨⟨z₀, hzK, hzS⟩⟩
  let H₁ : SimpleGraph KS := G.induce KS
  let incl : H₁ →g G.induce S := { toFun := fun x ↦ ⟨x.1, x.2.2⟩, map_rel' := fun h ↦ h }
  have hincl_inj : Function.Injective incl :=
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)
  have hsub_acyc : H₁.IsAcyclic := hHT.1.isAcyclic.comap incl hincl_inj
  have hdeg_ge : ∀ x : KS, 2 ≤ H₁.degree x + (if x.1 = w then 1 else 0) := fun x ↦ by
    have hK2 : 2 ≤ (G.induce K).degree ⟨x.1, x.2.1⟩ := by
      simpa [(G.induce K).ncard_neighborSet] using hMin2 ⟨x.1, x.2.1⟩
    rw [← card_neighborFinset_eq_degree] at hK2 ⊢
    let N_K := (G.induce K).neighborFinset ⟨x.1, x.2.1⟩
    change 2 ≤ N_K.card at hK2
    have hsplit := Finset.card_filter_add_card_filter_not (s := N_K) (fun y : K ↦ y.1 ∈ S)
    have hin : (N_K.filter fun y : K ↦ y.1 ∈ S).card ≤ (H₁.neighborFinset x).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective,
        ← Finset.card_image_of_injective (H₁.neighborFinset x) Subtype.val_injective]
      refine Finset.card_le_card fun v hv ↦ ?_
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      rcases Finset.mem_filter.mp hy with ⟨hyN, hyS⟩
      exact Finset.mem_image.mpr ⟨⟨y.1, y.2, hyS⟩,
        (mem_neighborFinset H₁ x ⟨y.1, y.2, hyS⟩).mpr
          ((mem_neighborFinset (G.induce K) ⟨x.1, x.2.1⟩ y).mp hyN), rfl⟩
    have hout : (N_K.filter fun y : K ↦ y.1 ∉ S).card ≤ if x.1 = w then 1 else 0 := by
      by_cases hxw : x.1 = w
      · simp only [hxw, ↓reduceIte]
        by_cases hemp : (N_K.filter fun y : K ↦ y.1 ∉ S) = ∅
        · simp [hemp]
        · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hsub : (N_K.filter fun y : K ↦ y.1 ∉ S) ⊆ {y₀} := fun y hy ↦ by
            have hy1 := Finset.mem_filter.mp hy
            have hy0 := Finset.mem_filter.mp hy₀
            have hadj1 : G.Adj y.1 x.1 := ((mem_neighborFinset (G.induce K) _ y).mp hy1.1).symm
            have hadj0 : G.Adj y₀.1 x.1 := ((mem_neighborFinset (G.induce K) _ y₀).mp hy0.1).symm
            have hu1 := (hHT.2.2.2.2 y.1 hy1.2 x.1 x.2.2 hadj1).1
            have hu0 := (hHT.2.2.2.2 y₀.1 hy0.2 x.1 x.2.2 hadj0).1
            exact Finset.mem_singleton.mpr (Subtype.ext (hu1.trans hu0.symm))
          exact (Finset.card_le_card hsub).trans (by simp)
      · simp only [hxw, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hyS
        have hadj : G.Adj y.1 x.1 := ((mem_neighborFinset (G.induce K) _ y).mp hy).symm
        exact hxw (hHT.2.2.2.2 y.1 hyS x.1 x.2.2 hadj).2
    omega
  have hno_end_deg2 : ∀ (a b : KS) (q : H₁.Walk a b), q.IsPath →
      (∀ (u' v' : KS) (r : H₁.Walk u' v'), r.IsPath → r.length ≤ q.length) →
      2 ≤ H₁.degree a → False := by
    intro a b q hq hqmax hdeg2
    rw [← card_neighborFinset_eq_degree] at hdeg2
    cases q with
    | nil =>
      obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (H₁.neighborFinset a).card)
      have hay₁ : H₁.Adj a y₁ := (mem_neighborFinset H₁ a y₁).mp hy₁
      have hle := hqmax a y₁ (Walk.cons hay₁ Walk.nil)
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hay₁.ne]))
      simp at hle
    | @cons _ c _ hadj₀ q₀ =>
      have hc_mem : c ∈ H₁.neighborFinset a := (mem_neighborFinset H₁ a c).mpr hadj₀
      have her_pos : 0 < ((H₁.neighborFinset a).erase c).card := by
        rw [Finset.card_erase_of_mem hc_mem]; omega
      obtain ⟨y, hy_er⟩ := Finset.card_pos.mp her_pos
      have hyc : y ≠ c := (Finset.mem_erase.mp hy_er).1
      have hay : H₁.Adj a y := (mem_neighborFinset H₁ a y).mp (Finset.mem_erase.mp hy_er).2
      have hy_supp : y ∈ (Walk.cons hadj₀ q₀).support := by
        by_contra hnot
        have hp_ext : (Walk.cons hay.symm (Walk.cons hadj₀ q₀)).IsPath :=
          (Walk.cons_isPath_iff hay.symm _).mpr ⟨hq, hnot⟩
        have hle := hqmax y b _ hp_ext
        simp only [Walk.length_cons] at hle
        omega
      have hy_q0 : y ∈ q₀.support := by
        rcases List.mem_cons.mp hy_supp with rfl | hmem
        · exact absurd hay (H₁.loopless.irrefl y)
        · exact hmem
      obtain ⟨hq₀, ha_not_q0⟩ := (Walk.cons_isPath_iff hadj₀ q₀).mp hq
      let q₁ := q₀.takeUntil y hy_q0
      have hp₂ : (Walk.cons hadj₀ q₁).IsPath :=
        (Walk.cons_isPath_iff hadj₀ q₁).mpr ⟨hq₀.takeUntil hy_q0,
          fun ha_in ↦ ha_not_q0 (Walk.support_takeUntil_subset_support q₀ hy_q0 ha_in)⟩
      have hp₁ : (Walk.cons hay Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hay.ne])
      have hsub_p := isAcyclic_iff_subsingleton_path.mp hsub_acyc
      have heq_w : Walk.cons hadj₀ q₁ = Walk.cons hay Walk.nil :=
        congrArg Subtype.val ((hsub_p a y).elim ⟨_, hp₂⟩ ⟨_, hp₁⟩)
      have hsnd := congrArg Walk.snd heq_w
      simp only [Walk.snd_cons] at hsnd
      exact hyc hsnd.symm
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H₁
  have hab : a ≠ b := by
    rintro rfl
    have hp0 : p = Walk.nil := by
      cases p with
      | nil => rfl
      | @cons _ c _ hadj₀ q₀ =>
        exact absurd q₀.end_mem_support ((Walk.cons_isPath_iff hadj₀ q₀).mp hp).2
    have hdeg1 : 1 ≤ (H₁.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg_ge a; split_ifs at this <;> omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hdeg1
    have hay₁ : H₁.Adj a y₁ := (mem_neighborFinset H₁ a y₁).mp hy₁
    have hle := hmax a y₁ (Walk.cons hay₁ Walk.nil)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hay₁.ne]))
    rw [hp0] at hle
    simp at hle
  by_cases haw : a.1 = w
  · have hbw : b.1 ≠ w := fun hbw ↦ hab (Subtype.ext (haw.trans hbw.symm))
    have hb2 : 2 ≤ H₁.degree b := by have := hdeg_ge b; simp [hbw] at this; omega
    exact hno_end_deg2 b a p.reverse hp.reverse (by simpa [Walk.length_reverse] using hmax) hb2
  · have ha2 : 2 ≤ H₁.degree a := by have := hdeg_ge a; simp [haw] at this; omega
    exact hno_end_deg2 a b p hp hmax ha2

end HangingTree

/-! ### 2. Branch-Transformation and Structural Invariants -/

section BranchTransform

/-- The graph obtained from `G` by deleting the edge `s(u, w)` and adding the edge `s(v, w)`. -/
def branchTransform {V : Type*} (G : SimpleGraph V) (u v w : V) : SimpleGraph V :=
  G.deleteEdges {s(u, w)} ⊔ SimpleGraph.fromEdgeSet {s(v, w)}

theorem branchTransform_def {V : Type*} (G : SimpleGraph V) (u v w : V) :
    branchTransform G u v w = G.deleteEdges {s(u, w)} ⊔ SimpleGraph.fromEdgeSet {s(v, w)} :=
  rfl

@[simp, grind =]
theorem branchTransform_adj {V : Type*} (G : SimpleGraph V) (u v w x y : V) :
    (branchTransform G u v w).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(u, w)) ∨ (s(x, y) = s(v, w) ∧ x ≠ y) := by
  simp [branchTransform, deleteEdges_adj, fromEdgeSet_adj]

/-- `IsBranchTransformation G G' u v` means `G'` is obtained from `G` by a branch-transformation
from vertex `u` to vertex `v`: `G` has at least two pendent vertices, `d_G(u) ≥ 3`, `d_G(v) = 1`,
and there exists a hanging tree `S` of `G` attached to `u` at `w ∈ S` with `v ∉ S` and
`G' = branchTransform G u v w`. -/
def IsBranchTransformation {V : Type*} (G G' : SimpleGraph V) (u v : V) : Prop :=
  2 ≤ pendantCount G ∧
    3 ≤ (G.neighborSet u).ncard ∧
    (G.neighborSet v).ncard = 1 ∧
    ∃ S : Set V, ∃ w : V, IsHangingTreeAt G S u w ∧ v ∉ S ∧ G' = branchTransform G u v w

theorem isBranchTransformation_def {V : Type*} (G G' : SimpleGraph V) (u v : V) :
    IsBranchTransformation G G' u v ↔
      2 ≤ pendantCount G ∧
        3 ≤ (G.neighborSet u).ncard ∧
        (G.neighborSet v).ncard = 1 ∧
        ∃ S : Set V, ∃ w : V, IsHangingTreeAt G S u w ∧ v ∉ S ∧ G' = branchTransform G u v w :=
  Iff.rfl

@[simp, grind =]
theorem isBranchTransformation_iff {V : Type*} {G G' : SimpleGraph V} {u v : V} :
    IsBranchTransformation G G' u v ↔
      2 ≤ pendantCount G ∧
        3 ≤ (G.neighborSet u).ncard ∧
        (G.neighborSet v).ncard = 1 ∧
        ∃ S : Set V, ∃ w : V, IsHangingTreeAt G S u w ∧ v ∉ S ∧ G' = branchTransform G u v w :=
  Iff.rfl

/-- In any branch-transformation from `u` to `v`, `u ≠ v`. -/
theorem IsBranchTransformation.ne_uv {V : Type*} {G G' : SimpleGraph V} {u v : V}
    (h : IsBranchTransformation G G' u v) : u ≠ v := by
  intro huv
  subst huv
  have := h.2.1; have := h.2.2.1; omega

private lemma neighborSet_branchTransform_facts {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {u v w : V}
    (h3 : 3 ≤ (G.neighborSet u).ncard) (h1 : (G.neighborSet v).ncard = 1)
    (hHT : IsHangingTreeAt G S u w) (hvS : v ∉ S) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬G.Adj v w ∧
      (branchTransform G u v w).neighborSet u = G.neighborSet u \ {w} ∧
      (branchTransform G u v w).neighborSet v = insert w (G.neighborSet v) ∧
      ∀ x : V, x ≠ u → x ≠ v →
        ((branchTransform G u v w).neighborSet x).ncard = (G.neighborSet x).ncard := by
  have huv : u ≠ v := fun h ↦ by subst h; omega
  have huw : u ≠ w := fun h ↦ hHT.2.1 (h ▸ hHT.2.2.1)
  have hvw : v ≠ w := fun h ↦ hvS (h ▸ hHT.2.2.1)
  have hnvw : ¬G.Adj v w := fun hadj ↦ huv (hHT.2.2.2.2 v hvS w hHT.2.2.1 hadj).1.symm
  refine ⟨huv, huw, hvw, hnvw, ?_, ?_, ?_⟩
  · ext y
    simp only [mem_neighborSet, branchTransform_adj, Set.mem_sdiff, Set.mem_singleton_iff,
      ne_eq, Sym2.eq_iff]
    grind
  · ext y
    simp only [mem_neighborSet, branchTransform_adj, Set.mem_insert_iff, ne_eq, Sym2.eq_iff]
    grind
  · intro x hxu hxv
    by_cases hxw : x = w
    · subst hxw
      have hset : (branchTransform G u v x).neighborSet x =
          insert v (G.neighborSet x \ {u}) := by
        ext y
        simp only [mem_neighborSet, branchTransform_adj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, ne_eq, Sym2.eq_iff]
        grind
      have hnot_v : v ∉ G.neighborSet x \ {u} := fun hv_in ↦ hnvw hv_in.1.symm
      rw [hset, Set.ncard_insert_of_notMem hnot_v,
        Set.ncard_sdiff_singleton_of_mem hHT.2.2.2.1.symm]
      have hpos : 1 ≤ (G.neighborSet x).ncard := by
        have hle := Set.ncard_le_ncard (s := {u}) (t := G.neighborSet x)
          (Set.singleton_subset_iff.mpr hHT.2.2.2.1.symm)
        simpa using hle
      omega
    · have hset : (branchTransform G u v w).neighborSet x = G.neighborSet x := by
        ext y
        simp only [mem_neighborSet, branchTransform_adj, ne_eq, Sym2.eq_iff]
        grind
      rw [hset]

/-- After branch-transformation from `u` to `v`, $d_{G'}(u) = d_G(u) - 1$. -/
theorem IsBranchTransformation.ncard_neighborSet_u {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    (G'.neighborSet u).ncard = (G.neighborSet u).ncard - 1 := by
  obtain ⟨_, h3, h1, S, w, hHT, hvS, rfl⟩ := h
  have hf := neighborSet_branchTransform_facts h3 h1 hHT hvS
  rw [hf.2.2.2.2.1, Set.ncard_sdiff_singleton_of_mem hHT.2.2.2.1]

/-- After branch-transformation from `u` to `v`, $d_{G'}(u) \ge 2$. -/
theorem IsBranchTransformation.two_le_ncard_neighborSet_u {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    2 ≤ (G'.neighborSet u).ncard := by
  have hu := h.ncard_neighborSet_u
  have h3 := h.2.1
  omega

/-- After branch-transformation from `u` to `v`, $d_{G'}(v) = 2$. -/
theorem IsBranchTransformation.ncard_neighborSet_v {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    (G'.neighborSet v).ncard = 2 := by
  obtain ⟨_, h3, h1, S, w, hHT, hvS, rfl⟩ := h
  have hf := neighborSet_branchTransform_facts h3 h1 hHT hvS
  have hnw : w ∉ G.neighborSet v := hf.2.2.2.1
  rw [hf.2.2.2.2.2.1, Set.ncard_insert_of_notMem hnw, h1]

/-- Branch-transformation from `u` to `v` leaves $d_{G'}(x) = d_G(x)$ for every $x \notin \{u, v\}$.
-/
theorem IsBranchTransformation.ncard_neighborSet_of_ne {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v x : V} (h : IsBranchTransformation G G' u v)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (G'.neighborSet x).ncard = (G.neighborSet x).ncard := by
  obtain ⟨_, h3, h1, S, w, hHT, hvS, rfl⟩ := h
  exact (neighborSet_branchTransform_facts h3 h1 hHT hvS).2.2.2.2.2.2 x hxu hxv

/-- Branch-transformation reduces `pendantCount` by exactly `1`. -/
theorem IsBranchTransformation.pendantCount_eq {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    pendantCount G' = pendantCount G - 1 := by
  have hu' := h.two_le_ncard_neighborSet_u
  have hv' := h.ncard_neighborSet_v
  have hv1 := h.2.2.1
  have hset : {w : V | (G'.neighborSet w).ncard = 1} =
      {w : V | (G.neighborSet w).ncard = 1} \ {v} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hxu : x = u
    · subst hxu; exact ⟨fun hx ↦ by omega, fun ⟨hx, _⟩ ↦ by have := h.2.1; omega⟩
    · by_cases hxv : x = v
      · subst hxv; exact ⟨fun hx ↦ by omega, fun ⟨_, hne⟩ ↦ absurd rfl hne⟩
      · rw [h.ncard_neighborSet_of_ne hxu hxv]
        exact ⟨fun hx ↦ ⟨hx, hxv⟩, fun hx ↦ hx.1⟩
  rw [pendantCount_def, pendantCount_def, hset, Set.ncard_sdiff_singleton_of_mem hv1]

/-- Branch-transformation preserves positive vertex degrees. -/
theorem IsBranchTransformation.one_le_ncard_neighborSet {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v)
    (hpos : ∀ x : V, 1 ≤ (G.neighborSet x).ncard) (x : V) :
    1 ≤ (G'.neighborSet x).ncard := by
  by_cases hxu : x = u
  · subst hxu; have := h.two_le_ncard_neighborSet_u; omega
  · by_cases hxv : x = v
    · subst hxv; rw [h.ncard_neighborSet_v]; omega
    · rw [h.ncard_neighborSet_of_ne hxu hxv]; exact hpos x

/-- Branch-transformation preserves the total number of edges. -/
theorem IsBranchTransformation.card_edgeFinset_eq {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) :
    G'.edgeFinset.card = G.edgeFinset.card := by
  classical
  have huv := h.ne_uv
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hhandG' := G'.sum_degrees_eq_twice_card_edges
  simp_rw [← G.ncard_neighborSet] at hhandG
  simp_rw [← G'.ncard_neighborSet] at hhandG'
  have hvmem : v ∈ Finset.univ := Finset.mem_univ v
  have humem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
  rw [← Finset.sum_erase_add Finset.univ _ hvmem,
    ← Finset.sum_erase_add (Finset.univ.erase v) _ humem] at hhandG hhandG'
  have hrest : ∑ x ∈ (Finset.univ.erase v).erase u, (G'.neighborSet x).ncard =
      ∑ x ∈ (Finset.univ.erase v).erase u, (G.neighborSet x).ncard :=
    Finset.sum_congr rfl fun x hx ↦
      h.ncard_neighborSet_of_ne (Finset.mem_erase.mp hx).1
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
  rw [h.2.2.1] at hhandG
  rw [hrest, h.ncard_neighborSet_u, h.ncard_neighborSet_v] at hhandG'
  have hu3 := h.2.1
  omega

private lemma mem_edges_of_notMem_of_mem {V : Type*} {G : SimpleGraph V} {S : Set V} {u w : V}
    (hHT : IsHangingTreeAt G S u w) :
    ∀ {a b : V} (q : G.Walk a b), a ∉ S → b ∈ S → s(u, w) ∈ q.edges
  | _, _, .nil, ha, hb => False.elim (ha hb)
  | a, _, .cons (v := c) hac q', ha, hb => by
    rw [Walk.edges_cons, List.mem_cons]
    by_cases hc : c ∈ S
    · obtain ⟨rfl, rfl⟩ := hHT.2.2.2.2 a ha c hc hac
      exact Or.inl rfl
    · exact Or.inr (mem_edges_of_notMem_of_mem hHT q' hc hb)

private lemma walk_lift_of_not_mem_edges {V : Type*} {G : SimpleGraph V} {u v w : V} :
    ∀ {a b : V} (q : G.Walk a b), s(u, w) ∉ q.edges → (branchTransform G u v w).Reachable a b
  | _, _, .nil, _ => Reachable.rfl
  | a, _, .cons (v := c) hac q', hnot => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hadj : (branchTransform G u v w).Adj a c :=
      (branchTransform_adj G u v w a c).mpr (Or.inl ⟨hac, Ne.symm hnot.1⟩)
    exact hadj.reachable.trans (walk_lift_of_not_mem_edges q' hnot.2)

/-- Branch-transformation preserves connectedness of finite simple graphs. -/
theorem IsBranchTransformation.connected {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v)
    (hConn : G.Connected) : G'.Connected := by
  classical
  obtain ⟨_, h3, h1, S, w, hHT, hvS, rfl⟩ := h
  have hf := neighborSet_branchTransform_facts h3 h1 hHT hvS
  have hv_adj_w : (branchTransform G u v w).Adj v w :=
    (branchTransform_adj G u v w v w).mpr (Or.inr ⟨rfl, hf.2.2.1⟩)
  have hreach_out : ∀ x : V, x ∉ S → (branchTransform G u v w).Reachable x v := fun x hxS ↦ by
    obtain ⟨p, hp⟩ := (hConn x v).exists_isPath
    have hnot_S : ∀ z ∈ p.support, z ∉ S := fun z hz hzS ↦ by
      have h1_ed : s(u, w) ∈ (p.takeUntil z hz).edges :=
        mem_edges_of_notMem_of_mem hHT (p.takeUntil z hz) hxS hzS
      have h2_rev : s(u, w) ∈ (p.dropUntil z hz).reverse.edges :=
        mem_edges_of_notMem_of_mem hHT (p.dropUntil z hz).reverse hvS hzS
      rw [Walk.edges_reverse, List.mem_reverse] at h2_rev
      have hspec : (p.takeUntil z hz).append (p.dropUntil z hz) = p := p.take_spec hz
      have hnodup : ((p.takeUntil z hz).edges ++ (p.dropUntil z hz).edges).Nodup := by
        rw [← Walk.edges_append, hspec]
        exact hp.isTrail.edges_nodup
      exact (List.nodup_append.mp hnodup).2.2 _ h1_ed _ h2_rev rfl
    have hno_uw : s(u, w) ∉ p.edges := fun hmem ↦ by
      have hw_mem : w ∈ p.support :=
        p.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem)
      exact hnot_S w hw_mem hHT.2.2.1
    exact walk_lift_of_not_mem_edges p hno_uw
  have hreach_in : ∀ z : V, z ∈ S → (branchTransform G u v w).Reachable z v := fun z hzS ↦ by
    obtain ⟨q⟩ := hHT.1.connected ⟨z, hzS⟩ ⟨w, hHT.2.2.1⟩
    have hno_uw : s(u, w) ∉ (q.map (Embedding.induce S).toHom).edges := fun hmem ↦ by
      have hu_mem : u ∈ (q.map (Embedding.induce S).toHom).support :=
        Walk.fst_mem_support_of_mem_edges _ hmem
      rw [Walk.support_map, List.mem_map] at hu_mem
      obtain ⟨y, _, hyu⟩ := hu_mem
      exact hHT.2.1 (hyu ▸ y.2)
    exact (walk_lift_of_not_mem_edges (q.map (Embedding.induce S).toHom) hno_uw).trans
      hv_adj_w.symm.reachable
  have : Nonempty V := ⟨v⟩
  refine ⟨fun x y ↦ ?_⟩
  have hxv : (branchTransform G u v w).Reachable x v :=
    if hx : x ∈ S then hreach_in x hx else hreach_out x hx
  have hyv : (branchTransform G u v w).Reachable y v :=
    if hy : y ∈ S then hreach_in y hy else hreach_out y hy
  exact hxv.trans hyv.symm

/-- Induced subgraphs on sets `K` of minimum degree at least `2` are unchanged by
branch-transformation. -/
theorem IsBranchTransformation.induce_eq_of_minDegree_two {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} {K : Set V}
    (h : IsBranchTransformation G G' u v)
    (hMin2 : ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard) :
    G'.induce K = G.induce K := by
  obtain ⟨_, _, _, S, w, hHT, _, rfl⟩ := h
  have hdisj := disjoint_of_isHangingTreeAt_of_minDegree_two hHT hMin2
  have hwK : w ∉ K := fun hwK ↦ Set.disjoint_left.mp hdisj hwK hHT.2.2.1
  ext ⟨a, haK⟩ ⟨b, hbK⟩
  simp only [induce_adj, branchTransform_adj, ne_eq, Sym2.eq_iff]
  grind

end BranchTransform

/-! ### 3. Strict Decrease of Total Irregularity -/

section Lemma2

/-- Exact total-irregularity difference under branch-transformation: if `G'` is obtained from `G`
by a branch-transformation from `u` to `v`, then
$\mathrm{irr}_t(G') + (2 r + 2) = \mathrm{irr}_t(G)$,
where $r = |\{w \in V \mid 2 \le d_G(w) < d_G(u)\}|$. -/
theorem totalIrregularity_add_eq_of_isBranchTransformation {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    totalIrregularity G' +
        (2 * {w : V | 2 ≤ (G.neighborSet w).ncard ∧
          (G.neighborSet w).ncard < (G.neighborSet u).ncard}.ncard + 2) =
      totalIrregularity G := by
  classical
  have huv := h.ne_uv
  have hu3 := h.2.1
  have hv1 := h.2.2.1
  have hu' := h.ncard_neighborSet_u
  have hv' := h.ncard_neighborSet_v
  let U : Finset V := (Finset.univ.erase v).erase u
  have humem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
  have hvmem : v ∈ Finset.univ := Finset.mem_univ v
  have hsplit : ∀ f : V → ℕ, ∑ x : V, f x = ∑ x ∈ U, f x + f u + f v := fun f ↦ by
    rw [← Finset.sum_erase_add Finset.univ f hvmem,
      ← Finset.sum_erase_add (Finset.univ.erase v) f humem]
  let F : SimpleGraph V → V → V → ℕ := fun H a b ↦
    Int.natAbs (((H.neighborSet a).ncard : ℤ) - ((H.neighborSet b).ncard : ℤ))
  have hsym : ∀ H a b, F H a b = F H b a := fun H a b ↦ by dsimp [F]; omega
  have hdiag : ∀ H a, F H a a = 0 := fun H a ↦ by simp [F]
  have hexpand : ∀ H : SimpleGraph V,
      2 * totalIrregularity H =
        (∑ x ∈ U, ∑ y ∈ U, F H x y) +
          2 * (F H u v + ∑ x ∈ U, (F H u x + F H v x)) := fun H ↦ by
    rw [two_mul_totalIrregularity]
    change ∑ a : V, ∑ b : V, F H a b = _
    rw [hsplit]
    simp only [hsplit (F H u), hsplit (F H v), hdiag, add_zero]
    have hU : ∑ x ∈ U, ∑ b : V, F H x b =
        (∑ x ∈ U, ∑ y ∈ U, F H x y) + ∑ x ∈ U, (F H u x + F H v x) := by
      have h1 : ∀ x ∈ U, ∑ b : V, F H x b =
          (∑ y ∈ U, F H x y) + (F H u x + F H v x) := fun x _ ↦ by
        rw [hsplit (F H x), hsym H x u, hsym H x v]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [hU, hsym H v u, Finset.sum_add_distrib]
    ring
  have hUU : ∑ x ∈ U, ∑ y ∈ U, F G' x y = ∑ x ∈ U, ∑ y ∈ U, F G x y := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxu := (Finset.mem_erase.mp hx).1
    have hxv := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
    have hyu := (Finset.mem_erase.mp hy).1
    have hyv := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1
    dsimp [F]
    rw [h.ncard_neighborSet_of_ne hxu hxv, h.ncard_neighborSet_of_ne hyu hyv]
  have hrcard : {w : V | 2 ≤ (G.neighborSet w).ncard ∧
      (G.neighborSet w).ncard < (G.neighborSet u).ncard}.ncard =
      (U.filter fun x ↦ 2 ≤ (G.neighborSet x).ncard ∧
        (G.neighborSet x).ncard < (G.neighborSet u).ncard).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [U, Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred]
    constructor
    · intro hx
      refine ⟨⟨?_, ?_⟩, hx⟩
      · intro hxu; subst hxu; omega
      · intro hxv; subst hxv; omega
    · exact fun hx ↦ hx.2
  have hterm : ∀ x ∈ U,
      (F G' u x + F G' v x) +
        (if 2 ≤ (G.neighborSet x).ncard ∧
          (G.neighborSet x).ncard < (G.neighborSet u).ncard then 2 else 0) =
      F G u x + F G v x := fun x hx ↦ by
    have hxu := (Finset.mem_erase.mp hx).1
    have hxv := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
    dsimp [F]
    rw [hu', hv', hv1, h.ncard_neighborSet_of_ne hxu hxv]
    split_ifs <;> omega
  have hsum_term :
      (∑ x ∈ U, (F G' u x + F G' v x)) +
        2 * (U.filter fun x ↦ 2 ≤ (G.neighborSet x).ncard ∧
          (G.neighborSet x).ncard < (G.neighborSet u).ncard).card =
      ∑ x ∈ U, (F G u x + F G v x) := by
    have h1 := Finset.sum_congr (s₁ := U) rfl hterm
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm _ 2] at h1
    exact h1
  have huv_term : F G' u v + 2 = F G u v := by
    dsimp [F]
    rw [hu', hv', hv1]
    omega
  have hG_exp := hexpand G
  have hG'_exp := hexpand G'
  rw [hrcard]
  omega

/-- If `G'` is obtained from a finite simple graph `G` by a branch-transformation from `u` to `v`,
then $\mathrm{irr}_t(G') < \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_lt_of_isBranchTransformation {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    totalIrregularity G' < totalIrregularity G := by
  have heq := totalIrregularity_add_eq_of_isBranchTransformation h
  omega

end Lemma2

/-! ### 4. Hanging-Path Construction and Branch-Transformation Criteria -/

section ExistenceCriterion

/-- In any finite simple graph `G`, if `v₁` is a pendent vertex reachable from some vertex `z` of
degree at least `3`, then `G` admits a hanging path `S'` attached to a branch vertex `u'`
(`3 ≤ d_G(u')`) at `w' ∈ S'` such that every vertex in `S'` has degree at most `2` in `G` and `v₁`
is the unique pendent vertex of `G` lying in `S'`. -/
theorem exists_hangingPath_of_reachable_branch {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₁ z : V}
    (hv₁ : (G.neighborSet v₁).ncard = 1)
    (hreach : G.Reachable v₁ z)
    (hz : 3 ≤ (G.neighborSet z).ncard) :
    ∃ (S' : Set V) (u' w' : V),
      IsHangingTreeAt G S' u' w' ∧
      3 ≤ (G.neighborSet u').ncard ∧
      v₁ ∈ S' ∧
      (∀ x ∈ S', (G.neighborSet x).ncard ≤ 2) ∧
      (∀ x ∈ S', (G.neighborSet x).ncard = 1 → x = v₁) := by
  classical
  cases nonempty_fintype V
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hex : ∃ k : ℕ, k ≤ p.length ∧ 3 ≤ G.degree (p.getVert k) :=
    ⟨p.length, le_rfl, by rw [Walk.getVert_length, ← G.ncard_neighborSet]; exact hz⟩
  let k : ℕ := Nat.find hex
  have hk_spec : k ≤ p.length ∧ 3 ≤ G.degree (p.getVert k) := Nat.find_spec hex
  have hk_min : ∀ i < k, G.degree (p.getVert i) ≤ 2 := fun i hi ↦ by
    have hnot := Nat.find_min hex hi
    omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hdeg0 : G.degree v₁ = 1 := by simpa [G.ncard_neighborSet] using hv₁
    have h3 := hk_spec.2
    rw [hk0', Walk.getVert_zero, hdeg0] at h3
    omega
  let S' : Set V := {x : V | ∃ i : Fin k, x = p.getVert i.1}
  let u' : V := p.getVert k
  let w' : V := p.getVert (k - 1)
  have hnodup_idx : ∀ {i j : ℕ}, i ≤ p.length → j ≤ p.length →
      p.getVert i = p.getVert j → i = j := fun {i j} hi hj heq ↦ by
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hi' : i < p.support.length := by omega
    have hj' : j < p.support.length := by omega
    rw [← p.support_getElem_eq_getVert hi', ← p.support_getElem_eq_getVert hj'] at heq
    exact (hp.support_nodup.getElem_inj_iff (i := i) (j := j)).mp heq
  have hu'_notMem : u' ∉ S' := by
    rintro ⟨i, hi⟩
    have := hnodup_idx hk_spec.1 (by omega) hi
    omega
  have hw'_mem : w' ∈ S' := ⟨⟨k - 1, by omega⟩, rfl⟩
  have hv₁_mem : v₁ ∈ S' := ⟨⟨0, hk_pos⟩, p.getVert_zero.symm⟩
  have hadj_consec : ∀ i : ℕ, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi ↦ p.adj_getVert_succ hi
  have hneig_zero : G.neighborFinset (p.getVert 0) = {p.getVert 1} := by
    have h01 : G.Adj (p.getVert 0) (p.getVert 1) := hadj_consec 0 (by omega)
    have hcard1 : (G.neighborFinset (p.getVert 0)).card = 1 := by
      rw [G.card_neighborFinset_eq_degree, Walk.getVert_zero, ← G.ncard_neighborSet, hv₁]
    exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G _ _).mpr h01))
      (by simp [hcard1])).symm
  have hneig_int : ∀ i : ℕ, 0 < i → i < k →
      G.neighborFinset (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} :=
    fun i hi0 hik ↦ by
      have hprev : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        simpa [show i - 1 + 1 = i from by omega] using (hadj_consec (i - 1) (by omega)).symm
      have hnext : G.Adj (p.getVert i) (p.getVert (i + 1)) := hadj_consec i (by omega)
      have hne_pn : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
        have := hnodup_idx (by omega) (by omega) h; omega
      have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
          G.neighborFinset (p.getVert i) := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (mem_neighborFinset G _ _).mpr hprev
        · rw [Finset.mem_singleton.mp hy]; exact (mem_neighborFinset G _ _).mpr hnext
      have hle2 : (G.neighborFinset (p.getVert i)).card ≤ 2 := by
        rw [G.card_neighborFinset_eq_degree]; exact hk_min i hik
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hne_pn]; exact hle2)).symm
  have hiso_path : Nonempty (pathGraph k ≃g G.induce S') := by
    let toS : Fin k → S' := fun i ↦ ⟨p.getVert i.1, ⟨i, rfl⟩⟩
    have hbij : Function.Bijective toS := ⟨fun i j h ↦ Fin.ext
        (hnodup_idx (by omega) (by omega) (congrArg Subtype.val h)),
      fun ⟨y, i, hy⟩ ↦ ⟨i, Subtype.ext hy.symm⟩⟩
    refine ⟨{ toEquiv := Equiv.ofBijective toS hbij, map_rel_iff' := ?_ }⟩
    intro a b
    change G.Adj (p.getVert a.1) (p.getVert b.1) ↔ (pathGraph k).Adj a b
    rw [pathGraph_adj, ← mem_neighborFinset]
    by_cases ha0 : a.1 = 0
    · rw [ha0, hneig_zero, Finset.mem_singleton]
      constructor
      · exact fun h ↦ Or.inl (hnodup_idx (by omega) (by omega) h.symm)
      · rintro (h | h)
        · exact (congrArg p.getVert h).symm
        · omega
    · rw [hneig_int a.1 (by omega) a.2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · have := hnodup_idx (by omega) (by omega) h; omega
        · have := hnodup_idx (by omega) (by omega) h; omega
      · rintro (h | h)
        · exact Or.inr (congrArg p.getVert h.symm)
        · exact Or.inl (congrArg p.getVert (by omega))
  obtain ⟨iso⟩ := hiso_path
  have hTree : (G.induce S').IsTree :=
    iso.isTree_iff.mp (isTree_pathGraph.mpr (by omega))
  have hadj_uw : G.Adj u' w' := by
    dsimp [u', w']
    simpa [show k - 1 + 1 = k from by omega] using (hadj_consec (k - 1) (by omega)).symm
  have hbound : ∀ x ∉ S', ∀ y ∈ S', G.Adj x y → x = u' ∧ y = w' := by
    rintro x hxS y ⟨i, hy⟩ hxy
    subst hy
    have hx_mem : x ∈ G.neighborFinset (p.getVert i.1) := (mem_neighborFinset G _ _).mpr hxy.symm
    by_cases hi0 : i.1 = 0
    · rw [hi0, hneig_zero, Finset.mem_singleton] at hx_mem
      subst hx_mem
      by_cases hk1 : k = 1
      · dsimp [u', w']
        exact ⟨congrArg p.getVert hk1.symm, congrArg p.getVert (by omega)⟩
      · exact absurd ⟨⟨1, by omega⟩, rfl⟩ hxS
    · rw [hneig_int i.1 (by omega) i.2, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with rfl | rfl
      · exact absurd ⟨⟨i.1 - 1, by omega⟩, rfl⟩ hxS
      · by_cases hik : i.1 + 1 = k
        · exact ⟨congrArg p.getVert hik, congrArg p.getVert (by omega)⟩
        · exact absurd ⟨⟨i.1 + 1, by omega⟩, rfl⟩ hxS
  refine ⟨S', u', w', ⟨hTree, hu'_notMem, hw'_mem, hadj_uw, hbound⟩,
    by simpa [G.ncard_neighborSet] using hk_spec.2, hv₁_mem, ?_, ?_⟩
  · rintro x ⟨i, rfl⟩
    rw [G.ncard_neighborSet]
    exact hk_min i.1 i.2
  · rintro x ⟨i, rfl⟩ hx1
    by_cases hi0 : i.1 = 0
    · rw [hi0, Walk.getVert_zero]
    · have hcard2 : (G.neighborFinset (p.getVert i.1)).card = 2 := by
        rw [hneig_int i.1 (by omega) i.2]
        exact Finset.card_pair fun h ↦ by have := hnodup_idx (by omega) (by omega) h; omega
      rw [G.ncard_neighborSet, ← G.card_neighborFinset_eq_degree, hcard2] at hx1
      omega

/-- Sharp same-vertex applicability criterion: a branch-transformation on `G` from the specific
vertex `u` exists if and only if `2 ≤ pendantCount G`, `3 ≤ d_G(u)`, and there exists a hanging
tree `S` of `G` connecting to `u` that omits at least one pendent vertex of `G`. -/
theorem exists_isBranchTransformation_from_same_iff {V : Type*} (G : SimpleGraph V) (u : V) :
    (∃ G' : SimpleGraph V, ∃ v : V, IsBranchTransformation G G' u v) ↔
      2 ≤ pendantCount G ∧
        3 ≤ (G.neighborSet u).ncard ∧
        ∃ S : Set V, IsHangingTreeConnectingTo G S u ∧
          ∃ v ∉ S, (G.neighborSet v).ncard = 1 := by
  constructor
  · rintro ⟨G', v, hp, hu3, hv1, S, w, hHT, hvS, _⟩
    exact ⟨hp, hu3, S, ⟨w, hHT⟩, v, hvS, hv1⟩
  · rintro ⟨hp, hu3, S, ⟨w, hHT⟩, v, hvS, hv1⟩
    exact ⟨branchTransform G u v w, v, hp, hu3, hv1, S, w, hHT, hvS, rfl⟩

/-- Necessary and sufficient criterion for branch-transformation: for any finite simple graph `G`,
a branch-transformation on `G` exists if and only if there exists a vertex `u` with `d_G(u) ≥ 3`
and a hanging tree of `G` connecting to `u`, and `G` has at least two pendent vertices. -/
theorem exists_isBranchTransformation_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ G' : SimpleGraph V, ∃ u v : V, IsBranchTransformation G G' u v) ↔
      (∃ u : V, 3 ≤ (G.neighborSet u).ncard ∧ ∃ S : Set V, IsHangingTreeConnectingTo G S u) ∧
        2 ≤ pendantCount G := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨G', u, v, hp, hu3, _, S, w, hHT, _, _⟩
    exact ⟨⟨u, hu3, S, w, hHT⟩, hp⟩
  · rintro ⟨⟨u, hu3, S, w, hHT⟩, hp⟩
    have hcard_p : 1 < (Finset.univ.filter fun x : V ↦ (G.neighborSet x).ncard = 1).card := by
      have hp' := hp
      rw [pendantCount_eq_card_filter] at hp'
      simp only [G.ncard_neighborSet] at hp' ⊢
      omega
    obtain ⟨v₁, hv₁_mem, v₂, hv₂_mem, hvne⟩ := Finset.one_lt_card.mp hcard_p
    have hv₁ : (G.neighborSet v₁).ncard = 1 := (Finset.mem_filter.mp hv₁_mem).2
    have hv₂ : (G.neighborSet v₂).ncard = 1 := (Finset.mem_filter.mp hv₂_mem).2
    by_cases hv₁S : v₁ ∉ S
    · exact ⟨branchTransform G u v₁ w, u, v₁, hp, hu3, hv₁, S, w, hHT, hv₁S, rfl⟩
    by_cases hv₂S : v₂ ∉ S
    · exact ⟨branchTransform G u v₂ w, u, v₂, hp, hu3, hv₂, S, w, hHT, hv₂S, rfl⟩
    push Not at hv₁S hv₂S
    have hcardS_ge2 : 2 ≤ Fintype.card S := by
      have hne_sub : (⟨v₁, hv₁S⟩ : S) ≠ ⟨v₂, hv₂S⟩ := fun h ↦ hvne (congrArg Subtype.val h)
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨v₁, hv₁S⟩, ⟨v₂, hv₂S⟩, hne_sub⟩
    have hex_branch_S : ∃ z ∈ S, 3 ≤ (G.neighborSet z).ncard := by
      by_contra! hall2
      have hdeg_rel : ∀ x : S,
          G.degree x.1 = (G.induce S).degree x + (if x.1 = w then 1 else 0) := fun x ↦ by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := G.neighborFinset x.1) (· ∈ S)
        have hin : ((G.neighborFinset x.1).filter (· ∈ S)).card =
            ((G.induce S).neighborFinset x).card := by
          refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
            (fun y hy ↦ (mem_neighborFinset (G.induce S) x _).mpr
              ((mem_neighborFinset G x.1 y).mp (Finset.mem_filter.mp hy).1))
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr
              ⟨(mem_neighborFinset G x.1 z.1).mpr
                ((mem_neighborFinset (G.induce S) x z).mp hz), z.2⟩, rfl⟩)
        have hout : ((G.neighborFinset x.1).filter (· ∉ S)).card =
            if x.1 = w then 1 else 0 := by
          by_cases hxw : x.1 = w
          · simp only [hxw, ↓reduceIte]
            have heq : ((G.neighborFinset x.1).filter (· ∉ S)) = {u} := by
              ext y
              simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
              exact ⟨fun ⟨hxy, hyS⟩ ↦ (hHT.2.2.2.2 y hyS x.1 x.2 hxy.symm).1,
                fun hyu ↦ ⟨hyu ▸ hxw ▸ hHT.2.2.2.1.symm, hyu ▸ hHT.2.1⟩⟩
            rw [heq, Finset.card_singleton]
          · simp only [hxw, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y hy hyS
            exact hxw (hHT.2.2.2.2 y hyS x.1 x.2 ((mem_neighborFinset G x.1 y).mp hy).symm).2
        omega
      have hsum_T := (G.induce S).sum_degrees_eq_twice_card_edges
      have hce_T := hHT.1.card_edgeFinset
      have hsum_w : (∑ x : S, if x.1 = w then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨w, hHT.2.2.1⟩]
        · simp
        · intro b _ hb; exact ite_eq_right (fun h : b.1 = w ↦ hb (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_G : ∑ x : S, G.degree x.1 = 2 * Fintype.card S - 1 := by
        simp_rw [hdeg_rel]
        rw [Finset.sum_add_distrib, hsum_T, hsum_w]
        omega
      let a₁ : S := ⟨v₁, hv₁S⟩
      let a₂ : S := ⟨v₂, hv₂S⟩
      have ha_ne : a₁ ≠ a₂ := fun h ↦ hvne (congrArg Subtype.val h)
      have ha₁_deg : G.degree a₁.1 = 1 := by simpa [G.ncard_neighborSet] using hv₁
      have ha₂_deg : G.degree a₂.1 = 1 := by simpa [G.ncard_neighborSet] using hv₂
      have hrest_le : ∑ x ∈ (Finset.univ.erase a₂).erase a₁, G.degree x.1 ≤
          2 * (Fintype.card S - 2) := by
        calc ∑ x ∈ (Finset.univ.erase a₂).erase a₁, G.degree x.1
            ≤ ∑ _ ∈ (Finset.univ.erase a₂).erase a₁, 2 :=
              Finset.sum_le_sum fun x _ ↦
                Nat.lt_succ_iff.mp (by simpa [G.ncard_neighborSet] using hall2 x.1 x.2)
          _ = 2 * (Fintype.card S - 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem
                (Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a₁⟩),
                Finset.card_erase_of_mem (Finset.mem_univ a₂), Finset.card_univ, smul_eq_mul]
              omega
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a₂),
        ← Finset.sum_erase_add (Finset.univ.erase a₂) _
          (Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a₁⟩),
        ha₁_deg, ha₂_deg] at hsum_G
      omega
    obtain ⟨z, hzS, hz3⟩ := hex_branch_S
    obtain ⟨q⟩ := hHT.1.connected ⟨v₁, hv₁S⟩ ⟨z, hzS⟩
    have hreach : G.Reachable v₁ z := ⟨q.map (Embedding.induce S).toHom⟩
    obtain ⟨S', u', w', hHT', hu'3, _, _, huniq_p⟩ :=
      exists_hangingPath_of_reachable_branch hv₁ hreach hz3
    have hv₂_not : v₂ ∉ S' := fun hv₂S' ↦ hvne (huniq_p v₂ hv₂S' hv₂).symm
    exact ⟨branchTransform G u' v₂ w', u', v₂, hp, hu'3, hv₂, S', w', hHT', hv₂_not, rfl⟩

/-- Every connected finite simple graph `G` with at least two pendent vertices and at least one
vertex of degree `≥ 3` admits a branch-transformation `IsBranchTransformation G G' u' v'`. -/
theorem exists_isBranchTransformation_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hConn : G.Connected) (hp : 2 ≤ pendantCount G)
    (hbr : ∃ z : V, 3 ≤ (G.neighborSet z).ncard) :
    ∃ G' : SimpleGraph V, ∃ u' v' : V, IsBranchTransformation G G' u' v' := by
  classical
  cases nonempty_fintype V
  obtain ⟨z, hz3⟩ := hbr
  have hcard_p : 1 < (Finset.univ.filter fun x : V ↦ (G.neighborSet x).ncard = 1).card := by
    have hp' := hp
    rw [pendantCount_eq_card_filter] at hp'
    simp only [G.ncard_neighborSet] at hp' ⊢
    omega
  obtain ⟨v₁, hv₁_mem, v₂, hv₂_mem, hvne⟩ := Finset.one_lt_card.mp hcard_p
  have hv₁ : (G.neighborSet v₁).ncard = 1 := (Finset.mem_filter.mp hv₁_mem).2
  have hv₂ : (G.neighborSet v₂).ncard = 1 := (Finset.mem_filter.mp hv₂_mem).2
  obtain ⟨S', u', w', hHT', hu'3, _, _, huniq_p⟩ :=
    exists_hangingPath_of_reachable_branch hv₁ (hConn v₁ z) hz3
  have hv₂_not : v₂ ∉ S' := fun hv₂S' ↦ hvne (huniq_p v₂ hv₂S' hv₂).symm
  exact ⟨branchTransform G u' v₂ w', u', v₂, hp, hu'3, hv₂, S', w', hHT', hv₂_not, rfl⟩

/-- Iterated branch-transformation from a fixed vertex `u`: starting from any finite simple graph
`G` with `2 ≤ (G.neighborSet u).ncard`, repeating branch-transformations from `u` terminates at a
graph `G_star` satisfying `totalIrregularity G_star ≤ totalIrregularity G` and either
`(G_star.neighborSet u).ncard = 2`, `pendantCount G_star ≤ 1`, or absence of any hanging tree of
`G_star` connecting to `u` that omits a pendent vertex of `G_star`, with strict inequality
`totalIrregularity G_star < totalIrregularity G` whenever `G_star ≠ G`. -/
theorem exists_iterated_branchTransformation_from_same {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (hu2 : 2 ≤ (G.neighborSet u).ncard) :
    ∃ G_star : SimpleGraph V,
      Relation.ReflTransGen (fun H₁ H₂ ↦ ∃ v : V, IsBranchTransformation H₁ H₂ u v) G G_star ∧
      ((G_star.neighborSet u).ncard = 2 ∨
        pendantCount G_star ≤ 1 ∨
        ¬∃ S : Set V, IsHangingTreeConnectingTo G_star S u ∧
          ∃ v ∉ S, (G_star.neighborSet v).ncard = 1) ∧
      totalIrregularity G_star ≤ totalIrregularity G ∧
      (G_star ≠ G → totalIrregularity G_star < totalIrregularity G) := by
  suffices ∀ (k : ℕ) (H : SimpleGraph V), pendantCount H ≤ k → 2 ≤ (H.neighborSet u).ncard →
      ∃ G_star : SimpleGraph V,
        Relation.ReflTransGen (fun H₁ H₂ ↦ ∃ v : V, IsBranchTransformation H₁ H₂ u v) H G_star ∧
        ((G_star.neighborSet u).ncard = 2 ∨
          pendantCount G_star ≤ 1 ∨
          ¬∃ S : Set V, IsHangingTreeConnectingTo G_star S u ∧
            ∃ v ∉ S, (G_star.neighborSet v).ncard = 1) ∧
        totalIrregularity G_star ≤ totalIrregularity H ∧
        (G_star ≠ H → totalIrregularity G_star < totalIrregularity H) from
    this (pendantCount G) G le_rfl hu2
  intro k
  induction k with
  | zero =>
    intro H hk _
    exact ⟨H, .refl, Or.inr (Or.inl (by omega)), le_rfl, fun hne ↦ absurd rfl hne⟩
  | succ k ih =>
    intro H hk hHu2
    by_cases hstep : ∃ H' : SimpleGraph V, ∃ v : V, IsBranchTransformation H H' u v
    · obtain ⟨H', v, hBT⟩ := hstep
      have hkp : pendantCount H' ≤ k := by
        have hp := hBT.pendantCount_eq
        have hp2 := hBT.1
        omega
      have hlt : totalIrregularity H' < totalIrregularity H :=
        totalIrregularity_lt_of_isBranchTransformation hBT
      obtain ⟨G_star, hrel, hstop, hle, _⟩ := ih H' hkp hBT.two_le_ncard_neighborSet_u
      exact ⟨G_star, .head ⟨v, hBT⟩ hrel, hstop, (hle.trans_lt hlt).le,
        fun _ ↦ hle.trans_lt hlt⟩
    · refine ⟨H, .refl, ?_, le_rfl, fun hne ↦ absurd rfl hne⟩
      rw [exists_isBranchTransformation_from_same_iff] at hstep
      by_cases hp : pendantCount H ≤ 1
      · exact Or.inr (Or.inl hp)
      · by_cases hu3 : 3 ≤ (H.neighborSet u).ncard
        · exact Or.inr (Or.inr fun hex ↦ hstep ⟨by omega, hu3, hex⟩)
        · exact Or.inl (by omega)

/-- Iterated branch-transformation with unrestricted source selection: starting from any finite
simple graph `G`, repeating branch-transformations terminates at a graph `G_star` satisfying
`totalIrregularity G_star ≤ totalIrregularity G` and either `pendantCount G_star ≤ 1` or absence of
any vertex of degree `≥ 3` with a hanging tree connecting to it, with
`totalIrregularity G_star < totalIrregularity G` whenever `G_star ≠ G`. -/
theorem exists_iterated_branchTransformation {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G_star : SimpleGraph V,
      Relation.ReflTransGen (fun H₁ H₂ ↦ ∃ u v : V, IsBranchTransformation H₁ H₂ u v) G G_star ∧
      (pendantCount G_star ≤ 1 ∨
        ¬∃ u : V, 3 ≤ (G_star.neighborSet u).ncard ∧
          ∃ S : Set V, IsHangingTreeConnectingTo G_star S u) ∧
      totalIrregularity G_star ≤ totalIrregularity G ∧
      (G_star ≠ G → totalIrregularity G_star < totalIrregularity G) := by
  suffices ∀ (k : ℕ) (H : SimpleGraph V), pendantCount H ≤ k →
      ∃ G_star : SimpleGraph V,
        Relation.ReflTransGen (fun H₁ H₂ ↦ ∃ u v : V, IsBranchTransformation H₁ H₂ u v) H G_star ∧
        (pendantCount G_star ≤ 1 ∨
          ¬∃ u : V, 3 ≤ (G_star.neighborSet u).ncard ∧
            ∃ S : Set V, IsHangingTreeConnectingTo G_star S u) ∧
        totalIrregularity G_star ≤ totalIrregularity H ∧
        (G_star ≠ H → totalIrregularity G_star < totalIrregularity H) from
    this (pendantCount G) G le_rfl
  intro k
  induction k with
  | zero =>
    intro H hk
    exact ⟨H, .refl, Or.inl (by omega), le_rfl, fun hne ↦ absurd rfl hne⟩
  | succ k ih =>
    intro H hk
    by_cases hstep : ∃ H' : SimpleGraph V, ∃ u v : V, IsBranchTransformation H H' u v
    · obtain ⟨H', u, v, hBT⟩ := hstep
      have hkp : pendantCount H' ≤ k := by
        have hp := hBT.pendantCount_eq
        have hp2 := hBT.1
        omega
      have hlt : totalIrregularity H' < totalIrregularity H :=
        totalIrregularity_lt_of_isBranchTransformation hBT
      obtain ⟨G_star, hrel, hstop, hle, _⟩ := ih H' hkp
      exact ⟨G_star, .head ⟨u, v, hBT⟩ hrel, hstop, (hle.trans_lt hlt).le,
        fun _ ↦ hle.trans_lt hlt⟩
    · refine ⟨H, .refl, ?_, le_rfl, fun hne ↦ absurd rfl hne⟩
      rw [exists_isBranchTransformation_iff] at hstep
      by_cases hp : pendantCount H ≤ 1
      · exact Or.inl hp
      · exact Or.inr fun hex ↦ hstep ⟨hex, by omega⟩

end ExistenceCriterion

end Papers.arxiv_1404_0931
