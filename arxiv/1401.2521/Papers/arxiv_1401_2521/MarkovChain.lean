module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2521.Defs
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Motivating Markov Chain on Labeled Trees

Formalizes the motivating Markov chain $(A_t^n)$ on `LabeledTree n` (`n ≥ 2`) from Attila Deák,
*Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201): edge-swap
tree preservation (`swapEdgeGraph`, `swapEdgeGraph_isTree`, `swapLabeledTree`), transition kernel
`deakStepProb` (`deakStepProb_nonneg`, `sum_deakStepProb`, `deakStepProb_self`,
`deakStepProb_self_pos`), reversibility and stationarity of `Π_n`
(`deakStepProb_detailed_balance`, `deakStepProb_stationary`), and the multi-step kernel
`deakChainStep` (`deakChainStep_nonneg`, `sum_deakChainStep`, `deakChainStep_irreducible`),
corresponding to Section 1 (`main.tex` 61–76).
-/

public section

namespace Papers.arxiv_1401_2521

open scoped Nat

private lemma cIte_pos {α : Type*} {p : Prop} (hp : p) {a b : α} :
    @ite α p (Classical.propDecidable _) a b = a :=
  (@ite_eq_left_iff _ p (Classical.propDecidable _) a b).mpr (absurd hp)

private lemma cIte_neg {α : Type*} {p : Prop} (hp : ¬ p) {a b : α} :
    @ite α p (Classical.propDecidable _) a b = b :=
  (@ite_eq_right_iff _ p (Classical.propDecidable _) a b).mpr (fun h ↦ absurd h hp)

private lemma cIte_and_left {α : Type*} {p q : Prop} (hp : p) {a b : α} :
    @ite α (p ∧ q) (Classical.propDecidable _) a b =
      @ite α q (Classical.propDecidable _) a b := by
  by_cases hq : q <;> [rw [cIte_pos ⟨hp, hq⟩, cIte_pos hq];
    rw [cIte_neg (fun h ↦ hq h.2), cIte_neg hq]]

/-! ### 1. Edge-Swap Operation and Tree Preservation -/

section EdgeSwap

/-- Remove `s(x, vOld)` from `G` and insert `s(x, vNew)` when `x ≠ vNew` (leaving `G` unchanged
when `x = vNew`). -/
noncomputable def swapEdgeGraph {V : Type*} (G : SimpleGraph V) (x vOld vNew : V) :
    SimpleGraph V :=
  @ite (SimpleGraph V) (x = vNew) (Classical.propDecidable _) G
    (G.deleteEdges {s(x, vOld)} ⊔ SimpleGraph.edge x vNew)

theorem swapEdgeGraph_def {V : Type*} (G : SimpleGraph V) (x vOld vNew : V) :
    swapEdgeGraph G x vOld vNew =
      @ite (SimpleGraph V) (x = vNew) (Classical.propDecidable _) G
        (G.deleteEdges {s(x, vOld)} ⊔ SimpleGraph.edge x vNew) := by rfl

/-- Swapping `s(x, vOld)` to `s(x, x)` leaves the graph unchanged. -/
@[simp] theorem swapEdgeGraph_self {V : Type*} (G : SimpleGraph V) (x vOld : V) :
    swapEdgeGraph G x vOld x = G := by rw [swapEdgeGraph_def, cIte_pos rfl]

/-- Explicit form of `swapEdgeGraph` when `x ≠ vNew`. -/
theorem swapEdgeGraph_of_ne {V : Type*} (G : SimpleGraph V) {x vOld vNew : V} (h : x ≠ vNew) :
    swapEdgeGraph G x vOld vNew = G.deleteEdges {s(x, vOld)} ⊔ SimpleGraph.edge x vNew := by
  rw [swapEdgeGraph_def, cIte_neg h]

/-- Adjacency characterization of `swapEdgeGraph` when `x ≠ vNew`. -/
theorem swapEdgeGraph_adj_of_ne {V : Type*} (G : SimpleGraph V) {x vOld vNew : V} (h : x ≠ vNew)
    (u w : V) :
    (swapEdgeGraph G x vOld vNew).Adj u w ↔
      (G.Adj u w ∧ s(u, w) ≠ s(x, vOld)) ∨ s(u, w) = s(x, vNew) := by
  rw [swapEdgeGraph_of_ne G h, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, SimpleGraph.adj_edge]
  refine or_congr Iff.rfl ⟨fun ⟨hs, _⟩ ↦ hs.symm, fun hs ↦ ⟨hs.symm, fun heq ↦ ?_⟩⟩
  subst heq; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h rfl

private lemma sym2_ne_of_adj_adj_ne {V : Type*} {G : SimpleGraph V} {x vOld vNew : V}
    (h₂ : G.Adj vOld vNew) (hxn : x ≠ vNew) : s(vOld, vNew) ≠ s(x, vOld) := fun he ↦ by
  rcases Sym2.eq_iff.mp he with ⟨_, hnv⟩ | ⟨_, hnx⟩; exacts [h₂.ne hnv.symm, hxn hnx.symm]

private lemma not_reachable_deleteEdges_of_tree {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {x vOld vNew : V} (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew)
    (hxn : x ≠ vNew) : ¬ (G.deleteEdges {s(x, vOld)}).Reachable x vNew := fun hr ↦
  (SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h₁))
    (hr.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h₂, sym2_ne_of_adj_adj_ne h₂ hxn⟩).reachable.symm)

/-- Swapping `s(x, vOld)` to `s(x, vNew)` along `x — vOld — vNew` preserves `IsTree`. -/
theorem swapEdgeGraph_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {x vOld vNew : V}
    (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) : (swapEdgeGraph G x vOld vNew).IsTree := by
  by_cases hxn : x = vNew
  · subst hxn; simpa only [swapEdgeGraph_self] using hT
  · rw [swapEdgeGraph_of_ne G hxn]
    have hacyc : (G.deleteEdges {s(x, vOld)} ⊔ SimpleGraph.edge x vNew).IsAcyclic :=
      (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable
        (not_reachable_deleteEdges_of_tree hT h₁ h₂ hxn)
    have hreach : (G.deleteEdges {s(x, vOld)} ⊔ SimpleGraph.edge x vNew).Reachable x vOld :=
      ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.edge_adj x vNew x vNew).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hxn⟩))).reachable.trans ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inl (SimpleGraph.deleteEdges_adj.mpr
            ⟨h₂, sym2_ne_of_adj_adj_ne h₂ hxn⟩))).symm.reachable
    have _ : Nonempty V := hT.connected.nonempty
    refine ⟨⟨fun u v ↦ ?_⟩, hacyc⟩
    obtain ⟨p⟩ := hT.connected u v
    induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      refine .trans ?_ ih
      by_cases hs : s(a, b) = s(x, vOld)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hreach, hreach.symm]
      · exact ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hs⟩))).reachable

/-- Edge-swap operator on `LabeledTree n`. -/
noncomputable def swapLabeledTree {n : ℕ} (T : LabeledTree n) (x vOld vNew : Fin n)
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) : LabeledTree n :=
  ⟨swapEdgeGraph T.1 x vOld vNew, swapEdgeGraph_isTree T.2 h₁ h₂⟩

theorem swapLabeledTree_def {n : ℕ} (T : LabeledTree n) (x vOld vNew : Fin n)
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) :
    (swapLabeledTree T x vOld vNew h₁ h₂).1 = swapEdgeGraph T.1 x vOld vNew := by rfl

private lemma not_adj_of_tree_move {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {x vOld vNew : V} (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) (hxn : x ≠ vNew) :
    ¬ G.Adj x vNew := fun hadj ↦ by
  have hne : s(x, vNew) ≠ s(x, vOld) := fun he ↦ by
    rcases Sym2.eq_iff.mp he with ⟨_, hnv⟩ | ⟨hxo, _⟩; exacts [h₂.ne hnv.symm, h₁.ne hxo]
  exact not_reachable_deleteEdges_of_tree hT h₁ h₂ hxn
    (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable

private lemma edgeSet_swapEdgeGraph {V : Type*} {G : SimpleGraph V} {x vOld vNew : V}
    (hxn : x ≠ vNew) :
    (swapEdgeGraph G x vOld vNew).edgeSet = insert s(x, vNew) (G.edgeSet \ {s(x, vOld)}) := by
  rw [swapEdgeGraph_of_ne G hxn, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
    SimpleGraph.edgeSet_edge_of_ne hxn, Set.union_singleton]

private lemma edgeSet_sdiff_swapEdgeGraph {V : Type*} {G : SimpleGraph V} {x vOld vNew : V}
    (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) (hxn : x ≠ vNew) :
    G.edgeSet \ (swapEdgeGraph G x vOld vNew).edgeSet = {s(x, vOld)} := by
  rw [edgeSet_swapEdgeGraph hxn]
  have hne : s(x, vOld) ≠ s(x, vNew) := fun he ↦ by
    rcases Sym2.eq_iff.mp he with ⟨_, hov⟩ | ⟨_, hox⟩; exacts [h₂.ne hov, h₁.ne hox.symm]
  ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨heG, hnot⟩ ↦ by_contra fun hn ↦ hnot (Or.inr ⟨heG, hn⟩),
    by rintro rfl; exact ⟨G.mem_edgeSet.mpr h₁, fun ho ↦ ho.elim hne (fun ⟨_, hr⟩ ↦ hr rfl)⟩⟩

private lemma swapEdgeGraph_edgeSet_sdiff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {x vOld vNew : V} (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) (hxn : x ≠ vNew) :
    (swapEdgeGraph G x vOld vNew).edgeSet \ G.edgeSet = {s(x, vNew)} := by
  rw [edgeSet_swapEdgeGraph hxn]
  have hnotG : s(x, vNew) ∉ G.edgeSet := G.mem_edgeSet.not.mpr (not_adj_of_tree_move hT h₁ h₂ hxn)
  ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim id (fun ⟨heG, _⟩ ↦ (hne heG).elim),
    by rintro rfl; exact ⟨Or.inl rfl, hnotG⟩⟩

private lemma swapEdgeGraph_eq_self_iff {V : Type*} {G : SimpleGraph V} {x vOld vNew : V}
    (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) : swapEdgeGraph G x vOld vNew = G ↔ x = vNew := by
  refine ⟨fun heq ↦ by_contra fun hxn ↦ ?_, fun h ↦ h ▸ swapEdgeGraph_self G x vOld⟩
  have hm : s(x, vOld) ∈ G.edgeSet \ (swapEdgeGraph G x vOld vNew).edgeSet := by
    rw [edgeSet_sdiff_swapEdgeGraph h₁ h₂ hxn]; exact Set.mem_singleton _
  rw [heq, Set.sdiff_self] at hm; exact hm

private lemma swapEdgeGraph_inj_of_ne {V : Type*} {G G' : SimpleGraph V} (hT : G.IsTree)
    (hne : G' ≠ G) {x₁ vOld₁ vNew₁ x₂ vOld₂ vNew₂ : V} (h₁₁ : G.Adj x₁ vOld₁)
    (h₂₁ : G.Adj vOld₁ vNew₁) (heq₁ : swapEdgeGraph G x₁ vOld₁ vNew₁ = G')
    (h₁₂ : G.Adj x₂ vOld₂) (h₂₂ : G.Adj vOld₂ vNew₂)
    (heq₂ : swapEdgeGraph G x₂ vOld₂ vNew₂ = G') : x₁ = x₂ ∧ vOld₁ = vOld₂ ∧ vNew₁ = vNew₂ := by
  have hx₁ : x₁ ≠ vNew₁ := fun h ↦ hne (by rw [← heq₁, h, swapEdgeGraph_self])
  have hx₂ : x₂ ≠ vNew₂ := fun h ↦ hne (by rw [← heq₂, h, swapEdgeGraph_self])
  have hsOld : s(x₁, vOld₁) = s(x₂, vOld₂) := Set.singleton_eq_singleton_iff.mp <| by
    rw [← edgeSet_sdiff_swapEdgeGraph h₁₁ h₂₁ hx₁, heq₁, ← heq₂,
      edgeSet_sdiff_swapEdgeGraph h₁₂ h₂₂ hx₂]
  have hsNew : s(x₁, vNew₁) = s(x₂, vNew₂) := Set.singleton_eq_singleton_iff.mp <| by
    rw [← swapEdgeGraph_edgeSet_sdiff hT h₁₁ h₂₁ hx₁, heq₁, ← heq₂,
      swapEdgeGraph_edgeSet_sdiff hT h₁₂ h₂₂ hx₂]
  rcases Sym2.eq_iff.mp hsOld with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp hsNew with ⟨ha, hb⟩ | ⟨ha, _⟩
  exacts [⟨rfl, rfl, hb⟩, (hx₂ ha).elim, (h₁₂.ne ha.symm).elim, (h₂₂.ne ha).elim]

private lemma swapEdgeGraph_involutive {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {x vOld vNew : V} (h₁ : G.Adj x vOld) (h₂ : G.Adj vOld vNew) (hxn : x ≠ vNew) :
    (swapEdgeGraph G x vOld vNew).Adj x vNew ∧ (swapEdgeGraph G x vOld vNew).Adj vNew vOld ∧
      swapEdgeGraph (swapEdgeGraph G x vOld vNew) x vNew vOld = G := by
  refine ⟨(swapEdgeGraph_adj_of_ne G hxn x vNew).mpr (Or.inr rfl),
    (swapEdgeGraph_adj_of_ne G hxn vNew vOld).mpr
      (Or.inl ⟨h₂.symm, by rw [Sym2.eq_swap]; exact sym2_ne_of_adj_adj_ne h₂ hxn⟩),
    SimpleGraph.edgeSet_inj.mp ?_⟩
  rw [edgeSet_swapEdgeGraph h₁.ne, edgeSet_swapEdgeGraph hxn]
  have hnm : s(x, vNew) ∉ G.edgeSet \ {s(x, vOld)} :=
    fun h ↦ G.mem_edgeSet.not.mpr (not_adj_of_tree_move hT h₁ h₂ hxn) h.1
  rw [Set.insert_sdiff_self_of_notMem hnm, Set.insert_sdiff_singleton,
    Set.insert_eq_self.mpr (G.mem_edgeSet.mpr h₁)]

private lemma treeDeg_swapLabeledTree_vOld {n : ℕ} (T : LabeledTree n) {x vOld vNew : Fin n}
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) (hxn : x ≠ vNew) :
    treeDeg (swapLabeledTree T x vOld vNew h₁ h₂) vOld = treeDeg T vOld - 1 := by
  have hset : (swapLabeledTree T x vOld vNew h₁ h₂).1.neighborSet vOld =
      T.1.neighborSet vOld \ {x} := by
    ext y; simp only [SimpleGraph.mem_neighborSet, swapLabeledTree_def,
      swapEdgeGraph_adj_of_ne _ hxn, Set.mem_sdiff, Set.mem_singleton_iff, ne_eq, Sym2.eq_iff,
      h₁.ne.symm, h₂.ne, eq_false, false_and, true_and, false_or, or_false, not_false_eq_true]
  rw [treeDeg_def, hset, Set.ncard_sdiff_singleton_of_mem h₁.symm, ← treeDeg_def]

private lemma treeDeg_swapLabeledTree_vNew {n : ℕ} (T : LabeledTree n) {x vOld vNew : Fin n}
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) (hxn : x ≠ vNew) :
    treeDeg (swapLabeledTree T x vOld vNew h₁ h₂) vNew = treeDeg T vNew + 1 := by
  have hnotAdj : ¬ T.1.Adj vNew x := fun h ↦ not_adj_of_tree_move T.2 h₁ h₂ hxn h.symm
  have hset : (swapLabeledTree T x vOld vNew h₁ h₂).1.neighborSet vNew =
      insert x (T.1.neighborSet vNew) := by
    ext y; simp only [SimpleGraph.mem_neighborSet, swapLabeledTree_def,
      swapEdgeGraph_adj_of_ne _ hxn, Set.mem_insert_iff, ne_eq, Sym2.eq_iff, hxn.symm, h₂.ne.symm,
      eq_false, false_and, true_and, false_or, or_false, not_false_eq_true, and_true, or_comm]
  rw [treeDeg_def, hset, Set.ncard_insert_of_notMem hnotAdj (T.1.neighborSet vNew).toFinite,
    ← treeDeg_def]

private lemma treeDeg_swapLabeledTree_of_ne {n : ℕ} (T : LabeledTree n) {x vOld vNew w : Fin n}
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) (hxn : x ≠ vNew)
    (hwo : w ≠ vOld) (hwn : w ≠ vNew) :
    treeDeg (swapLabeledTree T x vOld vNew h₁ h₂) w = treeDeg T w := by
  by_cases hwx : w = x
  · subst hwx
    have hnm : vNew ∉ T.1.neighborSet w \ {vOld} := fun h ↦ not_adj_of_tree_move T.2 h₁ h₂ hxn h.1
    have hset : (swapLabeledTree T w vOld vNew h₁ h₂).1.neighborSet w =
        insert vNew (T.1.neighborSet w \ {vOld}) := by
      ext y; simp only [SimpleGraph.mem_neighborSet, swapLabeledTree_def,
        swapEdgeGraph_adj_of_ne _ hxn, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        ne_eq, Sym2.eq_iff, h₁.ne, hxn, false_and, true_and, false_or, or_comm]
    have hpos : 0 < treeDeg T w := by
      rw [treeDeg_def]; exact (Set.ncard_pos (T.1.neighborSet w).toFinite).mpr ⟨vOld, h₁⟩
    rw [treeDeg_def, hset, Set.ncard_insert_of_notMem hnm (T.1.neighborSet w \ {vOld}).toFinite,
      Set.ncard_sdiff_singleton_of_mem h₁, ← treeDeg_def]; omega
  · have hset : (swapLabeledTree T x vOld vNew h₁ h₂).1.neighborSet w = T.1.neighborSet w := by
      ext y; simp only [SimpleGraph.mem_neighborSet, swapLabeledTree_def,
        swapEdgeGraph_adj_of_ne _ hxn, ne_eq, Sym2.eq_iff, hwx, hwo, hwn, eq_false, false_and,
        or_self, not_false_eq_true, and_true, or_false]
    rw [treeDeg_def, hset, ← treeDeg_def]

private lemma deakTreeWeight_swapLabeledTree {n : ℕ} (T : LabeledTree n) {x vOld vNew : Fin n}
    (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) (hxn : x ≠ vNew) :
    deakTreeWeight T * treeDeg (swapLabeledTree T x vOld vNew h₁ h₂) vNew =
      deakTreeWeight (swapLabeledTree T x vOld vNew h₁ h₂) * treeDeg T vOld := by
  let T' := swapLabeledTree T x vOld vNew h₁ h₂
  have hpos : 0 < treeDeg T vOld := by
    rw [treeDeg_def]; exact (Set.ncard_pos (T.1.neighborSet vOld).toFinite).mpr ⟨x, h₁.symm⟩
  have hvOld : (treeDeg T vOld)! = treeDeg T vOld * (treeDeg T' vOld)! := by
    rw [treeDeg_swapLabeledTree_vOld T h₁ h₂ hxn, (Nat.mul_factorial_pred hpos.ne').symm]
  have hvNew : (treeDeg T' vNew)! = treeDeg T' vNew * (treeDeg T vNew)! := by
    rw [treeDeg_swapLabeledTree_vNew T h₁ h₂ hxn, Nat.factorial_succ]
  have hrest : ∏ i ∈ (Finset.univ.erase vOld).erase vNew, (treeDeg T i)! =
      ∏ i ∈ (Finset.univ.erase vOld).erase vNew, (treeDeg T' i)! :=
    Finset.prod_congr rfl fun i hi ↦ treeDeg_swapLabeledTree_of_ne T h₁ h₂ hxn
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1 ▸ rfl
  have hm : vNew ∈ Finset.univ.erase vOld := Finset.mem_erase.mpr ⟨h₂.ne.symm, Finset.mem_univ _⟩
  rw [deakTreeWeight_def, deakTreeWeight_def,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ (treeDeg T i)!) (Finset.mem_univ vOld),
    ← Finset.mul_prod_erase (Finset.univ.erase vOld) (fun i ↦ (treeDeg T i)!) hm,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ (treeDeg T' i)!) (Finset.mem_univ vOld),
    ← Finset.mul_prod_erase (Finset.univ.erase vOld) (fun i ↦ (treeDeg T' i)!) hm,
    hrest, hvOld, hvNew]; ring

end EdgeSwap

/-! ### 2. One-Step Transition Probability Kernel `deakStepProb` -/

section StepProb

/-- One-step transition probability `P(T, T')` of Deák's motivating Markov chain `(A_t^n)` on
`LabeledTree n` (`n ≥ 2`). -/
noncomputable def deakStepProb {n : ℕ} (_hn : 2 ≤ n) (T T' : LabeledTree n) : ℝ :=
  ∑ x : Fin n, ∑ vOld : Fin n, ∑ vNew : Fin n,
    @ite ℝ (T.1.Adj x vOld ∧ T.1.Adj vOld vNew ∧ swapEdgeGraph T.1 x vOld vNew = T'.1)
      (Classical.propDecidable _)
      ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0

theorem deakStepProb_def {n : ℕ} (hn : 2 ≤ n) (T T' : LabeledTree n) :
    deakStepProb hn T T' = ∑ x : Fin n, ∑ vOld : Fin n, ∑ vNew : Fin n,
      @ite ℝ (T.1.Adj x vOld ∧ T.1.Adj vOld vNew ∧ swapEdgeGraph T.1 x vOld vNew = T'.1)
        (Classical.propDecidable _)
        ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0 := by rfl

/-- Every transition probability `deakStepProb hn T T'` is nonnegative. -/
theorem deakStepProb_nonneg {n : ℕ} (hn : 2 ≤ n) (T T' : LabeledTree n) :
    0 ≤ deakStepProb hn T T' := by
  rw [deakStepProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

private lemma sum_ite_adj_const {n : ℕ} (T : LabeledTree n) (v : Fin n) (c : ℝ) :
    (∑ w : Fin n, @ite ℝ (T.1.Adj v w) (Classical.propDecidable _) c 0) =
      (treeDeg T v : ℝ) * c := by
  classical
  have hcard : (Finset.univ.filter (fun w : Fin n ↦ T.1.Adj v w)).card = treeDeg T v := by
    rw [treeDeg_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma sum_adj_inner {n : ℕ} (T : LabeledTree n) (vOld : Fin n) (c : ℝ)
    (f : Fin n → Fin n → ℝ) (hf : ∀ x, T.1.Adj x vOld → (∑ vNew : Fin n, f x vNew) = c)
    (hf0 : ∀ x, ¬ T.1.Adj x vOld → (∑ vNew : Fin n, f x vNew) = 0) :
    (∑ x : Fin n, ∑ vNew : Fin n, f x vNew) = (treeDeg T vOld : ℝ) * c := by
  have h (x : Fin n) : (∑ vNew : Fin n, f x vNew) =
      @ite ℝ (T.1.Adj vOld x) (Classical.propDecidable _) c 0 := by
    by_cases hx : T.1.Adj x vOld
    · rw [cIte_pos hx.symm, hf x hx]
    · rw [cIte_neg (fun h ↦ hx h.symm), hf0 x hx]
  simp_rw [h, sum_ite_adj_const]

private lemma two_mul_sub_one_cast {n : ℕ} (hn : 2 ≤ n) :
    ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num

private lemma two_mul_sub_one_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < ((2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (n - 1))

/-- Row-stochasticity of `deakStepProb`: for every tree `T`, `∑ T', P(T, T') = 1`. -/
theorem sum_deakStepProb {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    ∑ T' : LabeledTree n, deakStepProb hn T T' = 1 := by
  simp only [deakStepProb_def]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (LabeledTree n)))]
  have hT' (x vOld vNew : Fin n) : (∑ T' : LabeledTree n, @ite ℝ (T.1.Adj x vOld ∧
      T.1.Adj vOld vNew ∧ swapEdgeGraph T.1 x vOld vNew = T'.1) (Classical.propDecidable _)
      ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0) = @ite ℝ
      (T.1.Adj x vOld ∧ T.1.Adj vOld vNew) (Classical.propDecidable _)
      ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0 := by
    by_cases h : T.1.Adj x vOld ∧ T.1.Adj vOld vNew
    · rw [cIte_pos h, Finset.sum_eq_single_of_mem (swapLabeledTree T x vOld vNew h.1 h.2)
        (Finset.mem_univ _)]
      · exact cIte_pos ⟨h.1, h.2, swapLabeledTree_def T x vOld vNew h.1 h.2⟩
      · exact fun _ _ hne ↦ cIte_neg (fun ⟨_, _, he⟩ ↦ hne (Subtype.ext he.symm))
    · rw [cIte_neg h]; exact Finset.sum_eq_zero fun _ _ ↦ cIte_neg (fun ⟨a, b, _⟩ ↦ h ⟨a, b⟩)
  simp_rw [hT']; rw [Finset.sum_comm]
  have hvOld (vOld : Fin n) : (∑ x : Fin n, ∑ vNew : Fin n, @ite ℝ
      (T.1.Adj x vOld ∧ T.1.Adj vOld vNew) (Classical.propDecidable _)
      ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0) =
      (treeDeg T vOld : ℝ) * (1 / ((2 * (n - 1) : ℕ) : ℝ)) := by
    refine sum_adj_inner T vOld (1 / ((2 * (n - 1) : ℕ) : ℝ)) _ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.sum_congr rfl (fun _ _ ↦ cIte_and_left hx), sum_ite_adj_const]
      field_simp [(Nat.cast_pos.mpr (treeDeg_pos hn T vOld)).ne']
    · exact Finset.sum_eq_zero fun _ _ ↦ cIte_neg (fun h ↦ hx h.1)
  simp_rw [hvOld]; rw [← Finset.sum_mul, ← Nat.cast_sum, sum_treeDeg hn T,
    show 2 * n - 2 = 2 * (n - 1) by omega, mul_one_div, div_self (two_mul_sub_one_pos hn).ne']

/-- Exact self-loop probability `P(T, T) = n / (2 * (n - 1))`. -/
theorem deakStepProb_self {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    deakStepProb hn T T = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  rw [deakStepProb_def, Finset.sum_comm]
  have hvOld (vOld : Fin n) : (∑ x : Fin n, ∑ vNew : Fin n, @ite ℝ (T.1.Adj x vOld ∧
      T.1.Adj vOld vNew ∧ swapEdgeGraph T.1 x vOld vNew = T.1) (Classical.propDecidable _)
      ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) 0) =
      (1 : ℝ) / ((2 * (n - 1) : ℕ) : ℝ) := by
    rw [sum_adj_inner T vOld ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ))) _
      (fun x hax ↦ ?_) (fun x hax ↦ ?_)]
    · field_simp [(Nat.cast_pos.mpr (treeDeg_pos hn T vOld)).ne']
    · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
      · exact cIte_pos ⟨hax, hax.symm, swapEdgeGraph_self T.1 x vOld⟩
      · exact fun _ _ hne ↦
          cIte_neg fun ⟨_, h2, he⟩ ↦ hne ((swapEdgeGraph_eq_self_iff hax h2).mp he).symm
    · exact Finset.sum_eq_zero fun _ _ ↦ cIte_neg (fun h ↦ hax h.1)
  simp_rw [hvOld]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    two_mul_sub_one_cast hn]; ring

/-- The self-loop probability `P(T, T)` is strictly positive for all `n ≥ 2` (aperiodicity). -/
theorem deakStepProb_self_pos {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    0 < deakStepProb hn T T := by
  rw [deakStepProb_self hn T]
  exact div_pos (by exact_mod_cast (by omega : 0 < n))
    (by rw [← two_mul_sub_one_cast hn]; exact two_mul_sub_one_pos hn)

end StepProb

/-! ### 3. Reversibility and Stationarity of `Π_n` -/

section Reversibility

private lemma deakStepProb_of_swap_ne {n : ℕ} (hn : 2 ≤ n) {T T' : LabeledTree n} (hne : T ≠ T')
    {x vOld vNew : Fin n} (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew)
    (heq : swapEdgeGraph T.1 x vOld vNew = T'.1) :
    deakStepProb hn T T' = (1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T vOld : ℝ)) := by
  have hneG : T'.1 ≠ T.1 := fun h ↦ hne (Subtype.ext h.symm)
  have inj {a b c : Fin n} (h₁' : T.1.Adj a b) (h₂' : T.1.Adj b c)
      (heq' : swapEdgeGraph T.1 a b c = T'.1) :=
    swapEdgeGraph_inj_of_ne T.2 hneG h₁ h₂ heq h₁' h₂' heq'
  rw [deakStepProb_def, Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem vOld (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem vNew (Finset.mem_univ _)]
  · exact cIte_pos ⟨h₁, h₂, heq⟩
  · exact fun _ _ h ↦ cIte_neg fun ⟨h₁', h₂', heq'⟩ ↦ h (inj h₁' h₂' heq').2.2.symm
  · exact fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      cIte_neg fun ⟨h₁', h₂', heq'⟩ ↦ h (inj h₁' h₂' heq').2.1.symm
  · exact fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      cIte_neg fun ⟨h₁', h₂', heq'⟩ ↦ h (inj h₁' h₂' heq').1.symm

private lemma deakStepProb_eq_zero_of_not_exists {n : ℕ} (hn : 2 ≤ n) (A B : LabeledTree n)
    (hno : ¬ ∃ x vOld vNew : Fin n,
      A.1.Adj x vOld ∧ A.1.Adj vOld vNew ∧ swapEdgeGraph A.1 x vOld vNew = B.1) :
    deakStepProb hn A B = 0 := by
  rw [deakStepProb_def]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun vOld _ ↦
    Finset.sum_eq_zero fun vNew _ ↦ cIte_neg fun ⟨h1, h2, h3⟩ ↦ hno ⟨x, vOld, vNew, h1, h2, h3⟩

/-- **Reversibility / Detailed Balance**: `deakTreeMeasure n hn` satisfies exact detailed balance
with respect to `deakStepProb hn`. -/
theorem deakStepProb_detailed_balance {n : ℕ} (hn : 2 ≤ n) (T T' : LabeledTree n) :
    (deakTreeMeasure n hn).real {T} * deakStepProb hn T T' =
      (deakTreeMeasure n hn).real {T'} * deakStepProb hn T' T := by
  by_cases hTT' : T = T'
  · subst hTT'; rfl
  · by_cases hex : ∃ x vOld vNew : Fin n,
        T.1.Adj x vOld ∧ T.1.Adj vOld vNew ∧ swapEdgeGraph T.1 x vOld vNew = T'.1
    · rcases hex with ⟨x, vOld, vNew, h₁, h₂, heq⟩
      have hxn : x ≠ vNew := fun h ↦ hTT' (Subtype.ext (by rw [← heq, h, swapEdgeGraph_self]))
      have hinv := swapEdgeGraph_involutive T.2 h₁ h₂ hxn
      rw [heq] at hinv
      have hw : (deakTreeWeight T : ℝ) * (treeDeg T' vNew : ℝ) =
          (deakTreeWeight T' : ℝ) * (treeDeg T vOld : ℝ) := by
        exact_mod_cast ((Subtype.ext heq.symm : T' = swapLabeledTree T x vOld vNew h₁ h₂) ▸
          deakTreeWeight_swapLabeledTree T h₁ h₂ hxn)
      rw [deakStepProb_of_swap_ne hn hTT' h₁ h₂ heq,
        deakStepProb_of_swap_ne hn (Ne.symm hTT') hinv.1 hinv.2.1 hinv.2.2,
        deakTreeMeasure_real_singleton hn T, deakTreeMeasure_real_singleton hn T']
      field_simp [(Nat.cast_pos.mpr (deakTreeConst_pos hn)).ne', (two_mul_sub_one_pos hn).ne',
        (Nat.cast_pos.mpr (treeDeg_pos hn T vOld)).ne',
        (Nat.cast_pos.mpr (treeDeg_pos hn T' vNew)).ne']
      rw [hw, mul_comm]
    · rw [deakStepProb_eq_zero_of_not_exists hn T T' hex,
        deakStepProb_eq_zero_of_not_exists hn T' T ?_, mul_zero, mul_zero]
      rintro ⟨x, vOld, vNew, h₁, h₂, heq⟩
      have hxn : x ≠ vNew :=
        fun h ↦ hTT' (Subtype.ext (by rw [← heq, h, swapEdgeGraph_self])).symm
      have hinv := swapEdgeGraph_involutive T'.2 h₁ h₂ hxn
      rw [heq] at hinv; exact hex ⟨x, vNew, vOld, hinv.1, hinv.2.1, hinv.2.2⟩

/-- **Stationarity**: `deakTreeMeasure n hn` (`Π_n`) is stationary for `deakStepProb hn`. -/
theorem deakStepProb_stationary {n : ℕ} (hn : 2 ≤ n) (T' : LabeledTree n) :
    ∑ T : LabeledTree n, (deakTreeMeasure n hn).real {T} * deakStepProb hn T T' =
      (deakTreeMeasure n hn).real {T'} := by
  rw [Finset.sum_congr rfl (fun T _ ↦ deakStepProb_detailed_balance hn T T'), ← Finset.mul_sum,
    sum_deakStepProb hn T', mul_one]

end Reversibility

/-! ### 4. Multi-Step Kernel and Irreducibility -/

section Irreducibility

/-- `m`-step transition probability `P^m(T, T')` of the Markov chain `(A_t^n)`. -/
noncomputable def deakChainStep {n : ℕ} (hn : 2 ≤ n) :
    ℕ → LabeledTree n → LabeledTree n → ℝ
  | 0, T, T' => @ite ℝ (T = T') (Classical.propDecidable _) 1 0
  | m + 1, T, T' => ∑ S : LabeledTree n, deakChainStep hn m T S * deakStepProb hn S T'

theorem deakChainStep_def {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (T T' : LabeledTree n) :
    deakChainStep hn m T T' = match m with
      | 0 => @ite ℝ (T = T') (Classical.propDecidable _) 1 0
      | k + 1 => ∑ S : LabeledTree n, deakChainStep hn k T S * deakStepProb hn S T' := by
  cases m <;> rfl

/-- Zero-step transition kernel equals the identity indicator. -/
@[simp] theorem deakChainStep_zero {n : ℕ} (hn : 2 ≤ n) (T T' : LabeledTree n) :
    deakChainStep hn 0 T T' = @ite ℝ (T = T') (Classical.propDecidable _) 1 0 := by rfl

/-- One-step recurrence for `deakChainStep`. -/
@[simp] theorem deakChainStep_succ {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (T T' : LabeledTree n) :
    deakChainStep hn (m + 1) T T' =
      ∑ S : LabeledTree n, deakChainStep hn m T S * deakStepProb hn S T' := by rfl

/-- Every `m`-step transition probability is nonnegative. -/
theorem deakChainStep_nonneg {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (T T' : LabeledTree n) :
    0 ≤ deakChainStep hn m T T' := by
  induction m generalizing T' with
  | zero => rw [deakChainStep_zero]; split_ifs <;> norm_num
  | succ m ih =>
    rw [deakChainStep_succ]
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (ih S) (deakStepProb_nonneg hn S T')

/-- Row-stochasticity of the `m`-step transition kernel `deakChainStep`. -/
theorem sum_deakChainStep {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (T : LabeledTree n) :
    ∑ T' : LabeledTree n, deakChainStep hn m T T' = 1 := by
  induction m with
  | zero =>
    simp only [deakChainStep_zero]; rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
    · exact cIte_pos rfl
    · exact fun _ _ hne ↦ cIte_neg hne.symm
  | succ m ih =>
    simp only [deakChainStep_succ]; rw [Finset.sum_comm]
    have hS (S : LabeledTree n) : (∑ T' : LabeledTree n, deakChainStep hn m T S *
        deakStepProb hn S T') = deakChainStep hn m T S := by
      rw [← Finset.mul_sum, sum_deakStepProb hn S, mul_one]
    simp_rw [hS, ih]

private lemma deakChainStep_zero_pos {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    0 < deakChainStep hn 0 T T := by rw [deakChainStep_zero, cIte_pos rfl]; norm_num

private lemma exists_pos_step_of_chainStep_succ_pos {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    {T₁ T₂ : LabeledTree n} (h : 0 < deakChainStep hn (m + 1) T₁ T₂) :
    ∃ S : LabeledTree n, 0 < deakChainStep hn m T₁ S ∧ 0 < deakStepProb hn S T₂ := by
  rw [deakChainStep_succ] at h
  obtain ⟨S, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨S, lt_of_le_of_ne (deakChainStep_nonneg hn m T₁ S) fun e ↦ hne (by simp [← e]),
    lt_of_le_of_ne (deakStepProb_nonneg hn S T₂) fun e ↦ hne (by simp [← e])⟩

private lemma deakChainStep_pos_step {n : ℕ} (hn : 2 ≤ n) {m : ℕ} {T₁ T₂ T₃ : LabeledTree n}
    (h₁₂ : 0 < deakChainStep hn m T₁ T₂) (h₂₃ : 0 < deakStepProb hn T₂ T₃) :
    0 < deakChainStep hn (m + 1) T₁ T₃ := by
  rw [deakChainStep_succ]
  exact lt_of_lt_of_le (mul_pos h₁₂ h₂₃) (Finset.single_le_sum
    (fun S _ ↦ mul_nonneg (deakChainStep_nonneg hn m T₁ S) (deakStepProb_nonneg hn S T₃))
    (Finset.mem_univ T₂))

private lemma deakChainStep_pos_trans {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : ℕ}
    {T₁ T₂ T₃ : LabeledTree n} (h₁₂ : 0 < deakChainStep hn m₁ T₁ T₂)
    (h₂₃ : 0 < deakChainStep hn m₂ T₂ T₃) : 0 < deakChainStep hn (m₁ + m₂) T₁ T₃ := by
  induction m₂ generalizing T₃ with
  | zero =>
    rw [deakChainStep_zero] at h₂₃; by_cases heq : T₂ = T₃
    · subst heq; simpa using h₁₂
    · rw [cIte_neg heq] at h₂₃; exact (lt_irrefl (0 : ℝ) h₂₃).elim
  | succ m₂ ih =>
    obtain ⟨S, hS1, hS2⟩ := exists_pos_step_of_chainStep_succ_pos hn h₂₃
    rw [← Nat.add_assoc]; exact deakChainStep_pos_step hn (ih hS1) hS2

private lemma deakStepProb_pos_symm {n : ℕ} (hn : 2 ≤ n) {T₁ T₂ : LabeledTree n}
    (h : 0 < deakStepProb hn T₁ T₂) : 0 < deakStepProb hn T₂ T₁ := by
  have hm : 0 < (deakTreeMeasure n hn).real {T₁} := by
    rw [deakTreeMeasure_real_singleton hn T₁]
    exact div_pos (Nat.cast_pos.mpr (deakTreeWeight_pos T₁))
      (Nat.cast_pos.mpr (deakTreeConst_pos hn))
  have hpos : 0 < (deakTreeMeasure n hn).real {T₂} * deakStepProb hn T₂ T₁ := by
    rw [← deakStepProb_detailed_balance hn T₁ T₂]; exact mul_pos hm h
  exact lt_of_le_of_ne (deakStepProb_nonneg hn T₂ T₁) fun e ↦ by
    rw [← e, mul_zero] at hpos; exact lt_irrefl (0 : ℝ) hpos

private lemma exists_deakChainStep_pos_symm {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    {T₁ T₂ : LabeledTree n} (h : 0 < deakChainStep hn m T₁ T₂) :
    ∃ k : ℕ, 0 < deakChainStep hn k T₂ T₁ := by
  induction m generalizing T₂ with
  | zero =>
    rw [deakChainStep_zero] at h; by_cases heq : T₁ = T₂
    · subst heq; exact ⟨0, deakChainStep_zero_pos hn _⟩
    · rw [cIte_neg heq] at h; exact (lt_irrefl (0 : ℝ) h).elim
  | succ m ih =>
    obtain ⟨S, hS1, hS2⟩ := exists_pos_step_of_chainStep_succ_pos hn h
    obtain ⟨k, hk⟩ := ih hS1
    exact ⟨1 + k, deakChainStep_pos_trans hn (deakChainStep_pos_step hn
      (deakChainStep_zero_pos hn T₂) (deakStepProb_pos_symm hn hS2)) hk⟩

/-- The canonical star tree on `Fin n` (`n ≥ 2`) centered at `0`. -/
def starLabeledTree {n : ℕ} (hn : 2 ≤ n) : LabeledTree n :=
  ⟨SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n),
    SimpleGraph.isTree_starGraph (⟨0, by omega⟩ : Fin n)⟩

theorem starLabeledTree_def {n : ℕ} (hn : 2 ≤ n) :
    (starLabeledTree hn).1 = SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n) := by rfl

private lemma compl_singleton_ncard {n : ℕ} (r : Fin n) : ({r}ᶜ : Set (Fin n)).ncard = n - 1 := by
  rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma eq_starLabeledTree_of_treeDeg_eq {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n)
    (hdeg : treeDeg T ⟨0, by omega⟩ = n - 1) : T = starLabeledTree hn := by
  let r : Fin n := ⟨0, by omega⟩
  have hsub : T.1.neighborSet r ⊆ ({r}ᶜ : Set (Fin n)) :=
    fun _ hw hwr ↦ T.1.ne_of_adj hw (Set.mem_singleton_iff.mp hwr).symm
  have hns : T.1.neighborSet r = ({r}ᶜ : Set (Fin n)) := Set.eq_of_subset_of_ncard_le hsub
    (by rw [compl_singleton_ncard, ← treeDeg_def, hdeg]) ({r}ᶜ : Set (Fin n)).toFinite
  have huniv : T.1.IsUniversal r :=
    fun _ hwr ↦ by rw [← SimpleGraph.mem_neighborSet, hns]; exact hwr.symm
  apply Subtype.ext; rw [starLabeledTree_def]
  exact SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
    T.2.isAcyclic.cliqueFree_three

private lemma deakStepProb_pos_of_move {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n)
    {x vOld vNew : Fin n} (h₁ : T.1.Adj x vOld) (h₂ : T.1.Adj vOld vNew) :
    0 < deakStepProb hn T (swapLabeledTree T x vOld vNew h₁ h₂) := by
  let f : Fin n → Fin n → Fin n → ℝ := fun a b c ↦ @ite ℝ (T.1.Adj a b ∧ T.1.Adj b c ∧
    swapEdgeGraph T.1 a b c = (swapLabeledTree T x vOld vNew h₁ h₂).1)
    (Classical.propDecidable _) ((1 : ℝ) / (((2 * (n - 1) : ℕ) : ℝ) * (treeDeg T b : ℝ))) 0
  have hterm : 0 < f x vOld vNew := by
    dsimp [f]; rw [cIte_pos ⟨h₁, h₂, rfl⟩]
    exact div_pos one_pos (mul_pos (two_mul_sub_one_pos hn)
      (Nat.cast_pos.mpr (treeDeg_pos hn T vOld)))
  have hnn (a b c) : 0 ≤ f a b c := by dsimp [f]; split_ifs <;> positivity
  rw [deakStepProb_def]
  refine hterm.trans_le ((Finset.single_le_sum (fun c _ ↦ hnn x vOld c) (Finset.mem_univ _)).trans
    ((Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hnn x b c)
      (Finset.mem_univ _)).trans (Finset.single_le_sum (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hnn a b c) (Finset.mem_univ _))))

private lemma exists_reach_star_of_gap {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∀ T : LabeledTree n, (n - 1) - treeDeg T ⟨0, by omega⟩ = k →
      ∃ m : ℕ, 0 < deakChainStep hn m T (starLabeledTree hn) := by
  intro k; induction k with
  | zero =>
    intro T hk; have hle := treeDeg_le_sub_one hn T ⟨0, by omega⟩
    exact ⟨0, (eq_starLabeledTree_of_treeDeg_eq hn T (by omega)) ▸ deakChainStep_zero_pos hn _⟩
  | succ k ih =>
    intro T hk; let r : Fin n := ⟨0, by omega⟩
    have hlt : treeDeg T r < n - 1 := by
      have hle := treeDeg_le_sub_one hn T r; change (n - 1) - treeDeg T r = k + 1 at hk; omega
    have hsub : T.1.neighborSet r ⊆ ({r}ᶜ : Set (Fin n)) :=
      fun _ hw hwr ↦ T.1.ne_of_adj hw (Set.mem_singleton_iff.mp hwr).symm
    have hne_ns : T.1.neighborSet r ≠ ({r}ᶜ : Set (Fin n)) :=
      fun heq ↦ hlt.ne (by rw [treeDeg_def, heq, compl_singleton_ncard])
    obtain ⟨z, hzr_mem, hnotAdj⟩ := Set.not_subset.mp fun h ↦
      hne_ns (Set.Subset.antisymm hsub h)
    obtain ⟨p, hp⟩ := T.2.connected.exists_isPath r z
    have ⟨vOld, x, h₁, h₂, hxr⟩ :
        ∃ vOld x : Fin n, T.1.Adj r vOld ∧ T.1.Adj vOld x ∧ x ≠ r := by
      rcases p with _ | ⟨hab, _ | ⟨hbc, rest'⟩⟩
      · exact (hzr_mem rfl).elim
      · exact (hnotAdj hab).elim
      · have hsup := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hsup
        exact ⟨_, _, hab, hbc, fun hcr ↦ (List.nodup_cons.mp hsup).1
          (List.mem_cons_of_mem _ (hcr ▸ rest'.start_mem_support))⟩
    let T' := swapLabeledTree T x vOld r h₂.symm h₁.symm
    have hgap' : (n - 1) - treeDeg T' r = k := by
      change (n - 1) - treeDeg T r = k + 1 at hk
      rw [treeDeg_swapLabeledTree_vNew T h₂.symm h₁.symm hxr]; omega
    obtain ⟨m, hm⟩ := ih T' hgap'
    exact ⟨1 + m, deakChainStep_pos_trans hn (deakChainStep_pos_step hn
      (deakChainStep_zero_pos hn T) (deakStepProb_pos_of_move hn T h₂.symm h₁.symm)) hm⟩

/-- **Irreducibility**: for any `n ≥ 2` and any two labeled trees `T₁, T₂ : LabeledTree n`, there
exists `m : ℕ` such that `0 < deakChainStep hn m T₁ T₂`. -/
theorem deakChainStep_irreducible {n : ℕ} (hn : 2 ≤ n) (T₁ T₂ : LabeledTree n) :
    ∃ m : ℕ, 0 < deakChainStep hn m T₁ T₂ := by
  obtain ⟨m₁, hm₁⟩ := exists_reach_star_of_gap hn ((n - 1) - treeDeg T₁ ⟨0, by omega⟩) T₁ rfl
  obtain ⟨m₂, hm₂⟩ := exists_reach_star_of_gap hn ((n - 1) - treeDeg T₂ ⟨0, by omega⟩) T₂ rfl
  obtain ⟨k₂, hk₂⟩ := exists_deakChainStep_pos_symm hn hm₂
  exact ⟨m₁ + k₂, deakChainStep_pos_trans hn hm₁ hk₂⟩

end Irreducibility

end Papers.arxiv_1401_2521
