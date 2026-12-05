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
public import Papers.arxiv_1401_2521.ForestDefs
public import Papers.arxiv_1401_2521.LimitBallProb
public import Papers.arxiv_1401_2521.MaxDegree

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Closed-Ball Subgraph Counting and Boundary-Index Counterexample

Formalizes Section 5 closed-ball counting via boundary remainder degrees (`\label{neigh_stat}`,
`\label{labsubg_neigh}`, Eqs. (30)–(31)), `card_pointedIso_pos`, and the counterexample for the
lower-bound indexing discrepancy (Formalization Note 7) from Attila Deák, *Limits of Random Trees*
(`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».leafRemExt`, `Papers.«arxiv-1401.2521».leaf_neighborSet_ncard_eq_one`,
  `Papers.«arxiv-1401.2521».forestConst_leafRemExt`, `Papers.«arxiv-1401.2521».card_pointedIso_pos`
- `Papers.«arxiv-1401.2521».hasLabeledForest_leafRemExt_eq_sub_one`,
  `Papers.«arxiv-1401.2521».hasLabeledForest_leafRemExt_add_one`,
  `Papers.«arxiv-1401.2521».hasLabeledForest_leafRemExt_iff_pointedIso`
- `Papers.«arxiv-1401.2521».sum_forestCount_leafRemExt_le_card`,
  `Papers.«arxiv-1401.2521».sum_forestCount_leafRemExt_eq_ncard`,
  `Papers.«arxiv-1401.2521».sum_forestCount_leafRemExt_eq_card`
- `Papers.«arxiv-1401.2521».ballProb_empiricalRootMeasure_eq_sum_forestCount`,
  `Papers.«arxiv-1401.2521».sum_forestCount_div_le_ballProb_empiricalRootMeasure`,
  `Papers.«arxiv-1401.2521».ballProb_empiricalRootMeasure_eq_zero_of_not_finiteTree`,
  `Papers.«arxiv-1401.2521».ballProb_empiricalRootMeasure_eq_zero_of_depthLayer_empty`
- `Papers.«arxiv-1401.2521».neigh_stat_zero_remDeg_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.2521v1`, Section 5):
- Eq. (30) (`\label{neigh_stat}`, lines 733–740): `hasLabeledForest_leafRemExt_iff_pointedIso`,
  `sum_forestCount_leafRemExt_eq_card`, `sum_forestCount_leafRemExt_le_card`.
- Remark 5 & Eq. (31) (`\label{max_deg_rem}`, `\label{labsubg_neigh}`, lines 742–753):
  `ballProb_empiricalRootMeasure_eq_sum_forestCount`,
  `sum_forestCount_div_le_ballProb_empiricalRootMeasure`.

## Formalization notes

In `main.tex` lines 736–738 (Eq. (30), `\label{neigh_stat}`) and 751–753 (Eq. (31),
`\label{labsubg_neigh}`), the remainder-degree sums over boundary vertices of `T_x^l` start at
`r_i = 1`, which omits boundary leaves of degree `1` in `X_n` (`r_i = 0`). On the `3`-path
`0 — 1 — 2` rooted at `1` with `l = 1` (`neigh_stat_zero_remDeg_counterexample`), restricting to
`r_i ≥ 1` gives `0` whereas including `r_i = 0` gives `|Aut(G₀, 1)| * 1 = 2`.
-/

public section
noncomputable section

open scoped BigOperators Nat
open MeasureTheory SimpleGraph

namespace Papers.arxiv_1401_2521

/-! ### 1. Boundary-Layer Remainder Degrees and Closed-Ball Bijection (Eqs. 30–31) -/

section BallBijection

/-- Extend boundary remainder degrees `rL : depthLayer G₀ x₀ l → ℕ` by `0` on all interior
vertices of `G₀`. -/
def leafRemExt {k : ℕ} (G₀ : SimpleGraph (Fin k)) (x₀ : Fin k) (l : ℕ)
    (rL : depthLayer G₀ x₀ l → ℕ) : Fin k → ℕ :=
  fun i ↦ if hi : i ∈ depthLayer G₀ x₀ l then rL ⟨i, hi⟩ else 0

theorem leafRemExt_def {k : ℕ} (G₀ : SimpleGraph (Fin k)) (x₀ : Fin k) (l : ℕ)
    (rL : depthLayer G₀ x₀ l → ℕ) :
    leafRemExt G₀ x₀ l rL =
      fun i ↦ if hi : i ∈ depthLayer G₀ x₀ l then rL ⟨i, hi⟩ else 0 := by
  unfold leafRemExt; rfl

theorem leafRemExt_apply {k : ℕ} (G₀ : SimpleGraph (Fin k)) (x₀ : Fin k) (l : ℕ)
    (rL : depthLayer G₀ x₀ l → ℕ) (i : Fin k) :
    leafRemExt G₀ x₀ l rL i =
      if hi : i ∈ depthLayer G₀ x₀ l then rL ⟨i, hi⟩ else 0 := by
  unfold leafRemExt; rfl

@[simp]
theorem leafRemExt_apply_mem {k : ℕ} {G₀ : SimpleGraph (Fin k)} {x₀ : Fin k} {l : ℕ}
    (rL : depthLayer G₀ x₀ l → ℕ) {i : Fin k} (hi : i ∈ depthLayer G₀ x₀ l) :
    leafRemExt G₀ x₀ l rL i = rL ⟨i, hi⟩ := by
  rw [leafRemExt_apply]; split_ifs; rfl

@[simp]
theorem leafRemExt_apply_notMem {k : ℕ} {G₀ : SimpleGraph (Fin k)} {x₀ : Fin k} {l : ℕ}
    (rL : depthLayer G₀ x₀ l → ℕ) {i : Fin k} (hi : i ∉ depthLayer G₀ x₀ l) :
    leafRemExt G₀ x₀ l rL i = 0 := by
  rw [leafRemExt_apply]; split_ifs; rfl

@[simp]
theorem sum_leafRemExt {k : ℕ} (G₀ : SimpleGraph (Fin k)) (x₀ : Fin k) (l : ℕ)
    (rL : depthLayer G₀ x₀ l → ℕ) :
    ∑ i : Fin k, leafRemExt G₀ x₀ l rL i = ∑ u : depthLayer G₀ x₀ l, rL u := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ depthLayer G₀ x₀ l)]
  have h1 : Finset.univ.filter (· ∈ depthLayer G₀ x₀ l) = depthLayer G₀ x₀ l := by
    ext i; simp
  have h0 : ∑ i ∈ Finset.univ.filter (· ∉ depthLayer G₀ x₀ l), leafRemExt G₀ x₀ l rL i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ leafRemExt_apply_notMem rL (Finset.mem_filter.mp hi).2
  rw [h1, h0, add_zero, ← Finset.sum_coe_sort (depthLayer G₀ x₀ l)]
  exact Finset.sum_congr rfl fun u _ ↦ leafRemExt_apply_mem rL u.2

/-- Every vertex in the outer boundary layer `depthLayer G₀ x₀ l` of a finite tree of depth `≤ l`
(`1 ≤ l`) is a leaf (has degree `1`). -/
theorem leaf_neighborSet_ncard_eq_one {V : Type*} [Fintype V] {G₀ : SimpleGraph V}
    (hG₀ : G₀.IsTree) (x₀ : V) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : V, G₀.dist x₀ v ≤ l)
    (u : depthLayer G₀ x₀ l) : (G₀.neighborSet u.1).ncard = 1 := by
  have hu_ne : u.1 ≠ x₀ := by
    rintro h; have hd := mem_depthLayer_iff.mp u.2
    rw [h, SimpleGraph.dist_self] at hd; omega
  have hset : G₀.neighborSet u.1 = {hG₀.treeParent x₀ u.1} := by
    ext w; rw [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ (hG₀.isChild_treeParent hu_ne).adj.symm⟩
    rcases (hG₀.adj_iff_isChild_or_isChild (o := x₀)).mp hadj with hchild | hup
    · have hd := hchild.vertexLength_eq
      rw [vertexLength_def, vertexLength_def, mem_depthLayer_iff.mp u.2] at hd
      have := hdepth w; omega
    · exact ((hG₀.treeParent_eq_iff hu_ne).mpr hup).symm
  rw [hset, Set.ncard_singleton]

/-- Exact evaluation of `forestConst G₀ (leafRemExt G₀ x₀ l rL)` for a finite rooted tree `G₀` of
depth `≤ l` (`1 ≤ l`). -/
theorem forestConst_leafRemExt {k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (rL : depthLayer G₀ x₀ l → ℕ) :
    forestConst G₀ (leafRemExt G₀ x₀ l rL) =
      (∑ u : depthLayer G₀ x₀ l, rL u) *
        (∏ u : depthLayer G₀ x₀ l, (rL u + 1)) *
        ∏ v ∈ @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l) (Classical.decPred _) Finset.univ,
          (G₀.neighborSet v).ncard ! := by
  classical
  rw [forestConst_of_isTree hG₀, sum_leafRemExt]
  let F_lt := @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l) (Classical.decPred _) Finset.univ
  have hsplit : (Finset.univ : Finset (Fin k)) = F_lt ∪ depthLayer G₀ x₀ l := by
    ext v; simp only [F_lt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      mem_depthLayer_iff, true_iff]
    have := hdepth v; omega
  have hdisj : Disjoint F_lt (depthLayer G₀ x₀ l) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    simp only [F_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [mem_depthLayer_iff] at h2; omega
  have hprod :
      ∏ j : Fin k, ((G₀.neighborSet j).ncard + leafRemExt G₀ x₀ l rL j)! /
          (leafRemExt G₀ x₀ l rL j)! =
        (∏ v ∈ F_lt, (G₀.neighborSet v).ncard !) *
          ∏ u : depthLayer G₀ x₀ l, (rL u + 1) := by
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hnot : v ∉ depthLayer G₀ x₀ l := Finset.disjoint_left.mp hdisj hv
      rw [leafRemExt_apply_notMem rL hnot, add_zero, Nat.factorial_zero, Nat.div_one]
    · rw [← Finset.prod_coe_sort (depthLayer G₀ x₀ l)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [leafRemExt_apply_mem rL u.2, leaf_neighborSet_ncard_eq_one hG₀ x₀ hl hdepth u,
        add_comm, Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  rw [hprod]; ring

private lemma pointedIso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have he : H.edist (e u) (e v) = G.edist u v := le_antisymm (e.toIso.toHom.edist_le u v)
    (by simpa using e.symm.toIso.toHom.edist_le (e u) (e v))
  simp only [SimpleGraph.dist, he]

private lemma pointedIso_dist_root {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (v : V) : H.dist r₂ (e v) = G.dist r₁ v := by
  have h := pointedIso_dist e r₁ v; rwa [e.map_root] at h

private lemma mem_closedBallSet_iff_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} {l : ℕ} : v ∈ G.closedBallSet r l ↔ G.dist r v ≤ l := by
  rw [mem_closedBallSet, ← (hconn r v).coe_dist_eq_edist, Nat.cast_le]

private lemma closedBallGraph_dist_root {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) (l : ℕ) (u : G.closedBallSet r l) :
    (G.closedBallGraph r l).dist (G.closedBallRoot r l) u = G.dist r u.1 := by
  have h1 := ((G.connected_closedBallGraph r l) (G.closedBallRoot r l) u).coe_dist_eq_edist
  exact_mod_cast h1.trans ((edist_closedBallGraph_root G r l u).trans
    (hconn r u.1).coe_dist_eq_edist.symm)

private lemma hasLabeledForest_dist_root_eq {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {r : Fin k → ℕ} {s : Fin k ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest G₀ r s T) (i : Fin k) :
    T.1.dist (s x₀) (s i) = G₀.dist x₀ i := by
  let sHom : G₀ →g T.1 := ⟨s, fun {_ _} h ↦ hFT.1 _ _ h⟩
  have hp : ((hG₀.uniquePath x₀ i).map sHom).IsPath :=
    (hG₀.uniquePath_isPath x₀ i).map s.injective
  have heq : (hG₀.uniquePath x₀ i).map sHom = T.2.uniquePath (s x₀) (s i) :=
    T.2.uniquePath_eq_of_isPath hp
  have hlen := congrArg Walk.length heq
  rw [Walk.length_map, hG₀.uniquePath_length_eq_dist] at hlen
  exact (hlen.trans (T.2.uniquePath_length_eq_dist (s x₀) (s i))).symm

private lemma hasLabeledForest_adj_iff_of_connected {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) {r : Fin k → ℕ} {s : Fin k ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest G₀ r s T) (i j : Fin k) :
    T.1.Adj (s i) (s j) ↔ G₀.Adj i j := by
  refine ⟨fun hadj ↦ ?_, hFT.1 i j⟩
  let sHom : G₀ →g T.1 := ⟨s, fun {_ _} h ↦ hFT.1 _ _ h⟩
  have heq : (⟨(hG₀.uniquePath i j).map sHom, (hG₀.uniquePath_isPath i j).map s.injective⟩ :
      T.1.Path (s i) (s j)) = SimpleGraph.Path.singleton hadj :=
    (T.2.isAcyclic.subsingleton_path (s i) (s j)).elim _ _
  have hlen := congrArg (fun p : T.1.Path (s i) (s j) ↦ p.val.length) heq
  simp only [Walk.length_map, hG₀.uniquePath_length_eq_dist, Path.singleton] at hlen
  exact G₀.dist_eq_one_iff_adj.mp hlen

/-- Uniqueness of the boundary remainder degrees witnessing `HasLabeledForest`: every boundary
vertex `u ∈ depthLayer G₀ x₀ l` has `rL u = treeDeg T (s u.1) - 1`. -/
theorem hasLabeledForest_leafRemExt_eq_sub_one {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    {rL : depthLayer G₀ x₀ l → ℕ} {s : Fin k ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest G₀ (leafRemExt G₀ x₀ l rL) s T) (u : depthLayer G₀ x₀ l) :
    rL u = treeDeg T (s u.1) - 1 := by
  have hdeg := hFT.2 u.1
  rw [leaf_neighborSet_ncard_eq_one hG₀ x₀ hl hdepth u, leafRemExt_apply_mem rL u.2] at hdeg
  change treeDeg T (s u.1) = 1 + rL u at hdeg
  omega

/-- Companion identity `rL u + 1 = treeDeg T (s u.1)` for a boundary-extended forest witness. -/
theorem hasLabeledForest_leafRemExt_add_one {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    {rL : depthLayer G₀ x₀ l → ℕ} {s : Fin k ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest G₀ (leafRemExt G₀ x₀ l rL) s T) (u : depthLayer G₀ x₀ l) :
    rL u + 1 = treeDeg T (s u.1) := by
  have hdeg := hFT.2 u.1
  rw [leaf_neighborSet_ncard_eq_one hG₀ x₀ hl hdepth u, leafRemExt_apply_mem rL u.2] at hdeg
  change treeDeg T (s u.1) = 1 + rL u at hdeg
  omega

/-- Exact bijection characterizing boundary-extended embeddings of `(G₀, x₀)` into `T`:
an embedding `s : Fin k ↪ Fin n` witnesses `HasLabeledForest G₀ (leafRemExt G₀ x₀ l rL) s T` for
some `rL` iff `s` extends to a pointed isomorphism from `T`'s closed `l`-ball around `s x₀` onto
`(G₀, x₀)`. -/
theorem hasLabeledForest_leafRemExt_iff_pointedIso {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (s : Fin k ↪ Fin n) (T : LabeledTree n) :
    (∃ rL : depthLayer G₀ x₀ l → ℕ, HasLabeledForest G₀ (leafRemExt G₀ x₀ l rL) s T) ↔
      ∃ e : PointedIso (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) G₀ x₀,
        ∀ i : Fin k, (e.symm i).1 = s i := by
  constructor
  · rintro ⟨rL, hFT⟩
    have hmem_ball : ∀ i : Fin k, s i ∈ T.1.closedBallSet (s x₀) l := fun i ↦
      (mem_closedBallSet_iff_dist_le T.2.connected).mpr
        (by rw [hasLabeledForest_dist_root_eq hG₀ x₀ hFT i]; exact hdepth i)
    have hsurj : ∀ d : ℕ, ∀ v : Fin n, T.1.dist (s x₀) v = d → d ≤ l → ∃ i : Fin k, s i = v := by
      intro d
      induction d with
      | zero =>
        intro v hv _
        exact ⟨x₀, T.2.connected.dist_eq_zero_iff.mp hv⟩
      | succ d ih =>
        intro v hv hdl
        have hne : v ≠ s x₀ := by rintro rfl; rw [SimpleGraph.dist_self] at hv; omega
        have hpar := T.2.vertexLength_treeParent_add_one hne
        rw [vertexLength_def, vertexLength_def, hv] at hpar
        obtain ⟨i, hi⟩ := ih (T.2.treeParent (s x₀) v) (by omega) (by omega)
        have hi_notMem : i ∉ depthLayer G₀ x₀ l := by
          rw [mem_depthLayer_iff, ← hasLabeledForest_dist_root_eq hG₀ x₀ hFT i, hi]
          omega
        have hdeg_i : (T.1.neighborSet (s i)).ncard = (G₀.neighborSet i).ncard := by
          rw [← treeDeg_def, hFT.2 i, leafRemExt_apply_notMem rL hi_notMem, add_zero]
        have himg_sub : s '' G₀.neighborSet i ⊆ T.1.neighborSet (s i) := by
          rintro _ ⟨j, hj, rfl⟩; exact hFT.1 i j hj
        have himg_eq : s '' G₀.neighborSet i = T.1.neighborSet (s i) := by
          refine Set.eq_of_subset_of_ncard_le himg_sub ?_ (Set.toFinite _)
          rw [Set.ncard_image_of_injective _ s.injective, hdeg_i]
        have hv_mem : v ∈ T.1.neighborSet (s i) := by
          rw [mem_neighborSet, hi]; exact T.2.adj_treeParent hne
        rw [← himg_eq] at hv_mem
        obtain ⟨j, _, hjv⟩ := hv_mem
        exact ⟨j, hjv⟩
    let f : Fin k → T.1.closedBallSet (s x₀) l := fun i ↦ ⟨s i, hmem_ball i⟩
    have hfbij : Function.Bijective f := by
      refine ⟨fun i j h ↦ s.injective (congrArg Subtype.val h), fun v ↦ ?_⟩
      obtain ⟨i, hi⟩ := hsurj _ v.1 rfl ((mem_closedBallSet_iff_dist_le T.2.connected).mp v.2)
      exact ⟨i, Subtype.ext hi⟩
    let eSymm : PointedIso G₀ x₀ (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) :=
      ⟨{ toEquiv := Equiv.ofBijective f hfbij
         map_rel_iff' := fun {i j} ↦ by
           change T.1.Adj (s i) (s j) ↔ G₀.Adj i j
           exact hasLabeledForest_adj_iff_of_connected hG₀ hFT i j },
       Subtype.ext rfl⟩
    exact ⟨eSymm.symm, fun i ↦ rfl⟩
  · rintro ⟨e, he⟩
    let rL : depthLayer G₀ x₀ l → ℕ := fun u ↦ treeDeg T (s u.1) - 1
    refine ⟨rL, ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [← he i, ← he j]
      exact (e.symm.map_adj_iff).mpr hij
    · by_cases hi : i ∈ depthLayer G₀ x₀ l
      · rw [leafRemExt_apply_mem rL hi, leaf_neighborSet_ncard_eq_one hG₀ x₀ hl hdepth ⟨i, hi⟩]
        have hne : (G₀.neighborSet i).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by
            rw [leaf_neighborSet_ncard_eq_one hG₀ x₀ hl hdepth ⟨i, hi⟩]; omega)
        obtain ⟨j, hj⟩ := hne
        have hadjT : T.1.Adj (s i) (s j) := by
          rw [← he i, ← he j]; exact (e.symm.map_adj_iff).mpr hj
        have hpos_lt : 0 < treeDeg T (s i) := by
          rw [treeDeg_def, Set.ncard_pos (Set.toFinite _)]
          exact ⟨s j, hadjT⟩
        change treeDeg T (s i) = 1 + (treeDeg T (s i) - 1)
        omega
      · rw [leafRemExt_apply_notMem rL hi, add_zero, treeDeg_def]
        have hidist : G₀.dist x₀ i < l := by
          have := hdepth i; rw [mem_depthLayer_iff] at hi; omega
        have hTdist : T.1.dist (s x₀) (s i) < l := by
          have h1 := pointedIso_dist_root e.symm i
          rw [closedBallGraph_dist_root T.2.connected (s x₀) l, he i] at h1
          omega
        have himg_eq : s '' G₀.neighborSet i = T.1.neighborSet (s i) := by
          ext v; simp only [Set.mem_image, mem_neighborSet]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rw [← he i, ← he j]; exact (e.symm.map_adj_iff).mpr hj
          · intro hadj
            have hv_edist : T.1.edist (s x₀) v ≤ l := by
              have hle1 : T.1.edist (s x₀) (s i) = (T.1.dist (s x₀) (s i) : ℕ∞) :=
                (T.2.connected (s x₀) (s i)).coe_dist_eq_edist.symm
              have h1 : T.1.edist (s x₀) (s i) + T.1.edist (s i) v ≤ (l : ℕ∞) := by
                rw [hle1, edist_eq_one_iff_adj.mpr hadj]
                exact_mod_cast (by omega : T.1.dist (s x₀) (s i) + 1 ≤ l)
              exact T.1.edist_triangle.trans h1
            let v' : T.1.closedBallSet (s x₀) l := ⟨v, hv_edist⟩
            refine ⟨e v', ?_, ?_⟩
            · rw [← e.symm.map_adj_iff, e.symm_apply_apply]
              change T.1.Adj (e.symm i).1 v
              rwa [he i]
            · rw [← he (e v'), e.symm_apply_apply]
        rw [← himg_eq, Set.ncard_image_of_injective _ s.injective]

private lemma ballClass_eq_mk_iff_pointedIso {n k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) (l : ℕ) (T : LabeledTree n) (v : Fin n) :
    (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀) ↔
      Nonempty (PointedIso (T.1.closedBallGraph v l) (T.1.closedBallRoot v l) G₀ x₀) := by
  rw [componentRootedClass_ballClass_eq_of_connected T.1 T.2.connected v l]
  let y := RootedCountableGraph.ofCountable T.1 T.2.connected v
  let eT := (y.closedBallPointedIso l).trans
    ((RootedCountableGraph.ofCountablePointedIso T.1 T.2.connected v).symm.restrictClosedBall l)
  let eG := RootedCountableGraph.ofCountablePointedIso G₀ hG₀.connected x₀
  change RootedCountableClass.mk (y.closedBall l) = _ ↔ _
  rw [RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff, isPointedIso_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(eT.symm.trans e).trans eG.symm⟩, fun ⟨e⟩ ↦ ⟨(eT.trans e).trans eG⟩⟩

private def pointedIso_castRoot {n k : ℕ} {G₀ : SimpleGraph (Fin k)} {x₀ : Fin k} {l : ℕ}
    {T : LabeledTree n} {u v : Fin n} (h : u = v)
    (e : PointedIso (T.1.closedBallGraph u l) (T.1.closedBallRoot u l) G₀ x₀) :
    PointedIso (T.1.closedBallGraph v l) (T.1.closedBallRoot v l) G₀ x₀ :=
  h ▸ e

private lemma pointedIso_castRoot_symm_val {n k : ℕ} {G₀ : SimpleGraph (Fin k)} {x₀ : Fin k}
    {l : ℕ} {T : LabeledTree n} {u v : Fin n} (h : u = v)
    (e : PointedIso (T.1.closedBallGraph u l) (T.1.closedBallRoot u l) G₀ x₀) (i : Fin k) :
    ((pointedIso_castRoot h e).symm i).1 = (e.symm i).1 := by
  subst h; rfl

private lemma pointedIso_ball_ext {n k : ℕ} {G₀ : SimpleGraph (Fin k)} {x₀ : Fin k} {l : ℕ}
    {T : LabeledTree n} {v : Fin n}
    {e₁ e₂ : PointedIso (T.1.closedBallGraph v l) (T.1.closedBallRoot v l) G₀ x₀}
    (hi : ∀ i : Fin k, (e₁.symm i).1 = (e₂.symm i).1) : e₁ = e₂ := by
  rw [← e₁.symm_symm, ← e₂.symm_symm]
  exact congrArg PointedIso.symm (PointedIso.ext (RelIso.ext fun i ↦ Subtype.ext (hi i)))

private lemma card_goodEmb_eq {n k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) (l : ℕ) (T : LabeledTree n) :
    ({s : Fin k ↪ Fin n |
        ∃ e : PointedIso (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) G₀ x₀,
          ∀ i : Fin k, (e.symm i).1 = s i}.ncard : ℝ) =
      (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) *
        ({v : Fin n | (componentRootedClass T.1
            (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
          RootedCountableClass.mk
            (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)}.ncard : ℝ) := by
  classical
  let GoodEmb := {s : Fin k ↪ Fin n //
    ∃ e : PointedIso (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) G₀ x₀,
      ∀ i : Fin k, (e.symm i).1 = s i}
  let Vgood := {v : Fin n //
    (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)}
  let proj : GoodEmb → Vgood := fun s ↦
    ⟨s.1 x₀, (ballClass_eq_mk_iff_pointedIso hG₀ x₀ l T (s.1 x₀)).mpr ⟨s.2.choose⟩⟩
  have hfib : ∀ v : Vgood,
      Nat.card {s : GoodEmb // proj s = v} = Nat.card (PointedIso G₀ x₀ G₀ x₀) := fun v ↦ by
    obtain ⟨e₀⟩ := (ballClass_eq_mk_iff_pointedIso hG₀ x₀ l T v.1).mp v.2
    let toIso : {s : GoodEmb // proj s = v} →
        PointedIso (T.1.closedBallGraph v.1 l) (T.1.closedBallRoot v.1 l) G₀ x₀ := fun s ↦
      pointedIso_castRoot (congrArg Subtype.val s.2) s.1.2.choose
    let ofIso : PointedIso (T.1.closedBallGraph v.1 l) (T.1.closedBallRoot v.1 l) G₀ x₀ →
        {s : GoodEmb // proj s = v} := fun e ↦
      let emb : Fin k ↪ Fin n :=
        ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.toIso.injective (Subtype.ext h)⟩
      have hroot : emb x₀ = v.1 := by change (e.symm x₀).1 = v.1; rw [e.symm.map_root]; rfl
      ⟨⟨emb, ⟨pointedIso_castRoot hroot.symm e,
        fun i ↦ pointedIso_castRoot_symm_val hroot.symm e i⟩⟩, Subtype.ext hroot⟩
    have h1 : Nat.card {s : GoodEmb // proj s = v} =
        Nat.card (PointedIso (T.1.closedBallGraph v.1 l) (T.1.closedBallRoot v.1 l) G₀ x₀) := by
      refine Nat.card_congr
        { toFun := toIso
          invFun := ofIso
          left_inv := fun s ↦ by
            apply Subtype.ext; apply Subtype.ext; refine DFunLike.ext _ _ fun i ↦ ?_
            rw [show (ofIso (toIso s)).1.1 i = ((toIso s).symm i).1 from rfl]
            dsimp only [toIso]
            rw [pointedIso_castRoot_symm_val]
            exact s.1.2.choose_spec i
          right_inv := fun e ↦ by
            refine pointedIso_ball_ext fun i ↦ ?_
            dsimp only [toIso]
            rw [pointedIso_castRoot_symm_val]
            exact (ofIso e).1.2.choose_spec i }
    have h2 : Nat.card (PointedIso (T.1.closedBallGraph v.1 l) (T.1.closedBallRoot v.1 l) G₀ x₀) =
        Nat.card (PointedIso G₀ x₀ G₀ x₀) :=
      Nat.card_congr ⟨fun e ↦ e₀.symm.trans e, fun g ↦ e₀.trans g,
        fun e ↦ PointedIso.ext (RelIso.ext fun _ ↦ by simp),
        fun g ↦ PointedIso.ext (RelIso.ext fun _ ↦ by simp)⟩
    exact h1.trans h2
  have hcard : Nat.card GoodEmb = Nat.card (PointedIso G₀ x₀ G₀ x₀) * Nat.card Vgood := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
      mul_comm]
  rw [Set.ncard_def, Set.ncard_def]
  change (Nat.card GoodEmb : ℝ) = _ * (Nat.card Vgood : ℝ)
  rw [hcard, Nat.cast_mul]

/-- Universal upper bound for the truncated remainder-degree sum of `forestCount`, valid for all
labeled trees `T : LabeledTree n` and all cutoffs `B : ℕ`. -/
theorem sum_forestCount_leafRemExt_le_card {n k : ℕ} (B : ℕ) {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (T : LabeledTree n) :
    ∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
        forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T ≤
      (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) *
        ({v : Fin n | (componentRootedClass T.1
            (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
          RootedCountableClass.mk
            (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)}.ncard : ℝ) := by
  classical
  simp_rw [forestCount_def]
  rw [Finset.sum_comm]
  let GoodEmb : Set (Fin k ↪ Fin n) := {s |
    ∃ e : PointedIso (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) G₀ x₀,
      ∀ i : Fin k, (e.symm i).1 = s i}
  have hterm : ∀ s : Fin k ↪ Fin n,
      (∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
        forestIndicator G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) s T) ≤
        if s ∈ GoodEmb then (1 : ℝ) else 0 := fun s ↦ by
    split_ifs with hs
    · by_cases hex : ∃ rL₀ : depthLayer G₀ x₀ l → Fin (B + 1),
          HasLabeledForest G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL₀ u).1)) s T
      · obtain ⟨rL₀, hrL₀⟩ := hex
        rw [Finset.sum_eq_single rL₀]
        · exact (forestIndicator_eq_one_iff.mpr hrL₀).le
        · intro rL _ hne
          refine forestIndicator_eq_zero_iff.mpr fun hFT ↦ hne (funext fun u ↦ Fin.ext ?_)
          exact (hasLabeledForest_leafRemExt_eq_sub_one hG₀ x₀ hl hdepth hFT u).trans
            (hasLabeledForest_leafRemExt_eq_sub_one hG₀ x₀ hl hdepth hrL₀ u).symm
        · intro hmem; exact absurd (Finset.mem_univ rL₀) hmem
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun rL _ ↦ ?_)) zero_le_one
        exact forestIndicator_eq_zero_iff.mpr fun hFT ↦ hex ⟨rL, hFT⟩
    · refine le_of_eq (Finset.sum_eq_zero fun rL _ ↦ forestIndicator_eq_zero_iff.mpr fun hFT ↦ ?_)
      exact hs ((hasLabeledForest_leafRemExt_iff_pointedIso hG₀ x₀ hl hdepth s T).mp ⟨_, hFT⟩)
  calc ∑ s : Fin k ↪ Fin n,
          ∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
            forestIndicator G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) s T
      ≤ ∑ s : Fin k ↪ Fin n, if s ∈ GoodEmb then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (GoodEmb.ncard : ℝ) := by
          have hcard : (Finset.univ.filter (· ∈ GoodEmb)).card = GoodEmb.ncard := by
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            congr 1; ext s; simp [GoodEmb]
          rw [← Finset.sum_filter (p := (· ∈ GoodEmb)), Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard]
    _ = _ := card_goodEmb_eq hG₀ x₀ l T

/-- Exact ball-counting identity (`Set.ncard` form, Eqs. 30–31) when `maxTreeDeg T ≤ B + 1`. -/
theorem sum_forestCount_leafRemExt_eq_ncard {n k B : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (T : LabeledTree n) (hdeg : maxTreeDeg T ≤ B + 1) :
    ∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
        forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T =
      (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) *
        ({v : Fin n | (componentRootedClass T.1
            (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
          RootedCountableClass.mk
            (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)}.ncard : ℝ) := by
  classical
  simp_rw [forestCount_def]
  rw [Finset.sum_comm]
  let GoodEmb : Set (Fin k ↪ Fin n) := {s |
    ∃ e : PointedIso (T.1.closedBallGraph (s x₀) l) (T.1.closedBallRoot (s x₀) l) G₀ x₀,
      ∀ i : Fin k, (e.symm i).1 = s i}
  have hterm : ∀ s : Fin k ↪ Fin n,
      (∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
        forestIndicator G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) s T) =
        if s ∈ GoodEmb then (1 : ℝ) else 0 := fun s ↦ by
    split_ifs with hs
    · obtain ⟨rL, hrL⟩ := (hasLabeledForest_leafRemExt_iff_pointedIso hG₀ x₀ hl hdepth s T).mpr hs
      have hlt : ∀ u : depthLayer G₀ x₀ l, rL u < B + 1 := fun u ↦ by
        have h1 := hasLabeledForest_leafRemExt_add_one hG₀ x₀ hl hdepth hrL u
        have h2 := le_maxTreeDeg T (s u.1)
        omega
      let rL_fin : depthLayer G₀ x₀ l → Fin (B + 1) := fun u ↦ ⟨rL u, hlt u⟩
      have hrL_fin : HasLabeledForest G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL_fin u).1)) s T := hrL
      rw [Finset.sum_eq_single rL_fin]
      · exact forestIndicator_eq_one_iff.mpr hrL_fin
      · intro rL' _ hne
        refine forestIndicator_eq_zero_iff.mpr fun hFT ↦ hne (funext fun u ↦ Fin.ext ?_)
        exact (hasLabeledForest_leafRemExt_eq_sub_one hG₀ x₀ hl hdepth hFT u).trans
          (hasLabeledForest_leafRemExt_eq_sub_one hG₀ x₀ hl hdepth hrL_fin u).symm
      · intro hmem; exact absurd (Finset.mem_univ rL_fin) hmem
    · refine Finset.sum_eq_zero fun rL _ ↦ forestIndicator_eq_zero_iff.mpr fun hFT ↦ ?_
      exact hs ((hasLabeledForest_leafRemExt_iff_pointedIso hG₀ x₀ hl hdepth s T).mp ⟨_, hFT⟩)
  simp_rw [hterm]
  have hcard : (Finset.univ.filter (· ∈ GoodEmb)).card = GoodEmb.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext s; simp [GoodEmb]
  rw [← Finset.sum_filter (p := (· ∈ GoodEmb)), Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  exact card_goodEmb_eq hG₀ x₀ l T

/-- Exact ball-counting identity (`Finset.filter` form, Eqs. 30–31) when `maxTreeDeg T ≤ B + 1`. -/
theorem sum_forestCount_leafRemExt_eq_card {n k B : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (T : LabeledTree n) (hdeg : maxTreeDeg T ≤ B + 1)
    [DecidablePred fun v : Fin n ↦
      (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
        RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)] :
    ∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
        forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T =
      (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) *
        ((Finset.univ.filter fun v : Fin n ↦
          (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
            RootedCountableClass.mk
              (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)).card : ℝ) := by
  rw [sum_forestCount_leafRemExt_eq_ncard hG₀ x₀ hl hdepth T hdeg,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 3; ext v; simp

/-- Positivity of the pointed automorphism group order of a finite rooted graph. -/
theorem card_pointedIso_pos {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    0 < Nat.card (PointedIso G r G r) := by
  have _ : Finite (PointedIso G r G r) :=
    Finite.of_injective (fun f : PointedIso G r G r ↦ (f : V → V)) DFunLike.coe_injective
  have _ : Nonempty (PointedIso G r G r) := ⟨PointedIso.refl G r⟩
  exact Nat.card_pos

/-- **Eq. (31)** (`\label{labsubg_neigh}`): on `{T | maxTreeDeg T ≤ B + 1}`, the closed-ball
fraction `ballProb` equals the normalized truncated remainder-degree sum of `forestCount`. -/
theorem ballProb_empiricalRootMeasure_eq_sum_forestCount {n k B : ℕ}
    {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l)
    (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) (T : LabeledTree n) (hdeg : maxTreeDeg T ≤ B + 1) :
    ballProb l (RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
        (SimpleGraph.empiricalRootMeasure T.1) =
      (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
        ∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
          forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / (n : ℝ) := by
  have haut_ne : (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pointedIso_pos G₀ x₀).ne'
  rw [ballProb_empiricalRootMeasure_ncard, Fintype.card_fin, ← Finset.sum_div,
    sum_forestCount_leafRemExt_eq_ncard hG₀ x₀ hl hdepth T hdeg]
  field_simp

/-- Universal lower inequality for the truncated `forestCount` estimator against `ballProb`, valid
for all `T : LabeledTree n` and all cutoffs `B : ℕ`. -/
theorem sum_forestCount_div_le_ballProb_empiricalRootMeasure {n k B : ℕ}
    {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l)
    (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) (T : LabeledTree n) :
    (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
        (∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
          forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / (n : ℝ)) ≤
      ballProb l (RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
        (SimpleGraph.empiricalRootMeasure T.1) := by
  have haut_pos : (0 : ℝ) < (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) :=
    Nat.cast_pos.mpr (card_pointedIso_pos G₀ x₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨v₀⟩ := T.2.connected.nonempty; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      intro hn0; have := v₀.isLt; omega))
  rw [ballProb_empiricalRootMeasure_ncard, Fintype.card_fin, ← Finset.sum_div]
  have hle := sum_forestCount_leafRemExt_le_card B hG₀ x₀ hl hdepth T
  calc (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
        ((∑ rL : depthLayer G₀ x₀ l → Fin (B + 1),
          forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T) / (n : ℝ))
      ≤ (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
          (((Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) *
            ({v : Fin n | (componentRootedClass T.1
                (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
              RootedCountableClass.mk
                (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)}.ncard : ℝ)) /
            (n : ℝ)) := by gcongr
    _ = _ := by field_simp [haut_pos.ne']

/-- Every `l`-ball probability of a finite tree vanishes outside `IsFiniteRootedTree ∧ ballClass l =
self`. -/
theorem ballProb_empiricalRootMeasure_eq_zero_of_not_finiteTree {n : ℕ} (T : LabeledTree n)
    (l : ℕ) {F : RootedCountableClass}
    (h : ¬ (IsFiniteRootedTree F ∧ F.ballClass l = F)) :
    ballProb l F (SimpleGraph.empiricalRootMeasure T.1) = 0 := by
  rw [ballProb_empiricalRootMeasure_ncard]
  have hemp : {v : Fin n |
      (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l = F} =
      ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hF; apply h; subst hF
    let y := RootedCountableGraph.ofCountable T.1 T.2.connected v
    have hball_self :
        ((componentRootedClass T.1
            (IsLocallyFinite.of_finite T.1) v).1.ballClass l).ballClass l =
          (componentRootedClass T.1
            (IsLocallyFinite.of_finite T.1) v).1.ballClass l :=
      RootedCountableClass.ballClass_ballClass _ le_rfl
    refine ⟨?_, hball_self⟩
    rw [componentRootedClass_ballClass_eq_of_connected T.1 T.2.connected v l,
      RootedCountableClass.ballClass_mk, isFiniteRootedTree_mk_iff]
    let e := y.closedBallPointedIso l
    let eT :=
      (RootedCountableGraph.ofCountablePointedIso T.1 T.2.connected v).symm.restrictClosedBall l
    have _ : Finite (T.1.closedBallSet v l) := Subtype.finite
    have _ : Finite (y.closedBall l).verts :=
      Finite.of_equiv _ (e.trans eT).toIso.toEquiv.symm
    have htree : (T.1.closedBallGraph v l).IsTree :=
      ⟨T.1.connected_closedBallGraph v l, fun _ p hp ↦
        T.2.isAcyclic (p.map (Embedding.induce _).toHom)
          (hp.map (Embedding.induce (G := T.1) _).injective)⟩
    exact ⟨Set.toFinite _, (pointedIso_isTree_iff (e.trans eT)).mpr htree⟩
  rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- If `G₀` has no vertices at depth `l` (`depthLayer G₀ x₀ l = ∅`) and `k < n`, then no vertex of
`T : LabeledTree n` has closed `l`-ball isomorphic to `(G₀, x₀)`. -/
theorem ballProb_empiricalRootMeasure_eq_zero_of_depthLayer_empty {n k : ℕ} (hk : k < n)
    {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ}
    (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) (hempty : depthLayer G₀ x₀ l = ∅)
    (T : LabeledTree n) :
    ballProb l (RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
      (SimpleGraph.empiricalRootMeasure T.1) = 0 := by
  rw [ballProb_empiricalRootMeasure_ncard]
  have hemp : {v : Fin n |
      (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass l =
        RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hv
    obtain ⟨e⟩ := (ballClass_eq_mk_iff_pointedIso hG₀ x₀ l T v).mp hv
    let s : Fin k ↪ Fin n :=
      ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.toIso.injective (Subtype.ext h)⟩
    have hsx : s x₀ = v := by change (e.symm x₀).1 = v; rw [e.symm.map_root]; rfl
    have hex_out : ∃ w : Fin n, w ∉ Set.range s := by
      by_contra hall; push Not at hall
      have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin k) :=
        Fintype.card_le_of_surjective s fun w ↦ hall w
      rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
    obtain ⟨w, hw⟩ := hex_out
    obtain ⟨p⟩ := T.2.connected (s x₀) w
    have hstep : ∀ {a b : Fin n} (q : T.1.Walk a b), a ∈ Set.range s → b ∉ Set.range s →
        ∃ i : Fin k, ∃ z : Fin n, z ∉ Set.range s ∧ T.1.Adj (s i) z := by
      intro a b q; induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a c b hac _ ih =>
        intro ha hb
        by_cases hc : c ∈ Set.range s
        · exact ih hc hb
        · obtain ⟨i, rfl⟩ := ha; exact ⟨i, c, hc, hac⟩
    obtain ⟨i, z, hz_not, hadj⟩ := hstep p ⟨x₀, rfl⟩ hw
    have hidist : G₀.dist x₀ i < l := by
      have h1 := hdepth i
      have h2 : i ∉ depthLayer G₀ x₀ l := by rw [hempty]; simp
      rw [mem_depthLayer_iff] at h2; omega
    have hTdist : T.1.dist v (s i) < l := by
      have h1 := pointedIso_dist_root e.symm i
      rw [closedBallGraph_dist_root T.2.connected v l] at h1
      change T.1.dist v (s i) = G₀.dist x₀ i at h1; omega
    have hz_ball : z ∈ T.1.closedBallSet v l := by
      rw [mem_closedBallSet]
      have h1 : T.1.edist v (s i) = (T.1.dist v (s i) : ℕ∞) :=
        (T.2.connected v (s i)).coe_dist_eq_edist.symm
      have h2 : T.1.edist v (s i) + T.1.edist (s i) z ≤ (l : ℕ∞) := by
        rw [h1, edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast (by omega : T.1.dist v (s i) + 1 ≤ l)
      exact T.1.edist_triangle.trans h2
    exact hz_not ⟨e ⟨z, hz_ball⟩, by change (e.symm (e ⟨z, hz_ball⟩)).1 = z; simp⟩
  rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_div]

end BallBijection

/-! ### 2. Boundary-Index Counterexample (`\label{neigh_stat}` / `\label{labsubg_neigh}`) -/

section BoundaryIndexCounterexample

/-- Concrete counterexample to starting the boundary remainder-degree sums at `r_i = 1` in Eqs.
(30)–(31) (`\label{neigh_stat}`, `main.tex:736–738`, and `\label{labsubg_neigh}`,
`main.tex:751–753`): on the `3`-path `0 — 1 — 2` rooted at `1` (`l = 1`), the `r_i ≥ 1` sum
evaluates to `0`, whereas including `r_i = 0` yields `|Aut(G₀, 1)| * 1 = 2`. -/
theorem neigh_stat_zero_remDeg_counterexample :
    ∃ (G₀ : SimpleGraph (Fin 3)) (hG₀ : G₀.IsTree) (T : LabeledTree 3),
      (∀ v : Fin 3, G₀.dist 1 v ≤ 1) ∧
      (depthLayer G₀ 1 1).Nonempty ∧
      Nat.card (PointedIso G₀ 1 G₀ 1) = 2 ∧
      {v : Fin 3 | (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass 1 =
        RootedCountableClass.mk
          (RootedCountableGraph.ofCountable G₀ hG₀.connected 1)}.ncard = 1 ∧
      (∑ rL : {rL : depthLayer G₀ 1 1 → Fin 4 // ∀ u, 1 ≤ (rL u).1},
        forestCount G₀ (leafRemExt G₀ 1 1 (fun u ↦ (rL.1 u).1)) T) = 0 ∧
      (∑ rL : depthLayer G₀ 1 1 → Fin 4,
        forestCount G₀ (leafRemExt G₀ 1 1 (fun u ↦ (rL u).1)) T) = 2 := by
  classical
  let P3 : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  have hP3_conn : P3.Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
    have h01 : P3.Adj 0 1 := Or.inl rfl
    have h12 : P3.Adj 1 2 := Or.inl rfl
    have h0 : ∀ x : Fin 3, P3.Reachable 0 x := fun x ↦ by
      fin_cases x; exacts [Reachable.refl 0, h01.reachable, h01.reachable.trans h12.reachable]
    exact (h0 a).symm.trans (h0 b)
  have hP3_edges : P3.edgeSet = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
    ext e; obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
    fin_cases a <;> fin_cases b <;> simp [P3]
  have hP3_tree : P3.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hP3_conn, ?_⟩
    have hne_e : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
    rw [hP3_edges, Nat.card_coe_set_eq, Set.ncard_pair hne_e, Nat.card_fin]
  have h01 : P3.Adj 1 0 := Or.inr rfl
  have h12 : P3.Adj 1 2 := Or.inl rfl
  have hdist0 : P3.dist 1 0 = 1 := dist_eq_one_iff_adj.mpr h01
  have hdist1 : P3.dist 1 1 = 0 := SimpleGraph.dist_self
  have hdist2 : P3.dist 1 2 = 1 := dist_eq_one_iff_adj.mpr h12
  have hdepth : ∀ v : Fin 3, P3.dist 1 v ≤ 1 := fun v ↦ by
    fin_cases v <;> simp [hdist0, hdist2]
  have hmem0 : (0 : Fin 3) ∈ depthLayer P3 1 1 := mem_depthLayer_iff.mpr hdist0
  have hmem2 : (2 : Fin 3) ∈ depthLayer P3 1 1 := mem_depthLayer_iff.mpr hdist2
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have haut2 : Nat.card (PointedIso P3 1 P3 1) = 2 := by
    let swap02 : Equiv.Perm (Fin 3) :=
      ⟨fun i ↦ if i = 0 then 2 else if i = 2 then 0 else 1,
       fun i ↦ if i = 0 then 2 else if i = 2 then 0 else 1,
       fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    let σ₁ : PointedIso P3 1 P3 1 := PointedIso.refl P3 1
    let σ₂ : PointedIso P3 1 P3 1 :=
      ⟨{ toEquiv := swap02
         map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }, rfl⟩
    have hneq : σ₁ ≠ σ₂ := fun h ↦ by
      have h0 : (σ₁ : Fin 3 → Fin 3) 0 = (σ₂ : Fin 3 → Fin 3) 0 :=
        congrArg (fun f : PointedIso P3 1 P3 1 ↦ f 0) h
      change (0 : Fin 3) = swap02 0 at h0
      simp [swap02] at h0
    have huniv : ∀ f : PointedIso P3 1 P3 1, f = σ₁ ∨ f = σ₂ := fun f ↦ by
      have hf1 : f 1 = 1 := f.map_root
      have hf0 : f 0 = 0 ∨ f 0 = 2 := by
        have hne01 : f 0 ≠ f 1 := fun h ↦ absurd (f.toIso.injective h) (by decide)
        rw [hf1] at hne01
        rcases hfin3 (f 0) with h0 | h0 | h0
        · exact .inl h0
        · exact absurd h0 hne01
        · exact .inr h0
      rcases hf0 with h0 | h0
      · have hf2 : f 2 = 2 := by
          have h20 : f 2 ≠ f 0 := fun h ↦ absurd (f.toIso.injective h) (by decide)
          have h21 : f 2 ≠ f 1 := fun h ↦ absurd (f.toIso.injective h) (by decide)
          rw [h0] at h20; rw [hf1] at h21
          rcases hfin3 (f 2) with h2 | h2 | h2
          · exact absurd h2 h20
          · exact absurd h2 h21
          · exact h2
        left; exact PointedIso.ext (RelIso.ext fun x ↦ by fin_cases x <;> simp [σ₁, h0, hf1, hf2])
      · have hf2 : f 0 = 2 := h0
        have hf2' : f 2 = 0 := by
          have h20 : f 2 ≠ f 0 := fun h ↦ absurd (f.toIso.injective h) (by decide)
          have h21 : f 2 ≠ f 1 := fun h ↦ absurd (f.toIso.injective h) (by decide)
          rw [h0] at h20; rw [hf1] at h21
          rcases hfin3 (f 2) with h2 | h2 | h2
          · exact h2
          · exact absurd h2 h21
          · exact absurd h2 h20
        right; exact PointedIso.ext (RelIso.ext fun x ↦ by
          fin_cases x <;> simp [σ₂, swap02, hf2, hf1, hf2'])
    have heqv : PointedIso P3 1 P3 1 ≃ Bool :=
      ⟨fun f ↦ decide (f = σ₁), fun b ↦ if b then σ₁ else σ₂,
       fun f ↦ by
         rcases huniv f with rfl | rfl
         · dsimp only; rw [decide_eq_true rfl]; rfl
         · dsimp only; rw [decide_eq_false hneq.symm]; rfl,
       fun b ↦ by
         cases b
         · simp [hneq.symm]
         · simp⟩
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  let T : LabeledTree 3 := ⟨P3, hP3_tree⟩
  have hTdeg0 : treeDeg T 0 = 1 := by
    have hs : P3.neighborSet 0 = {1} := by ext v; fin_cases v <;> simp [P3]
    rw [treeDeg_def, hs, Set.ncard_singleton]
  have hTdeg1 : treeDeg T 1 = 2 := by
    have hs : P3.neighborSet 1 = {0, 2} := by ext v; fin_cases v <;> simp [P3]
    rw [treeDeg_def, hs, Set.ncard_pair (by decide)]
  have hTdeg2 : treeDeg T 2 = 1 := by
    have hs : P3.neighborSet 2 = {1} := by ext v; fin_cases v <;> simp [P3]
    rw [treeDeg_def, hs, Set.ncard_singleton]
  have hmax_deg : maxTreeDeg T ≤ 4 :=
    (maxTreeDeg_le_iff T 4).mpr fun v ↦ by fin_cases v <;> simp [hTdeg0, hTdeg1, hTdeg2]
  have hVgood : {v : Fin 3 |
      (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass 1 =
      RootedCountableClass.mk
        (RootedCountableGraph.ofCountable P3 hP3_tree.connected 1)} = {1} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      ballClass_eq_mk_iff_pointedIso hP3_tree 1 1 T v]
    fin_cases v
    · refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hle : Fintype.card (Fin 3) ≤ Fintype.card (T.1.closedBallSet 0 1) :=
        Fintype.card_le_of_injective e.symm e.symm.toIso.injective
      have hcard2 : Fintype.card (T.1.closedBallSet 0 1) ≤ 2 := by
        have hsub : ∀ x : T.1.closedBallSet 0 1, x.1 ∈ ({0, 1} : Finset (Fin 3)) := fun x ↦ by
          have hx := (mem_closedBallSet_iff_dist_le hP3_conn).mp x.2
          have hd2 : P3.dist 0 2 = 2 := by
            have := (hP3_tree.uniquePath_length_eq_dist 0 2).symm
            have hp : (Walk.cons (Or.inl rfl : P3.Adj 0 1) (.cons (Or.inl rfl) .nil) :
                P3.Walk 0 2).IsPath := by rw [Walk.isPath_def]; decide
            rw [← hP3_tree.uniquePath_eq_of_isPath hp] at this; exact this
          rcases hfin3 x.1 with h | h | h
          · simp [h]
          · simp [h]
          · exfalso; rw [h, hd2] at hx; omega
        have hinj : Function.Injective (fun x : T.1.closedBallSet 0 1 ↦
            (⟨x.1, hsub x⟩ : ({0, 1} : Finset (Fin 3)))) :=
          fun _ _ h ↦ Subtype.ext (congrArg (fun y : ({0, 1} : Finset (Fin 3)) ↦ y.1) h)
        exact (Fintype.card_le_of_injective _ hinj).trans (by rw [Fintype.card_coe]; decide)
      rw [Fintype.card_fin] at hle; omega
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨{
        toIso :=
          { toFun := fun x ↦ x.1
            invFun := fun i ↦ ⟨i, (mem_closedBallSet_iff_dist_le hP3_conn).mpr (hdepth i)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        map_root' := rfl }⟩⟩
    · refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hle : Fintype.card (Fin 3) ≤ Fintype.card (T.1.closedBallSet 2 1) :=
        Fintype.card_le_of_injective e.symm e.symm.toIso.injective
      have hcard2 : Fintype.card (T.1.closedBallSet 2 1) ≤ 2 := by
        have hsub : ∀ x : T.1.closedBallSet 2 1, x.1 ∈ ({1, 2} : Finset (Fin 3)) := fun x ↦ by
          have hx := (mem_closedBallSet_iff_dist_le hP3_conn).mp x.2
          have hd0 : P3.dist 2 0 = 2 := by
            have := (hP3_tree.uniquePath_length_eq_dist 2 0).symm
            have hp : (Walk.cons (Or.inr rfl : P3.Adj 2 1) (.cons (Or.inr rfl) .nil) :
                P3.Walk 2 0).IsPath := by rw [Walk.isPath_def]; decide
            rw [← hP3_tree.uniquePath_eq_of_isPath hp] at this; exact this
          rcases hfin3 x.1 with h | h | h
          · exfalso; rw [h, hd0] at hx; omega
          · simp [h]
          · simp [h]
        have hinj : Function.Injective (fun x : T.1.closedBallSet 2 1 ↦
            (⟨x.1, hsub x⟩ : ({1, 2} : Finset (Fin 3)))) :=
          fun _ _ h ↦ Subtype.ext (congrArg (fun y : ({1, 2} : Finset (Fin 3)) ↦ y.1) h)
        exact (Fintype.card_le_of_injective _ hinj).trans (by rw [Fintype.card_coe]; decide)
      rw [Fintype.card_fin] at hle; omega
  have hncard1 : {v : Fin 3 |
      (componentRootedClass T.1 (IsLocallyFinite.of_finite T.1) v).1.ballClass 1 =
      RootedCountableClass.mk
        (RootedCountableGraph.ofCountable P3 hP3_tree.connected 1)}.ncard = 1 := by
    rw [hVgood, Set.ncard_singleton]
  have hzero_restr :
      (∑ rL : {rL : depthLayer P3 1 1 → Fin 4 // ∀ u, 1 ≤ (rL u).1},
        forestCount P3 (leafRemExt P3 1 1 (fun u ↦ (rL.1 u).1)) T) = 0 := by
    refine Finset.sum_eq_zero fun rL _ ↦ ?_
    rw [forestCount_def]
    refine Finset.sum_eq_zero fun s _ ↦ forestIndicator_eq_zero_iff.mpr fun hFT ↦ ?_
    have hs1 : s 1 = 1 := by
      have hdeg := hFT.2 1
      have hnb1 : (P3.neighborSet 1).ncard = 2 := by
        change (T.1.neighborSet 1).ncard = 2
        rw [← treeDeg_def]; exact hTdeg1
      rw [hnb1] at hdeg
      have hge2 : 2 ≤ treeDeg T (s 1) := by omega
      rcases hfin3 (s 1) with h | h | h
      · rw [h, hTdeg0] at hge2; omega
      · exact h
      · rw [h, hTdeg2] at hge2; omega
    have hs0_ne : s 0 ≠ 1 := by rw [← hs1]; exact fun h ↦ absurd (s.injective h) (by decide)
    have hr0_eq : (rL.1 ⟨0, hmem0⟩).1 = 0 := by
      have hsub := hasLabeledForest_leafRemExt_eq_sub_one hP3_tree 1 le_rfl hdepth hFT ⟨0, hmem0⟩
      rcases hfin3 (s 0) with h | h | h
      · rw [h, hTdeg0] at hsub; exact hsub
      · exact absurd h hs0_ne
      · rw [h, hTdeg2] at hsub; exact hsub
    have hge1 := rL.2 ⟨0, hmem0⟩
    omega
  have htwo_full :
      (∑ rL : depthLayer P3 1 1 → Fin 4,
        forestCount P3 (leafRemExt P3 1 1 (fun u ↦ (rL u).1)) T) = 2 := by
    rw [sum_forestCount_leafRemExt_eq_ncard hP3_tree 1 le_rfl hdepth T hmax_deg, haut2, hncard1]
    norm_num
  exact ⟨P3, hP3_tree, T, hdepth, ⟨0, hmem0⟩, haut2, hncard1, hzero_restr, htwo_full⟩

end BoundaryIndexCounterexample

end Papers.arxiv_1401_2521

end
