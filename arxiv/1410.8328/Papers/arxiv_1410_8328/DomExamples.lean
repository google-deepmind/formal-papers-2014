module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Susanth C, "Contemplating some
   invariants of the Jaco Graph, $J_n(1), n \in \Bbb N$", arXiv:1410.8328 (v1),
   https://arxiv.org/abs/1410.8328. Original paper copyright (c) 2014 Johan Kok and Susanth C,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8328.DomSequences
public import Papers.arxiv_1410_8328.MurtageTrees
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Worked $d_{om}$-Sequence Examples, Counterexample Witnesses, and Non-Vacuity Benchmarks

This module formalizes the worked small-graph benchmarks ($P_4, P_5, C_4, C_5$), the finite
connected counterexample witnesses (`murtageCounterexampleGraph` and $P_4 \sqcup P_4$), and
non-vacuity witnesses (`doubleStarSixGraph`, $P_5$, and $C_5$) for both branches of the repaired
two-branch $\theta(G)$ equivalence and the joint $(\Delta, \gamma, m)$-preserving spanning-tree
theorem from Subsection 2.3 of Johan Kok and Susanth C, *"Contemplating some invariants of the
Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1`
(`main.tex`, lines 96–97, 102–116, and 126–135).

## Main declarations

- **Spanning-tree corollary on $\gamma$-sets and non-tree witness**:
  `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_murtageNumber_eq_of_isMinDominatingSet`,
  `Papers.arxiv_1410_8328.cycleGraph_five_spanningTree_witness`.
- **Worked path and cycle benchmarks**:
  `Papers.arxiv_1410_8328.pathGraph_and_cycleGraph_benchmarks`,
  `Papers.arxiv_1410_8328.pathGraph_four_dom_examples`,
  `Papers.arxiv_1410_8328.pathGraph_five_dom_examples`.
- **Two-branch $\theta(G)$ non-vacuity witnesses**:
  `Papers.arxiv_1410_8328.doubleStarSixGraph`,
  `Papers.arxiv_1410_8328.instDecidableRelDoubleStarSixGraphAdj`,
  `Papers.arxiv_1410_8328.doubleStarSixGraph_adj`,
  `Papers.arxiv_1410_8328.doubleStarSixGraph_properties`,
  `Papers.arxiv_1410_8328.murtageTheta_iff_both_branches_witness`.
- **Counterexample witnesses for Subsection 2.3**:
  `Papers.arxiv_1410_8328.murtageCounterexampleGraph`,
  `Papers.arxiv_1410_8328.instDecidableRelMurtageCounterexampleGraphAdj`,
  `Papers.arxiv_1410_8328.murtageCounterexampleGraph_adj`,
  `Papers.arxiv_1410_8328.murtageCounterexampleGraph_properties`,
  `Papers.arxiv_1410_8328.not_literal_spanningTree_preserves_invariants`,
  `Papers.arxiv_1410_8328.isCompactGammaSet_murtageCounterexampleGraph`,
  `Papers.arxiv_1410_8328.not_literal_murtageTheta_theorem`,
  `Papers.arxiv_1410_8328.murtageNumber_pathGraph_four_sum_ne_add`,
  `Papers.arxiv_1410_8328.not_literal_murtageNumber_sum_eq_add`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.3, lines 96–97 ($P_4$ and $P_5$ worked $d_{om}$-sequence and compact
    $\gamma$-set examples):
    `Papers.arxiv_1410_8328.pathGraph_and_cycleGraph_benchmarks`,
    `Papers.arxiv_1410_8328.pathGraph_four_dom_examples`,
    `Papers.arxiv_1410_8328.pathGraph_five_dom_examples`.
  - Subsection 2.3, Theorem 2.4, lines 102–116 (non-vacuity witnesses for both branches and
    counterexample to the unguarded lower bound):
    `Papers.arxiv_1410_8328.doubleStarSixGraph_properties`,
    `Papers.arxiv_1410_8328.murtageTheta_iff_both_branches_witness`,
    `Papers.arxiv_1410_8328.murtageCounterexampleGraph_properties`,
    `Papers.arxiv_1410_8328.isCompactGammaSet_murtageCounterexampleGraph`,
    `Papers.arxiv_1410_8328.not_literal_murtageTheta_theorem`.
  - Subsection 2.3, Theorem 2.6 and line 135 (spanning-tree bridge, non-tree $C_5$ witness, and
    connected counterexamples):
    `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_murtageNumber_eq_of_isMinDominatingSet`,
    `Papers.arxiv_1410_8328.cycleGraph_five_spanningTree_witness`,
    `Papers.arxiv_1410_8328.murtageCounterexampleGraph_properties`,
    `Papers.arxiv_1410_8328.not_literal_spanningTree_preserves_invariants`,
    `Papers.arxiv_1410_8328.murtageNumber_pathGraph_four_sum_ne_add`,
    `Papers.arxiv_1410_8328.not_literal_murtageNumber_sum_eq_add`.

## Formalization notes

Three statement discrepancies in Subsection 2.3 of `arXiv:1410.8328v1` are witnessed here on
finite connected simple graphs:

- **Theorem 2.4 (`main.tex`, lines 102–116)**: On the 6-vertex connected graph
  `murtageCounterexampleGraph`, $\{0, 4\}$ is the unique (hence compact) $\gamma$-set with $0$ and
  $4$ non-adjacent and $\theta = 3$, while $\{3\}$ leaves only $\{0, 5\}$ uncovered so
  $m = 2 < 3$ (`murtageCounterexampleGraph_properties`,
  `isCompactGammaSet_murtageCounterexampleGraph`, and `not_literal_murtageTheta_theorem`). When
  removing $v_1$ from $X_i$ realizes $m(G)$, both branches of the repaired equivalence are
  witnessed on `doubleStarSixGraph` ($m = 2 = \theta - 1$ with adjacent $\{2, 3\}$) and
  `pathGraph 5` ($m = 2 = \theta$ with non-adjacent $\{1, 3\}$) in
  `murtageTheta_iff_both_branches_witness`.
- **Theorem 2.6 (`main.tex`, lines 126–134)**: On `murtageCounterexampleGraph`, no spanning tree
  simultaneously preserves $\Delta = 3$ and $\gamma = 2$ (`murtageCounterexampleGraph_properties`,
  `not_literal_spanningTree_preserves_invariants`), whereas `cycleGraph_five_spanningTree_witness`
  witnesses a non-tree connected graph with $\gamma = 2$ satisfying the repaired $\gamma$-set
  criterion.
- **Disjoint-union murtage formula (`main.tex`, line 135)**: For $P_4 \sqcup P_4$ (two connected
  summands with $m(P_4) = 1$), $m(P_4 \sqcup P_4) = 1 \ne 2 = m(P_4) + m(P_4)$
  (`murtageNumber_pathGraph_four_sum_ne_add`, `not_literal_murtageNumber_sum_eq_add`).
-/

public section

namespace Papers.arxiv_1410_8328

open SimpleGraph

/-! ### 1. Spanning-Tree Bridge, Small-Graph Benchmarks, and Counterexamples -/

section BenchmarksAndCounterexamples

/-- Joint $(\Delta, \gamma, m)$-preserving spanning-tree theorem stated in terms of
`SimpleGraph.IsMinDominatingSet`: if `G` is connected and either $\gamma(G) \le 1$ or `G` admits a
$\gamma$-set `X` containing a maximum-degree vertex `vmax` and a distinct vertex `v₀ ∈ X` whose
removal `(X : Set V) \ {v₀}` realizes $m(G)$, then `G` admits a spanning tree `T ≤ G` preserving
$\Delta$, $\gamma$, and $m$. -/
theorem exists_isTree_le_maxDegree_murtageNumber_eq_of_isMinDominatingSet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected)
    (hcond : G.dominationNumber ≤ 1 ∨
      ∃ X : Finset V, G.IsMinDominatingSet X ∧ ∃ vmax ∈ X, ∃ v₀ ∈ X, v₀ ≠ vmax ∧
        G.degree vmax = G.maxDegree ∧
        (G.setClosedNeighborSet ((X : Set V) \ {v₀}))ᶜ.ncard = murtageNumber G) :
    ∃ T : SimpleGraph V, ∃ (_ : DecidableRel T.Adj),
      T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree ∧
        T.dominationNumber = G.dominationNumber ∧ murtageNumber T = murtageNumber G :=
  exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq hG
    (hcond.imp id fun ⟨X, hX, hrest⟩ ↦ ⟨X, hX.isDominatingSet, hX.card_eq, hrest⟩)

private lemma exists_mem_eq_of_card_le_one_fin {n : ℕ} {D : Finset (Fin n)} (hle : D.card ≤ 1)
    (hne : D.Nonempty) : ∃ v, D = {v} := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨⟨v, hv⟩, fun x hx ↦ Finset.card_le_one.mp hle x hx v hv⟩⟩

private lemma dominationNumber_eq_two_of_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (D₀ : Finset (Fin n)) (hD0_card : D₀.card = 2)
    (hD0_dom : G.IsDominatingSet (D₀ : Set (Fin n)))
    (hno1 : ∀ v : Fin n, ¬ G.IsDominatingSet (({v} : Finset (Fin n)) : Set (Fin n))) :
    G.dominationNumber = 2 := by
  have hγle : G.dominationNumber ≤ 2 :=
    (G.dominationNumber_le_of_isDominatingSet hD0_dom).trans_eq hD0_card
  have hγge : 2 ≤ G.dominationNumber := by
    by_contra hlt
    obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    rcases D.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < D₀.card)
      have : Nonempty (Fin n) := ⟨v₀⟩
      have h1 := G.one_le_dominationNumber_of_nonempty
      simp only [Finset.card_empty] at hcard; omega
    · obtain ⟨v, rfl⟩ := exists_mem_eq_of_card_le_one_fin (by omega) hne
      exact hno1 v hD
  exact le_antisymm hγle hγge

private lemma dominationNumber_eq_two_of_decidable {n : ℕ} (G : SimpleGraph (Fin n))
    (D₀ : Finset (Fin n)) (hD0_card : D₀.card = 2)
    (hdom : ∀ u : Fin n, u ∉ D₀ → ∃ v ∈ D₀, G.Adj u v)
    (hno1 : ∀ v : Fin n, ∃ u : Fin n, u ≠ v ∧ ¬ G.Adj u v) :
    G.dominationNumber = 2 :=
  dominationNumber_eq_two_of_fin G D₀ hD0_card (fun u hu ↦ hdom u hu) fun v hD ↦
    let ⟨u, huv, hnadj⟩ := hno1 v
    let ⟨w, hw, hwu⟩ := hD u (by simpa using huv)
    hnadj ((Finset.mem_singleton.mp hw) ▸ hwu)

private lemma murtageNumber_eq_two_of_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (hγ : G.dominationNumber = 2)
    (hge2 : ∀ v : Fin n, 2 ≤ (Finset.univ \ G.finsetClosedNeighborFinset {v}).card)
    (hex2 : ∃ v : Fin n, (Finset.univ \ G.finsetClosedNeighborFinset {v}).card = 2) :
    murtageNumber G = 2 := by
  obtain ⟨v₀, hv₀⟩ := hex2
  have hm_le : murtageNumber G ≤ 2 :=
    (murtageNumber_le_card_sdiff_closedNeighborFinset (G := G) (Finset.singleton_nonempty v₀)
      (by simp [hγ])).trans_eq hv₀
  have hm_ge : 2 ≤ murtageNumber G := by
    obtain ⟨S, hScard, hSeq⟩ :=
      exists_finset_card_sub_one_uncovered_eq_murtageNumber (G := G) (by omega)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    rw [← hSeq]; exact hge2 v
  exact le_antisymm hm_le hm_ge

private lemma murtageNumber_eq_two_of_adj_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Fin n → Fin n → Prop) [DecidableRel R] (hR : ∀ u v, G.Adj u v ↔ R u v)
    (hγ : G.dominationNumber = 2)
    (hge2 : ∀ v : Fin n, 2 ≤ (Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ R v w).card)
    (hex2 : ∃ v : Fin n, (Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ R v w).card = 2) :
    murtageNumber G = 2 := by
  have heq : ∀ v : Fin n, Finset.univ \ G.finsetClosedNeighborFinset {v} =
      Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ R v w := fun v ↦ by
    ext w; rw [Finset.mem_sdiff, Finset.mem_filter, mem_finsetClosedNeighborFinset]
    simp [not_or, hR]
  exact murtageNumber_eq_two_of_fin G hγ (fun v ↦ by rw [heq]; exact hge2 v)
    (let ⟨v, hv⟩ := hex2; ⟨v, (congrArg Finset.card (heq v)).trans hv⟩)

/-- Exact domination and murtage invariants for small paths and cycles:
`γ(P_4) = 2, m(P_4) = 1`; `γ(P_5) = 2, m(P_5) = 2`; `γ(C_4) = 2, m(C_4) = 1`;
`γ(C_5) = 2, m(C_5) = 2`. -/
theorem pathGraph_and_cycleGraph_benchmarks :
    (pathGraph 4).dominationNumber = 2 ∧ murtageNumber (pathGraph 4) = 1 ∧
    (pathGraph 5).dominationNumber = 2 ∧ murtageNumber (pathGraph 5) = 2 ∧
    (cycleGraph 4).dominationNumber = 2 ∧ murtageNumber (cycleGraph 4) = 1 ∧
    (cycleGraph 5).dominationNumber = 2 ∧ murtageNumber (cycleGraph 5) = 2 := by
  have hmem_cov : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n),
      w ∈ Finset.univ \ G.finsetClosedNeighborFinset {v} ↔ w ≠ v ∧ ¬ G.Adj v w := by
    intro n G v w
    rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset]
    simp [Finset.mem_univ, Finset.mem_singleton, true_and, not_or]
  have hp4_dom : (pathGraph 4).dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable (pathGraph 4) {0, 3} (by decide)
      (by simp only [pathGraph_adj]; decide) (by simp only [pathGraph_adj]; decide)
  have hp4_m : murtageNumber (pathGraph 4) = 1 := by
    have hge1 : 1 ≤ murtageNumber (pathGraph 4) := (one_le_murtageNumber_iff _).mpr (by omega)
    have hcov1 : Finset.univ \ (pathGraph 4).finsetClosedNeighborFinset {1} = {3} := by
      ext w; rw [hmem_cov]; fin_cases w <;> simp [pathGraph_adj]
    have hle1 : murtageNumber (pathGraph 4) ≤ 1 := by
      have := murtageNumber_le_card_sdiff_closedNeighborFinset (G := pathGraph 4) (S := {1})
        (Finset.singleton_nonempty 1) (by simp [hp4_dom])
      rwa [hcov1, Finset.card_singleton] at this
    omega
  have hp5_dom : (pathGraph 5).dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable (pathGraph 5) {1, 4} (by decide)
      (by simp only [pathGraph_adj]; decide) (by simp only [pathGraph_adj]; decide)
  have hp5_m : murtageNumber (pathGraph 5) = 2 :=
    murtageNumber_eq_two_of_adj_iff (pathGraph 5) (fun u v ↦ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)
      (fun _ _ ↦ pathGraph_adj) hp5_dom (by decide) (by decide)
  have hc4_dom : (cycleGraph 4).dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable (cycleGraph 4) {0, 2} (by decide) (by decide) (by decide)
  have hc4_m : murtageNumber (cycleGraph 4) = 1 := by
    have hge1 : 1 ≤ murtageNumber (cycleGraph 4) := (one_le_murtageNumber_iff _).mpr (by omega)
    have hcov0 : Finset.univ \ (cycleGraph 4).finsetClosedNeighborFinset {0} = {2} := by
      ext w; rw [hmem_cov]; fin_cases w <;> decide
    have hle1 : murtageNumber (cycleGraph 4) ≤ 1 := by
      have := murtageNumber_le_card_sdiff_closedNeighborFinset (G := cycleGraph 4) (S := {0})
        (Finset.singleton_nonempty 0) (by simp [hc4_dom])
      rwa [hcov0, Finset.card_singleton] at this
    omega
  have hc5_dom : (cycleGraph 5).dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable (cycleGraph 5) {0, 2} (by decide) (by decide) (by decide)
  have hc5_m : murtageNumber (cycleGraph 5) = 2 :=
    murtageNumber_eq_two_of_adj_iff (cycleGraph 5) (cycleGraph 5).Adj (fun _ _ ↦ Iff.rfl)
      hc5_dom (by decide) (by decide)
  exact ⟨hp4_dom, hp4_m, hp5_dom, hp5_m, hc4_dom, hc4_m, hc5_dom, hc5_m⟩

/-- The 6-vertex connected graph `murtageCounterexampleGraph` consisting of the 4-cycle
`0 — 1 — 3 — 2 — 0` together with the 2-edge tail `3 — 4 — 5`, satisfying `Δ = 3`, `γ = 2`,
`m = 2`, and `θ = 3`. -/
@[expose]
def murtageCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `murtageCounterexampleGraph`. -/
instance instDecidableRelMurtageCounterexampleGraphAdj :
    DecidableRel murtageCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)))

/-- Explicit adjacency characterization of `murtageCounterexampleGraph`. -/
lemma murtageCounterexampleGraph_adj (u v : Fin 6) :
    murtageCounterexampleGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := by
  rfl

private lemma not_exists_spanningTree_counterexample (T : SimpleGraph (Fin 6))
    [DecidableRel T.Adj] (hTG : T ≤ murtageCounterexampleGraph) (hTtree : T.IsTree)
    (hTmax : T.maxDegree = 3) (hTdom : T.dominationNumber = 2) : False := by
  have hdeg_eq : ∀ v : Fin 6, murtageCounterexampleGraph.degree v =
      if v = 3 then 3 else if v = 5 then 1 else 2 := fun v ↦ by fin_cases v <;> decide
  have hTdeg3 : T.degree 3 = 3 := by
    have hge3 : ¬ T.degree 3 ≤ 2 := by
      intro hle2
      have hall : ∀ v : Fin 6, T.degree v ≤ 2 := fun v ↦ by
        by_cases hv3 : v = 3
        · exact hv3 ▸ hle2
        · have hG_le2 : murtageCounterexampleGraph.degree v ≤ 2 := by
            rw [hdeg_eq]; split_ifs <;> omega
          exact (T.degree_le_of_le hTG (v := v)).trans hG_le2
      have hmax_le : T.maxDegree ≤ 2 := T.maxDegree_le_of_forall_degree_le 2 hall
      omega
    have hle3 : T.degree 3 ≤ 3 :=
      (T.degree_le_of_le hTG (v := 3)).trans_eq (by simpa using hdeg_eq 3)
    omega
  have hT3_all : T.Adj 3 1 ∧ T.Adj 3 2 ∧ T.Adj 3 4 := by
    have hsub : T.neighborFinset 3 ⊆ {1, 2, 4} := fun w hw ↦ by
      have hadjG := hTG ((mem_neighborFinset T 3 w).mp hw)
      revert hadjG; fin_cases w <;> decide
    have hcard_eq : (T.neighborFinset 3).card = ({1, 2, 4} : Finset (Fin 6)).card := by
      rw [T.card_neighborFinset_eq_degree, hTdeg3]; decide
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    exact ⟨(mem_neighborFinset T 3 1).mp (heq ▸ by simp),
      (mem_neighborFinset T 3 2).mp (heq ▸ by simp),
      (mem_neighborFinset T 3 4).mp (heq ▸ by simp)⟩
  have hnot_both : ¬ (T.Adj 0 1 ∧ T.Adj 0 2) := by
    rintro ⟨h01, h02⟩
    let w : T.Walk 0 0 := Walk.cons h01 (Walk.cons hT3_all.1.symm
      (Walk.cons hT3_all.2.1 (Walk.cons h02.symm Walk.nil)))
    have hnodup : w.edges.Nodup := by
      dsimp only [w]
      rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil]
      decide
    have hsupp : w.support.tail.Nodup := by
      dsimp only [w]
      change [1, 3, 2, 0].Nodup; decide
    exact hTtree.isAcyclic w ⟨⟨⟨hnodup⟩, by simp [w]⟩, hsupp⟩
  obtain ⟨D, hDdom, hDcard⟩ := T.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hDcard.trans hTdom)
  have hleaf : ¬ T.Adj 0 1 ∨ ¬ T.Adj 0 2 :=
    Classical.em (T.Adj 0 1) |>.elim (fun h01 ↦ Or.inr fun h02 ↦ hnot_both ⟨h01, h02⟩) Or.inl
  rcases hleaf with hn01 | hn02
  · have hno : ∀ u v : Fin 6, u ≠ v →
        ¬ (∀ w : Fin 6, w ≠ u → w ≠ v →
          (murtageCounterexampleGraph.Adj w u ∧ ¬ (w = 0 ∧ u = 1 ∨ w = 1 ∧ u = 0)) ∨
          (murtageCounterexampleGraph.Adj w v ∧ ¬ (w = 0 ∧ v = 1 ∨ w = 1 ∧ v = 0))) := by decide
    refine hno a b hab fun w hwu hwv ↦ ?_
    obtain ⟨z, hz, hwz⟩ := hDdom w (by simp [hwu, hwv])
    have hwz_not : ¬ (w = 0 ∧ z = 1 ∨ w = 1 ∧ z = 0) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hn01 hwz; exact hn01 hwz.symm]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact .inl ⟨hTG hwz, hwz_not⟩
    · exact .inr ((Finset.mem_singleton.mp hz') ▸ ⟨hTG hwz, hwz_not⟩)
  · have hno : ∀ u v : Fin 6, u ≠ v →
        ¬ (∀ w : Fin 6, w ≠ u → w ≠ v →
          (murtageCounterexampleGraph.Adj w u ∧ ¬ (w = 0 ∧ u = 2 ∨ w = 2 ∧ u = 0)) ∨
          (murtageCounterexampleGraph.Adj w v ∧ ¬ (w = 0 ∧ v = 2 ∨ w = 2 ∧ v = 0))) := by decide
    refine hno a b hab fun w hwu hwv ↦ ?_
    obtain ⟨z, hz, hwz⟩ := hDdom w (by simp [hwu, hwv])
    have hwz_not : ¬ (w = 0 ∧ z = 2 ∨ w = 2 ∧ z = 0) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hn02 hwz; exact hn02 hwz.symm]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact .inl ⟨hTG hwz, hwz_not⟩
    · exact .inr ((Finset.mem_singleton.mp hz') ▸ ⟨hTG hwz, hwz_not⟩)

/-- `murtageCounterexampleGraph` is connected with `Δ = 3`, `γ = 2`, `m = 2`, and `θ = 3`, and
admits no spanning tree `T ≤ murtageCounterexampleGraph` preserving `(Δ, γ, m)` simultaneously. -/
theorem murtageCounterexampleGraph_properties :
    murtageCounterexampleGraph.Connected ∧
    murtageCounterexampleGraph.maxDegree = 3 ∧
    murtageCounterexampleGraph.dominationNumber = 2 ∧
    murtageNumber murtageCounterexampleGraph = 2 ∧
    murtageTheta murtageCounterexampleGraph = 3 ∧
    ¬ ∃ (T : SimpleGraph (Fin 6)) (_ : DecidableRel T.Adj),
      T ≤ murtageCounterexampleGraph ∧ T.IsTree ∧
      T.maxDegree = murtageCounterexampleGraph.maxDegree ∧
      T.dominationNumber = murtageCounterexampleGraph.dominationNumber ∧
      murtageNumber T = murtageNumber murtageCounterexampleGraph := by
  have hconn : murtageCounterexampleGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have hto0 : ∀ x : Fin 6, murtageCounterexampleGraph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : murtageCounterexampleGraph.Adj 3 1)).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : murtageCounterexampleGraph.Adj 4 3)).trans
          ((Adj.reachable (by decide : murtageCounterexampleGraph.Adj 3 1)).trans
            (Adj.reachable (by decide)))
      · exact (Adj.reachable (by decide : murtageCounterexampleGraph.Adj 5 4)).trans
          ((Adj.reachable (by decide : murtageCounterexampleGraph.Adj 4 3)).trans
            ((Adj.reachable (by decide : murtageCounterexampleGraph.Adj 3 1)).trans
              (Adj.reachable (by decide))))
    exact (hto0 u).trans (hto0 v).symm
  have hdeg_eq : ∀ v : Fin 6, murtageCounterexampleGraph.degree v =
      if v = 3 then 3 else if v = 5 then 1 else 2 := fun v ↦ by fin_cases v <;> decide
  have hdeg3 : murtageCounterexampleGraph.degree 3 = 3 := by decide
  have hmax : murtageCounterexampleGraph.maxDegree = 3 := by
    refine le_antisymm (murtageCounterexampleGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_)
      (hdeg3 ▸ murtageCounterexampleGraph.degree_le_maxDegree 3)
    rw [hdeg_eq]; split_ifs <;> omega
  have hγ : murtageCounterexampleGraph.dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable murtageCounterexampleGraph {0, 4}
      (by decide) (by decide) (by decide)
  have hgam04 : murtageCounterexampleGraph.IsMinDominatingSet {0, 4} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> decide, by simp [hγ]⟩
  have hm : murtageNumber murtageCounterexampleGraph = 2 :=
    murtageNumber_eq_two_of_adj_iff murtageCounterexampleGraph murtageCounterexampleGraph.Adj
      (fun _ _ ↦ Iff.rfl) hγ (by decide) (by decide)
  have hθ : murtageTheta murtageCounterexampleGraph = 3 := by
    have hepn4 : murtageCounterexampleGraph.extPrivateNeighborFinset 4 {0, 4} = {3, 5} := by
      ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> decide
    have hθle : murtageTheta murtageCounterexampleGraph ≤ 3 := by
      have := murtageTheta_le_one_add_card_extPrivateNeighborFinset hgam04 (y := 4) (by simp)
      rwa [hepn4] at this
    have hθge : 3 ≤ murtageTheta murtageCounterexampleGraph := by
      rw [murtageTheta_eq_sInf_extPrivateNeighborFinset]
      refine le_csInf ⟨3, ⟨{0, 4}, hgam04, 4, by simp, by rw [hepn4]; decide⟩⟩ ?_
      rintro t ⟨X, hX, y, hy, rfl⟩
      have hX_eq : X = {0, 4} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hX.card_eq.trans hγ)
        have hcheck : ∀ u v : Fin 6, u ≠ v →
            (∀ w : Fin 6, w ≠ u → w ≠ v →
              murtageCounterexampleGraph.Adj w u ∨ murtageCounterexampleGraph.Adj w v) →
            ({u, v} : Finset (Fin 6)) = {0, 4} := by decide
        refine hcheck a b hab fun w hwu hwv ↦ ?_
        obtain ⟨z, hz, hwz⟩ := hX.isDominatingSet w (by simp [hwu, hwv])
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact .inl hwz
        · exact .inr ((Finset.mem_singleton.mp hz') ▸ hwz)
      subst hX_eq
      rcases Finset.mem_insert.mp hy with rfl | hy4
      · have : murtageCounterexampleGraph.extPrivateNeighborFinset 0 {0, 4} = {1, 2} := by
          ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> decide
        rw [this]; decide
      · rw [Finset.mem_singleton.mp hy4, hepn4]; decide
    exact le_antisymm hθle hθge
  refine ⟨hconn, hmax, hγ, hm, hθ, ?_⟩
  rintro ⟨T, _, hTG, hTtree, hTmax, hTdom, _⟩
  exact not_exists_spanningTree_counterexample T hTG hTtree (hTmax.trans hmax) (hTdom.trans hγ)

/-- Explicit refutation of the literal unguarded statement of Theorem 2.6 (`main.tex`,
lines 126–134): not every finite connected graph admits a spanning tree simultaneously preserving
maximum degree, domination number, and murtage number. -/
theorem not_literal_spanningTree_preserves_invariants :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
        ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
          T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree ∧
            T.dominationNumber = G.dominationNumber ∧ murtageNumber T = murtageNumber G) := by
  intro h
  exact murtageCounterexampleGraph_properties.2.2.2.2.2
    (h 6 murtageCounterexampleGraph murtageCounterexampleGraph_properties.1)

/-- `{0, 4}` is the unique $\gamma$-set and unique compact $\gamma$-set of
`murtageCounterexampleGraph`, with `0` and `4` non-adjacent, while
`murtageNumber murtageCounterexampleGraph = 2 < 3 = murtageTheta murtageCounterexampleGraph`. -/
theorem isCompactGammaSet_murtageCounterexampleGraph :
    (∀ X : Finset (Fin 6), murtageCounterexampleGraph.IsMinDominatingSet X ↔ X = {0, 4}) ∧
    IsCompactGammaSet murtageCounterexampleGraph {0, 4} ∧
    ¬ murtageCounterexampleGraph.Adj 0 4 ∧
    murtageNumber murtageCounterexampleGraph = 2 ∧
    murtageTheta murtageCounterexampleGraph = 3 := by
  obtain ⟨hconn, _, hγ, hm, hθ, _⟩ := murtageCounterexampleGraph_properties
  have hgam04 : murtageCounterexampleGraph.IsMinDominatingSet {0, 4} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> decide, by simp [hγ]⟩
  have hiff :
      ∀ X : Finset (Fin 6), murtageCounterexampleGraph.IsMinDominatingSet X ↔ X = {0, 4} := by
    intro X
    refine ⟨fun hX ↦ ?_, fun h ↦ h ▸ hgam04⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hX.card_eq.trans hγ)
    have hcheck : ∀ u v : Fin 6, u ≠ v →
        (∀ w : Fin 6, w ≠ u → w ≠ v →
          murtageCounterexampleGraph.Adj w u ∨ murtageCounterexampleGraph.Adj w v) →
        ({u, v} : Finset (Fin 6)) = {0, 4} := by decide
    refine hcheck a b hab fun w hwu hwv ↦ ?_
    obtain ⟨z, hz, hwz⟩ := hX.isDominatingSet w (by simp [hwu, hwv])
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact .inl hwz
    · exact .inr ((Finset.mem_singleton.mp hz') ▸ hwz)
  obtain ⟨X₀, hX₀c⟩ := exists_isCompactGammaSet hconn
  have hX₀_eq : X₀ = {0, 4} := (hiff X₀).mp hX₀c.isMinDominatingSet
  exact ⟨hiff, hX₀_eq ▸ hX₀c, by decide, hm, hθ⟩

/-- Explicit refutation of the literal unguarded statement of Theorem 2.4 (`main.tex`,
lines 102–116): even on a finite connected graph `G` with a compact $\gamma$-partition `(x, D)`
in which `x 0` is non-adjacent to every vertex of `X`, `murtageNumber G = murtageTheta G` can fail
(as witnessed on `murtageCounterexampleGraph`, where `m = 2 < 3 = θ`). -/
theorem not_literal_murtageTheta_theorem :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) {k : ℕ} (h0 : 0 < k)
        (X : Finset (Fin n)) (x : Fin k → Fin n) (D : Fin k → Finset (Fin n)),
        IsCompactGammaPartition G X x D →
        (∀ y ∈ X, ¬ G.Adj (x ⟨0, h0⟩) y) →
        murtageNumber G = murtageTheta G) := by
  intro h
  obtain ⟨_, hCset, hnadj04, hm, hθ⟩ := isCompactGammaSet_murtageCounterexampleGraph
  obtain ⟨k, x, D, hC⟩ := (isCompactGammaSet_def _ _).mp hCset
  obtain ⟨_, h0, hP, _⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC
  have hnadj : ∀ y ∈ ({0, 4} : Finset (Fin 6)),
      ¬ murtageCounterexampleGraph.Adj (x ⟨0, h0⟩) y := by
    intro y hy
    rcases Finset.mem_insert.mp (hP.apply_mem ⟨0, h0⟩) with hx0 | hx4
    · rw [hx0]
      rcases Finset.mem_insert.mp hy with rfl | hy4
      · exact fun h00 ↦ h00.ne rfl
      · rwa [Finset.mem_singleton.mp hy4]
    · rw [Finset.mem_singleton.mp hx4]
      rcases Finset.mem_insert.mp hy with rfl | hy4
      · exact fun h04 ↦ hnadj04 h04.symm
      · rw [Finset.mem_singleton.mp hy4]; exact fun h44 ↦ h44.ne rfl
  have heq := h 6 murtageCounterexampleGraph h0 {0, 4} x D hC hnadj
  omega

/-- Disjoint-union murtage benchmark on $P_4 \sqcup P_4$: each summand `pathGraph 4` is connected
with `m(P_4) = 1`, yet `m(P_4 ⊕g P_4) = 1 ≠ 2 = m(P_4) + m(P_4)`. -/
theorem murtageNumber_pathGraph_four_sum_ne_add :
    (pathGraph 4).Connected ∧
    murtageNumber (pathGraph 4 ⊕g pathGraph 4) = 1 ∧
    murtageNumber (pathGraph 4) + murtageNumber (pathGraph 4) = 2 ∧
    murtageNumber (pathGraph 4 ⊕g pathGraph 4) ≠
      murtageNumber (pathGraph 4) + murtageNumber (pathGraph 4) := by
  obtain ⟨hp4_dom, hp4_m, _⟩ := pathGraph_and_cycleGraph_benchmarks
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hsum : murtageNumber (pathGraph 4 ⊕g pathGraph 4) = 1 := by
    rw [murtageNumber_sum, hp4_dom, hp4_m]; decide
  exact ⟨hconn, hsum, by omega, by omega⟩

/-- Explicit refutation of the literal disjoint-union murtage additivity claim (`main.tex`,
line 135): `murtageNumber (G ⊕g H)` does not equal `murtageNumber G + murtageNumber H` for all
finite connected graphs `G` and `H`. -/
theorem not_literal_murtageNumber_sum_eq_add :
    ¬ (∀ (n₁ n₂ : ℕ) (G : SimpleGraph (Fin n₁)) (H : SimpleGraph (Fin n₂)),
        G.Connected → H.Connected →
        murtageNumber (G ⊕g H) = murtageNumber G + murtageNumber H) := by
  intro h
  exact murtageNumber_pathGraph_four_sum_ne_add.2.2.2
    (h 4 4 (pathGraph 4) (pathGraph 4)
      murtageNumber_pathGraph_four_sum_ne_add.1 murtageNumber_pathGraph_four_sum_ne_add.1)

/-- Worked $d_{om}$-sequence, compact $\gamma$-set, and murtage partition benchmark on $P_4$:
`θ(P_4) = 1`; `{1, 2}` has $d_{om}$-sequence `[2, 2]` and is non-compact; `{0, 2}` has
$d_{om}$-sequence `[1, 3]`, is a compact $\gamma$-set, and induces murtage partition
`{{0}, {1, 2, 3}}`. -/
theorem pathGraph_four_dom_examples :
    murtageTheta (pathGraph 4) = 1 ∧
    IsDomSequence (pathGraph 4) {1, 2} [2, 2] ∧
    ¬ IsCompactGammaSet (pathGraph 4) {1, 2} ∧
    IsDomSequence (pathGraph 4) {0, 2} [1, 3] ∧
    IsCompactGammaSet (pathGraph 4) {0, 2} ∧
    IsMurtagePartition (pathGraph 4) {{0}, {1, 2, 3}} := by
  obtain ⟨hp4_dom, _⟩ := pathGraph_and_cycleGraph_benchmarks
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hgam12 : (pathGraph 4).IsMinDominatingSet {1, 2} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> simp only [pathGraph_adj] <;> decide,
        by simp [hp4_dom]⟩
  have hgam02 : (pathGraph 4).IsMinDominatingSet {0, 2} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> simp only [pathGraph_adj] <;> decide,
        by simp [hp4_dom]⟩
  have hepn02_0 : (pathGraph 4).extPrivateNeighborFinset 0 {0, 2} = ∅ := by
    ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [pathGraph_adj]
  have hθ : murtageTheta (pathGraph 4) = 1 := le_antisymm
    (by
      have := murtageTheta_le_one_add_card_extPrivateNeighborFinset hgam02 (y := 0) (by simp)
      rwa [hepn02_0, Finset.card_empty, Nat.add_zero] at this)
    (one_le_murtageTheta (pathGraph 4))
  have hepn12 : ∀ y ∈ ({1, 2} : Finset (Fin 4)),
      ((pathGraph 4).extPrivateNeighborFinset y {1, 2}).card = 1 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · have h : (pathGraph 4).extPrivateNeighborFinset 1 {1, 2} = {0} := by
        ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [pathGraph_adj]
      rw [h]; rfl
    · rw [Finset.mem_singleton.mp hy2]
      have h : (pathGraph 4).extPrivateNeighborFinset 2 {1, 2} = {3} := by
        ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [pathGraph_adj]
      rw [h]; rfl
  let x12 : Fin 2 → Fin 4 := ![1, 2]
  let D12 : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hP12 : IsDomPartition (pathGraph 4) {1, 2} x12 D12 := by
    rw [isDomPartition_def]
    refine ⟨hgam12, hp4_dom.symm,
      by intro i j h; fin_cases i <;> fin_cases j <;> simp [x12] at h ⊢,
      fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x12] at hi <;> simp [← hi]⟩,
      fun i ↦ by fin_cases i <;> decide,
      fun i u hu hne ↦ by
        fin_cases i <;> fin_cases u <;> simp [x12, D12, pathGraph_adj] at hu hne ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D12] at hij ⊢,
      fun u ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D12] at hij ⊢⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Finset.mem_singleton.mp hy2).symm⟩
    · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]
  have hx12_0 : x12 ⟨0, by decide⟩ = 1 := rfl
  have hseq12 : IsDomSequence (pathGraph 4) {1, 2} [2, 2] := by
    rw [isDomSequence_def]
    refine ⟨2, x12, D12, (isMinFirstDomPartition_iff (by decide : 0 < 2)).mpr ⟨hP12, ?_, ?_⟩,
      by decide⟩
    · change ({0, 1} : Finset (Fin 4)).card = 1 + _
      rw [hx12_0, hepn12 1 (by simp)]; decide
    · intro y hy; rw [hx12_0, hepn12 1 (by simp), hepn12 y hy]
  have hnot_comp12 : ¬ IsCompactGammaSet (pathGraph 4) {1, 2} := by
    intro hcomp
    obtain ⟨k, x, D, hC⟩ := (isCompactGammaSet_def _ _).mp hcomp
    obtain ⟨_, h0, hP, hD0, _⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC
    have hle := hP.one_add_card_extPrivateNeighborFinset_le ⟨0, h0⟩
    rw [hepn12 (x ⟨0, h0⟩) (hP.apply_mem ⟨0, h0⟩), hD0, hθ] at hle
    omega
  let x02 : Fin 2 → Fin 4 := ![0, 2]
  let D02 : Fin 2 → Finset (Fin 4) := ![{0}, {1, 2, 3}]
  have hP02 : IsDomPartition (pathGraph 4) {0, 2} x02 D02 := by
    rw [isDomPartition_def]
    refine ⟨hgam02, hp4_dom.symm,
      by intro i j h; fin_cases i <;> fin_cases j <;> simp [x02] at h ⊢,
      fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x02] at hi <;> simp [← hi]⟩,
      fun i ↦ by fin_cases i <;> decide,
      fun i u hu hne ↦ by
        fin_cases i <;> fin_cases u <;> simp [x02, D02, pathGraph_adj] at hu hne ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D02] at hij ⊢,
      fun u ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D02] at hij ⊢⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Finset.mem_singleton.mp hy2).symm⟩
    · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]
  have hx02_0 : x02 ⟨0, by decide⟩ = 0 := rfl
  have hcomp02 : IsCompactGammaPartition (pathGraph 4) {0, 2} x02 D02 := by
    rw [isCompactGammaPartition_def]
    refine ⟨hconn, by decide, hP02, by simp [D02, hθ], fun X' x' D' hP' hD'0 ↦ ?_⟩
    rw [hx02_0]
    have hd02 : ∑ y ∈ ({0, 2} : Finset (Fin 4)), (pathGraph 4).dist 0 y ≤ 2 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), dist_self, Nat.zero_add]
      let p : (pathGraph 4).Walk 0 2 :=
        Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
          (Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2) Walk.nil)
      exact (dist_le p).trans_eq rfl
    refine hd02.trans ?_
    have hP'_def := (isDomPartition_def _ _ _ _).mp hP'
    have hne01 : x' 0 ≠ x' 1 := hP'_def.2.2.1.ne (by decide)
    have hX'_eq : X' = {x' 0, x' 1} := by
      ext y; simp only [hP'_def.2.2.2.1 y, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun h1 ↦ ⟨1, h1.symm⟩⟩
    have hepn0 : ((pathGraph 4).extPrivateNeighborFinset (x' 0) X').card = 0 := by
      have hle := hP'.one_add_card_extPrivateNeighborFinset_le 0
      change 1 + _ ≤ (D' ⟨0, _⟩).card at hle
      rw [hD'0, hθ] at hle; omega
    have hnadj : ¬ (pathGraph 4).Adj (x' 0) (x' 1) := by
      intro hadj
      have hdom_pair : ∀ u : Fin 4, u ≠ x' 0 → u ≠ x' 1 →
          (pathGraph 4).Adj u (x' 0) ∨ (pathGraph 4).Adj u (x' 1) := fun u hu0 hu1 ↦ by
        obtain ⟨z, hz, huz⟩ := hP'_def.1.isDominatingSet u (by rw [hX'_eq]; simp [hu0, hu1])
        rw [hX'_eq] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact .inl huz
        · exact .inr ((Finset.mem_singleton.mp hz1) ▸ huz)
      have hchk : ∀ a b : Fin 4, (pathGraph 4).Adj a b → a ≠ b →
          (∀ u : Fin 4, u ≠ a → u ≠ b → (pathGraph 4).Adj u a ∨ (pathGraph 4).Adj u b) →
          ({a, b} : Finset (Fin 4)) = {1, 2} := by
        simp only [pathGraph_adj]; decide
      have h12 : X' = {1, 2} := hX'_eq.trans (hchk (x' 0) (x' 1) hadj hne01 hdom_pair)
      have hmem0 : x' 0 ∈ ({1, 2} : Finset (Fin 4)) :=
        h12 ▸ hX'_eq.symm ▸ Finset.mem_insert_self _ _
      rw [h12, hepn12 (x' 0) hmem0] at hepn0; exact absurd hepn0 (by decide)
    have hgt1 : 1 < (pathGraph 4).dist (x' 0) (x' 1) :=
      hconn.one_lt_dist_of_ne_of_not_adj hne01 hnadj
    have hx'0_eq : x' ⟨0, by decide⟩ = x' 0 := rfl
    rw [hx'0_eq, hX'_eq, Finset.sum_pair hne01, dist_self, Nat.zero_add]
    omega
  have hseq02 : IsDomSequence (pathGraph 4) {0, 2} [1, 3] :=
    (isDomSequence_def _ _ _).mpr ⟨2, x02, D02, hcomp02.isMinFirstDomPartition, by decide⟩
  have hmurt02 : IsMurtagePartition (pathGraph 4) {{0}, {1, 2, 3}} := by
    rw [isMurtagePartition_def]
    exact ⟨2, {0, 2}, x02, D02, hcomp02, by decide⟩
  exact ⟨hθ, hseq12, hnot_comp12, hseq02,
    (isCompactGammaSet_def _ _).mpr ⟨2, x02, D02, hcomp02⟩, hmurt02⟩

private lemma isCompactGammaPartition_pathGraph_five :
    IsCompactGammaPartition (pathGraph 5) {1, 3} ![1, 3] ![{0, 1}, {2, 3, 4}] ∧
      murtageTheta (pathGraph 5) = 2 := by
  obtain ⟨_, _, hp5_dom, _⟩ := pathGraph_and_cycleGraph_benchmarks
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hgam13 : (pathGraph 5).IsMinDominatingSet {1, 3} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> simp only [pathGraph_adj] <;> decide,
        by simp [hp5_dom]⟩
  have hepn13_1 : (pathGraph 5).extPrivateNeighborFinset 1 {1, 3} = {0} := by
    ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [pathGraph_adj]
  have hpair_epn_pos : ∀ (X : Finset (Fin 5)), (pathGraph 5).IsMinDominatingSet X →
      ∀ y ∈ X, 1 ≤ ((pathGraph 5).extPrivateNeighborFinset y X).card := by
    intro X hX y hy
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hX.card_eq.trans hp5_dom)
    have hdom_pair : ∀ u : Fin 5, u ≠ a → u ≠ b →
        (pathGraph 5).Adj u a ∨ (pathGraph 5).Adj u b := fun u hua hub ↦ by
      obtain ⟨z, hz, huz⟩ := hX.isDominatingSet u (by simp [hua, hub])
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact .inl huz
      · exact .inr ((Finset.mem_singleton.mp hzb) ▸ huz)
    have hchk5 : ∀ a b y : Fin 5, a ≠ b → (y = a ∨ y = b) →
        (∀ u : Fin 5, u ≠ a → u ≠ b → (pathGraph 5).Adj u a ∨ (pathGraph 5).Adj u b) →
        ∃ u : Fin 5, u ≠ a ∧ u ≠ b ∧ (pathGraph 5).Adj y u ∧
          ∀ z : Fin 5, (z = a ∨ z = b) → z ≠ y → ¬ (pathGraph 5).Adj z u := by
      simp only [pathGraph_adj]; decide
    obtain ⟨u, hua, hub, hyu, hpriv⟩ := hchk5 a b y hab (by simpa using hy) hdom_pair
    refine Finset.card_pos.mpr ⟨u, (mem_extPrivateNeighborFinset _ _ _ _).mpr
      ⟨by simp [hua, hub], hyu, fun z hz hzy ↦ hpriv z (by simpa using hz) hzy⟩⟩
  have hθ : murtageTheta (pathGraph 5) = 2 := by
    refine le_antisymm ?_ ?_
    · have := murtageTheta_le_one_add_card_extPrivateNeighborFinset hgam13 (y := 1) (by simp)
      rwa [hepn13_1, Finset.card_singleton] at this
    · rw [murtageTheta_eq_sInf_extPrivateNeighborFinset]
      refine le_csInf ⟨2, {1, 3}, hgam13, 1, by simp, by rw [hepn13_1]; rfl⟩ ?_
      rintro t ⟨X, hX, y, hy, rfl⟩
      have := hpair_epn_pos X hX y hy
      omega
  let x13 : Fin 2 → Fin 5 := ![1, 3]
  let D13 : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
  have hP13 : IsDomPartition (pathGraph 5) {1, 3} x13 D13 := by
    rw [isDomPartition_def]
    refine ⟨hgam13, hp5_dom.symm,
      by intro i j h; fin_cases i <;> fin_cases j <;> simp [x13] at h ⊢,
      fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x13] at hi <;> simp [← hi]⟩,
      fun i ↦ by fin_cases i <;> decide,
      fun i u hu hne ↦ by
        fin_cases i <;> fin_cases u <;> simp [x13, D13, pathGraph_adj] at hu hne ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D13] at hij ⊢,
      fun u ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D13] at hij ⊢⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy3
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Finset.mem_singleton.mp hy3).symm⟩
    · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]
  have hd13 : ∑ y ∈ ({1, 3} : Finset (Fin 5)), (pathGraph 5).dist 1 y ≤ 2 := by
    rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), dist_self, Nat.zero_add]
    let p : (pathGraph 5).Walk 1 3 :=
      Walk.cons (by simp [pathGraph_adj] : (pathGraph 5).Adj 1 2)
        (Walk.cons (by simp [pathGraph_adj] : (pathGraph 5).Adj 2 3) Walk.nil)
    exact (dist_le p).trans_eq rfl
  have hx13_0 : x13 ⟨0, by decide⟩ = 1 := rfl
  have hcomp13 : IsCompactGammaPartition (pathGraph 5) {1, 3} x13 D13 := by
    rw [isCompactGammaPartition_def]
    refine ⟨hconn, by decide, hP13, by simp [D13, hθ], fun X' x' D' hP' _ ↦ ?_⟩
    rw [hx13_0]
    refine hd13.trans ?_
    have hP'_def := (isDomPartition_def _ _ _ _).mp hP'
    have hne01 : x' 0 ≠ x' 1 := hP'_def.2.2.1.ne (by decide)
    have hX'_eq : X' = {x' 0, x' 1} := by
      ext y; simp only [hP'_def.2.2.2.1 y, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun h1 ↦ ⟨1, h1.symm⟩⟩
    have hnadj : ¬ (pathGraph 5).Adj (x' 0) (x' 1) := by
      intro hadj
      have hdom_pair : ∀ u : Fin 5, u ≠ x' 0 → u ≠ x' 1 →
          (pathGraph 5).Adj u (x' 0) ∨ (pathGraph 5).Adj u (x' 1) := fun u hu0 hu1 ↦ by
        obtain ⟨z, hz, huz⟩ := hP'_def.1.isDominatingSet u (by rw [hX'_eq]; simp [hu0, hu1])
        rw [hX'_eq] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact .inl huz
        · exact .inr ((Finset.mem_singleton.mp hz1) ▸ huz)
      have hbad : ∀ a b : Fin 5, (pathGraph 5).Adj a b →
          ¬ (∀ u : Fin 5, u ≠ a → u ≠ b → (pathGraph 5).Adj u a ∨ (pathGraph 5).Adj u b) := by
        simp only [pathGraph_adj]; decide
      exact hbad (x' 0) (x' 1) hadj hdom_pair
    have hgt1 : 1 < (pathGraph 5).dist (x' 0) (x' 1) :=
      hconn.one_lt_dist_of_ne_of_not_adj hne01 hnadj
    have hx'0_eq : x' ⟨0, by decide⟩ = x' 0 := rfl
    rw [hx'0_eq, hX'_eq, Finset.sum_pair hne01, dist_self, Nat.zero_add]
    omega
  exact ⟨hcomp13, hθ⟩

/-- Worked $d_{om}$-sequence, compact $\gamma$-set, and murtage partition benchmark on $P_5$:
`θ(P_5) = 2`; both `{0, 3}` and `{1, 3}` have $d_{om}$-sequence `[2, 3]`; `{1, 3}` is a compact
$\gamma$-set (`dist 1 3 = 2`) with murtage partition `{{0, 1}, {2, 3, 4}}`, whereas `{0, 3}` is
not compact (`dist 0 3 = 3 > 2`). -/
theorem pathGraph_five_dom_examples :
    murtageTheta (pathGraph 5) = 2 ∧
    IsDomSequence (pathGraph 5) {0, 3} [2, 3] ∧
    IsDomSequence (pathGraph 5) {1, 3} [2, 3] ∧
    IsCompactGammaSet (pathGraph 5) {1, 3} ∧
    ¬ IsCompactGammaSet (pathGraph 5) {0, 3} ∧
    IsMurtagePartition (pathGraph 5) {{0, 1}, {2, 3, 4}} := by
  obtain ⟨_, _, hp5_dom, _⟩ := pathGraph_and_cycleGraph_benchmarks
  obtain ⟨hcomp13, hθ⟩ := isCompactGammaPartition_pathGraph_five
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hgam03 : (pathGraph 5).IsMinDominatingSet {0, 3} := by
    rw [isMinDominatingSet_iff]
    refine ⟨fun u hu ↦ ?_, by simp [hp5_dom]⟩
    fin_cases u
    · exact absurd (by simp) hu
    · exact ⟨0, by simp, by simp [pathGraph_adj]⟩
    · exact ⟨3, by simp, by simp [pathGraph_adj]⟩
    · exact absurd (by simp) hu
    · exact ⟨3, by simp, by simp [pathGraph_adj]⟩
  let x03 : Fin 2 → Fin 5 := ![0, 3]
  let D03 : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
  have hP03 : IsDomPartition (pathGraph 5) {0, 3} x03 D03 := by
    rw [isDomPartition_def]
    refine ⟨hgam03, hp5_dom.symm,
      by intro i j h; fin_cases i <;> fin_cases j <;> simp [x03] at h ⊢,
      fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x03] at hi <;> simp [← hi]⟩,
      fun i ↦ by fin_cases i <;> decide,
      fun i u hu hne ↦ by
        fin_cases i <;> fin_cases u <;> simp [x03, D03, pathGraph_adj] at hu hne ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D03] at hij ⊢,
      fun u ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D03] at hij ⊢⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy3
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Finset.mem_singleton.mp hy3).symm⟩
    · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]
  have hM03 : IsMinFirstDomPartition (pathGraph 5) {0, 3} x03 D03 :=
    (isMinFirstDomPartition_def _ _ _ _).mpr ⟨hP03, fun h0' _ D' hP' ↦ by
      have := murtageTheta_le_of_isDomPartition h0' hP'
      change ({0, 1} : Finset (Fin 5)).card ≤ _; rw [hθ] at this; exact this⟩
  have hseq03 : IsDomSequence (pathGraph 5) {0, 3} [2, 3] :=
    (isDomSequence_def _ _ _).mpr ⟨2, x03, D03, hM03, by decide⟩
  let x13 : Fin 2 → Fin 5 := ![1, 3]
  let D13 : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
  have hseq13 : IsDomSequence (pathGraph 5) {1, 3} [2, 3] :=
    (isDomSequence_def _ _ _).mpr ⟨2, x13, D13, hcomp13.isMinFirstDomPartition, by decide⟩
  have hd13 : ∑ y ∈ ({1, 3} : Finset (Fin 5)), (pathGraph 5).dist 1 y ≤ 2 := by
    rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), dist_self, Nat.zero_add]
    let p : (pathGraph 5).Walk 1 3 :=
      Walk.cons (by simp [pathGraph_adj] : (pathGraph 5).Adj 1 2)
        (Walk.cons (by simp [pathGraph_adj] : (pathGraph 5).Adj 2 3) Walk.nil)
    exact (dist_le p).trans_eq rfl
  have hnot_comp03 : ¬ IsCompactGammaSet (pathGraph 5) {0, 3} := by
    intro hcomp
    obtain ⟨k, x, D, hC⟩ := (isCompactGammaSet_def _ _).mp hcomp
    obtain ⟨_, h0, hP, _, hmin_dist⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC
    have hk : k = 2 := ((isDomPartition_def _ _ _ _).mp hP).2.1.trans hp5_dom
    subst hk
    have hx13_0' : x13 ⟨0, h0⟩ = 1 := rfl
    obtain ⟨_, _, hP13, _⟩ := (isCompactGammaPartition_def _ _ _ _).mp hcomp13
    have hle2 : ∑ y ∈ ({0, 3} : Finset (Fin 5)), (pathGraph 5).dist (x ⟨0, h0⟩) y ≤ 2 := by
      refine (hmin_dist {1, 3} x13 D13 hP13 (by simp [D13, hθ])).trans ?_
      rwa [hx13_0']
    have hx0_mem : x ⟨0, h0⟩ ∈ ({0, 3} : Finset (Fin 5)) := hP.apply_mem ⟨0, h0⟩
    have hd_gt2 : ∀ a b : Fin 5, a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0 → 2 < (pathGraph 5).dist a b := by
      intro a b hab
      have h2lt : (2 : ℕ∞) < (pathGraph 5).edist a b := by
        rw [two_lt_edist_iff]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by simp [pathGraph_adj], ?_⟩
        · ext w; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
          fin_cases w <;> simp [pathGraph_adj]
        · ext w; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
          fin_cases w <;> simp [pathGraph_adj]
      rw [← (hconn a b).coe_dist_eq_edist] at h2lt
      exact_mod_cast h2lt
    rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 3)] at hle2
    rcases Finset.mem_insert.mp hx0_mem with hx0 | hx3
    · have := hd_gt2 0 3 (.inl ⟨rfl, rfl⟩)
      rw [hx0, dist_self] at hle2; omega
    · have hx3' := Finset.mem_singleton.mp hx3
      have := hd_gt2 3 0 (.inr ⟨rfl, rfl⟩)
      rw [hx3', dist_self] at hle2; omega
  have hmurt13 : IsMurtagePartition (pathGraph 5) {{0, 1}, {2, 3, 4}} := by
    rw [isMurtagePartition_def]
    exact ⟨2, {1, 3}, x13, D13, hcomp13, by decide⟩
  exact ⟨hθ, hseq03, hseq13, (isCompactGammaSet_def _ _).mpr ⟨2, x13, D13, hcomp13⟩,
    hnot_comp03, hmurt13⟩

end BenchmarksAndCounterexamples

/-! ### 2. Non-Vacuity Witnesses for Both $\theta(G)$ Branches and Joint Spanning Trees -/

section NonVacuityWitnesses

/-- The 6-vertex connected double-star graph on `Fin 6` with central edge `2 — 3` and two leaves
attached to each endpoint (`0 — 2`, `1 — 2`, `3 — 4`, `3 — 5`), satisfying `γ = 2`, `θ = 3`, and
`m = 2 = θ - 1`. -/
@[expose]
def doubleStarSixGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `doubleStarSixGraph`. -/
instance instDecidableRelDoubleStarSixGraphAdj :
    DecidableRel doubleStarSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)))

/-- Explicit adjacency characterization of `doubleStarSixGraph`. -/
lemma doubleStarSixGraph_adj (u v : Fin 6) :
    doubleStarSixGraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by
  rfl

private lemma isDomPartition_doubleStarSixGraph
    (hgam23 : doubleStarSixGraph.IsMinDominatingSet {2, 3})
    (hγ : doubleStarSixGraph.dominationNumber = 2) :
    IsDomPartition doubleStarSixGraph {2, 3} ![2, 3] ![{0, 1, 2}, {3, 4, 5}] := by
  rw [isDomPartition_def]
  refine ⟨hgam23, hγ.symm,
    by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢,
    fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi <;> simp [← hi]⟩,
    fun i ↦ by fin_cases i <;> decide,
    fun i u hu hne ↦ by
      fin_cases i <;> fin_cases u <;> simp [doubleStarSixGraph_adj] at hu hne ⊢,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun u ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy3
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Finset.mem_singleton.mp hy3).symm⟩
  · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]

private lemma doubleStarSixGraph_invariants :
    doubleStarSixGraph.dominationNumber = 2 ∧
    (∀ X : Finset (Fin 6), doubleStarSixGraph.IsMinDominatingSet X ↔ X = {2, 3}) ∧
    murtageNumber doubleStarSixGraph = 2 ∧
    murtageTheta doubleStarSixGraph = 3 := by
  have hγ : doubleStarSixGraph.dominationNumber = 2 :=
    dominationNumber_eq_two_of_decidable doubleStarSixGraph {2, 3}
      (by decide) (by decide) (by decide)
  have hgam23 : doubleStarSixGraph.IsMinDominatingSet {2, 3} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> decide, by simp [hγ]⟩
  have hiff : ∀ X : Finset (Fin 6), doubleStarSixGraph.IsMinDominatingSet X ↔ X = {2, 3} := by
    intro X
    refine ⟨fun hX ↦ ?_, fun h ↦ h ▸ hgam23⟩
    have hXdom := hX.isDominatingSet
    have hXcard := hX.card_eq
    have hmem2 : (2 : Fin 6) ∈ X := by
      by_contra h2
      have h0 : (0 : Fin 6) ∈ X := by_contra fun h0 ↦ by
        obtain ⟨z, hz, hadj⟩ := hXdom 0 h0
        have hz2 : z = 2 := by revert hadj; fin_cases z <;> decide
        exact h2 (hz2 ▸ hz)
      have h1 : (1 : Fin 6) ∈ X := by_contra fun h1 ↦ by
        obtain ⟨z, hz, hadj⟩ := hXdom 1 h1
        have hz2 : z = 2 := by revert hadj; fin_cases z <;> decide
        exact h2 (hz2 ▸ hz)
      have hX01 : X = {0, 1} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by fin_cases hx <;> [exact h0; exact h1]) (by simp [hXcard, hγ])).symm
      obtain ⟨z, hz, hadj⟩ := hXdom 4 (by simp [hX01])
      rw [hX01] at hz; revert hz hadj; fin_cases z <;> decide
    have hmem3 : (3 : Fin 6) ∈ X := by
      by_contra h3
      have h4 : (4 : Fin 6) ∈ X := by_contra fun h4 ↦ by
        obtain ⟨z, hz, hadj⟩ := hXdom 4 h4
        have hz3 : z = 3 := by revert hadj; fin_cases z <;> decide
        exact h3 (hz3 ▸ hz)
      have h5 : (5 : Fin 6) ∈ X := by_contra fun h5 ↦ by
        obtain ⟨z, hz, hadj⟩ := hXdom 5 h5
        have hz3 : z = 3 := by revert hadj; fin_cases z <;> decide
        exact h3 (hz3 ▸ hz)
      have hsub : ({2, 4, 5} : Finset (Fin 6)) ⊆ X := fun x hx ↦ by
        fin_cases hx <;> [exact hmem2; exact h4; exact h5]
      have hcard3 := Finset.card_le_card hsub
      rw [hXcard, hγ] at hcard3; exact absurd hcard3 (by decide)
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by fin_cases hx <;> [exact hmem2; exact hmem3]) (by simp [hXcard, hγ])).symm
  have hm : murtageNumber doubleStarSixGraph = 2 :=
    murtageNumber_eq_two_of_adj_iff doubleStarSixGraph doubleStarSixGraph.Adj
      (fun _ _ ↦ Iff.rfl) hγ (by decide) (by decide)
  have hθ : murtageTheta doubleStarSixGraph = 3 := by
    have hepn2 : doubleStarSixGraph.extPrivateNeighborFinset 2 {2, 3} = {0, 1} := by
      ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> decide
    have hθle : murtageTheta doubleStarSixGraph ≤ 3 := by
      have := murtageTheta_le_one_add_card_extPrivateNeighborFinset hgam23 (y := 2) (by simp)
      rwa [hepn2] at this
    have hθge : 3 ≤ murtageTheta doubleStarSixGraph := by
      rw [murtageTheta_eq_sInf_extPrivateNeighborFinset]
      refine le_csInf ⟨3, ⟨{2, 3}, hgam23, 2, by simp, by rw [hepn2]; decide⟩⟩ ?_
      rintro t ⟨X, hX, y, hy, rfl⟩
      rw [(hiff X).mp hX] at hy ⊢
      rcases Finset.mem_insert.mp hy with rfl | hy3
      · rw [hepn2]; decide
      · rw [Finset.mem_singleton.mp hy3]
        have hepn3 : doubleStarSixGraph.extPrivateNeighborFinset 3 {2, 3} = {4, 5} := by
          ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> decide
        rw [hepn3]; decide
    exact le_antisymm hθle hθge
  exact ⟨hγ, hiff, hm, hθ⟩

/-- `doubleStarSixGraph` is connected with `γ = 2`, unique (hence compact) $\gamma$-set `{2, 3}`
whose vertices `2` and `3` are adjacent, `θ = 3`, and `m = 2 = θ - 1`. -/
theorem doubleStarSixGraph_properties :
    doubleStarSixGraph.Connected ∧
    doubleStarSixGraph.dominationNumber = 2 ∧
    (∀ X : Finset (Fin 6), doubleStarSixGraph.IsMinDominatingSet X ↔ X = {2, 3}) ∧
    IsCompactGammaPartition doubleStarSixGraph {2, 3} ![2, 3] ![{0, 1, 2}, {3, 4, 5}] ∧
    IsCompactGammaSet doubleStarSixGraph {2, 3} ∧
    doubleStarSixGraph.Adj 2 3 ∧
    murtageTheta doubleStarSixGraph = 3 ∧
    murtageNumber doubleStarSixGraph = 2 := by
  obtain ⟨hγ, hiff, hm, hθ⟩ := doubleStarSixGraph_invariants
  have hconn : doubleStarSixGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have hto2 : ∀ x : Fin 6, doubleStarSixGraph.Reachable x 2 := fun x ↦ by
      fin_cases x
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Reachable.refl 2
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : doubleStarSixGraph.Adj 4 3)).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : doubleStarSixGraph.Adj 5 3)).trans
          (Adj.reachable (by decide))
    exact (hto2 u).trans (hto2 v).symm
  have hPDS := isDomPartition_doubleStarSixGraph ((hiff {2, 3}).mpr rfl) hγ
  have hD0_card :
      ((![{0, 1, 2}, {3, 4, 5}] : Fin 2 → Finset (Fin 6)) ⟨0, Nat.zero_lt_two⟩).card =
        murtageTheta doubleStarSixGraph :=
    (by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3).trans hθ.symm
  have hcompDS :
      IsCompactGammaPartition doubleStarSixGraph {2, 3} ![2, 3] ![{0, 1, 2}, {3, 4, 5}] := by
    refine isCompactGammaPartition_of_forall_dist_le hconn Nat.zero_lt_two hPDS hD0_card
      fun X' x' _ hP' _ i ↦ ?_
    have h0_eq : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [h0_eq, Matrix.cons_val_zero, dist_self]; exact Nat.zero_le _
    · rw [h0_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 : doubleStarSixGraph.dist 2 3 ≤ 1 :=
        (dist_le (Walk.cons (by decide : doubleStarSixGraph.Adj 2 3) Walk.nil)).trans_eq rfl
      exact h1.trans ((hconn _ _).pos_dist_of_ne
        (((isDomPartition_def _ _ _ _).mp hP').2.2.1.ne (by decide)))
  exact ⟨hconn, hγ, hiff, hcompDS,
    (isCompactGammaSet_def _ _).mpr ⟨2, ![2, 3], ![{0, 1, 2}, {3, 4, 5}], hcompDS⟩,
    by decide, hθ, hm⟩

/-- Non-vacuity witness instantiating both branches of
`murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition`: `doubleStarSixGraph` with `{2, 3}`
realizes the adjacent branch `m = θ - 1`, and `pathGraph 5` with `{1, 3}` realizes the
non-adjacent branch `m = θ`. -/
theorem murtageTheta_iff_both_branches_witness :
    (IsCompactGammaPartition doubleStarSixGraph {2, 3} ![2, 3] ![{0, 1, 2}, {3, 4, 5}] ∧
      (doubleStarSixGraph.setClosedNeighborSet
        ((({2, 3} : Finset (Fin 6)) : Set (Fin 6)) \ {2}))ᶜ.ncard =
        murtageNumber doubleStarSixGraph ∧
      (∃ y ∈ ({2, 3} : Finset (Fin 6)), doubleStarSixGraph.Adj 2 y) ∧
      murtageNumber doubleStarSixGraph = murtageTheta doubleStarSixGraph - 1) ∧
    (IsCompactGammaPartition (pathGraph 5) {1, 3} ![1, 3] ![{0, 1}, {2, 3, 4}] ∧
      ((pathGraph 5).setClosedNeighborSet
        ((({1, 3} : Finset (Fin 5)) : Set (Fin 5)) \ {1}))ᶜ.ncard =
        murtageNumber (pathGraph 5) ∧
      (∀ y ∈ ({1, 3} : Finset (Fin 5)), ¬ (pathGraph 5).Adj 1 y) ∧
      murtageNumber (pathGraph 5) = murtageTheta (pathGraph 5)) := by
  obtain ⟨_, _, _, hcompDS, _, hadj23, _, hmDS⟩ := doubleStarSixGraph_properties
  obtain ⟨_, _, _, hmP5, _⟩ := pathGraph_and_cycleGraph_benchmarks
  obtain ⟨hcompP5, _⟩ := isCompactGammaPartition_pathGraph_five
  have hoptDS :
      (doubleStarSixGraph.setClosedNeighborSet
        ((({2, 3} : Finset (Fin 6)) : Set (Fin 6)) \ {2}))ᶜ.ncard =
        murtageNumber doubleStarSixGraph := by
    rw [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff, hmDS]
    have her : ({2, 3} : Finset (Fin 6)).erase 2 = {3} := by decide
    have hcov : Finset.univ \ doubleStarSixGraph.finsetClosedNeighborFinset {3} = {0, 1} := by
      ext u; rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset]
      fin_cases u <;> decide
    rw [her, hcov]; decide
  have hadj_ex : ∃ y ∈ ({2, 3} : Finset (Fin 6)), doubleStarSixGraph.Adj 2 y :=
    ⟨3, by simp, hadj23⟩
  have h0_eq : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
  have hxDS0 : (![2, 3] : Fin 2 → Fin 6) ⟨0, Nat.zero_lt_two⟩ = 2 := by
    rw [h0_eq, Matrix.cons_val_zero]
  have hiffDS := murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition
    Nat.zero_lt_two hcompDS (by rwa [hxDS0])
  rw [hxDS0] at hiffDS
  have hoptP5 :
      ((pathGraph 5).setClosedNeighborSet
        ((({1, 3} : Finset (Fin 5)) : Set (Fin 5)) \ {1}))ᶜ.ncard =
        murtageNumber (pathGraph 5) := by
    rw [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff, hmP5]
    have her : ({1, 3} : Finset (Fin 5)).erase 1 = {3} := by decide
    have hcov : Finset.univ \ (pathGraph 5).finsetClosedNeighborFinset {3} = {0, 1} := by
      ext u; rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset]
      fin_cases u <;> simp [pathGraph_adj]
    rw [her, hcov]; decide
  have hnadjP5 : ∀ y ∈ ({1, 3} : Finset (Fin 5)), ¬ (pathGraph 5).Adj 1 y := by
    intro y hy; fin_cases hy <;> simp [pathGraph_adj]
  have hxP50 : (![1, 3] : Fin 2 → Fin 5) ⟨0, Nat.zero_lt_two⟩ = 1 := by
    rw [h0_eq, Matrix.cons_val_zero]
  have hiffP5 := murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition
    Nat.zero_lt_two hcompP5 (by rwa [hxP50])
  rw [hxP50] at hiffP5
  exact ⟨⟨hcompDS, hoptDS, hadj_ex, hiffDS.2.mpr hadj_ex⟩,
    ⟨hcompP5, hoptP5, hnadjP5, hiffP5.1.mpr hnadjP5⟩⟩

/-- Non-vacuity witness on the non-tree 5-cycle `cycleGraph 5` (`γ = 2`) for the `γ ≥ 2` branch of
`exists_isTree_le_maxDegree_murtageNumber_eq_of_isMinDominatingSet` applied to `X = {0, 2}`,
`vmax = 2`, and `v₀ = 0`. -/
theorem cycleGraph_five_spanningTree_witness :
    ¬ (cycleGraph 5).IsTree ∧ (cycleGraph 5).dominationNumber = 2 ∧
      ∃ (T : SimpleGraph (Fin 5)) (_ : DecidableRel T.Adj),
        T ≤ cycleGraph 5 ∧ T.IsTree ∧ T.maxDegree = (cycleGraph 5).maxDegree ∧
          T.dominationNumber = (cycleGraph 5).dominationNumber ∧
          murtageNumber T = murtageNumber (cycleGraph 5) := by
  obtain ⟨_, _, _, _, _, _, hc5_dom, hc5_m⟩ := pathGraph_and_cycleGraph_benchmarks
  have hnot_tree : ¬ (cycleGraph 5).IsTree := by
    intro htree
    let w : (cycleGraph 5).Walk 0 0 :=
      Walk.cons (by decide : (cycleGraph 5).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 2)
          (Walk.cons (by decide : (cycleGraph 5).Adj 2 3)
            (Walk.cons (by decide : (cycleGraph 5).Adj 3 4)
              (Walk.cons (by decide : (cycleGraph 5).Adj 4 0) Walk.nil))))
    have hnodup : w.edges.Nodup := by
      dsimp only [w]
      rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_cons,
        Walk.edges_nil]
      decide
    have hsupp : w.support.tail.Nodup := by
      dsimp only [w]
      change [1, 2, 3, 4, 0].Nodup; decide
    exact htree.isAcyclic w ⟨⟨⟨hnodup⟩, by simp [w]⟩, hsupp⟩
  have hconn : (cycleGraph 5).Connected := by
    refine Connected.mk fun u v ↦ ?_
    have hto0 : ∀ x : Fin 5, (cycleGraph 5).Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 2 1)).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 3 4)).trans
          (Adj.reachable (by decide))
      · exact Adj.reachable (by decide)
    exact (hto0 u).trans (hto0 v).symm
  have hgam02 : (cycleGraph 5).IsMinDominatingSet {0, 2} :=
    (isMinDominatingSet_iff _ _).mpr
      ⟨fun u hu ↦ by revert hu; fin_cases u <;> decide, by simp [hc5_dom]⟩
  have hdeg2 : (cycleGraph 5).degree 2 = (cycleGraph 5).maxDegree := by
    have hall : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := fun v ↦ by fin_cases v <;> decide
    exact le_antisymm ((cycleGraph 5).degree_le_maxDegree 2)
      (((cycleGraph 5).maxDegree_le_of_forall_degree_le 2 fun v ↦ (hall v).le).trans_eq
        (hall 2).symm)
  have hopt :
      ((cycleGraph 5).setClosedNeighborSet
        ((({0, 2} : Finset (Fin 5)) : Set (Fin 5)) \ {0}))ᶜ.ncard =
        murtageNumber (cycleGraph 5) := by
    rw [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff, hc5_m]
    have her : ({0, 2} : Finset (Fin 5)).erase 0 = {2} := by decide
    have hcov : Finset.univ \ (cycleGraph 5).finsetClosedNeighborFinset {2} = {0, 4} := by
      ext u; rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset]
      fin_cases u <;> decide
    rw [her, hcov]; decide
  exact ⟨hnot_tree, hc5_dom,
    exists_isTree_le_maxDegree_murtageNumber_eq_of_isMinDominatingSet hconn
      (Or.inr ⟨{0, 2}, hgam02, 2, by simp, 0, by simp, by decide, hdeg2, hopt⟩)⟩

end NonVacuityWitnesses

end Papers.arxiv_1410_8328
