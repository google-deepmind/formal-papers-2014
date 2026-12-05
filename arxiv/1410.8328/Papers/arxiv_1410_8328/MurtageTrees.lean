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

public import Papers.arxiv_1410_8328.MurtageNumber
public import PaperLib.Combinatorics.Domination.Product
public import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning Trees and Disjoint-Union Formulas for the Murtage Number

This module formalizes spanning-tree constructions preserving maximum degree, domination number,
and murtage number, together with exact disjoint-union, connected-component, complete-graph, and
edgeless-graph formulas for the murtage number from Subsection 2.3 of Johan Kok and Susanth C,
*"Contemplating some invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*,
`arXiv:1410.8328v1` (`main.tex`, lines 126–135).

## Main declarations

- **Spanning trees preserving $\Delta$, $\gamma$, and $m$**:
  `Papers.arxiv_1410_8328.exists_isTree_le_dominationNumber_eq`,
  `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_eq`,
  `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_dominationNumber_eq_of_mem`,
  `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq`.
- **Disjoint unions, connected components, and extremal families**:
  `Papers.arxiv_1410_8328.murtageNumber_sum`,
  `Papers.arxiv_1410_8328.murtageNumber_sigmaGraph`,
  `Papers.arxiv_1410_8328.dominationNumber_sigmaGraph_mono`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_inf'_connectedComponents`,
  `Papers.arxiv_1410_8328.murtageNumber_top`,
  `Papers.arxiv_1410_8328.murtageNumber_bot`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.3, Theorem 2.6, lines 126–134 (spanning trees preserving $\Delta$, $\gamma$,
    and $m$):
    `Papers.arxiv_1410_8328.exists_isTree_le_dominationNumber_eq`,
    `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_eq`,
    `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_dominationNumber_eq_of_mem`,
    `Papers.arxiv_1410_8328.exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq`.
  - Subsection 2.3, line 135 (domination and murtage numbers of disjoint unions):
    `Papers.arxiv_1410_8328.murtageNumber_sum`,
    `Papers.arxiv_1410_8328.murtageNumber_sigmaGraph`,
    `Papers.arxiv_1410_8328.dominationNumber_sigmaGraph_mono`,
    `Papers.arxiv_1410_8328.murtageNumber_eq_inf'_connectedComponents`.

## Formalization notes

Two statement discrepancies in Subsection 2.3 of `arXiv:1410.8328v1` are repaired here (see
`Papers/arxiv_1410_8328/README.md`, `## Formalization Notes`, for counterexample witnesses):

- **Theorem 2.6 (`main.tex`, lines 126–134)**: Every finite connected graph admits a spanning tree
  preserving $\gamma$ (`exists_isTree_le_dominationNumber_eq`) and a spanning tree preserving
  $\Delta$ (`exists_isTree_le_maxDegree_eq`), but preserving both simultaneously requires a
  $\gamma$-set containing a maximum-degree vertex
  (`exists_isTree_le_maxDegree_dominationNumber_eq_of_mem`), and preserving $(\Delta, \gamma, m)$
  jointly holds when $\gamma(G) \le 1$ or some $\gamma$-set contains both a maximum-degree vertex
  $v_{\max}$ and a distinct vertex $v_0 \ne v_{\max}$ whose removal realizes $m(G)$
  (`exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq`).
- **Disjoint-union murtage formula (`main.tex`, line 135)**: Reducing the domination number of a
  disjoint union by $1$ only requires adding edges in or into a single component, so
  $m(\bigsqcup_i G_i)$ is given by the componentwise minimum formula proved in
  `murtageNumber_sum` and `murtageNumber_sigmaGraph` rather than $\sum_i m(G_i)$.
-/

public section

namespace Papers.arxiv_1410_8328

open SimpleGraph

/-! ### 1. Spanning Trees Preserving $\Delta$, $\gamma$, and $m$ -/

section SpanningTrees

variable {V : Type*}

/-- Every finite connected graph `G` admits a spanning tree `T ≤ G` preserving its domination
number: $\gamma(T) = \gamma(G)$. -/
theorem exists_isTree_le_dominationNumber_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ T.dominationNumber = G.dominationNumber := by
  classical
  obtain ⟨X, hXdom, hXcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  choose f hfX hfAdj using fun u (hu : u ∉ X) ↦ hXdom u hu
  let R : V → V → Prop := fun a b ↦ ∃ ha : a ∉ X, b = f a ha
  let F : SimpleGraph V := fromRel R
  have hFG : F ≤ G := fun a b hab ↦ by
    rcases (fromRel_adj R a b).mp hab with ⟨_, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
    · exact hfAdj a ha
    · exact (hfAdj b hb).symm
  let height : V → ℕ := fun v ↦ if v ∈ X then 0 else 1
  have hFacyc : F.IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq height fun v u w huv hvw hlu _ ↦ ?_
    by_cases hvX : v ∈ X
    · exfalso
      rcases (fromRel_adj R v u).mp huv with ⟨_, ⟨hv', _⟩ | ⟨hu', _⟩⟩
      · exact hv' hvX
      · simp [height, hvX, hu'] at hlu
    · have hunq : ∀ z, F.Adj v z → z = f v hvX := fun z hvz ↦ by
        rcases (fromRel_adj R v z).mp hvz with ⟨_, ⟨_, rfl⟩ | ⟨hz', hveq⟩⟩
        · rfl
        · exact absurd (hveq ▸ hfX z hz') hvX
      exact (hunq u huv).trans (hunq w hvw).symm
  obtain ⟨T, hFT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hFacyc
  have hXdomF : F.IsDominatingSet (X : Set V) := fun u hu ↦ by
    have hne_uf : u ≠ f u hu := fun h ↦ hu (h.symm ▸ Finset.mem_coe.mpr (hfX u hu))
    exact ⟨f u hu, hfX u hu, (fromRel_adj R u (f u hu)).mpr ⟨hne_uf, Or.inl ⟨hu, rfl⟩⟩⟩
  exact ⟨T, hTG, hTtree, le_antisymm
    ((T.dominationNumber_le_of_isDominatingSet (hXdomF.of_le hFT)).trans_eq hXcard)
    (dominationNumber_anti hTG)⟩

/-- Every finite connected graph `G` admits a spanning tree `T ≤ G` preserving its maximum degree:
$\Delta(T) = \Delta(G)$. -/
theorem exists_isTree_le_maxDegree_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ T : SimpleGraph V, ∃ (_ : DecidableRel T.Adj),
      T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  let R : V → V → Prop := fun a b ↦ G.Adj a b ∧ a = v₀
  let F : SimpleGraph V := fromRel R
  have hFG : F ≤ G := fun a b hab ↦ by
    rcases (fromRel_adj R a b).mp hab with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact h
    · exact h.symm
  let height : V → ℕ := fun v ↦ if v = v₀ then 0 else 1
  have hFacyc : F.IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq height fun v u w huv hvw hlu _ ↦ ?_
    by_cases hv : v = v₀
    · subst hv; have hne := (hFG huv).ne.symm; simp [height, hne] at hlu
    · have hunq : ∀ z, F.Adj v z → z = v₀ := fun z hvz ↦ by
        rcases (fromRel_adj R v z).mp hvz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact absurd h hv
        · exact h
      exact (hunq u huv).trans (hunq w hvw).symm
  obtain ⟨T, hFT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hFacyc
  refine ⟨T, Classical.decRel T.Adj, hTG, hTtree, le_antisymm
    (T.maxDegree_le_of_forall_degree_le _ fun v ↦
      (T.degree_le_of_le hTG).trans (G.degree_le_maxDegree v)) ?_⟩
  have hFdeg : G.degree v₀ ≤ T.degree v₀ := by
    rw [← G.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun w hw ↦ (mem_neighborFinset T v₀ w).mpr ?_
    have hadj := (mem_neighborFinset G v₀ w).mp hw
    have hr : R v₀ w := ⟨hadj, rfl⟩
    exact hFT ((fromRel_adj R v₀ w).mpr ⟨hadj.ne, Or.inl hr⟩)
  exact hv₀.trans_le (hFdeg.trans (T.degree_le_maxDegree v₀))

/-- If a finite connected graph `G` has a dominating set `X` of size $\gamma(G)$ containing a
maximum-degree vertex, then `G` admits a spanning tree preserving both $\Delta$ and $\gamma$. -/
theorem exists_isTree_le_maxDegree_dominationNumber_eq_of_mem [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hX : ∃ X : Finset V, G.IsDominatingSet (X : Set V) ∧ X.card = G.dominationNumber ∧
      ∃ v ∈ X, G.degree v = G.maxDegree) :
    ∃ T : SimpleGraph V, ∃ (_ : DecidableRel T.Adj),
      T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree ∧ T.dominationNumber = G.dominationNumber := by
  classical
  obtain ⟨X, hXdom, hXcard, vmax, hvmaxX, hvmaxDeg⟩ := hX
  have hex : ∀ u : V, u ∉ X → ¬ G.Adj vmax u → ∃ x ∈ X.erase vmax, G.Adj u x :=
    fun u huX hnadj ↦ by
      obtain ⟨x, hxX, hux⟩ := hXdom u huX
      exact ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hnadj (h ▸ hux.symm), hxX⟩, hux⟩
  choose f hfMem hfAdj using hex
  let R : V → V → Prop := fun a b ↦
    (G.Adj a b ∧ a = vmax) ∨ (∃ ha : a ∉ X, ∃ hna : ¬ G.Adj vmax a, b = f a ha hna)
  let F : SimpleGraph V := fromRel R
  have hR_le : ∀ {a b}, R a b → G.Adj a b := by
    rintro a b (⟨hadj, _⟩ | ⟨ha, hna, rfl⟩)
    · exact hadj
    · exact hfAdj a ha hna
  have hFG : F ≤ G := fun a b hab ↦ by
    rcases (fromRel_adj R a b).mp hab with ⟨_, h | h⟩
    · exact hR_le h
    · exact (hR_le h).symm
  let height : V → ℕ := fun v ↦ if v = vmax then 0 else if v ∈ X then 1 else 2
  have hFacyc : F.IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq height fun v u w huv hvw hlu hlw ↦ ?_
    by_cases hv0 : v = vmax
    · subst hv0; have hne := (hFG huv).ne.symm
      by_cases huX : u ∈ X <;> simp [height, hne, huX] at hlu
    · by_cases hvX : v ∈ X
      · have hle1 : ∀ z, F.Adj v z → height z ≤ height v → z = vmax := fun z hvz hlz ↦ by
          rcases (fromRel_adj R v z).mp hvz with
            ⟨_, (⟨_, h⟩ | ⟨hv', _, _⟩) | (⟨_, h⟩ | ⟨hz', _, _⟩)⟩
          · exact absurd h hv0
          · exact absurd hvX hv'
          · exact h
          · have hzne : z ≠ vmax := fun h ↦ hz' (h ▸ hvmaxX)
            simp [height, hv0, hvX, hz', hzne] at hlz
        exact (hle1 u huv hlu).trans (hle1 w hvw hlw).symm
      · have hleaf : ∀ z, F.Adj v z → z = if hna : G.Adj vmax v then vmax else f v hvX hna := by
          intro z hvz
          rcases (fromRel_adj R v z).mp hvz with
            ⟨_, (⟨_, h⟩ | ⟨_, hna, rfl⟩) | (⟨hadj, rfl⟩ | ⟨hz', _, hveq⟩)⟩
          · exact absurd h hv0
          · simp [hna]
          · simp [hadj]
          · exact absurd (hveq ▸ Finset.mem_of_mem_erase (hfMem z hz' _)) hvX
        exact (hleaf u huv).trans (hleaf w hvw).symm
  obtain ⟨T, hFT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hFacyc
  have hXdomF : F.IsDominatingSet (X : Set V) := fun u huX ↦ by
    by_cases hadj : G.Adj vmax u
    · have hr : R vmax u := Or.inl ⟨hadj, rfl⟩
      exact ⟨vmax, hvmaxX, (fromRel_adj R u vmax).mpr ⟨hadj.symm.ne, Or.inr hr⟩⟩
    · have hf_mem := Finset.mem_of_mem_erase (hfMem u huX hadj)
      have hne_uf : u ≠ f u huX hadj := fun h ↦ huX (h.symm ▸ Finset.mem_coe.mpr hf_mem)
      have hr : R u (f u huX hadj) := Or.inr ⟨huX, hadj, rfl⟩
      exact ⟨f u huX hadj, hf_mem, (fromRel_adj R u (f u huX hadj)).mpr ⟨hne_uf, Or.inl hr⟩⟩
  have hTdom : T.dominationNumber = G.dominationNumber := le_antisymm
    ((T.dominationNumber_le_of_isDominatingSet (hXdomF.of_le hFT)).trans_eq hXcard)
    (dominationNumber_anti hTG)
  have hTmax : T.maxDegree = G.maxDegree := by
    refine le_antisymm
      (T.maxDegree_le_of_forall_degree_le _ fun v ↦
        (T.degree_le_of_le hTG).trans (G.degree_le_maxDegree v)) ?_
    have hdeg : G.degree vmax ≤ T.degree vmax := by
      rw [← G.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun w hw ↦ (mem_neighborFinset T vmax w).mpr ?_
      have hadj := (mem_neighborFinset G vmax w).mp hw
      have hr : R vmax w := Or.inl ⟨hadj, rfl⟩
      exact hFT ((fromRel_adj R vmax w).mpr ⟨hadj.ne, Or.inl hr⟩)
    exact hvmaxDeg.symm.trans_le (hdeg.trans (T.degree_le_maxDegree vmax))
  exact ⟨T, Classical.decRel T.Adj, hTG, hTtree, hTmax, hTdom⟩

/-- Repaired joint spanning-tree theorem: if `G` is connected and either $\gamma(G) \le 1$ or `G`
admits a dominating set `X` of cardinality $\gamma(G)$ containing a maximum-degree vertex `vmax`
and a distinct vertex `v₀ ∈ X` whose removal `(X : Set V) \ {v₀}` realizes $m(G)$, then `G` has a
spanning tree `T ≤ G` simultaneously preserving $\Delta$, $\gamma$, and $m$. -/
theorem exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hcond : G.dominationNumber ≤ 1 ∨
      ∃ X : Finset V, G.IsDominatingSet (X : Set V) ∧ X.card = G.dominationNumber ∧
        ∃ vmax ∈ X, ∃ v₀ ∈ X, v₀ ≠ vmax ∧ G.degree vmax = G.maxDegree ∧
          (G.setClosedNeighborSet ((X : Set V) \ {v₀}))ᶜ.ncard = murtageNumber G) :
    ∃ T : SimpleGraph V, ∃ (_ : DecidableRel T.Adj),
      T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree ∧
        T.dominationNumber = G.dominationNumber ∧ murtageNumber T = murtageNumber G := by
  classical
  rcases hcond with hγ1 | ⟨X, hXdom, hXcard, vmax, hvmaxX, v₀, hv₀X, hv₀_ne, hvmaxDeg, hm_opt'⟩
  · have : Nonempty V := hG.nonempty
    have hγeq1 : G.dominationNumber = 1 := le_antisymm hγ1 G.one_le_dominationNumber_of_nonempty
    obtain ⟨S, hSdom, hScard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hScard.trans hγeq1)
    have hdeg_v : G.degree v = Fintype.card V - 1 := by
      refine le_antisymm (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)) ?_
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := fun u hu ↦ by
        obtain ⟨w, hw, hadj⟩ := hSdom u (by simp [(Finset.mem_erase.mp hu).1])
        exact (mem_neighborFinset G v u).mpr ((Finset.mem_singleton.mp hw) ▸ hadj.symm)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using Finset.card_le_card hsub
    have hmax : G.degree v = G.maxDegree := le_antisymm (G.degree_le_maxDegree v)
      (G.maxDegree_le_of_forall_degree_le _ fun w ↦
        (Nat.le_sub_one_of_lt (G.degree_lt_card_verts w)).trans_eq hdeg_v.symm)
    obtain ⟨T, hdec, hTG, hTtree, hTmax, hTdom⟩ :=
      exists_isTree_le_maxDegree_dominationNumber_eq_of_mem hG
        ⟨{v}, hSdom, by simp [hγeq1], v, Finset.mem_singleton_self v, hmax⟩
    exact ⟨T, hdec, hTG, hTtree, hTmax, hTdom, by
      rw [murtageNumber_of_dominationNumber_le_one (hTdom.trans_le hγ1),
        murtageNumber_of_dominationNumber_le_one hγ1]⟩
  · have hm_opt :
        (Finset.univ \ G.finsetClosedNeighborFinset (X.erase v₀)).card = murtageNumber G := by
      rwa [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff] at hm_opt'
    let Mid : Finset V := (X.erase v₀).erase vmax
    have hex_out : ∀ u : V, u ∉ X → ¬ G.Adj vmax u →
        ∃ x ∈ X.erase vmax, G.Adj u x ∧ ((∃ y ∈ Mid, G.Adj y u) → x ≠ v₀) :=
      fun u huX hnadj ↦ by
        by_cases hcov : ∃ y ∈ Mid, G.Adj y u
        · obtain ⟨y, hy, hyu⟩ := hcov
          have hy_er : y ∈ X.erase v₀ := (Finset.mem_erase.mp hy).2
          exact ⟨y, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hy).1, Finset.mem_of_mem_erase hy_er⟩,
            hyu.symm, fun _ ↦ (Finset.mem_erase.mp hy_er).1⟩
        · obtain ⟨x, hxX, hux⟩ := hXdom u huX
          exact ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hnadj (h ▸ hux.symm), hxX⟩, hux,
            fun h ↦ absurd h hcov⟩
    choose f hfMem hfAdj hfAvoid using hex_out
    let R : V → V → Prop := fun a b ↦
      (G.Adj a b ∧ a = vmax) ∨
      (∃ hlink : ¬ G.Adj vmax v₀ ∧ ∃ y ∈ Mid, G.Adj v₀ y, a = v₀ ∧ b = hlink.2.choose) ∨
      (∃ ha : a ∉ X, ∃ hna : ¬ G.Adj vmax a, b = f a ha hna)
    let F : SimpleGraph V := fromRel R
    have hR_le : ∀ {a b}, R a b → G.Adj a b := by
      rintro a b (⟨hadj, _⟩ | ⟨hlink, rfl, rfl⟩ | ⟨ha, hna, rfl⟩)
      · exact hadj
      · exact hlink.2.choose_spec.2
      · exact hfAdj a ha hna
    have hFG : F ≤ G := fun a b hab ↦ by
      rcases (fromRel_adj R a b).mp hab with ⟨_, h | h⟩
      · exact hR_le h
      · exact (hR_le h).symm
    let height : V → ℕ := fun v ↦
      if v = vmax then 0 else if v ∈ Mid then 1 else if v = v₀ then 2 else 3
    have hh3 : ∀ z, z ∉ X → height z = 3 := fun z hzX ↦ by
      have hz1 : z ≠ vmax := fun h ↦ hzX (h ▸ hvmaxX)
      have hz2 : z ∉ Mid := fun h ↦ hzX (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hz3 : z ≠ v₀ := fun h ↦ hzX (h ▸ hv₀X)
      simp only [height, hz1, hz2, hz3, ↓reduceIte]
    have hFacyc : F.IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq height fun v u w huv hvw hlu hlw ↦ ?_
      by_cases hv0 : v = vmax
      · subst hv0; have hne := (hFG huv).ne.symm
        have hhv : height v = 0 := by simp [height]
        have hpos : 0 < height u := by simp only [height, hne, ↓reduceIte]; split_ifs <;> omega
        omega
      · by_cases hv1 : v ∈ Mid
        · have hvX : v ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv1)
          have hv_ne0 : v ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).1
          have hhv : height v = 1 := by simp only [height, hv0, hv1, ↓reduceIte]
          have hle1 : ∀ z, F.Adj v z → height z ≤ 1 → z = vmax := fun z hvz hlz ↦ by
            rcases (fromRel_adj R v z).mp hvz with
              ⟨_, (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨hv', _, _⟩) | (⟨_, h⟩ | ⟨_, hzv0, _⟩ | ⟨hz', _, _⟩)⟩
            · exact absurd h hv0
            · exact absurd h hv_ne0
            · exact absurd hvX hv'
            · exact h
            · subst hzv0
              have hnm : z ∉ Mid :=
                fun hm ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
              have hz2 : height z = 2 := by simp only [height, hv₀_ne, hnm, ↓reduceIte]
              omega
            · rw [hh3 z hz'] at hlz; omega
          exact (hle1 u huv (hhv ▸ hlu)).trans (hle1 w hvw (hhv ▸ hlw)).symm
        · by_cases hv2 : v = v₀
          · subst hv2
            have hhv : height v = 2 := by simp only [height, hv0, hv1, ↓reduceIte]
            have hle2 : ∀ z, F.Adj v z → height z ≤ 2 →
                G.Adj vmax v ∧ z = vmax ∨
                  ∃ hlink : ¬ G.Adj vmax v ∧ ∃ y ∈ Mid, G.Adj v y, z = hlink.2.choose := by
              intro z hvz hlz
              rcases (fromRel_adj R v z).mp hvz with
                ⟨_, (⟨_, h⟩ | ⟨hlink, _, hzeq⟩ | ⟨hv', _, _⟩) |
                  (⟨hadj, rfl⟩ | ⟨hlink, _, hveq⟩ | ⟨hz', _, _⟩)⟩
              · exact absurd h hv0
              · exact Or.inr ⟨hlink, hzeq⟩
              · exact absurd hv₀X hv'
              · exact Or.inl ⟨hadj, rfl⟩
              · exact absurd (hveq ▸ hlink.2.choose_spec.1) hv1
              · rw [hh3 z hz'] at hlz; omega
            rcases hle2 u huv (hhv ▸ hlu) with ⟨ha1, rfl⟩ | ⟨hl1, rfl⟩ <;>
              rcases hle2 w hvw (hhv ▸ hlw) with ⟨ha2, rfl⟩ | ⟨hl2, rfl⟩
            · rfl
            · exact absurd ha1 hl2.1
            · exact absurd ha2 hl1.1
            · rfl
          · have hvX : v ∉ X := fun hX' ↦
              hv1 (Finset.mem_erase.mpr ⟨hv0, Finset.mem_erase.mpr ⟨hv2, hX'⟩⟩)
            have hleaf :
                ∀ z, F.Adj v z → z = if hna : G.Adj vmax v then vmax else f v hvX hna := by
              intro z hvz
              rcases (fromRel_adj R v z).mp hvz with
                ⟨_, (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, hna, rfl⟩) |
                  (⟨hadj, rfl⟩ | ⟨hlink, _, hveq⟩ | ⟨hz', _, hveq⟩)⟩
              · exact absurd h hv0
              · exact absurd h hv2
              · simp [hna]
              · simp [hadj]
              · exact absurd (hveq ▸ hlink.2.choose_spec.1) hv1
              · exact absurd (hveq ▸ Finset.mem_of_mem_erase (hfMem z hz' _)) hvX
            exact (hleaf u huv).trans (hleaf w hvw).symm
    obtain ⟨T, hFT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hFacyc
    have hXdomF : F.IsDominatingSet (X : Set V) := fun u huX ↦ by
      by_cases hadj : G.Adj vmax u
      · have hr : R vmax u := Or.inl ⟨hadj, rfl⟩
        exact ⟨vmax, hvmaxX, (fromRel_adj R u vmax).mpr ⟨hadj.symm.ne, Or.inr hr⟩⟩
      · have hf_mem := Finset.mem_of_mem_erase (hfMem u huX hadj)
        have hne_uf : u ≠ f u huX hadj := fun h ↦ huX (h.symm ▸ Finset.mem_coe.mpr hf_mem)
        have hr : R u (f u huX hadj) := Or.inr (Or.inr ⟨huX, hadj, rfl⟩)
        exact ⟨f u huX hadj, hf_mem, (fromRel_adj R u (f u huX hadj)).mpr ⟨hne_uf, Or.inl hr⟩⟩
    have hTdom : T.dominationNumber = G.dominationNumber := le_antisymm
      ((T.dominationNumber_le_of_isDominatingSet (hXdomF.of_le hFT)).trans_eq hXcard)
      (dominationNumber_anti hTG)
    have hTmax : T.maxDegree = G.maxDegree := by
      refine le_antisymm
        (T.maxDegree_le_of_forall_degree_le _ fun v ↦
          (T.degree_le_of_le hTG).trans (G.degree_le_maxDegree v)) ?_
      have hdeg : G.degree vmax ≤ T.degree vmax := by
        rw [← G.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun w hw ↦ (mem_neighborFinset T vmax w).mpr ?_
        have hadj := (mem_neighborFinset G vmax w).mp hw
        have hr : R vmax w := Or.inl ⟨hadj, rfl⟩
        exact hFT ((fromRel_adj R vmax w).mpr ⟨hadj.ne, Or.inl hr⟩)
      exact hvmaxDeg.symm.trans_le (hdeg.trans (T.degree_le_maxDegree vmax))
    have hcov_sub : G.finsetClosedNeighborFinset (X.erase v₀) ⊆
        T.finsetClosedNeighborFinset (X.erase v₀) := fun u hu ↦ by
      rw [mem_finsetClosedNeighborFinset] at hu ⊢
      rcases hu with huEr | ⟨y, hyEr, hyu⟩
      · exact Or.inl huEr
      · by_cases huX : u ∈ X
        · by_cases huv0 : u = v₀
          · subst huv0; right
            by_cases hadj_max : G.Adj vmax u
            · have hr : R vmax u := Or.inl ⟨hadj_max, rfl⟩
              exact ⟨vmax, Finset.mem_erase.mpr ⟨hv₀_ne.symm, hvmaxX⟩,
                hFT ((fromRel_adj R vmax u).mpr ⟨hv₀_ne.symm, Or.inl hr⟩)⟩
            · have hy_ne_max : y ≠ vmax := fun h ↦ hadj_max (h ▸ hyu)
              have hlink : ¬ G.Adj vmax u ∧ ∃ z ∈ Mid, G.Adj u z :=
                ⟨hadj_max, y, Finset.mem_erase.mpr ⟨hy_ne_max, hyEr⟩, hyu.symm⟩
              have hc_mem := Finset.mem_of_mem_erase hlink.2.choose_spec.1
              have hr : R u hlink.2.choose := Or.inr (Or.inl ⟨hlink, rfl, rfl⟩)
              exact ⟨hlink.2.choose, hc_mem, hFT ((fromRel_adj R hlink.2.choose u).mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hc_mem).1 h, Or.inr hr⟩)⟩
          · exact Or.inl (Finset.mem_erase.mpr ⟨huv0, huX⟩)
        · right
          by_cases hadj_max : G.Adj vmax u
          · have hr : R vmax u := Or.inl ⟨hadj_max, rfl⟩
            exact ⟨vmax, Finset.mem_erase.mpr ⟨hv₀_ne.symm, hvmaxX⟩,
              hFT ((fromRel_adj R vmax u).mpr ⟨hadj_max.ne, Or.inl hr⟩)⟩
          · have hy_ne_max : y ≠ vmax := fun h ↦ hadj_max (h ▸ hyu)
            have hfu_ne_v0 : f u huX hadj_max ≠ v₀ :=
              hfAvoid u huX hadj_max ⟨y, Finset.mem_erase.mpr ⟨hy_ne_max, hyEr⟩, hyu⟩
            have hfu_er : f u huX hadj_max ∈ X.erase v₀ :=
              Finset.mem_erase.mpr ⟨hfu_ne_v0, Finset.mem_of_mem_erase (hfMem u huX hadj_max)⟩
            have hne_fu : f u huX hadj_max ≠ u :=
              fun h ↦ huX (h ▸ Finset.mem_of_mem_erase hfu_er)
            have hr : R u (f u huX hadj_max) := Or.inr (Or.inr ⟨huX, hadj_max, rfl⟩)
            exact ⟨f u huX hadj_max, hfu_er,
              hFT ((fromRel_adj R (f u huX hadj_max) u).mpr ⟨hne_fu, Or.inr hr⟩)⟩
    have hTmurtage : murtageNumber T = murtageNumber G := by
      refine le_antisymm ?_ (murtageNumber_le_of_le_of_dominationNumber_eq hTG hTdom)
      have hcard_er : (X.erase v₀).card = T.dominationNumber - 1 := by
        rw [Finset.card_erase_of_mem hv₀X, hXcard, hTdom]
      have hγ2 : 2 ≤ T.dominationNumber := by
        rw [hTdom, ← hXcard]; exact Finset.one_lt_card.mpr ⟨v₀, hv₀X, vmax, hvmaxX, hv₀_ne⟩
      exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := T)
        (Finset.card_pos.mp (by omega)) (by omega)).trans
        ((Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hcov_sub)).trans_eq
          hm_opt)
    exact ⟨T, Classical.decRel T.Adj, hTG, hTtree, hTmax, hTdom, hTmurtage⟩

end SpanningTrees

/-! ### 2. Disjoint Unions, Connected Components, and Extremal Families -/

section DisjointUnionAndFamilies

variable {V W : Type*}

private lemma murtageNumber_sum_le_left [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : 2 ≤ G.dominationNumber) :
    murtageNumber (G ⊕g H) ≤ murtageNumber G := by
  classical
  obtain ⟨S, hScard, hSeq⟩ := exists_finset_card_sub_one_uncovered_eq_murtageNumber hG
  obtain ⟨T, hTdom, hTcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  let ST : Finset (V ⊕ W) := S.disjSum T
  have hneST : ST.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨Sum.inl s₀, Finset.mem_disjSum.mpr (Or.inl ⟨s₀, hs₀, rfl⟩)⟩
  have hcardST : ST.card < (G ⊕g H).dominationNumber := by
    rw [dominationNumber_sum, Finset.card_disjSum, hScard, hTcard]; omega
  have hsub : Finset.univ \ (G ⊕g H).finsetClosedNeighborFinset ST ⊆
      (Finset.univ \ G.finsetClosedNeighborFinset S).image Sum.inl := fun z hz ↦ by
    rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset] at hz
    rcases z with v | w
    · refine Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hcov ↦ hz.2 ?_⟩)
      rcases (mem_finsetClosedNeighborFinset G S v).mp hcov with hvS | ⟨v', hv'S, hadj⟩
      · exact Or.inl (Finset.mem_disjSum.mpr (Or.inl ⟨v, hvS, rfl⟩))
      · exact Or.inr ⟨Sum.inl v', Finset.mem_disjSum.mpr (Or.inl ⟨v', hv'S, rfl⟩),
          by simpa [sum_adj] using hadj⟩
    · exfalso; refine hz.2 ?_
      by_cases hwT : w ∈ T
      · exact Or.inl (Finset.mem_disjSum.mpr (Or.inr ⟨w, hwT, rfl⟩))
      · obtain ⟨w', hw'T, hadj⟩ := hTdom w hwT
        exact Or.inr ⟨Sum.inr w', Finset.mem_disjSum.mpr (Or.inr ⟨w', hw'T, rfl⟩),
          by simpa [sum_adj] using hadj.symm⟩
  exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := G ⊕g H) hneST hcardST).trans
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hSeq)))

private lemma murtageNumber_sum_le_card_left_of_dom_one [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG1 : G.dominationNumber = 1) :
    murtageNumber (G ⊕g H) ≤ Fintype.card V := by
  classical
  by_cases hH : IsEmpty W
  · have heq : (G ⊕g H).dominationNumber = 1 := by
      rw [dominationNumber_sum, hG1, H.dominationNumber_of_isEmpty]
    rw [murtageNumber_of_dominationNumber_le_one heq.le]; exact Nat.zero_le _
  · rw [not_isEmpty_iff] at hH
    obtain ⟨T, hTdom, hTcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    have hTne : T.Nonempty := Finset.card_pos.mp
      (hTcard.symm ▸ H.one_le_dominationNumber_of_nonempty)
    let T' : Finset (V ⊕ W) := T.image Sum.inr
    have hcardT' : T'.card < (G ⊕g H).dominationNumber := by
      rw [dominationNumber_sum, hG1, Finset.card_image_of_injective _ Sum.inr_injective, hTcard]
      omega
    have hsub : Finset.univ \ (G ⊕g H).finsetClosedNeighborFinset T' ⊆
        (Finset.univ : Finset V).image Sum.inl := fun z hz ↦ by
      rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset] at hz
      rcases z with v | w
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
      · exfalso; refine hz.2 ?_
        by_cases hwT : w ∈ T
        · exact Or.inl (Finset.mem_image_of_mem _ hwT)
        · obtain ⟨w', hw'T, hadj⟩ := hTdom w hwT
          exact Or.inr ⟨Sum.inr w', Finset.mem_image_of_mem _ hw'T,
            by simpa [sum_adj] using hadj.symm⟩
    exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := G ⊕g H) (hTne.image _)
      hcardT').trans
      ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))

/-- Exact murtage number formula for the disjoint union `G ⊕g H` of two nonempty finite graphs:
`murtageNumber (G ⊕g H) = min (if G.dominationNumber = 1 then Fintype.card V else murtageNumber G)
  (if H.dominationNumber = 1 then Fintype.card W else murtageNumber H)`. -/
theorem murtageNumber_sum [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    murtageNumber (G ⊕g H) =
      min (if G.dominationNumber = 1 then Fintype.card V else murtageNumber G)
          (if H.dominationNumber = 1 then Fintype.card W else murtageNumber H) := by
  classical
  have hγ_ge2 : 2 ≤ (G ⊕g H).dominationNumber := by
    rw [dominationNumber_sum]
    have := G.one_le_dominationNumber_of_nonempty
    have := H.one_le_dominationNumber_of_nonempty; omega
  have hiso_comm : G ⊕g H ≃g H ⊕g G :=
    { toEquiv := Equiv.sumComm V W
      map_rel_iff' := by rintro (a | a) (b | b) <;> simp [sum_adj] }
  have hle : murtageNumber (G ⊕g H) ≤
      min (if G.dominationNumber = 1 then Fintype.card V else murtageNumber G)
          (if H.dominationNumber = 1 then Fintype.card W else murtageNumber H) := by
    refine le_min ?_ ?_
    · by_cases hG1 : G.dominationNumber = 1
      · simp only [hG1, ↓reduceIte]; exact murtageNumber_sum_le_card_left_of_dom_one hG1
      · have := G.one_le_dominationNumber_of_nonempty
        simp only [hG1, ↓reduceIte]; exact murtageNumber_sum_le_left (by omega)
    · rw [murtageNumber_eq_of_iso hiso_comm]
      by_cases hH1 : H.dominationNumber = 1
      · simp only [hH1, ↓reduceIte]; exact murtageNumber_sum_le_card_left_of_dom_one hH1
      · have := H.one_le_dominationNumber_of_nonempty
        simp only [hH1, ↓reduceIte]; exact murtageNumber_sum_le_left (by omega)
  refine le_antisymm hle ?_
  obtain ⟨ST, hSTcard, hSTeq⟩ :=
    exists_finset_card_sub_one_uncovered_eq_murtageNumber (G := G ⊕g H) hγ_ge2
  let S : Finset V := ST.preimage Sum.inl Sum.inl_injective.injOn
  let T : Finset W := ST.preimage Sum.inr Sum.inr_injective.injOn
  have hST_card_eq : S.card + T.card = ST.card := by
    have hdisj : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩)
        (T.map ⟨Sum.inr, Sum.inr_injective⟩) :=
      Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
        obtain ⟨_, _, h1⟩ := Finset.mem_map.mp hz1
        obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hz2
        have h12 := h2.trans h1.symm; cases h12
    have heq : ST = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        T.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (v | w) <;> simp [S, T]
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hU_eq : (Finset.univ \ (G ⊕g H).finsetClosedNeighborFinset ST).card =
      (Finset.univ \ G.finsetClosedNeighborFinset S).card +
      (Finset.univ \ H.finsetClosedNeighborFinset T).card := by
    let UV := Finset.univ \ G.finsetClosedNeighborFinset S
    let UW := Finset.univ \ H.finsetClosedNeighborFinset T
    have himg_disj : Disjoint (UV.map ⟨Sum.inl, Sum.inl_injective⟩)
        (UW.map ⟨Sum.inr, Sum.inr_injective⟩) :=
      Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
        obtain ⟨_, _, h1⟩ := Finset.mem_map.mp hz1
        obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hz2
        have h12 := h2.trans h1.symm; cases h12
    have heq_U : Finset.univ \ (G ⊕g H).finsetClosedNeighborFinset ST =
        UV.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ UW.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (v | w)
      · simp only [UV, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, mem_finsetClosedNeighborFinset, S,
          Finset.mem_preimage]
        constructor
        · intro hnot; left; refine ⟨v, fun hcov ↦ hnot ?_, rfl⟩
          rcases hcov with hvS | ⟨v', hv'S, hadj⟩
          · exact Or.inl hvS
          · exact Or.inr ⟨Sum.inl v', hv'S, by simpa [sum_adj] using hadj⟩
        · rintro (⟨v', hv', hvv⟩ | ⟨_, _, hw⟩)
          · rcases Sum.inl.inj hvv with rfl
            rintro (hvS | ⟨z, hzST, hadj⟩)
            · exact hv' (Or.inl hvS)
            · rcases z with v'' | w''
              · exact hv' (Or.inr ⟨v'', hzST, by simpa [sum_adj] using hadj⟩)
              · simp [sum_adj] at hadj
          · cases hw
      · simp only [UW, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, mem_finsetClosedNeighborFinset, T,
          Finset.mem_preimage]
        constructor
        · intro hnot; right; refine ⟨w, fun hcov ↦ hnot ?_, rfl⟩
          rcases hcov with hwT | ⟨w', hw'T, hadj⟩
          · exact Or.inl hwT
          · exact Or.inr ⟨Sum.inr w', hw'T, by simpa [sum_adj] using hadj⟩
        · rintro (⟨_, _, hv⟩ | ⟨w', hw', hww⟩)
          · cases hv
          · rcases Sum.inr.inj hww with rfl
            rintro (hwT | ⟨z, hzST, hadj⟩)
            · exact hw' (Or.inl hwT)
            · rcases z with v'' | w''
              · simp [sum_adj] at hadj
              · exact hw' (Or.inr ⟨w'', hzST, by simpa [sum_adj] using hadj⟩)
    rw [heq_U, Finset.card_union_of_disjoint himg_disj, Finset.card_map, Finset.card_map]
  rw [← hSTeq, hU_eq]
  have hcomp_left : S.card < G.dominationNumber →
      (if G.dominationNumber = 1 then Fintype.card V else murtageNumber G) ≤
        (Finset.univ \ G.finsetClosedNeighborFinset S).card := fun hSlt ↦ by
    by_cases h1 : G.dominationNumber = 1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [h1, ↓reduceIte, hS0, finsetClosedNeighborFinset_empty, Finset.sdiff_empty,
        Finset.card_univ, le_refl]
    · have := G.one_le_dominationNumber_of_nonempty
      simp only [h1, ↓reduceIte]
      have hle_univ : G.dominationNumber - 1 ≤ (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; have := G.dominationNumber_le_card; omega
      obtain ⟨S', hS'sub, _, hS'card⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ S) (by omega) hle_univ
      have hcov_sub : G.finsetClosedNeighborFinset S ⊆ G.finsetClosedNeighborFinset S' :=
        fun u hu ↦ (mem_finsetClosedNeighborFinset G S' u).mpr
          (((mem_finsetClosedNeighborFinset G S u).mp hu).imp
            (fun h ↦ hS'sub h) fun ⟨v, hv, hadj⟩ ↦ ⟨v, hS'sub hv, hadj⟩)
      exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := G)
        (Finset.card_pos.mp (by omega)) (by omega)).trans
        (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hcov_sub))
  have hcomp_right : T.card < H.dominationNumber →
      (if H.dominationNumber = 1 then Fintype.card W else murtageNumber H) ≤
        (Finset.univ \ H.finsetClosedNeighborFinset T).card := fun hTlt ↦ by
    by_cases h1 : H.dominationNumber = 1
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [h1, ↓reduceIte, hT0, finsetClosedNeighborFinset_empty, Finset.sdiff_empty,
        Finset.card_univ, le_refl]
    · have := H.one_le_dominationNumber_of_nonempty
      simp only [h1, ↓reduceIte]
      have hle_univ : H.dominationNumber - 1 ≤ (Finset.univ : Finset W).card := by
        rw [Finset.card_univ]; have := H.dominationNumber_le_card; omega
      obtain ⟨T', hT'sub, _, hT'card⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ T) (by omega) hle_univ
      have hcov_sub : H.finsetClosedNeighborFinset T ⊆ H.finsetClosedNeighborFinset T' :=
        fun u hu ↦ (mem_finsetClosedNeighborFinset H T' u).mpr
          (((mem_finsetClosedNeighborFinset H T u).mp hu).imp
            (fun h ↦ hT'sub h) fun ⟨v, hv, hadj⟩ ↦ ⟨v, hT'sub hv, hadj⟩)
      exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := H)
        (Finset.card_pos.mp (by omega)) (by omega)).trans
        (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hcov_sub))
  have hsum_dom : S.card + T.card = G.dominationNumber + H.dominationNumber - 1 := by
    rw [hST_card_eq, hSTcard, dominationNumber_sum]
  rcases (show S.card < G.dominationNumber ∨ T.card < H.dominationNumber by omega) with
      hSlt | hTlt
  · exact (min_le_left _ _).trans ((hcomp_left hSlt).trans (Nat.le_add_right _ _))
  · exact (min_le_right _ _).trans ((hcomp_right hTlt).trans (Nat.le_add_left _ _))

/-- Murtage number of an indexed disjoint union `sigmaGraph G` over a finite index type `ι`
with nonempty fibers: when `2 ≤ Fintype.card ι`, `murtageNumber (sigmaGraph G)` equals the
componentwise minimum over `i : ι` of `if (G i).dominationNumber = 1 then |W i| else m(G i)`. -/
theorem murtageNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (G : ∀ i, SimpleGraph (W i))
    (hι : 2 ≤ Fintype.card ι) :
    murtageNumber (sigmaGraph G) =
      (Finset.univ : Finset ι).inf'
        (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
        fun i ↦ if (G i).dominationNumber = 1 then Fintype.card (W i)
          else murtageNumber (G i) := by
  classical
  have hι_ne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hγ_sigma : (sigmaGraph G).dominationNumber = ∑ i : ι, (G i).dominationNumber :=
    dominationNumber_sigmaGraph G
  have hγ_ge2 : 2 ≤ (sigmaGraph G).dominationNumber := by
    rw [hγ_sigma]
    have hle : ∑ _i : ι, 1 ≤ ∑ i : ι, (G i).dominationNumber :=
      Finset.sum_le_sum fun i _ ↦ (G i).one_le_dominationNumber_of_nonempty
    simpa using hι.trans (by simpa using hle)
  let g : ι → ℕ := fun i ↦ if (G i).dominationNumber = 1 then Fintype.card (W i)
    else murtageNumber (G i)
  refine le_antisymm ?_ ?_
  · refine (Finset.le_inf'_iff hι_ne g).mpr fun i₀ _ ↦ ?_
    let eOpt : Option {j : ι // j ≠ i₀} ≃ ι :=
      { toFun := Option.elim' i₀ Subtype.val
        invFun := fun i ↦ if h : i = i₀ then none else some ⟨i, h⟩
        left_inv := fun o ↦ by
          rcases o with _ | ⟨j, hj⟩
          · simp
          · simp [hj]
        right_inv := fun i ↦ by by_cases h : i = i₀ <;> simp [h] }
    have hiso1 : sigmaGraph (fun o : Option {j : ι // j ≠ i₀} ↦ G (eOpt o)) ≃g sigmaGraph G :=
      sigmaGraphCongrIso eOpt fun _ ↦ Iso.refl
    have hiso : sigmaGraph G ≃g
        (G (eOpt none) ⊕g sigmaGraph (fun j : {j : ι // j ≠ i₀} ↦ G (eOpt (some j)))) :=
      hiso1.symm.trans (sigmaGraphOptionIso (fun o : Option {j : ι // j ≠ i₀} ↦ G (eOpt o)))
    have : Nonempty {j : ι // j ≠ i₀} := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
        by_contra hne
        by_cases ha : a = i₀
        · exact hempty.false ⟨b, ha ▸ Ne.symm hne⟩
        · exact hempty.false ⟨a, ha⟩
      omega
    have : Nonempty (Σ j : {j : ι // j ≠ i₀}, W (eOpt (some j))) :=
      ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
    rw [murtageNumber_eq_of_iso hiso, murtageNumber_sum]
    exact min_le_left _ _
  · obtain ⟨S, hScard, hSeq⟩ :=
      exists_finset_card_sub_one_uncovered_eq_murtageNumber (G := sigmaGraph G) hγ_ge2
    let block : ι → Finset (Σ i, W i) := fun i ↦ S.filter fun p ↦ p.1 = i
    have hsum_S : ∑ i : ι, (block i).card = S.card := by
      have hdisj : (Set.univ : Set ι).PairwiseDisjoint block := fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun p h1 h2 ↦
          hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcov : Finset.univ.biUnion block = S := by ext ⟨i, w⟩; simp [block]
      rw [← Finset.card_biUnion (by simpa using hdisj), hcov]
    have hex_i : ∃ i : ι, (block i).card < (G i).dominationNumber := by
      by_contra hnot; push Not at hnot
      have hsum_le : ∑ i : ι, (G i).dominationNumber ≤ ∑ i : ι, (block i).card :=
        Finset.sum_le_sum fun i _ ↦ hnot i
      rw [hsum_S, ← hγ_sigma, hScard] at hsum_le; omega
    obtain ⟨i₀, hi₀⟩ := hex_i
    let Si₀ : Finset (W i₀) := Finset.univ.filter fun w ↦ (⟨i₀, w⟩ : Σ i, W i) ∈ S
    have hSi₀_card : Si₀.card = (block i₀).card := by
      have himg : Si₀.image (fun w ↦ (⟨i₀, w⟩ : Σ i, W i)) = block i₀ := by
        ext ⟨j, w⟩
        simp only [Si₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, block]
        exact ⟨fun ⟨a, ha, heq⟩ ↦ by cases heq; exact ⟨ha, rfl⟩,
          fun ⟨hjS, hji⟩ ↦ by subst hji; exact ⟨w, hjS, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl]
    have hcov_i₀ : (Finset.univ \ (G i₀).finsetClosedNeighborFinset Si₀).card ≤
        (Finset.univ \ (sigmaGraph G).finsetClosedNeighborFinset S).card := by
      let f : W i₀ ↪ Σ i, W i := ⟨fun w ↦ ⟨i₀, w⟩, fun a b h ↦ by cases h; rfl⟩
      have hsub : (Finset.univ \ (G i₀).finsetClosedNeighborFinset Si₀).map f ⊆
          Finset.univ \ (sigmaGraph G).finsetClosedNeighborFinset S := by
        intro p hp; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hp
        rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset] at hw ⊢
        refine ⟨Finset.mem_univ _, fun hcov ↦ hw.2 ?_⟩
        rcases hcov with hmem | ⟨⟨j, w'⟩, hmem, hadj⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        · obtain ⟨hji, hadj'⟩ := (sigmaGraph_adj_iff G ⟨j, w'⟩ ⟨i₀, w⟩).mp hadj
          dsimp only at hji hadj'
          subst hji
          exact Or.inr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, hadj'⟩
      rw [← Finset.card_map f]; exact Finset.card_le_card hsub
    have hgi₀ : g i₀ ≤ (Finset.univ \ (G i₀).finsetClosedNeighborFinset Si₀).card := by
      by_cases h1 : (G i₀).dominationNumber = 1
      · have hSi0 : Si₀ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp only [g, h1, ↓reduceIte, hSi0, finsetClosedNeighborFinset_empty, Finset.sdiff_empty,
          Finset.card_univ, le_refl]
      · have := (G i₀).one_le_dominationNumber_of_nonempty
        simp only [g, h1, ↓reduceIte]
        have hle_univ : (G i₀).dominationNumber - 1 ≤ (Finset.univ : Finset (W i₀)).card := by
          rw [Finset.card_univ]; have := (G i₀).dominationNumber_le_card; omega
        obtain ⟨S', hS'sub, _, hS'card⟩ :=
          Finset.exists_subsuperset_card_eq (Finset.subset_univ Si₀) (by omega) hle_univ
        have hcov_sub :
            (G i₀).finsetClosedNeighborFinset Si₀ ⊆ (G i₀).finsetClosedNeighborFinset S' :=
          fun u hu ↦ (mem_finsetClosedNeighborFinset (G i₀) S' u).mpr
            (((mem_finsetClosedNeighborFinset (G i₀) Si₀ u).mp hu).imp
              (fun h ↦ hS'sub h) fun ⟨v, hv, hadj⟩ ↦ ⟨v, hS'sub hv, hadj⟩)
        exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := G i₀)
          (Finset.card_pos.mp (by omega)) (by omega)).trans
          (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hcov_sub))
    exact (Finset.inf'_le g (Finset.mem_univ i₀)).trans (hgi₀.trans (hcov_i₀.trans_eq hSeq))

/-- Componentwise monotonicity of the domination number across an indexed disjoint union: if
`γ(G i) ≤ γ(H i)` for every index `i`, then `γ(sigmaGraph G) ≤ γ(sigmaGraph H)`. -/
theorem dominationNumber_sigmaGraph_mono {ι : Type*} [Fintype ι]
    {W₁ W₂ : ι → Type*} [∀ i, Fintype (W₁ i)] [∀ i, Fintype (W₂ i)]
    {G : ∀ i, SimpleGraph (W₁ i)} {H : ∀ i, SimpleGraph (W₂ i)}
    (hle : ∀ i, (G i).dominationNumber ≤ (H i).dominationNumber) :
    (sigmaGraph G).dominationNumber ≤ (sigmaGraph H).dominationNumber := by
  rw [dominationNumber_sigmaGraph, dominationNumber_sigmaGraph]
  exact Finset.sum_le_sum fun i _ ↦ hle i

/-- Connected-component decomposition of the murtage number when `G` has at least two connected
components. -/
theorem murtageNumber_eq_inf'_connectedComponents [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C]
    (hdisc : 2 ≤ Fintype.card G.ConnectedComponent) :
    murtageNumber G =
      (Finset.univ : Finset G.ConnectedComponent).inf'
        (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
        fun C ↦ if C.toSimpleGraph.dominationNumber = 1 then Fintype.card C
          else murtageNumber C.toSimpleGraph := by
  have : ∀ C : G.ConnectedComponent, Nonempty C := fun C ↦
    let ⟨v, hv⟩ := C.nonempty_supp; ⟨⟨v, hv⟩⟩
  have hiso := G.connectedComponentSigmaIso
  rw [murtageNumber_eq_of_iso hiso, murtageNumber_sigmaGraph _ hdisc]

/-- The complete graph `⊤` on any finite type has murtage number `0`. -/
@[simp]
theorem murtageNumber_top [Fintype V] :
    murtageNumber (⊤ : SimpleGraph V) = 0 := by
  by_cases h : IsEmpty V
  · exact murtageNumber_of_isEmpty (⊤ : SimpleGraph V)
  · rw [not_isEmpty_iff] at h
    refine murtageNumber_of_dominationNumber_le_one ?_
    obtain ⟨v₀⟩ := h
    exact (⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet (S := {v₀}) fun u hu ↦
      ⟨v₀, Finset.mem_singleton_self v₀, by simpa using (show u ≠ v₀ from by simpa using hu)⟩

/-- The edgeless graph `⊥` on `V` has `murtageNumber ⊥ = 0` when `|V| ≤ 1`, and
`murtageNumber ⊥ = 1` when `2 ≤ |V|`. -/
theorem murtageNumber_bot [Fintype V] :
    murtageNumber (⊥ : SimpleGraph V) = if Fintype.card V ≤ 1 then 0 else 1 := by
  classical
  have hbot_dom : (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
    refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
    obtain ⟨D, hD, hc⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
    have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      by_contra fun hx ↦ let ⟨y, _, hadj⟩ := hD x hx; (bot_adj x y).mp hadj
    rw [← hc, huniv, Finset.card_univ]
  split_ifs with h1
  · exact murtageNumber_of_dominationNumber_le_one (hbot_dom ▸ h1)
  · have hpos : 1 ≤ murtageNumber (⊥ : SimpleGraph V) :=
      (one_le_murtageNumber_iff _).mpr (by omega)
    obtain ⟨u, _, _⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hle : murtageNumber (⊥ : SimpleGraph V) ≤ 1 := by
      have hne : (Finset.univ.erase u : Finset V).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        have := Finset.card_erase_of_mem (Finset.mem_univ u)
        rw [h0, Finset.card_empty, Finset.card_univ] at this; omega
      have hcard_lt : (Finset.univ.erase u).card < (⊥ : SimpleGraph V).dominationNumber := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hbot_dom]; omega
      have hsub :
          Finset.univ \ (⊥ : SimpleGraph V).finsetClosedNeighborFinset (Finset.univ.erase u) ⊆
            {u} := fun w hw ↦ by
        rw [Finset.mem_sdiff, mem_finsetClosedNeighborFinset] at hw
        rw [Finset.mem_singleton]
        by_contra hwu
        exact hw.2 (Or.inl (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩))
      exact (murtageNumber_le_card_sdiff_closedNeighborFinset (G := ⊥)
        hne hcard_lt).trans ((Finset.card_le_card hsub).trans (by simp))
    omega

end DisjointUnionAndFamilies

end Papers.arxiv_1410_8328
