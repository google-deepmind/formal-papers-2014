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
public import PaperLib.Combinatorics.Domination.Unique
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fin.Tuple.Sort

/-!
# $d_{om}$-Sequences, Compact $\gamma$-Sets, and First-Block Bounds for the Murtage Number

This module formalizes ordered domination partitions, $d_{om}$-sequences, the global minimum
first-block invariant $\theta(G)$, compact $\gamma$-sets, murtage partitions, and the universal
first-block bounds and sharp two-branch equivalences relating $m(G)$ and $\theta(G)$ from
Subsection 2.3 of Johan Kok and Susanth C, *"Contemplating some invariants of the Jaco Graph,
$J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1`
(`main.tex`, line 95 and lines 102–116), building on
`SimpleGraph.IsMinDominatingSet` and `SimpleGraph.extPrivateNeighborFinset` from
`PaperLib.Combinatorics.Domination.Unique`.

## Main declarations

- **Ordered domination partitions, $d_{om}$-sequences, and compactness**:
  `Papers.arxiv_1410_8328.IsDomPartition`,
  `Papers.arxiv_1410_8328.exists_isDomPartition_of_min_extPrivateNeighborFinset`,
  `Papers.arxiv_1410_8328.IsMinFirstDomPartition`,
  `Papers.arxiv_1410_8328.exists_isMinFirstDomPartition`,
  `Papers.arxiv_1410_8328.isMinFirstDomPartition_iff`,
  `Papers.arxiv_1410_8328.IsDomSequence`,
  `Papers.arxiv_1410_8328.exists_isDomSequence`,
  `Papers.arxiv_1410_8328.murtageTheta`,
  `Papers.arxiv_1410_8328.exists_isDomPartition_card_eq_murtageTheta`,
  `Papers.arxiv_1410_8328.murtageTheta_eq_sInf_extPrivateNeighborFinset`,
  `Papers.arxiv_1410_8328.IsCompactGammaPartition`,
  `Papers.arxiv_1410_8328.isCompactGammaPartition_of_forall_dist_le`,
  `Papers.arxiv_1410_8328.IsCompactGammaSet`,
  `Papers.arxiv_1410_8328.exists_isCompactGammaSet`,
  `Papers.arxiv_1410_8328.IsMurtagePartition`.
- **First-block bounds and sharp two-branch equivalences for $m(G)$ and $\theta(G)$**:
  `Papers.arxiv_1410_8328.sdiff_closedNeighborFinset_erase_eq`,
  `Papers.arxiv_1410_8328.murtageNumber_le_card_extPrivateNeighborFinset_of_mem`,
  `Papers.arxiv_1410_8328.murtageNumber_le_of_isDomPartition`,
  `Papers.arxiv_1410_8328.murtageNumber_le_murtageTheta`,
  `Papers.arxiv_1410_8328.murtageNumber_le_murtageTheta_sub_one_of_adj`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_or_sub_one_of_subset_minDominatingSet`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.3, line 95 ($d_{om}$-sequences, $\theta$, compact $\gamma$-sets, and murtage
    partitions; the secondary condition "$d(v_1, v_i)$ is minimum for all $v_i \in X_\ell$" is
    formalized as minimizing $\sum_{y \in X} d_G(x_0, y)$, which equals $d_G(x_0, x_1)$ when
    $\gamma(G) = 2$, always exists by `exists_isCompactGammaSet`, and is implied by pointwise
    minimization via `isCompactGammaPartition_of_forall_dist_le`):
    `Papers.arxiv_1410_8328.IsDomPartition`,
    `Papers.arxiv_1410_8328.IsMinFirstDomPartition`,
    `Papers.arxiv_1410_8328.IsDomSequence`,
    `Papers.arxiv_1410_8328.murtageTheta`,
    `Papers.arxiv_1410_8328.IsCompactGammaPartition`,
    `Papers.arxiv_1410_8328.IsCompactGammaSet`,
    `Papers.arxiv_1410_8328.IsMurtagePartition`.
  - Subsection 2.3, Theorem 2.4, lines 102–116 (relation between $m(G)$ and $\theta(G)$):
    `Papers.arxiv_1410_8328.murtageNumber_le_murtageTheta`,
    `Papers.arxiv_1410_8328.murtageNumber_le_murtageTheta_sub_one_of_adj`,
    `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_or_sub_one_of_subset_minDominatingSet`,
    `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta`,
    `Papers.arxiv_1410_8328.murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition`.

## Formalization notes

- **Theorem 2.4 (`main.tex`, lines 102–116)**: Removing $v_1$ from a compact $\gamma$-set $X_i$
  gives the universal upper bounds $m(G) \le \theta(G)$ (`murtageNumber_le_murtageTheta`) and,
  when $v_1$ is adjacent to another vertex of $X_i$, $m(G) \le \theta(G) - 1$
  (`murtageNumber_le_murtageTheta_sub_one_of_adj`). When removing $v_1$ from $X_i$ realizes
  $m(G)$, both sharp equivalences
  $m(G) = \theta(G) \iff \forall y \in X_i, \neg G.\mathrm{Adj}\; v_1\; y$ and
  $m(G) = \theta(G) - 1 \iff \exists y \in X_i, G.\mathrm{Adj}\; v_1\; y$ hold
  (`murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta` and
  `murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition`). Without that optimality
  hypothesis, a $(\gamma(G) - 1)$-element subset disjoint from every $\gamma$-set can leave
  strictly fewer uncovered vertices than $\theta(G) - 1$ (see `Papers/arxiv_1410_8328/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1410_8328

open SimpleGraph

/-! ### 1. Ordered Domination Partitions, $d_{om}$-Sequences, and Compactness -/

section DomSequencesAndCompactness

variable {V : Type*}

private lemma isMinDominatingSet_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {X : Finset V} (hX : G.IsMinDominatingSet X) : X.Nonempty :=
  Finset.card_pos.mp (hX.card_eq.symm ▸ G.one_le_dominationNumber_of_nonempty)

/-- An ordered **domination partition** `(x, D)` of `V` with respect to a $\gamma$-set `X`:
`x : Fin k → V` bijects `Fin k` ($k = \gamma(G)$) onto `X`, each block `D i` contains `x i` and
only neighbors of `x i` from `V \ X`, the blocks `D i` partition `V`, and their cardinalities are
nondecreasing (`Monotone (fun i ↦ (D i).card)`). -/
def IsDomPartition [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) : Prop :=
  G.IsMinDominatingSet X ∧ k = G.dominationNumber ∧ Function.Injective x ∧
    (∀ y, y ∈ X ↔ ∃ i, x i = y) ∧ (∀ i, x i ∈ D i) ∧
    (∀ i u, u ∈ D i → u ≠ x i → u ∉ X ∧ G.Adj (x i) u) ∧
    (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ u, ∃ i, u ∈ D i) ∧
    Monotone (fun i ↦ (D i).card)

/-- Definitional unfolding of `IsDomPartition`. -/
lemma isDomPartition_def [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) :
    IsDomPartition G X x D ↔
      G.IsMinDominatingSet X ∧ k = G.dominationNumber ∧ Function.Injective x ∧
        (∀ y, y ∈ X ↔ ∃ i, x i = y) ∧ (∀ i, x i ∈ D i) ∧
        (∀ i u, u ∈ D i → u ≠ x i → u ∉ X ∧ G.Adj (x i) u) ∧
        (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ u, ∃ i, u ∈ D i) ∧
        Monotone (fun i ↦ (D i).card) := Iff.rfl

/-- Every indexed representative `x i` of a domination partition `(x, D)` belongs to `X`. -/
lemma IsDomPartition.apply_mem [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : Finset V}
    {x : Fin k → V} {D : Fin k → Finset V} (hP : IsDomPartition G X x D) (i : Fin k) :
    x i ∈ X := (hP.2.2.2.1 (x i)).mpr ⟨i, rfl⟩

/-- Each block `D i` of a domination partition contains `x i` together with all external private
neighbors of `x i` with respect to `X`. -/
lemma IsDomPartition.insert_extPrivateNeighborFinset_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V}
    (hP : IsDomPartition G X x D) (i : Fin k) :
    insert (x i) (G.extPrivateNeighborFinset (x i) X) ⊆ D i := by
  intro u hu; rw [Finset.mem_insert, mem_extPrivateNeighborFinset] at hu
  rcases hu with rfl | ⟨huX, _, hpriv⟩
  · exact hP.2.2.2.2.1 i
  · obtain ⟨j, huj⟩ := hP.2.2.2.2.2.2.2.1 u
    by_cases hij : j = i
    · exact hij ▸ huj
    · exact absurd (hP.2.2.2.2.2.1 j u huj fun h ↦ huX (h ▸ hP.apply_mem j)).2
        (hpriv (x j) (hP.apply_mem j) (hP.2.2.1.ne hij))

/-- Lower bound `1 + |epn(x i, X)| ≤ |D i|` on every block of a domination partition. -/
lemma IsDomPartition.one_add_card_extPrivateNeighborFinset_le [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V}
    (hP : IsDomPartition G X x D) (i : Fin k) :
    1 + (G.extPrivateNeighborFinset (x i) X).card ≤ (D i).card := by
  classical
  have hcard := Finset.card_le_card (hP.insert_extPrivateNeighborFinset_subset i)
  have hnot : x i ∉ G.extPrivateNeighborFinset (x i) X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) (hP.apply_mem i)
  rwa [Finset.card_insert_of_notMem hnot, Nat.add_comm] at hcard

/-- The block cardinalities of any domination partition sum to `Fintype.card V`. -/
lemma IsDomPartition.sum_card_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V} (hP : IsDomPartition G X x D) :
    ∑ i : Fin k, (D i).card = Fintype.card V := by
  classical
  have hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint D :=
    fun i _ j _ hij ↦ hP.2.2.2.2.2.2.1 i j hij
  have hcov : Finset.univ.biUnion D = Finset.univ := by ext u; simp [hP.2.2.2.2.2.2.2.1 u]
  rw [← Finset.card_biUnion (by simpa using hdisj), hcov, Finset.card_univ]

/-- Given a $\gamma$-set `X` and an element `y₀ ∈ X` minimizing `|epn(y, X)|` over `X`, there
exists an ordered domination partition `(x, D)` of `X` with `x 0 = y₀` and
`D 0 = insert y₀ (G.extPrivateNeighborFinset y₀ X)`. -/
theorem exists_isDomPartition_of_min_extPrivateNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} (hX : G.IsMinDominatingSet X) {y₀ : V} (hy₀ : y₀ ∈ X)
    (hmin : ∀ y ∈ X, (G.extPrivateNeighborFinset y₀ X).card ≤
      (G.extPrivateNeighborFinset y X).card) :
    ∃ (h0 : 0 < G.dominationNumber) (x : Fin G.dominationNumber → V)
      (D : Fin G.dominationNumber → Finset V),
      IsDomPartition G X x D ∧ x ⟨0, h0⟩ = y₀ ∧
        D ⟨0, h0⟩ = insert y₀ (G.extPrivateNeighborFinset y₀ X) := by
  classical
  have h0 : 0 < G.dominationNumber := hX.card_eq ▸ Finset.card_pos.mpr ⟨y₀, hy₀⟩
  let Rest : Finset V := Finset.univ \ (X ∪ G.extPrivateNeighborFinset y₀ X)
  have hex_nbr : ∀ u ∈ Rest, ∃ y ∈ X.erase y₀, G.Adj y u := fun u hu ↦ by
    have hunot : u ∉ X ∪ G.extPrivateNeighborFinset y₀ X := (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_union, not_or, mem_extPrivateNeighborFinset] at hunot
    obtain ⟨z, hzX, hadjz⟩ := hX.isDominatingSet u hunot.1
    by_cases hzy : z = y₀
    · subst hzy; have hnot_epn := hunot.2; push Not at hnot_epn
      obtain ⟨y, hyX, hyn, hadjy⟩ := hnot_epn hunot.1 hadjz.symm
      exact ⟨y, Finset.mem_erase.mpr ⟨hyn, hyX⟩, hadjy⟩
    · exact ⟨z, Finset.mem_erase.mpr ⟨hzy, hzX⟩, hadjz.symm⟩
  choose pick hpick_mem hpick_adj using hex_nbr
  let owner : V → V := fun u ↦ if huR : u ∈ Rest then pick u huR else y₀
  let B : V → Finset V := fun y ↦ insert y ((Finset.univ \ X).filter fun u ↦ owner u = y)
  have howner_mem : ∀ u, u ∉ X → owner u ∈ X ∧ G.Adj (owner u) u := fun u huX ↦ by
    dsimp only [owner]; split_ifs with huR
    · exact ⟨Finset.mem_of_mem_erase (hpick_mem u huR), hpick_adj u huR⟩
    · have hepn : u ∈ G.extPrivateNeighborFinset y₀ X := by
        by_contra hnepn
        exact huR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun h ↦ (Finset.mem_union.mp h).elim huX hnepn⟩)
      exact ⟨hy₀, (mem_extPrivateNeighborFinset G y₀ X u |>.mp hepn).2.1⟩
  have hBy_mem : ∀ y ∈ X, y ∈ B y := fun y _ ↦ Finset.mem_insert_self _ _
  have hBy_adj : ∀ y ∈ X, ∀ u ∈ B y, u ≠ y → u ∉ X ∧ G.Adj y u := fun y _ u hu hne ↦ by
    have hfl := Finset.mem_filter.mp (Finset.mem_of_mem_insert_of_ne hu hne)
    have huX : u ∉ X := (Finset.mem_sdiff.mp hfl.1).2
    exact ⟨huX, hfl.2 ▸ (howner_mem u huX).2⟩
  have hBy_disj : ∀ y₁ ∈ X, ∀ y₂ ∈ X, y₁ ≠ y₂ → Disjoint (B y₁) (B y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne; rw [Finset.disjoint_left]; intro u hu₁ hu₂
    by_cases huX : u ∈ X
    · have eq1 : u = y₁ := by_contra fun h1 ↦ (hBy_adj y₁ hy₁ u hu₁ h1).1 huX
      have eq2 : u = y₂ := by_contra fun h2 ↦ (hBy_adj y₂ hy₂ u hu₂ h2).1 huX
      exact hne (eq1.symm.trans eq2)
    · have h1 :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_insert_of_ne hu₁ fun h ↦ huX (h ▸ hy₁))).2
      have h2 :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_insert_of_ne hu₂ fun h ↦ huX (h ▸ hy₂))).2
      exact hne (h1.symm.trans h2)
  have hBy_cov : ∀ u, ∃ y ∈ X, u ∈ B y := fun u ↦ by
    by_cases huX : u ∈ X
    · exact ⟨u, huX, hBy_mem u huX⟩
    · exact ⟨owner u, (howner_mem u huX).1, Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩, rfl⟩)⟩
  have hB0_eq : B y₀ = insert y₀ (G.extPrivateNeighborFinset y₀ X) := by
    ext u; simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    refine or_congr_right ⟨fun ⟨huX, hown⟩ ↦ ?_, fun hepn ↦ ⟨?_, ?_⟩⟩
    · dsimp only [owner] at hown; split_ifs at hown with huR
      · exact absurd hown (Finset.mem_erase.mp (hpick_mem u huR)).1
      · by_contra hnepn
        exact huR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun h ↦ (Finset.mem_union.mp h).elim huX hnepn⟩)
    · exact (mem_extPrivateNeighborFinset G y₀ X u |>.mp hepn).1
    · have hunR : u ∉ Rest := fun hr ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ hepn)
      simp [owner, hunR]
  have hBy_min : ∀ y ∈ X, (B y₀).card ≤ (B y).card := fun y hy ↦ by
    by_cases hy0 : y = y₀
    · rw [hy0]
    · have hsub_epn : insert y (G.extPrivateNeighborFinset y X) ⊆ B y := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hepn
        · exact hBy_mem u hy
        · obtain ⟨huX, _, hpriv⟩ := (mem_extPrivateNeighborFinset G y X u).mp hepn
          have hunot0 : u ∉ G.extPrivateNeighborFinset y₀ X := fun h0' ↦
            hpriv y₀ hy₀ (Ne.symm hy0) (mem_extPrivateNeighborFinset G y₀ X u |>.mp h0').2.1
          have huR : u ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
            fun h ↦ (Finset.mem_union.mp h).elim huX hunot0⟩
          have hp_eq : pick u huR = y := by_contra fun hne_p ↦
            hpriv _ (Finset.mem_of_mem_erase (hpick_mem u huR)) hne_p (hpick_adj u huR)
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩, by simp [owner, huR, hp_eq]⟩)
      have hnot0 : y₀ ∉ G.extPrivateNeighborFinset y₀ X :=
        Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hy₀
      have hc0 : (B y₀).card = 1 + (G.extPrivateNeighborFinset y₀ X).card := by
        rw [hB0_eq, Finset.card_insert_of_notMem hnot0, Nat.add_comm]
      have hnoty : y ∉ G.extPrivateNeighborFinset y X :=
        Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hy
      have hcy := Finset.card_le_card hsub_epn
      rw [Finset.card_insert_of_notMem hnoty, Nat.add_comm] at hcy
      exact hc0.symm ▸ (Nat.add_le_add_left (hmin y hy) 1).trans hcy
  have hcard_erase : (X.erase y₀).card = G.dominationNumber - 1 := by
    rw [Finset.card_erase_of_mem hy₀, hX.card_eq]
  let eErase : Fin (G.dominationNumber - 1) ≃ ↑(X.erase y₀) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_erase])).symm
  let σ : Equiv.Perm (Fin (G.dominationNumber - 1)) :=
    Tuple.sort (fun j ↦ (B (eErase j).1).card)
  let x : Fin G.dominationNumber → V := fun i ↦
    if hi : i.1 = 0 then y₀ else (eErase (σ ⟨i.1 - 1, by omega⟩)).1
  let D : Fin G.dominationNumber → Finset V := fun i ↦ B (x i)
  have hx0 : x ⟨0, h0⟩ = y₀ := by simp [x]
  have hx_mem : ∀ i, x i ∈ X := fun i ↦ by
    dsimp only [x]; split_ifs with hi
    · exact hy₀
    · exact Finset.mem_of_mem_erase (eErase _).2
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    dsimp only [x] at hij; split_ifs at hij with hi hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd hij.symm (Finset.mem_erase.mp (eErase _).2).1
    · exact absurd hij (Finset.mem_erase.mp (eErase _).2).1
    · have hval := congrArg Fin.val (σ.injective (eErase.injective (Subtype.ext hij)))
      dsimp only at hval; exact Fin.ext (by omega)
  have hx_iff : ∀ y, y ∈ X ↔ ∃ i, x i = y := by
    have himg : Finset.univ.image x = X := Finset.eq_of_subset_of_card_le
      (by intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hx_mem i)
      (by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin, hX.card_eq])
    intro y; rw [← himg, Finset.mem_image]; simp
  have hD_cov : ∀ u, ∃ i, u ∈ D i := fun u ↦ by
    obtain ⟨y, hyX, huB⟩ := hBy_cov u; obtain ⟨i, rfl⟩ := (hx_iff y).mp hyX; exact ⟨i, huB⟩
  have hD_mono : Monotone (fun i ↦ (D i).card) := fun i j hij ↦ by
    dsimp only [D, x]; split_ifs with hi hj
    · exact le_rfl
    · exact hBy_min _ (Finset.mem_of_mem_erase (eErase _).2)
    · omega
    · exact Tuple.monotone_sort (fun r ↦ (B (eErase r).1).card) (Fin.mk_le_mk.mpr (by omega))
  exact ⟨h0, x, D, ⟨hX, rfl, hx_inj, hx_iff, fun i ↦ hBy_mem (x i) (hx_mem i),
    fun i u hu hne ↦ hBy_adj (x i) (hx_mem i) u hu hne,
    fun i j hij ↦ hBy_disj (x i) (hx_mem i) (x j) (hx_mem j) (hx_inj.ne hij),
    hD_cov, hD_mono⟩, hx0, by simp [D, hx0, hB0_eq]⟩

/-- A domination partition `(x, D)` of `X` has **minimum first block** (`IsMinFirstDomPartition`)
if `|D 0|` is minimal among all domination partitions of `X`. -/
def IsMinFirstDomPartition [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) : Prop :=
  IsDomPartition G X x D ∧
    ∀ (h0 : 0 < k) (x' : Fin k → V) (D' : Fin k → Finset V),
      IsDomPartition G X x' D' → (D ⟨0, h0⟩).card ≤ (D' ⟨0, h0⟩).card

/-- Definitional unfolding of `IsMinFirstDomPartition`. -/
lemma isMinFirstDomPartition_def [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) :
    IsMinFirstDomPartition G X x D ↔
      IsDomPartition G X x D ∧
        ∀ (h0 : 0 < k) (x' : Fin k → V) (D' : Fin k → Finset V),
          IsDomPartition G X x' D' → (D ⟨0, h0⟩).card ≤ (D' ⟨0, h0⟩).card := Iff.rfl

/-- Every $\gamma$-set `X` on a nonempty finite graph admits a domination partition with minimum
first block, and its first block has cardinality $\min_{y \in X} (1 + |\mathrm{epn}_G(y, X)|)$. -/
theorem exists_isMinFirstDomPartition [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {X : Finset V} (hX : G.IsMinDominatingSet X) :
    ∃ (h0 : 0 < G.dominationNumber) (x : Fin G.dominationNumber → V)
      (D : Fin G.dominationNumber → Finset V),
      IsMinFirstDomPartition G X x D ∧
        ∀ y ∈ X, (D ⟨0, h0⟩).card ≤ 1 + (G.extPrivateNeighborFinset y X).card := by
  classical
  obtain ⟨y₀, hy₀, hmin⟩ := X.exists_min_image (fun y ↦ (G.extPrivateNeighborFinset y X).card)
    (isMinDominatingSet_nonempty hX)
  obtain ⟨h0, x, D, hP, _, hD0⟩ :=
    exists_isDomPartition_of_min_extPrivateNeighborFinset hX hy₀ hmin
  have hnot : y₀ ∉ G.extPrivateNeighborFinset y₀ X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hy₀
  have hcard0 : (D ⟨0, h0⟩).card = 1 + (G.extPrivateNeighborFinset y₀ X).card := by
    rw [hD0, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  exact ⟨h0, x, D, ⟨hP, fun h0' x' D' hP' ↦ hcard0.trans_le
    ((Nat.add_le_add_left (hmin _ (hP'.apply_mem ⟨0, h0'⟩)) 1).trans
      (hP'.one_add_card_extPrivateNeighborFinset_le ⟨0, h0'⟩))⟩,
    fun y hy ↦ hcard0.trans_le (Nat.add_le_add_left (hmin y hy) 1)⟩

/-- Characterization of `IsMinFirstDomPartition`: a domination partition `(x, D)` of `X` has
minimum first block iff `(D 0).card = 1 + |epn(x 0, X)|` and `x 0` minimizes `|epn(y, X)|` over
`y ∈ X`. -/
theorem isMinFirstDomPartition_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V} (h0 : 0 < k) :
    IsMinFirstDomPartition G X x D ↔
      IsDomPartition G X x D ∧
        (D ⟨0, h0⟩).card = 1 + (G.extPrivateNeighborFinset (x ⟨0, h0⟩) X).card ∧
        ∀ y ∈ X, (G.extPrivateNeighborFinset (x ⟨0, h0⟩) X).card ≤
          (G.extPrivateNeighborFinset y X).card := by
  classical
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, heq, hmin⟩ ↦ ⟨hP, fun h0' x' D' hP' ↦ ?_⟩⟩
  · have : Nonempty V := ⟨x ⟨0, h0⟩⟩
    obtain ⟨y₀, hy₀, hy₀min⟩ :=
      X.exists_min_image (fun y ↦ (G.extPrivateNeighborFinset y X).card)
        (isMinDominatingSet_nonempty hP.1)
    obtain ⟨_, x', D', hP', _, hD'0⟩ :=
      exists_isDomPartition_of_min_extPrivateNeighborFinset hP.1 hy₀ hy₀min
    have hk := hP.2.1; subst hk
    have hnot : y₀ ∉ G.extPrivateNeighborFinset y₀ X :=
      Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hy₀
    have hle1 : (D ⟨0, h0⟩).card ≤ 1 + (G.extPrivateNeighborFinset y₀ X).card := by
      have hle := hmin h0 x' D' hP'
      rwa [hD'0, Finset.card_insert_of_notMem hnot, Nat.add_comm] at hle
    have hge1 := hP.one_add_card_extPrivateNeighborFinset_le ⟨0, h0⟩
    have hmin0 := hy₀min (x ⟨0, h0⟩) (hP.apply_mem ⟨0, h0⟩)
    exact ⟨by omega, fun y hy ↦ by have := hy₀min y hy; omega⟩
  · exact heq.trans_le ((Nat.add_le_add_left (hmin _ (hP'.apply_mem ⟨0, h0'⟩)) 1).trans
      (hP'.one_add_card_extPrivateNeighborFinset_le ⟨0, h0'⟩))

/-- A list `s : List ℕ` is a **$d_{om}$-sequence** of a $\gamma$-set `X` in `G` if `s` is the list
of block cardinalities `[|D 0|, ..., |D (k - 1)|]` of a domination partition `(x, D)` of `X` whose
first block has minimum cardinality. -/
def IsDomSequence [Fintype V] (G : SimpleGraph V) (X : Finset V) (s : List ℕ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → V) (D : Fin k → Finset V),
    IsMinFirstDomPartition G X x D ∧ s = List.ofFn (fun i ↦ (D i).card)

/-- Definitional unfolding of `IsDomSequence`. -/
lemma isDomSequence_def [Fintype V] (G : SimpleGraph V) (X : Finset V) (s : List ℕ) :
    IsDomSequence G X s ↔ ∃ (k : ℕ) (x : Fin k → V) (D : Fin k → Finset V),
      IsMinFirstDomPartition G X x D ∧ s = List.ofFn (fun i ↦ (D i).card) := Iff.rfl

/-- Every $\gamma$-set on a nonempty finite graph admits at least one $d_{om}$-sequence. -/
theorem exists_isDomSequence [Fintype V] [Nonempty V] {G : SimpleGraph V} {X : Finset V}
    (hX : G.IsMinDominatingSet X) : ∃ s : List ℕ, IsDomSequence G X s := by
  obtain ⟨_, x, D, hM, _⟩ := exists_isMinFirstDomPartition hX
  exact ⟨List.ofFn (fun i ↦ (D i).card), G.dominationNumber, x, D, hM, rfl⟩

/-- The global minimum first-block cardinality $\theta(G) = \min_{X, D} |D_1|$ across all
domination partitions of $\gamma$-sets of `G` (`0` if `V` is empty). -/
noncomputable def murtageTheta [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | ∃ (k : ℕ) (h0 : 0 < k) (X : Finset V) (x : Fin k → V) (D : Fin k → Finset V),
    IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = t}

/-- Definitional `sInf` formula for `murtageTheta`. -/
lemma murtageTheta_def [Fintype V] (G : SimpleGraph V) :
    murtageTheta G = sInf {t : ℕ | ∃ (k : ℕ) (h0 : 0 < k) (X : Finset V) (x : Fin k → V)
      (D : Fin k → Finset V), IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = t} := by
  rfl

/-- Upper bound `murtageTheta G ≤ |D 0|` from any domination partition `(x, D)`. -/
lemma murtageTheta_le_of_isDomPartition [Fintype V] {G : SimpleGraph V} {k : ℕ} (h0 : 0 < k)
    {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V} (hP : IsDomPartition G X x D) :
    murtageTheta G ≤ (D ⟨0, h0⟩).card := by
  rw [murtageTheta_def]
  exact Nat.sInf_le ⟨k, h0, X, x, D, hP, rfl⟩

/-- Upper bound `murtageTheta G ≤ 1 + |epn(y, X)|` for every `y` in a $\gamma$-set `X`. -/
lemma murtageTheta_le_one_add_card_extPrivateNeighborFinset [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (hX : G.IsMinDominatingSet X) {y : V} (hy : y ∈ X) :
    murtageTheta G ≤ 1 + (G.extPrivateNeighborFinset y X).card := by
  have : Nonempty V := ⟨y⟩
  obtain ⟨h0, _, _, hM, hle⟩ := exists_isMinFirstDomPartition hX
  exact (murtageTheta_le_of_isDomPartition h0 hM.1).trans (hle y hy)

/-- On any nonempty finite graph, $\theta(G)$ is attained by some domination partition with minimum
first block. -/
theorem exists_isDomPartition_card_eq_murtageTheta [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (h0 : 0 < G.dominationNumber) (X : Finset V) (x : Fin G.dominationNumber → V)
      (D : Fin G.dominationNumber → Finset V),
      IsMinFirstDomPartition G X x D ∧ (D ⟨0, h0⟩).card = murtageTheta G := by
  obtain ⟨X₀, hX₀⟩ := G.exists_isMinDominatingSet
  obtain ⟨h0₀, x₀, D₀, hM₀, _⟩ := exists_isMinFirstDomPartition hX₀
  have hne : ({t : ℕ | ∃ (k : ℕ) (h0 : 0 < k) (X : Finset V) (x : Fin k → V)
      (D : Fin k → Finset V), IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = t}).Nonempty :=
    ⟨(D₀ ⟨0, h0₀⟩).card, G.dominationNumber, h0₀, X₀, x₀, D₀, hM₀.1, rfl⟩
  rw [murtageTheta_def]
  obtain ⟨k, h0, X, x, D, hP, heq⟩ := Nat.sInf_mem hne
  have hk := hP.2.1; subst hk
  exact ⟨h0, X, x, D, ⟨hP, fun h0' _ _ hP' ↦
    (heq.trans (murtageTheta_def G).symm).trans_le
      (murtageTheta_le_of_isDomPartition h0' hP')⟩, heq⟩

/-- On any nonempty finite graph, `1 ≤ murtageTheta G`. -/
lemma one_le_murtageTheta [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ murtageTheta G := by
  obtain ⟨h0, _, x, D, hM, heq⟩ := exists_isDomPartition_card_eq_murtageTheta G
  exact heq ▸ Finset.card_pos.mpr ⟨x ⟨0, h0⟩, hM.1.2.2.2.2.1 ⟨0, h0⟩⟩

/-- Exact external-private-neighbor formula for $\theta(G)$ on nonempty finite graphs:
$\theta(G) = \min_{X \in \mathcal{D}_\gamma(G),\, y \in X} (1 + |\mathrm{epn}_G(y, X)|)$. -/
theorem murtageTheta_eq_sInf_extPrivateNeighborFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    murtageTheta G = sInf {t : ℕ | ∃ X : Finset V, G.IsMinDominatingSet X ∧
      ∃ y ∈ X, 1 + (G.extPrivateNeighborFinset y X).card = t} := by
  obtain ⟨h0, X₀, x₀, _, hM₀, heq₀⟩ := exists_isDomPartition_card_eq_murtageTheta G
  have hchar := (isMinFirstDomPartition_iff h0).mp hM₀
  have hmem₀ : murtageTheta G ∈ {t : ℕ | ∃ X : Finset V, G.IsMinDominatingSet X ∧
      ∃ y ∈ X, 1 + (G.extPrivateNeighborFinset y X).card = t} :=
    ⟨X₀, hM₀.1.1, x₀ ⟨0, h0⟩, hM₀.1.apply_mem ⟨0, h0⟩, hchar.2.1.symm.trans heq₀⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem₀)
  obtain ⟨X, hX, y, hy, heq⟩ := Nat.sInf_mem ⟨murtageTheta G, hmem₀⟩
  exact (murtageTheta_le_one_add_card_extPrivateNeighborFinset hX hy).trans_eq heq

/-- A domination partition `(x, D)` of `X` in a connected finite graph `G` is a **compact
$\gamma$-partition** (`IsCompactGammaPartition`) if it satisfies the primary condition
`|D 0| = θ(G)` and, among all domination partitions satisfying the primary condition, minimizes
the secondary distance sum $\sum_{y \in X} d_G(x_0, y)$ (where $x_0 = x(0)$ is the first-block
vertex; this coincides with $d_G(x_0, x_1)$ when $\gamma(G) = 2$, guarantees existence for all
finite connected graphs, and agrees with simultaneous componentwise distance minimization
whenever a pointwise-minimum partition exists). -/
def IsCompactGammaPartition [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) : Prop :=
  G.Connected ∧ ∃ h0 : 0 < k, IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = murtageTheta G ∧
    ∀ (X' : Finset V) (x' : Fin k → V) (D' : Fin k → Finset V),
      IsDomPartition G X' x' D' → (D' ⟨0, h0⟩).card = murtageTheta G →
        ∑ y ∈ X, G.dist (x ⟨0, h0⟩) y ≤ ∑ y ∈ X', G.dist (x' ⟨0, h0⟩) y

/-- Definitional unfolding of `IsCompactGammaPartition`. -/
lemma isCompactGammaPartition_def [Fintype V] (G : SimpleGraph V) {k : ℕ} (X : Finset V)
    (x : Fin k → V) (D : Fin k → Finset V) :
    IsCompactGammaPartition G X x D ↔
      G.Connected ∧ ∃ h0 : 0 < k, IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = murtageTheta G ∧
        ∀ (X' : Finset V) (x' : Fin k → V) (D' : Fin k → Finset V),
          IsDomPartition G X' x' D' → (D' ⟨0, h0⟩).card = murtageTheta G →
            ∑ y ∈ X, G.dist (x ⟨0, h0⟩) y ≤ ∑ y ∈ X', G.dist (x' ⟨0, h0⟩) y := Iff.rfl

/-- Every compact $\gamma$-partition has minimum first block among all domination partitions of
`X`. -/
lemma IsCompactGammaPartition.isMinFirstDomPartition [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V}
    (hC : IsCompactGammaPartition G X x D) : IsMinFirstDomPartition G X x D := by
  obtain ⟨_, h0, hP, heq, _⟩ := hC
  exact ⟨hP, fun h0' _ _ hP' ↦ heq.trans_le (murtageTheta_le_of_isDomPartition h0' hP')⟩

/-- Pointwise secondary optimality implies `IsCompactGammaPartition`: if `(x, D)` on a connected
graph `G` satisfies `|D 0| = θ(G)` and `dist (x 0) (x i) ≤ dist (x' 0) (x' i)` for every index `i`
against every primary-optimal partition `(X', x', D')`, then `(x, D)` is a compact
$\gamma$-partition. -/
theorem isCompactGammaPartition_of_forall_dist_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (h0 : 0 < k) {X : Finset V} {x : Fin k → V}
    {D : Fin k → Finset V} (hP : IsDomPartition G X x D) (hθ : (D ⟨0, h0⟩).card = murtageTheta G)
    (hdist : ∀ (X' : Finset V) (x' : Fin k → V) (D' : Fin k → Finset V),
      IsDomPartition G X' x' D' → (D' ⟨0, h0⟩).card = murtageTheta G →
        ∀ i : Fin k, G.dist (x ⟨0, h0⟩) (x i) ≤ G.dist (x' ⟨0, h0⟩) (x' i)) :
    IsCompactGammaPartition G X x D := by
  classical
  refine ⟨hG, h0, hP, hθ, fun X' x' D' hP' hθ' ↦ ?_⟩
  have himg : Finset.univ.image x = X := by ext y; simp [hP.2.2.2.1 y]
  have himg' : Finset.univ.image x' = X' := by ext y; simp [hP'.2.2.2.1 y]
  rw [← himg, ← himg', Finset.sum_image (fun _ _ _ _ h ↦ hP.2.2.1 h),
    Finset.sum_image (fun _ _ _ _ h ↦ hP'.2.2.1 h)]
  exact Finset.sum_le_sum fun i _ ↦ hdist X' x' D' hP' hθ' i

/-- A $\gamma$-set `X` is a **compact $\gamma$-set** (`IsCompactGammaSet`) of a connected graph
`G` if it admits a compact $\gamma$-partition. -/
def IsCompactGammaSet [Fintype V] (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ (k : ℕ) (x : Fin k → V) (D : Fin k → Finset V), IsCompactGammaPartition G X x D

/-- Definitional unfolding of `IsCompactGammaSet`. -/
lemma isCompactGammaSet_def [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    IsCompactGammaSet G X ↔
      ∃ (k : ℕ) (x : Fin k → V) (D : Fin k → Finset V), IsCompactGammaPartition G X x D := Iff.rfl

/-- Every compact $\gamma$-set is a minimum dominating set. -/
lemma IsCompactGammaSet.isMinDominatingSet [Fintype V] {G : SimpleGraph V} {X : Finset V}
    (hC : IsCompactGammaSet G X) : G.IsMinDominatingSet X := by
  obtain ⟨_, _, _, _, _, hP, _, _⟩ := hC; exact hP.1

/-- Any graph admitting a compact $\gamma$-set is connected. -/
lemma IsCompactGammaSet.connected [Fintype V] {G : SimpleGraph V} {X : Finset V}
    (hC : IsCompactGammaSet G X) : G.Connected := by
  obtain ⟨_, _, _, hG, _⟩ := hC; exact hG

/-- Every finite connected graph admits at least one compact $\gamma$-set. -/
theorem exists_isCompactGammaSet [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ X : Finset V, IsCompactGammaSet G X := by
  have : Nonempty V := hG.nonempty
  obtain ⟨h0, X₀, x₀, D₀, hM₀, hθ₀⟩ := exists_isDomPartition_card_eq_murtageTheta G
  have hne : ({d : ℕ | ∃ (X : Finset V) (x : Fin G.dominationNumber → V)
      (D : Fin G.dominationNumber → Finset V),
      IsDomPartition G X x D ∧ (D ⟨0, h0⟩).card = murtageTheta G ∧
        ∑ y ∈ X, G.dist (x ⟨0, h0⟩) y = d}).Nonempty :=
    ⟨_, X₀, x₀, D₀, hM₀.1, hθ₀, rfl⟩
  obtain ⟨X, x, D, hP, hθ, hd⟩ := Nat.sInf_mem hne
  exact ⟨X, G.dominationNumber, x, D, hG, h0, hP, hθ, fun X' x' D' hP' hθ' ↦
    hd.trans_le (Nat.sInf_le ⟨X', x', D', hP', hθ', rfl⟩)⟩

/-- A family `P : Finset (Finset V)` is a **murtage partition** (`IsMurtagePartition`) of `V` in
a connected graph `G` if it is the family of blocks `{D 0, ..., D (k - 1)}` of a compact
$\gamma$-partition. -/
def IsMurtagePartition [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  ∃ (k : ℕ) (X : Finset V) (x : Fin k → V) (D : Fin k → Finset V),
    IsCompactGammaPartition G X x D ∧ ∀ B, B ∈ P ↔ ∃ i, D i = B

/-- Image characterization of `IsMurtagePartition`. -/
lemma isMurtagePartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finset (Finset V)) :
    IsMurtagePartition G P ↔
      ∃ (k : ℕ) (X : Finset V) (x : Fin k → V) (D : Fin k → Finset V),
        IsCompactGammaPartition G X x D ∧ P = Finset.univ.image D := by
  simp [IsMurtagePartition, Finset.ext_iff]

end DomSequencesAndCompactness

/-! ### 2. First-Block Bounds and Sharp Two-Branch Equivalences for the Murtage Number -/

section MurtageThetaBounds

variable {V : Type*}

/-- Uncovered-vertex characterization on `(γ - 1)`-subsets of a $\gamma$-set `X`: for any `v ∈ X`,
$V \setminus N_G[X \setminus \{v\}]$ equals `G.extPrivateNeighborFinset v X` when `v` has a
neighbor in `X \ {v}`, and equals `insert v (G.extPrivateNeighborFinset v X)` otherwise. -/
theorem sdiff_closedNeighborFinset_erase_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Finset V} (hX : G.IsMinDominatingSet X) {v : V} (hv : v ∈ X) :
    ((∃ y ∈ X.erase v, G.Adj v y) →
      Finset.univ \ G.finsetClosedNeighborFinset (X.erase v) =
        G.extPrivateNeighborFinset v X) ∧
    ((¬ ∃ y ∈ X.erase v, G.Adj v y) →
      Finset.univ \ G.finsetClosedNeighborFinset (X.erase v) =
        insert v (G.extPrivateNeighborFinset v X)) := by
  constructor
  · intro hadj_ex
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_finsetClosedNeighborFinset,
      mem_extPrivateNeighborFinset]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · rw [not_or, not_exists] at hnot
      have hu_ne_v : u ≠ v := by
        rintro rfl; obtain ⟨y, hy, hvy⟩ := hadj_ex; exact hnot.2 y ⟨hy, hvy.symm⟩
      have huX : u ∉ X := fun hX' ↦ hnot.1 (Finset.mem_erase.mpr ⟨hu_ne_v, hX'⟩)
      obtain ⟨z, hzX, hzu⟩ := hX.isDominatingSet u huX
      have hzv : z = v := by_contra fun hzn ↦ hnot.2 z ⟨Finset.mem_erase.mpr ⟨hzn, hzX⟩, hzu.symm⟩
      exact ⟨huX, hzv ▸ hzu.symm, fun y hyX hyn hyu ↦
        hnot.2 y ⟨Finset.mem_erase.mpr ⟨hyn, hyX⟩, hyu⟩⟩
    · rintro ⟨huX, _, hpriv⟩ (huEr | ⟨y, hyEr, hyu⟩)
      · exact huX (Finset.mem_of_mem_erase huEr)
      · exact hpriv y (Finset.mem_of_mem_erase hyEr) (Finset.mem_erase.mp hyEr).1 hyu
  · intro hadj_ex
    push Not at hadj_ex
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_finsetClosedNeighborFinset,
      Finset.mem_insert, mem_extPrivateNeighborFinset]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · rw [not_or, not_exists] at hnot
      by_cases huv : u = v
      · exact Or.inl huv
      · have huX : u ∉ X := fun hX' ↦ hnot.1 (Finset.mem_erase.mpr ⟨huv, hX'⟩)
        obtain ⟨z, hzX, hzu⟩ := hX.isDominatingSet u huX
        have hzv : z = v := by_contra fun hzn ↦
          hnot.2 z ⟨Finset.mem_erase.mpr ⟨hzn, hzX⟩, hzu.symm⟩
        exact Or.inr ⟨huX, hzv ▸ hzu.symm, fun y hyX hyn hyu ↦
          hnot.2 y ⟨Finset.mem_erase.mpr ⟨hyn, hyX⟩, hyu⟩⟩
    · rintro (rfl | ⟨huX, _, hpriv⟩) (huEr | ⟨y, hyEr, hyu⟩)
      · exact (Finset.mem_erase.mp huEr).1 rfl
      · exact hadj_ex y hyEr hyu.symm
      · exact huX (Finset.mem_of_mem_erase huEr)
      · exact hpriv y (Finset.mem_of_mem_erase hyEr) (Finset.mem_erase.mp hyEr).1 hyu

/-- Eliminating `v ∈ X` from a $\gamma$-set `X` (`2 ≤ γ(G)`) bounds $m(G)$ by
`1 + |epn(v, X)|` unconditionally, and by `|epn(v, X)|` when `v` has a neighbor in `X \ {v}`. -/
theorem murtageNumber_le_card_extPrivateNeighborFinset_of_mem [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (hX : G.IsMinDominatingSet X) (hγ : 2 ≤ G.dominationNumber) {v : V}
    (hv : v ∈ X) :
    murtageNumber G ≤ 1 + (G.extPrivateNeighborFinset v X).card ∧
      ((∃ y ∈ X, y ≠ v ∧ G.Adj v y) →
        murtageNumber G ≤ (G.extPrivateNeighborFinset v X).card) := by
  classical
  have hcard_erase : (X.erase v).card = G.dominationNumber - 1 := by
    rw [Finset.card_erase_of_mem hv, hX.card_eq]
  have hne : (X.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have hle := murtageNumber_le_card_sdiff_closedNeighborFinset (G := G) hne (by omega)
  have hchar := sdiff_closedNeighborFinset_erase_eq hX hv
  have hnot : v ∉ G.extPrivateNeighborFinset v X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hv
  refine ⟨?_, fun ⟨y, hyX, hyn, hadj⟩ ↦ ?_⟩
  · by_cases hex : ∃ z ∈ X.erase v, G.Adj v z
    · rw [hchar.1 hex] at hle; omega
    · rw [hchar.2 hex, Finset.card_insert_of_notMem hnot] at hle
      omega
  · rwa [hchar.1 ⟨y, Finset.mem_erase.mpr ⟨hyn, hyX⟩, hadj⟩] at hle

/-- Universal upper bound on the murtage number from any domination partition `(x, D)`:
$m(G) \le |D_0|$ always, and $m(G) \le |D_0| - 1$ whenever `x 0` is adjacent to another element
of `X`. -/
theorem murtageNumber_le_of_isDomPartition [Fintype V] {G : SimpleGraph V} {k : ℕ} (h0 : 0 < k)
    {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V} (hP : IsDomPartition G X x D) :
    murtageNumber G ≤ (D ⟨0, h0⟩).card ∧
      ((∃ j ≠ ⟨0, h0⟩, G.Adj (x ⟨0, h0⟩) (x j)) → murtageNumber G ≤ (D ⟨0, h0⟩).card - 1) := by
  by_cases hγ1 : G.dominationNumber ≤ 1
  · simp [murtageNumber_of_dominationNumber_le_one hγ1]
  · have hle_epn := murtageNumber_le_card_extPrivateNeighborFinset_of_mem hP.1 (by omega)
      (hP.apply_mem ⟨0, h0⟩)
    have hD0 := hP.one_add_card_extPrivateNeighborFinset_le ⟨0, h0⟩
    refine ⟨hle_epn.1.trans hD0, fun ⟨j, hjne, hadj⟩ ↦ ?_⟩
    have h2 := hle_epn.2 ⟨x j, hP.apply_mem j, hP.2.2.1.ne hjne, hadj⟩
    omega

/-- Universal upper bound $m(G) \le \theta(G)$ for every finite graph. -/
theorem murtageNumber_le_murtageTheta [Fintype V] (G : SimpleGraph V) :
    murtageNumber G ≤ murtageTheta G := by
  by_cases h1 : G.dominationNumber ≤ 1
  · simp [murtageNumber_of_dominationNumber_le_one h1]
  · have : Nonempty V := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have := G.dominationNumber_of_isEmpty; omega
    obtain ⟨h0, _, _, _, hM, hθ⟩ := exists_isDomPartition_card_eq_murtageTheta G
    exact (murtageNumber_le_of_isDomPartition h0 hM.1).1.trans_eq hθ

/-- Whenever some primary-optimal domination partition (`|D 0| = θ(G)`) has `x 0` adjacent to
another vertex of `X`, $m(G) \le \theta(G) - 1$. -/
theorem murtageNumber_le_murtageTheta_sub_one_of_adj [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h0 : 0 < k) {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V}
    (hP : IsDomPartition G X x D) (hθ : (D ⟨0, h0⟩).card = murtageTheta G)
    (hadj : ∃ j ≠ ⟨0, h0⟩, G.Adj (x ⟨0, h0⟩) (x j)) :
    murtageNumber G ≤ murtageTheta G - 1 :=
  hθ ▸ (murtageNumber_le_of_isDomPartition h0 hP).2 hadj

/-- Bounds and equality criterion between $m(G)$ and $\theta(G)$ when $m(G)$ is realized by a
$(\gamma(G) - 1)$-subset `X.erase v` of some $\gamma$-set `X`: then
$\theta(G) - 1 \le m(G) \le \theta(G)$, and if `v` has no neighbor in `X \ {v}` then
$m(G) = \theta(G)$. -/
theorem murtageNumber_eq_murtageTheta_or_sub_one_of_subset_minDominatingSet [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {X : Finset V} (hX : G.IsMinDominatingSet X) {v : V}
    (hv : v ∈ X)
    (hopt : (Finset.univ \ G.finsetClosedNeighborFinset (X.erase v)).card = murtageNumber G) :
    (murtageTheta G - 1 ≤ murtageNumber G ∧ murtageNumber G ≤ murtageTheta G) ∧
      ((∀ y ∈ X, y ≠ v → ¬ G.Adj v y) → murtageNumber G = murtageTheta G) := by
  have hθle := murtageTheta_le_one_add_card_extPrivateNeighborFinset hX hv
  have hmle := murtageNumber_le_murtageTheta G
  have hchar := sdiff_closedNeighborFinset_erase_eq hX hv
  have hnot_epn : v ∉ G.extPrivateNeighborFinset v X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hv
  refine ⟨⟨?_, hmle⟩, fun hiso ↦ ?_⟩
  · by_cases hex : ∃ y ∈ X.erase v, G.Adj v y
    · rw [hchar.1 hex] at hopt; omega
    · rw [hchar.2 hex, Finset.card_insert_of_notMem hnot_epn] at hopt
      omega
  · have hnot : ¬ ∃ y ∈ X.erase v, G.Adj v y := fun ⟨y, hy, hadj⟩ ↦
      hiso y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1 hadj
    rw [hchar.2 hnot, Finset.card_insert_of_notMem hnot_epn] at hopt
    omega

/-- Sharp two-branch equivalence between $m(G)$ and $\theta(G)$ for a primary-optimal domination
partition `(x, D)` (`|D 0| = θ(G)`) whose `(γ(G) - 1)`-subset `(X : Set V) \ {x 0}` realizes
$m(G)$: $m(G) = \theta(G)$ iff `x 0` has no neighbor in `X`, and $m(G) = \theta(G) - 1$ iff `x 0`
is adjacent to some vertex of `X`. -/
theorem murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (h0 : 0 < k) {X : Finset V} {x : Fin k → V}
    {D : Fin k → Finset V} (hP : IsDomPartition G X x D)
    (hθ : (D ⟨0, h0⟩).card = murtageTheta G)
    (hopt : (G.setClosedNeighborSet ((X : Set V) \ {x ⟨0, h0⟩}))ᶜ.ncard = murtageNumber G) :
    (murtageNumber G = murtageTheta G ↔ ∀ y ∈ X, ¬ G.Adj (x ⟨0, h0⟩) y) ∧
      (murtageNumber G = murtageTheta G - 1 ↔ ∃ y ∈ X, G.Adj (x ⟨0, h0⟩) y) := by
  classical
  have : Nonempty V := ⟨x ⟨0, h0⟩⟩
  have hθ_pos : 1 ≤ murtageTheta G := one_le_murtageTheta G
  have hM : IsMinFirstDomPartition G X x D :=
    ⟨hP, fun h0' _ _ hP' ↦ hθ.trans_le (murtageTheta_le_of_isDomPartition h0' hP')⟩
  have hD0_eq : (D ⟨0, h0⟩).card = 1 + (G.extPrivateNeighborFinset (x ⟨0, h0⟩) X).card :=
    ((isMinFirstDomPartition_iff h0).mp hM).2.1
  have hv0 : x ⟨0, h0⟩ ∈ X := hP.apply_mem ⟨0, h0⟩
  have hnot0 : x ⟨0, h0⟩ ∉ G.extPrivateNeighborFinset (x ⟨0, h0⟩) X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hv0
  have hadj_iff :
      (∃ y ∈ X, G.Adj (x ⟨0, h0⟩) y) ↔ ∃ y ∈ X.erase (x ⟨0, h0⟩), G.Adj (x ⟨0, h0⟩) y :=
    ⟨fun ⟨y, hyX, hadj⟩ ↦ ⟨y, Finset.mem_erase.mpr ⟨hadj.ne.symm, hyX⟩, hadj⟩,
      fun ⟨y, hyEr, hadj⟩ ↦ ⟨y, Finset.mem_of_mem_erase hyEr, hadj⟩⟩
  rw [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff] at hopt
  have hchar := sdiff_closedNeighborFinset_erase_eq hP.1 hv0
  by_cases hex : ∃ y ∈ X, G.Adj (x ⟨0, h0⟩) y
  · have hm_eq : murtageNumber G = murtageTheta G - 1 := by
      rw [hchar.1 (hadj_iff.mp hex)] at hopt; omega
    refine ⟨⟨fun hm ↦ by omega, fun hall ↦ ?_⟩, ⟨fun _ ↦ hex, fun _ ↦ hm_eq⟩⟩
    obtain ⟨y, hyX, hadj⟩ := hex
    exact absurd hadj (hall y hyX)
  · have hm_eq : murtageNumber G = murtageTheta G := by
      rw [hchar.2 (mt hadj_iff.mpr hex), Finset.card_insert_of_notMem hnot0] at hopt
      omega
    have hall : ∀ y ∈ X, ¬ G.Adj (x ⟨0, h0⟩) y := fun y hyX hadj ↦ hex ⟨y, hyX, hadj⟩
    exact ⟨⟨fun _ ↦ hall, fun _ ↦ hm_eq⟩, ⟨fun hm ↦ by omega, fun h ↦ absurd h hex⟩⟩

/-- Sharp two-branch equivalence between $m(G)$ and $\theta(G)$ for a compact $\gamma$-partition
`(x, D)` of `X` whose `(γ(G) - 1)`-subset `(X : Set V) \ {x 0}` realizes $m(G)$. -/
theorem murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (h0 : 0 < k) {X : Finset V} {x : Fin k → V}
    {D : Fin k → Finset V} (hC : IsCompactGammaPartition G X x D)
    (hopt : (G.setClosedNeighborSet ((X : Set V) \ {x ⟨0, h0⟩}))ᶜ.ncard = murtageNumber G) :
    (murtageNumber G = murtageTheta G ↔ ∀ y ∈ X, ¬ G.Adj (x ⟨0, h0⟩) y) ∧
      (murtageNumber G = murtageTheta G - 1 ↔ ∃ y ∈ X, G.Adj (x ⟨0, h0⟩) y) := by
  obtain ⟨_, _, hP, hθ, _⟩ := hC
  exact murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta h0 hP hθ hopt

end MurtageThetaBounds

end Papers.arxiv_1410_8328
