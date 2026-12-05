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
public import Papers.arxiv_1410_8328.JacoGammaSets
public import Papers.arxiv_1410_8328.MurtageTrees

/-!
# Murtage Number, $d_{om}$-Sequences, and Compact $\gamma$-Sets of Jaco Graphs $J_n(1)$

This module formalizes Subsection 2.4 of Johan Kok and Susanth C, *"Contemplating some invariants
of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1`
(`main.tex`, lines 138–151), establishing the sharp universal bounds
$0 \le m(J_n(1)) \le 3$, the exact murtage numbers, $d_{om}$-sequences, and exact compact
$\gamma$-set classifications for $1 \le n \le 13$, together with a non-tree Jaco spanning-tree
witness preserving $(\Delta, \gamma, m)$ on $J_6(1)$.

## Main declarations

- **Universal murtage bounds, small-$n$ values, and sharpness on $J_n(1)$**:
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_zero`,
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_eq_zero_iff`,
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_le_three`,
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_bounds`,
  `Papers.«arxiv-1410.8328».murtageNumber_of_dominationNumber_eq_two`,
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_one` through
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_thirteen`,
  `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_sharp`.
- **$d_{om}$-sequences, exact compact $\gamma$-sets, and spanning-tree witness**:
  `Papers.«arxiv-1410.8328».IsDomSequence.sum_eq_card`,
  `Papers.«arxiv-1410.8328».isDomSequence_iff_eq_of_dominationNumber_eq_two`,
  `Papers.«arxiv-1410.8328».isDomSequence_pair_of_epn_le`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_of_epn_eq_murtageNumber`,
  `Papers.«arxiv-1410.8328».jacoGraph_four_five_dom_compact`,
  `Papers.«arxiv-1410.8328».jacoGraph_six_seven_eight_dom_compact`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_six_iff`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_seven_iff`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_eight_iff`,
  `Papers.«arxiv-1410.8328».isDomSequence_jacoGraph_eight_one_four_iff`,
  `Papers.«arxiv-1410.8328».jacoGraph_nine_ten_eleven_dom_compact`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_nine_iff`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_ten_iff`,
  `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_eleven_iff`,
  `Papers.«arxiv-1410.8328».jacoGraph_twelve_thirteen_dom_compact`,
  `Papers.«arxiv-1410.8328».jacoGraph_six_spanningTree_witness`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.4, lines 138–144 (nonnegativity $m(J_n(1)) \ge 0$ and exact values,
    $d_{om}$-sequences, and compact $\gamma$-sets for $J_1(1)\dots J_{13}(1)$):
    `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_one` through
    `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_thirteen`,
    `Papers.«arxiv-1410.8328».jacoGraph_four_five_dom_compact`,
    `Papers.«arxiv-1410.8328».jacoGraph_six_seven_eight_dom_compact`,
    `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_six_iff` through
    `Papers.«arxiv-1410.8328».isCompactGammaSet_jacoGraph_eleven_iff`,
    `Papers.«arxiv-1410.8328».isDomSequence_jacoGraph_eight_one_four_iff`,
    `Papers.«arxiv-1410.8328».jacoGraph_nine_ten_eleven_dom_compact`,
    `Papers.«arxiv-1410.8328».jacoGraph_twelve_thirteen_dom_compact`.
  - Subsection 2.4, Theorem 2.7, lines 145–151 ($0 \le m(J_n(1)) \le 3$ and sharpness):
    `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_le_three`,
    `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_bounds`,
    `Papers.«arxiv-1410.8328».murtageNumber_jacoGraph_sharp`.
  - Subsection 2.3, Theorem 2.6 instantiated on $J_6(1)$ (lines 126–134):
    `Papers.«arxiv-1410.8328».jacoGraph_six_spanningTree_witness`.

## Formalization notes

Two statement discrepancies in Subsection 2.4 of `arXiv:1410.8328v1` are witnessed and repaired
in the scope of this module:

- **Second block size on $J_4(1)$ and $J_5(1)$ (`main.tex`, line 140)**: Because the blocks of a
  domination partition cover $V(G)$ (`Papers.«arxiv-1410.8328».IsDomSequence.sum_eq_card`), the
  compact $\gamma$-set $\{v_1, v_3\}$ has $d_{om}$-sequences $(1, 3)$ on $J_4(1)$ (matching
  line 96) and $(1, 4)$ on $J_5(1)$ rather than $(1, 2)$ and $(1, 3)$
  (`Papers.«arxiv-1410.8328».jacoGraph_four_five_dom_compact`).
- **Compact $\gamma$-set of $J_{12}(1)$ and $J_{13}(1)$ (`main.tex`, line 144)**: While
  $\{v_1, v_3, v_8\}$ achieves the primary minimum $|D_1| = 1$ and $d_{om}$-sequences $(1, 3, 8)$
  and $(1, 3, 9)$ (and $m(J_{12}(1)) = m(J_{13}(1)) = 1$ holds), the $\gamma$-set
  $\{v_2, v_4, v_8\}$ not containing $v_1$ also achieves $|D_1| = 1$ at $v_4$ with smaller
  distance sum $d(v_4, v_2) + d(v_4, v_8) = 2 + 2 = 4 < 6 = d(v_1, v_3) + d(v_1, v_8)$
  (`Papers.«arxiv-1410.8328».jacoGraph_twelve_thirteen_dom_compact`).
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. Universal Murtage Bounds, Small-$n$ Values, and Sharpness -/

/-- `jacoGraph 0` has murtage number `0`. -/
theorem murtageNumber_jacoGraph_zero : murtageNumber (jacoGraph 0) = 0 :=
  murtageNumber_of_isEmpty _

/-- For `1 ≤ n`, `murtageNumber (jacoGraph n) = 0` if and only if `n ∈ {1, 2, 3}`. -/
theorem murtageNumber_jacoGraph_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    murtageNumber (jacoGraph n) = 0 ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [murtageNumber_eq_zero_iff, dominationNumber_jacoGraph_eq_one_iff]

/-- The murtage number of `jacoGraph 1` is `0`. -/
@[simp]
theorem murtageNumber_jacoGraph_one : murtageNumber (jacoGraph 1) = 0 :=
  (murtageNumber_jacoGraph_eq_zero_iff le_rfl).mpr (.inl rfl)

/-- The murtage number of `jacoGraph 2` is `0`. -/
@[simp]
theorem murtageNumber_jacoGraph_two : murtageNumber (jacoGraph 2) = 0 :=
  (murtageNumber_jacoGraph_eq_zero_iff (by decide)).mpr (.inr (.inl rfl))

/-- The murtage number of `jacoGraph 3` is `0`. -/
@[simp]
theorem murtageNumber_jacoGraph_three : murtageNumber (jacoGraph 3) = 0 :=
  (murtageNumber_jacoGraph_eq_zero_iff (by decide)).mpr (.inr (.inr rfl))

/-- Universal upper bound on the murtage number of every finite Jaco graph:
for every `n : ℕ`, `murtageNumber (jacoGraph n) ≤ 3`. -/
theorem murtageNumber_jacoGraph_le_three (n : ℕ) : murtageNumber (jacoGraph n) ≤ 3 := by
  by_cases hn : 4 ≤ n
  · have hγ : 2 ≤ (jacoGraph n).dominationNumber := two_le_dominationNumber_jacoGraph hn
    have hm1 : 1 ≤ murtageNumber (jacoGraph n) := (one_le_murtageNumber_iff _).mpr hγ
    rw [murtageNumber_eq_domMinusStability hm1]
    let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    have hiso : (jacoGraph n).induce (S : Set (Fin n))ᶜ ≃g
        (jacoGraph n).induce {x : Fin n | 3 ≤ x.val} :=
      { toEquiv := Equiv.subtypeEquivRight fun x ↦ by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff, Set.mem_ofPred_eq, S]
          omega
        map_rel_iff' := Iff.rfl }
    have hlt : ((jacoGraph n).induce (S : Set (Fin n))ᶜ).dominationNumber <
        (jacoGraph n).dominationNumber := by
      rw [hiso.dominationNumber_eq]
      exact dominationNumber_induce_three_le_jacoGraph_lt hn
    exact (domMinusStability_le_of_lt hlt).trans_eq hScard
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (murtageNumber_jacoGraph_zero).le.trans (by decide)
    · simp
    · simp
    · simp

/-- Combined lower and upper bounds $0 \le m(J_n(1)) \le 3$ for every `n : ℕ`. -/
theorem murtageNumber_jacoGraph_bounds (n : ℕ) :
    0 ≤ murtageNumber (jacoGraph n) ∧ murtageNumber (jacoGraph n) ≤ 3 :=
  ⟨Nat.zero_le _, murtageNumber_jacoGraph_le_three n⟩

private lemma card_sdiff_closedNeighborFinset_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (Finset.univ \ G.finsetClosedNeighborFinset {x}).card =
      Fintype.card V - (G.degree x + 1) := by
  have heq : G.finsetClosedNeighborFinset {x} = insert x (G.neighborFinset x) := by
    ext u
    simp [mem_neighborFinset]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, heq,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    G.card_neighborFinset_eq_degree]

/-- For any finite graph `G` with domination number `2`, the murtage number equals
`|V| - 1 - Δ(G)`: if `x₀` achieves maximum degree `d` (`∀ x, G.degree x ≤ d`), then
`murtageNumber G = |V| - (d + 1)`. -/
theorem murtageNumber_of_dominationNumber_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hγ : G.dominationNumber = 2) {x₀ : V} {d : ℕ}
    (hx₀ : G.degree x₀ = d) (hmax : ∀ x : V, G.degree x ≤ d) :
    murtageNumber G = Fintype.card V - (d + 1) := by
  classical
  refine le_antisymm ?_ ?_
  · have hle := murtageNumber_le_card_sdiff_closedNeighborFinset (G := G)
      (Finset.singleton_nonempty x₀) (by simp [hγ])
    rwa [card_sdiff_closedNeighborFinset_singleton, hx₀] at hle
  · obtain ⟨S, hScard, hSeq⟩ :=
      exists_finset_card_sub_one_uncovered_eq_murtageNumber (G := G) (by omega)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    rw [← hSeq, card_sdiff_closedNeighborFinset_singleton]
    have := hmax x
    omega

private lemma degree_jacoGraph_val {n : ℕ} (x : Fin n) :
    (jacoGraph n).degree x =
      min (x.val + 1) (n - (x.val + 1) + jacoInDegree (x.val + 1)) := by
  rw [degree_jacoGraph, inDegree_jacoDigraph]

/-- The murtage number of `jacoGraph 4` is `1`. -/
@[simp]
theorem murtageNumber_jacoGraph_four : murtageNumber (jacoGraph 4) = 1 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_four (x₀ := 1) (d := 2)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 5` is `1`. -/
@[simp]
theorem murtageNumber_jacoGraph_five : murtageNumber (jacoGraph 5) = 1 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_five (x₀ := 2) (d := 3)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 6` is `2`. -/
@[simp]
theorem murtageNumber_jacoGraph_six : murtageNumber (jacoGraph 6) = 2 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_six (x₀ := 2) (d := 3)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 7` is `2`. -/
@[simp]
theorem murtageNumber_jacoGraph_seven : murtageNumber (jacoGraph 7) = 2 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_seven (x₀ := 3) (d := 4)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 8` is `2`. -/
@[simp]
theorem murtageNumber_jacoGraph_eight : murtageNumber (jacoGraph 8) = 2 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_eight (x₀ := 4) (d := 5)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 9` is `3`. -/
@[simp]
theorem murtageNumber_jacoGraph_nine : murtageNumber (jacoGraph 9) = 3 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_nine (x₀ := 4) (d := 5)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 10` is `3`. -/
@[simp]
theorem murtageNumber_jacoGraph_ten : murtageNumber (jacoGraph 10) = 3 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_ten (x₀ := 5) (d := 6)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- The murtage number of `jacoGraph 11` is `3`. -/
@[simp]
theorem murtageNumber_jacoGraph_eleven : murtageNumber (jacoGraph 11) = 3 :=
  murtageNumber_of_dominationNumber_eq_two dominationNumber_jacoGraph_eleven (x₀ := 6) (d := 7)
    (by rw [degree_jacoGraph_val]; simp)
    (fun x ↦ by fin_cases x <;> (rw [degree_jacoGraph_val]; simp))

/-- Arithmetic adjacency criterion on `jacoGraph n` in terms of `jacoInDegree` and `jacoReach`. -/
theorem jacoGraph_adj_nat {n : ℕ} {x y : Fin n} :
    (jacoGraph n).Adj x y ↔
      x ≠ y ∧ ((x.val + 1) - jacoInDegree (x.val + 1) ≤ y.val + 1 ∧
        y.val + 1 ≤ jacoReach (x.val + 1)) := by
  have hmem := mem_closedNeighborSet_jacoGraph_iff_nat (n := n) (x := x) (y := y)
  rw [mem_closedNeighborSet] at hmem
  refine ⟨fun hadj ↦ ⟨hadj.ne, hmem.mp (.inr hadj)⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  exact (hmem.mpr h).resolve_left hne.symm

private lemma murtageNumber_jacoGraph_twelve_thirteen_aux {n : ℕ} (hn12 : 12 ≤ n) (hn13 : n ≤ 13)
    (hγ : (jacoGraph n).dominationNumber = 3) : murtageNumber (jacoGraph n) = 1 := by
  refine le_antisymm ?_ ((one_le_murtageNumber_iff _).mpr (by omega))
  let S : Finset (Fin n) := {⟨2, by omega⟩, ⟨7, by omega⟩}
  have hScard : S.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  have hsub : Finset.univ \ (jacoGraph n).finsetClosedNeighborFinset S ⊆ {⟨0, by omega⟩} := by
    intro u hu
    have hnot : u ∉ (jacoGraph n).finsetClosedNeighborFinset S := (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_singleton]
    by_contra hu0
    have hu1 : 1 ≤ u.val := by have := Fin.ext_iff.not.mp hu0; dsimp at this; omega
    apply hnot
    rw [mem_finsetClosedNeighborFinset]
    by_cases hu4 : u.val ≤ 4
    · by_cases hu2 : u = ⟨2, by omega⟩
      · exact .inl (by simp [S, hu2])
      · refine .inr ⟨⟨2, by omega⟩, by simp [S], ?_⟩
        have hmem : u ∈ (jacoGraph n).closedNeighborSet ⟨2, by omega⟩ := by
          rw [mem_closedNeighborSet_jacoGraph_iff_nat]
          change (2 + 1) - jacoInDegree (2 + 1) ≤ u.val + 1 ∧ u.val + 1 ≤ jacoReach (2 + 1)
          simp; omega
        exact ((mem_closedNeighborSet _ _ _).mp hmem).resolve_left hu2
    · by_cases hu7 : u = ⟨7, by omega⟩
      · exact .inl (by simp [S, hu7])
      · refine .inr ⟨⟨7, by omega⟩, by simp [S], ?_⟩
        have hmem : u ∈ (jacoGraph n).closedNeighborSet ⟨7, by omega⟩ := by
          rw [mem_closedNeighborSet_jacoGraph_iff_nat]
          change (7 + 1) - jacoInDegree (7 + 1) ≤ u.val + 1 ∧ u.val + 1 ≤ jacoReach (7 + 1)
          simp; omega
        exact ((mem_closedNeighborSet _ _ _).mp hmem).resolve_left hu7
  have hle := murtageNumber_le_card_sdiff_closedNeighborFinset (G := jacoGraph n)
    (Finset.card_pos.mp (by omega : 0 < S.card)) (by omega)
  exact hle.trans ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _))

/-- The murtage number of `jacoGraph 12` is `1`. -/
@[simp]
theorem murtageNumber_jacoGraph_twelve : murtageNumber (jacoGraph 12) = 1 :=
  murtageNumber_jacoGraph_twelve_thirteen_aux le_rfl (by decide) dominationNumber_jacoGraph_twelve

/-- The murtage number of `jacoGraph 13` is `1`. -/
@[simp]
theorem murtageNumber_jacoGraph_thirteen : murtageNumber (jacoGraph 13) = 1 :=
  murtageNumber_jacoGraph_twelve_thirteen_aux (by decide) le_rfl
    dominationNumber_jacoGraph_thirteen

/-- Sharpness of the bounds $0 \le m(J_n(1)) \le 3$: every integer `k ∈ {0, 1, 2, 3}` is attained
as `murtageNumber (jacoGraph n)` for some positive `n ≥ 1`. -/
theorem murtageNumber_jacoGraph_sharp :
    ∀ k ≤ 3, ∃ n ≥ 1, murtageNumber (jacoGraph n) = k := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨1, le_rfl, murtageNumber_jacoGraph_one⟩
  · exact ⟨4, by decide, murtageNumber_jacoGraph_four⟩
  · exact ⟨6, by decide, murtageNumber_jacoGraph_six⟩
  · exact ⟨9, by decide, murtageNumber_jacoGraph_nine⟩

/-! ### 2. $d_{om}$-Sequences and Compact $\gamma$-Sets for $J_4(1)\dots J_{13}(1)$ -/

/-- The entries of any $d_{om}$-sequence of `G` sum to `Fintype.card V`. -/
theorem IsDomSequence.sum_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {s : List ℕ} (hs : IsDomSequence G X s) : s.sum = Fintype.card V := by
  obtain ⟨k, x, D, hM, rfl⟩ := (isDomSequence_def _ _ _).mp hs
  rw [List.sum_ofFn]
  exact ((isMinFirstDomPartition_def _ _ _ _).mp hM).1.sum_card_eq

/-- On any finite graph with domination number `2`, every $\gamma$-set has a unique
$d_{om}$-sequence: if `IsDomSequence G X [a, b]` holds, then
`IsDomSequence G X s ↔ s = [a, b]`. -/
theorem isDomSequence_iff_eq_of_dominationNumber_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hγ : G.dominationNumber = 2) {X : Finset V} {a b : ℕ}
    (hab : IsDomSequence G X [a, b]) (s : List ℕ) :
    IsDomSequence G X s ↔ s = [a, b] := by
  refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ hab⟩
  obtain ⟨k, x, D, hM, rfl⟩ := (isDomSequence_def _ _ _).mp hs
  obtain ⟨k', x', D', hM', heq'⟩ := (isDomSequence_def _ _ _).mp hab
  obtain ⟨hP, hmin⟩ := (isMinFirstDomPartition_def _ _ _ _).mp hM
  obtain ⟨hP', hmin'⟩ := (isMinFirstDomPartition_def _ _ _ _).mp hM'
  have hk : k = 2 := ((isDomPartition_def _ _ _ _).mp hP).2.1.trans hγ
  have hk' : k' = 2 := ((isDomPartition_def _ _ _ _).mp hP').2.1.trans hγ
  subst hk; subst hk'
  simp only [List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero, List.cons.injEq,
    and_true] at heq' ⊢
  have h0_le : (D 0).card ≤ (D' 0).card := hmin (by decide) x' D' hP'
  have h0_ge : (D' 0).card ≤ (D 0).card := hmin' (by decide) x D hP
  have hsum : (D 0).card + (D 1).card = Fintype.card V := by
    simpa [Fin.sum_univ_two] using hP.sum_card_eq
  have hsum' : (D' 0).card + (D' 1).card = Fintype.card V := by
    simpa [Fin.sum_univ_two] using hP'.sum_card_eq
  omega

/-- On a finite graph with domination number `2`, if `{a, b}` (`a ≠ b`) is a $\gamma$-set with
`|epn(a, {a, b})| ≤ |epn(b, {a, b})|` and `d₁ = 1 + |epn(a, {a, b})|`, then
`[d₁, |V| - d₁]` is a $d_{om}$-sequence of `{a, b}`. -/
theorem isDomSequence_pair_of_epn_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hγ : G.dominationNumber = 2) {a b : V} (hX : G.IsMinDominatingSet {a, b})
    (hle : (G.extPrivateNeighborFinset a {a, b}).card ≤
      (G.extPrivateNeighborFinset b {a, b}).card) :
    IsDomSequence G {a, b}
      [1 + (G.extPrivateNeighborFinset a {a, b}).card,
        Fintype.card V - (1 + (G.extPrivateNeighborFinset a {a, b}).card)] := by
  have ha : a ∈ ({a, b} : Finset V) := Finset.mem_insert_self a {b}
  have hmin : ∀ y ∈ ({a, b} : Finset V),
      (G.extPrivateNeighborFinset a {a, b}).card ≤ (G.extPrivateNeighborFinset y {a, b}).card := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyb
    · exact le_rfl
    · exact (Finset.mem_singleton.mp hyb) ▸ hle
  obtain ⟨h0, x, D, hP, hx0, hD0⟩ :=
    exists_isDomPartition_of_min_extPrivateNeighborFinset hX ha hmin
  have hnot_a : a ∉ G.extPrivateNeighborFinset a {a, b} :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) ha
  have hcard0 : (D ⟨0, h0⟩).card = 1 + (G.extPrivateNeighborFinset a {a, b}).card := by
    rw [hD0, Finset.card_insert_of_notMem hnot_a, Nat.add_comm]
  have hM : IsMinFirstDomPartition G {a, b} x D :=
    (isMinFirstDomPartition_iff h0).mpr ⟨hP, hx0 ▸ hcard0, hx0 ▸ hmin⟩
  have hsum := hP.sum_card_eq
  let e : Fin 2 ≃ Fin G.dominationNumber := finCongr hγ.symm
  let x' : Fin 2 → V := x ∘ e
  let D' : Fin 2 → Finset V := D ∘ e
  have he0 : e 0 = ⟨0, h0⟩ := by ext; rfl
  have hD'0 : (D' 0).card = 1 + (G.extPrivateNeighborFinset a {a, b}).card := by
    change (D (e 0)).card = _; rw [he0, hcard0]
  have hD'1 : (D' 1).card =
      Fintype.card V - (1 + (G.extPrivateNeighborFinset a {a, b}).card) := by
    have hsum' : (D' 0).card + (D' 1).card = Fintype.card V := by
      rw [← Fin.sum_univ_two (fun i ↦ (D' i).card), ← hsum]
      exact Equiv.sum_comp e (fun i ↦ (D i).card)
    omega
  have hP_def := (isDomPartition_def _ _ _ _).mp hP
  have hP' : IsDomPartition G {a, b} x' D' := by
    rw [isDomPartition_def]
    refine ⟨hP_def.1, hγ.symm, hP_def.2.2.1.comp e.injective, fun y ↦ ?_,
      fun i ↦ hP_def.2.2.2.2.1 (e i),
      fun i u hu hne ↦ hP_def.2.2.2.2.2.1 (e i) u hu hne,
      fun i j hij ↦ hP_def.2.2.2.2.2.2.1 (e i) (e j) (e.injective.ne hij),
      fun u ↦ let ⟨i, hi⟩ := hP_def.2.2.2.2.2.2.2.1 u; ⟨e.symm i, by simp [D', hi]⟩,
      fun i j hij ↦ hP_def.2.2.2.2.2.2.2.2 (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))⟩
    rw [hP_def.2.2.2.1 y]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simp [x', hi]⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
  have hM' : IsMinFirstDomPartition G {a, b} x' D' := by
    rw [isMinFirstDomPartition_def]
    refine ⟨hP', fun h0' x'' D'' hP'' ↦ ?_⟩
    have hD'0' : (D' ⟨0, h0'⟩).card = 1 + (G.extPrivateNeighborFinset a {a, b}).card := hD'0
    exact hD'0'.trans_le ((Nat.add_le_add_left (hmin _ (hP''.apply_mem ⟨0, h0'⟩)) 1).trans
      (hP''.one_add_card_extPrivateNeighborFinset_le ⟨0, h0'⟩))
  rw [isDomSequence_def]
  refine ⟨2, x', D', hM', ?_⟩
  simp [List.ofFn_succ, hD'0, hD'1]

/-- Sufficient criterion for compactness when $m(G) \ge 1$ matches $1 + |\mathrm{epn}_G(y_0, X)|$:
then $\theta(G) = m(G)$, every primary-optimal partition has its first vertex non-adjacent to all
other vertices of its $\gamma$-set (hence at distance $\ge 2$), so `dist y₀ y ≤ 2` for all
`y ∈ X \ {y₀}` guarantees `IsCompactGammaSet G X`. -/
theorem isCompactGammaSet_of_epn_eq_murtageNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hm : 1 ≤ murtageNumber G)
    {X : Finset V} (hX : G.IsMinDominatingSet X) {y₀ : V} (hy₀ : y₀ ∈ X)
    (hepn : 1 + (G.extPrivateNeighborFinset y₀ X).card = murtageNumber G)
    (hdist : ∀ y ∈ X, y ≠ y₀ → G.dist y₀ y ≤ 2) :
    murtageTheta G = murtageNumber G ∧ IsCompactGammaSet G X := by
  classical
  have hθ : murtageTheta G = murtageNumber G := le_antisymm
    ((murtageTheta_le_one_add_card_extPrivateNeighborFinset hX hy₀).trans_eq hepn)
    (murtageNumber_le_murtageTheta G)
  refine ⟨hθ, ?_⟩
  have hmin : ∀ y ∈ X,
      (G.extPrivateNeighborFinset y₀ X).card ≤ (G.extPrivateNeighborFinset y X).card :=
    fun y hy ↦ by
      have := murtageTheta_le_one_add_card_extPrivateNeighborFinset hX hy
      omega
  obtain ⟨h0, x, D, hP, hx0, hD0⟩ :=
    exists_isDomPartition_of_min_extPrivateNeighborFinset hX hy₀ hmin
  have hnot_y₀ : y₀ ∉ G.extPrivateNeighborFinset y₀ X :=
    Finset.disjoint_right.mp (G.extPrivateNeighborFinset_disjoint_self _ _) hy₀
  have hD0_θ : (D ⟨0, h0⟩).card = murtageTheta G := by
    rw [hD0, Finset.card_insert_of_notMem hnot_y₀, Nat.add_comm, hepn, hθ]
  have hP_inj := ((isDomPartition_def _ _ _ _).mp hP).2.2.1
  rw [isCompactGammaSet_def]
  refine ⟨G.dominationNumber, x, D,
    isCompactGammaPartition_of_forall_dist_le hG h0 hP hD0_θ fun X' x' D' hP' hD'0 i ↦ ?_⟩
  by_cases hi0 : i = ⟨0, h0⟩
  · subst hi0; simp
  · have hxi_ne : x i ≠ y₀ := hx0 ▸ hP_inj.ne hi0
    have hle2 : G.dist (x ⟨0, h0⟩) (x i) ≤ 2 := hx0 ▸ hdist (x i) (hP.apply_mem i) hxi_ne
    have hnadj' : ¬ G.Adj (x' ⟨0, h0⟩) (x' i) := fun hadj ↦ by
      have hsub := murtageNumber_le_murtageTheta_sub_one_of_adj h0 hP' hD'0 ⟨i, hi0, hadj⟩
      omega
    have hgt1 : 1 < G.dist (x' ⟨0, h0⟩) (x' i) := by
      have hne' : x' ⟨0, h0⟩ ≠ x' i := ((isDomPartition_def _ _ _ _).mp hP').2.2.1.ne (Ne.symm hi0)
      have h1lt : (1 : ℕ∞) < G.edist (x' ⟨0, h0⟩) (x' i) := by
        by_contra! hle1
        rcases Order.le_one_iff.mp hle1 with h0e | h1e
        · exact hne' (edist_eq_zero_iff.mp h0e)
        · exact hnadj' (edist_eq_one_iff_adj.mp h1e)
      rw [← (hG (x' ⟨0, h0⟩) (x' i)).coe_dist_eq_edist] at h1lt
      exact_mod_cast h1lt
    omega

private lemma dist_le_two_of_common_neighbor {V : Type*} {G : SimpleGraph V} {u w v : V}
    (huw : G.Adj u w) (hwv : G.Adj w v) : G.dist u v ≤ 2 :=
  (dist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans_eq rfl

private lemma dist_le_three_of_walk {V : Type*} {G : SimpleGraph V} {u a b v : V}
    (h1 : G.Adj u a) (h2 : G.Adj a b) (h3 : G.Adj b v) : G.dist u v ≤ 3 :=
  (dist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))).trans_eq rfl

/-- Compact $\gamma$-set and $d_{om}$-sequence properties on `jacoGraph 4` and `jacoGraph 5`:
`{0, 2}` (1-based $\{v_1, v_3\}$) is a compact $\gamma$-set of both `jacoGraph 4` and
`jacoGraph 5`, with $d_{om}$-sequences `[1, 3]` on `jacoGraph 4` and `[1, 4]` on `jacoGraph 5`
(whereas `[1, 2]` on `jacoGraph 4` and `[1, 3]` on `jacoGraph 5` have block sums strictly less
than `|V|`). -/
theorem jacoGraph_four_five_dom_compact :
    IsCompactGammaSet (jacoGraph 4) {0, 2} ∧
    IsDomSequence (jacoGraph 4) {0, 2} [1, 3] ∧
    ¬ IsDomSequence (jacoGraph 4) {0, 2} [1, 2] ∧
    IsCompactGammaSet (jacoGraph 5) {0, 2} ∧
    IsDomSequence (jacoGraph 5) {0, 2} [1, 4] ∧
    ¬ IsDomSequence (jacoGraph 5) {0, 2} [1, 3] := by
  have hgam4 : (jacoGraph 4).IsMinDominatingSet {0, 2} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_four,
      dominatingSetsOfCard_jacoGraph_four_two]
    decide
  have hgam5 : (jacoGraph 5).IsMinDominatingSet {0, 2} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_five,
      dominatingSetsOfCard_jacoGraph_five_two]
    decide
  have hepn4 : (jacoGraph 4).extPrivateNeighborFinset 0 {0, 2} = ∅ := by
    ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [jacoGraph_adj_nat]
  have hepn5 : (jacoGraph 5).extPrivateNeighborFinset 0 {0, 2} = ∅ := by
    ext u; rw [mem_extPrivateNeighborFinset]; fin_cases u <;> simp [jacoGraph_adj_nat]
  have hd4 : ∀ y ∈ ({0, 2} : Finset (Fin 4)), y ≠ 0 → (jacoGraph 4).dist 0 y ≤ 2 := by
    intro y hy hne
    have hy2 : y = 2 := by fin_cases y <;> simp at hy hne ⊢
    subst hy2
    exact dist_le_two_of_common_neighbor (w := 1)
      (jacoGraph_adj_succ (i := 0) (by decide)) (jacoGraph_adj_succ (i := 1) (by decide))
  have hd5 : ∀ y ∈ ({0, 2} : Finset (Fin 5)), y ≠ 0 → (jacoGraph 5).dist 0 y ≤ 2 := by
    intro y hy hne
    have hy2 : y = 2 := by fin_cases y <;> simp at hy hne ⊢
    subst hy2
    exact dist_le_two_of_common_neighbor (w := 1)
      (jacoGraph_adj_succ (i := 0) (by decide)) (jacoGraph_adj_succ (i := 1) (by decide))
  have hc4 := isCompactGammaSet_of_epn_eq_murtageNumber (jacoGraph_connected (by decide : 0 < 4))
    (by simp) hgam4 (y₀ := 0) (by decide) (by simp [hepn4]) hd4
  have hc5 := isCompactGammaSet_of_epn_eq_murtageNumber (jacoGraph_connected (by decide : 0 < 5))
    (by simp) hgam5 (y₀ := 0) (by decide) (by simp [hepn5]) hd5
  have hs4 : IsDomSequence (jacoGraph 4) {0, 2} [1, 3] := by
    simpa [hepn4] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_four hgam4
      (by simp [hepn4])
  have hs5 : IsDomSequence (jacoGraph 5) {0, 2} [1, 4] := by
    simpa [hepn5] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_five hgam5
      (by simp [hepn5])
  exact ⟨hc4.2, hs4, fun h ↦ by have := h.sum_eq_card; simp at this,
    hc5.2, hs5, fun h ↦ by have := h.sum_eq_card; simp at this⟩

/-- Compact $\gamma$-sets and $d_{om}$-sequences on `jacoGraph 6`, `jacoGraph 7`, and
`jacoGraph 8`: `{1, 3}` and `{1, 4}` (1-based $\{v_2, v_4\}$ and $\{v_2, v_5\}$) are compact
$\gamma$-sets of `jacoGraph 6` (with $d_{om}$-sequence `[2, 4]`) and `jacoGraph 7` (with
$d_{om}$-sequence `[2, 5]`), and `{1, 4}` is a compact $\gamma$-set of `jacoGraph 8` (with
$d_{om}$-sequence `[2, 6]`). -/
theorem jacoGraph_six_seven_eight_dom_compact :
    IsCompactGammaSet (jacoGraph 6) {1, 3} ∧ IsCompactGammaSet (jacoGraph 6) {1, 4} ∧
    IsDomSequence (jacoGraph 6) {1, 3} [2, 4] ∧ IsDomSequence (jacoGraph 6) {1, 4} [2, 4] ∧
    IsCompactGammaSet (jacoGraph 7) {1, 3} ∧ IsCompactGammaSet (jacoGraph 7) {1, 4} ∧
    IsDomSequence (jacoGraph 7) {1, 3} [2, 5] ∧ IsDomSequence (jacoGraph 7) {1, 4} [2, 5] ∧
    IsCompactGammaSet (jacoGraph 8) {1, 4} ∧ IsDomSequence (jacoGraph 8) {1, 4} [2, 6] := by
  have hg6_13 : (jacoGraph 6).IsMinDominatingSet {1, 3} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_six,
      dominatingSetsOfCard_jacoGraph_six_two]; decide
  have hg6_14 : (jacoGraph 6).IsMinDominatingSet {1, 4} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_six,
      dominatingSetsOfCard_jacoGraph_six_two]; decide
  have hg7_13 : (jacoGraph 7).IsMinDominatingSet {1, 3} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_seven,
      dominatingSetsOfCard_jacoGraph_seven_two]; decide
  have hg7_14 : (jacoGraph 7).IsMinDominatingSet {1, 4} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_seven,
      dominatingSetsOfCard_jacoGraph_seven_two]; decide
  have hg8_14 : (jacoGraph 8).IsMinDominatingSet {1, 4} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_eight,
      dominatingSetsOfCard_jacoGraph_eight_two]; decide
  have hepn_one : ∀ {n : ℕ} (hn6 : 6 ≤ n) (b : Fin n),
      ((b.val = 3 ∧ n ≤ 7) ∨ (b.val = 4 ∧ n ≤ 8)) →
      ((jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b}).card = 1 ∧
        1 ≤ ((jacoGraph n).extPrivateNeighborFinset b {⟨1, by omega⟩, b}).card := by
    intro n hn6 b hb
    have hbval : b.val = 3 ∨ b.val = 4 := hb.imp And.left And.left
    have h1 : (jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b} =
        {⟨0, by omega⟩} := by
      ext u
      rw [mem_extPrivateNeighborFinset, Finset.mem_singleton]
      refine ⟨fun ⟨huX, hadj, hpriv⟩ ↦ ?_, ?_⟩
      · rcases (jacoGraph_adj_one_iff (by omega) u).mp hadj with rfl | rfl
        · rfl
        · exfalso
          refine hpriv b (by simp) (Fin.ext_iff.not.mpr (by dsimp; omega)) ?_
          refine jacoGraph_adj_nat.mpr ⟨Fin.ext_iff.not.mpr (by dsimp; omega), ?_⟩
          rcases hbval with hb3 | hb4 <;>
            [simp only [hb3, Nat.reduceAdd, jacoInDegree_four, Nat.reduceSub, jacoReach_four];
             simp only [hb4, Nat.reduceAdd, jacoInDegree_five, Nat.reduceSub, jacoReach_five]] <;>
            decide
      · rintro rfl
        refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
          (jacoGraph_adj_succ (i := 0) (by omega)).symm, fun y hy hne hadj ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyb
        · exact hne rfl
        · rw [Finset.mem_singleton.mp hyb] at hadj
          have h := congrArg Fin.val ((jacoGraph_adj_zero_iff (by omega) b).mp hadj.symm)
          dsimp at h; omega
    refine ⟨by rw [h1]; rfl, Finset.card_pos.mpr ⟨⟨n - 1, by omega⟩, ?_⟩⟩
    rw [mem_extPrivateNeighborFinset]
    refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
      jacoGraph_adj_nat.mpr ⟨Fin.ext_iff.not.mpr (by dsimp; omega), ?_⟩,
      fun y hy hne hadj ↦ ?_⟩
    · change (b.val + 1) - jacoInDegree (b.val + 1) ≤ (n - 1) + 1 ∧
        (n - 1) + 1 ≤ jacoReach (b.val + 1)
      rcases hb with ⟨hb3, hn7⟩ | ⟨hb4, hn8⟩ <;>
        [simp only [hb3, Nat.reduceAdd, jacoInDegree_four, Nat.reduceSub, jacoReach_four];
         simp only [hb4, Nat.reduceAdd, jacoInDegree_five, Nat.reduceSub, jacoReach_five]] <;>
        omega
    · rcases Finset.mem_insert.mp hy with rfl | hyb
      · rcases (jacoGraph_adj_one_iff (by omega) ⟨n - 1, by omega⟩).mp hadj with h | h <;>
          (have hv := congrArg Fin.val h; dsimp at hv; omega)
      · exact hne (Finset.mem_singleton.mp hyb)
  have hd_two : ∀ {n : ℕ} (hn : 6 ≤ n) (b : Fin n), (b.val = 3 ∨ b.val = 4) →
      ∀ y ∈ ({⟨1, by omega⟩, b} : Finset (Fin n)), y ≠ ⟨1, by omega⟩ →
        (jacoGraph n).dist ⟨1, by omega⟩ y ≤ 2 := by
    intro n hn b hb y hy hne
    rcases Finset.mem_insert.mp hy with rfl | hyb
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hyb]
      refine dist_le_two_of_common_neighbor (w := ⟨2, by omega⟩)
        (jacoGraph_adj_succ (i := 1) (by omega)) (jacoGraph_adj_nat.mpr ⟨?_, ?_⟩)
      · exact Fin.ext_iff.not.mpr (by dsimp; omega)
      · change (2 + 1) - jacoInDegree (2 + 1) ≤ b.val + 1 ∧ b.val + 1 ≤ jacoReach (2 + 1)
        simp; omega
  have he6_13 : ((jacoGraph 6).extPrivateNeighborFinset 1 {1, 3}).card = 1 ∧
      1 ≤ ((jacoGraph 6).extPrivateNeighborFinset 3 {1, 3}).card :=
    hepn_one (n := 6) le_rfl 3 (.inl ⟨rfl, by decide⟩)
  have he6_14 : ((jacoGraph 6).extPrivateNeighborFinset 1 {1, 4}).card = 1 ∧
      1 ≤ ((jacoGraph 6).extPrivateNeighborFinset 4 {1, 4}).card :=
    hepn_one (n := 6) le_rfl 4 (.inr ⟨rfl, by decide⟩)
  have he7_13 : ((jacoGraph 7).extPrivateNeighborFinset 1 {1, 3}).card = 1 ∧
      1 ≤ ((jacoGraph 7).extPrivateNeighborFinset 3 {1, 3}).card :=
    hepn_one (n := 7) (by decide) 3 (.inl ⟨rfl, le_rfl⟩)
  have he7_14 : ((jacoGraph 7).extPrivateNeighborFinset 1 {1, 4}).card = 1 ∧
      1 ≤ ((jacoGraph 7).extPrivateNeighborFinset 4 {1, 4}).card :=
    hepn_one (n := 7) (by decide) 4 (.inr ⟨rfl, by decide⟩)
  have he8_14 : ((jacoGraph 8).extPrivateNeighborFinset 1 {1, 4}).card = 1 ∧
      1 ≤ ((jacoGraph 8).extPrivateNeighborFinset 4 {1, 4}).card :=
    hepn_one (n := 8) (by decide) 4 (.inr ⟨rfl, le_rfl⟩)
  have hc6_13 := isCompactGammaSet_of_epn_eq_murtageNumber
    (jacoGraph_connected (by decide : 0 < 6)) (by simp) hg6_13 (y₀ := 1) (by decide)
    (by simp [he6_13.1]) (hd_two le_rfl 3 (.inl rfl))
  have hc6_14 := isCompactGammaSet_of_epn_eq_murtageNumber
    (jacoGraph_connected (by decide : 0 < 6)) (by simp) hg6_14 (y₀ := 1) (by decide)
    (by simp [he6_14.1]) (hd_two le_rfl 4 (.inr rfl))
  have hc7_13 := isCompactGammaSet_of_epn_eq_murtageNumber
    (jacoGraph_connected (by decide : 0 < 7)) (by simp) hg7_13 (y₀ := 1) (by decide)
    (by simp [he7_13.1]) (hd_two (by decide) 3 (.inl rfl))
  have hc7_14 := isCompactGammaSet_of_epn_eq_murtageNumber
    (jacoGraph_connected (by decide : 0 < 7)) (by simp) hg7_14 (y₀ := 1) (by decide)
    (by simp [he7_14.1]) (hd_two (by decide) 4 (.inr rfl))
  have hc8_14 := isCompactGammaSet_of_epn_eq_murtageNumber
    (jacoGraph_connected (by decide : 0 < 8)) (by simp) hg8_14 (y₀ := 1) (by decide)
    (by simp [he8_14.1]) (hd_two (by decide) 4 (.inr rfl))
  refine ⟨hc6_13.2, hc6_14.2, ?_, ?_, hc7_13.2, hc7_14.2, ?_, ?_, hc8_14.2, ?_⟩
  · simpa [he6_13.1] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_six
      hg6_13 (by omega)
  · simpa [he6_14.1] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_six
      hg6_14 (by omega)
  · simpa [he7_13.1] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_seven
      hg7_13 (by omega)
  · simpa [he7_14.1] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_seven
      hg7_14 (by omega)
  · simpa [he8_14.1] using isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_eight
      hg8_14 (by omega)

private lemma three_le_dist_one_five_or_six {n : ℕ} {b : Fin n} (hb : 5 ≤ b.val) :
    3 ≤ (jacoGraph n).dist ⟨1, by have := b.isLt; omega⟩ b := by
  have hn : 6 ≤ n := by have := b.isLt; omega
  have hconn := jacoGraph_connected (show 0 < n by omega)
  have h2lt : (2 : ℕ∞) < (jacoGraph n).edist ⟨1, by omega⟩ b := by
    rw [two_lt_edist_iff]
    refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega), ?_, ?_⟩
    · rw [jacoGraph_adj_one_iff (by omega)]; intro h
      rcases h with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
    · ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1w hbw
      rcases (jacoGraph_adj_one_iff (by omega) w).mp h1w with rfl | rfl
      · have := (jacoGraph_adj_zero_iff (by omega) b).mp hbw.symm
        have hb1 := congrArg Fin.val this; dsimp at hb1; omega
      · have hmem := (jacoGraph_adj_nat.mp hbw.symm).2.2
        change b.val + 1 ≤ jacoReach (2 + 1) at hmem
        simp only [Nat.reduceAdd, jacoReach_three] at hmem
        omega
  rw [← (hconn ⟨1, by omega⟩ b).coe_dist_eq_edist] at h2lt
  have hlt : 2 < (jacoGraph n).dist ⟨1, by omega⟩ b := by exact_mod_cast h2lt
  omega

private lemma three_le_dist_zero_of_three_le {n : ℕ} {b : Fin n} (hb : 3 ≤ b.val) :
    3 ≤ (jacoGraph n).dist ⟨0, by have := b.isLt; omega⟩ b := by
  have hn : 4 ≤ n := by have := b.isLt; omega
  have hconn := jacoGraph_connected (show 0 < n by omega)
  have h2lt : (2 : ℕ∞) < (jacoGraph n).edist ⟨0, by omega⟩ b := by
    rw [two_lt_edist_iff]
    refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega), fun h ↦ ?_, ?_⟩
    · have hb1 := congrArg Fin.val ((jacoGraph_adj_zero_iff (by omega) b).mp h)
      dsimp at hb1; omega
    · ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0w hbw
      have hw1 := (jacoGraph_adj_zero_iff (by omega) w).mp h0w
      subst hw1
      rcases (jacoGraph_adj_one_iff (by omega) b).mp hbw.symm with h | h <;>
        (have hv := congrArg Fin.val h; dsimp at hv; omega)
  rw [← (hconn ⟨0, by omega⟩ b).coe_dist_eq_edist] at h2lt
  have hlt : 2 < (jacoGraph n).dist ⟨0, by omega⟩ b := by exact_mod_cast h2lt
  omega

private lemma not_isCompactGammaSet_pair_of_three_le_dist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hγ : G.dominationNumber = 2) {u₀ v₀ : V} (hne₀ : u₀ ≠ v₀)
    (hc₀ : IsCompactGammaSet G {u₀, v₀}) (hd₀ : G.dist u₀ v₀ ≤ 2)
    {a b : V} (hd : 3 ≤ G.dist a b) :
    ¬ IsCompactGammaSet G {a, b} := by
  intro hc
  obtain ⟨k, x, D, hC⟩ := (isCompactGammaSet_def _ _).mp hc
  obtain ⟨_, h0, hP, _, hmin_dist⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC
  obtain ⟨k₀, x₀, D₀, hC₀⟩ := (isCompactGammaSet_def _ _).mp hc₀
  obtain ⟨_, h0₀, hP₀, hθ₀, _⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC₀
  have hk : k = 2 := ((isDomPartition_def _ _ _ _).mp hP).2.1.trans hγ
  have hk₀ : k₀ = 2 := ((isDomPartition_def _ _ _ _).mp hP₀).2.1.trans hγ
  subst hk; subst hk₀
  have hab : a ≠ b := fun h ↦ by subst h; simp at hd
  have hle : ∑ y ∈ ({a, b} : Finset V), G.dist (x ⟨0, h0⟩) y ≤ 2 := by
    refine (hmin_dist {u₀, v₀} x₀ D₀ hP₀ hθ₀).trans ?_
    rw [Finset.sum_pair hne₀]
    rcases Finset.mem_insert.mp (hP₀.apply_mem ⟨0, h0⟩) with hx0_u | hx0_v
    · rw [hx0_u, dist_self, Nat.zero_add]; exact hd₀
    · rw [Finset.mem_singleton.mp hx0_v, dist_self, Nat.add_zero, dist_comm]; exact hd₀
  rw [Finset.sum_pair hab] at hle
  rcases Finset.mem_insert.mp (hP.apply_mem ⟨0, h0⟩) with hx_a | hx_b
  · rw [hx_a, dist_self, Nat.zero_add] at hle; omega
  · rw [Finset.mem_singleton.mp hx_b, dist_self, Nat.add_zero, dist_comm] at hle; omega

private lemma dist_one_four_le_two {n : ℕ} (hn : 6 ≤ n) :
    (jacoGraph n).dist ⟨1, by omega⟩ ⟨4, by omega⟩ ≤ 2 :=
  dist_le_two_of_common_neighbor (w := ⟨2, by omega⟩)
    (jacoGraph_adj_succ (i := 1) (by omega))
    (jacoGraph_adj_nat.mpr ⟨Fin.ext_iff.not.mpr (by dsimp; omega), by
      change (2 + 1) - jacoInDegree (2 + 1) ≤ 4 + 1 ∧ 4 + 1 ≤ jacoReach (2 + 1)
      simp⟩)

/-- Exact characterization of the compact $\gamma$-sets of `jacoGraph 6`: a vertex subset `X` is a
compact $\gamma$-set if and only if `X = {1, 3}` or `X = {1, 4}`
(1-based $\{v_2, v_4\}$ or $\{v_2, v_5\}$). -/
theorem isCompactGammaSet_jacoGraph_six_iff (X : Finset (Fin 6)) :
    IsCompactGammaSet (jacoGraph 6) X ↔ X = {1, 3} ∨ X = {1, 4} := by
  have hc := jacoGraph_six_seven_eight_dom_compact
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
      hX.isMinDominatingSet)
    rw [dominationNumber_jacoGraph_six, dominatingSetsOfCard_jacoGraph_six_two] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_six
        (by decide) hc.2.1 (dist_one_four_le_two le_rfl)
        (three_le_dist_zero_of_three_le (by decide)))
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_six
        (by decide) hc.2.1 (dist_one_four_le_two le_rfl)
        (three_le_dist_zero_of_three_le (by decide)))
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_six
        (by decide) hc.2.1 (dist_one_four_le_two le_rfl)
        (three_le_dist_one_five_or_six (by decide)))
  · rintro (rfl | rfl)
    · exact hc.1
    · exact hc.2.1

/-- Exact characterization of the compact $\gamma$-sets of `jacoGraph 7`: a vertex subset `X` is a
compact $\gamma$-set if and only if `X = {1, 3}` or `X = {1, 4}`
(1-based $\{v_2, v_4\}$ or $\{v_2, v_5\}$). -/
theorem isCompactGammaSet_jacoGraph_seven_iff (X : Finset (Fin 7)) :
    IsCompactGammaSet (jacoGraph 7) X ↔ X = {1, 3} ∨ X = {1, 4} := by
  have hc := jacoGraph_six_seven_eight_dom_compact
  have hc14 : IsCompactGammaSet (jacoGraph 7) {1, 4} := hc.2.2.2.2.2.1
  have hγ7 := dominationNumber_jacoGraph_seven
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
      hX.isMinDominatingSet)
    rw [hγ7, dominatingSetsOfCard_jacoGraph_seven_two] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist hγ7 (by decide) hc14
        (dist_one_four_le_two (by decide)) (three_le_dist_zero_of_three_le (by decide)))
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist hγ7 (by decide) hc14
        (dist_one_four_le_two (by decide)) (three_le_dist_zero_of_three_le (by decide)))
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist hγ7 (by decide) hc14
        (dist_one_four_le_two (by decide)) (three_le_dist_one_five_or_six (by decide)))
    · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist hγ7 (by decide) hc14
        (dist_one_four_le_two (by decide)) (three_le_dist_one_five_or_six (by decide)))
  · rintro (rfl | rfl)
    · exact hc.2.2.2.2.1
    · exact hc14

/-- Exact characterization of the unique compact $\gamma$-set of `jacoGraph 8`: `X` is a compact
$\gamma$-set if and only if `X = {1, 4}` (1-based $\{v_2, v_5\}$). -/
theorem isCompactGammaSet_jacoGraph_eight_iff (X : Finset (Fin 8)) :
    IsCompactGammaSet (jacoGraph 8) X ↔ X = {1, 4} := by
  have hc14 : IsCompactGammaSet (jacoGraph 8) {1, 4} :=
    jacoGraph_six_seven_eight_dom_compact.2.2.2.2.2.2.2.2.1
  refine ⟨fun hX ↦ ?_, fun h ↦ h ▸ hc14⟩
  have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
    hX.isMinDominatingSet)
  rw [dominationNumber_jacoGraph_eight, dominatingSetsOfCard_jacoGraph_eight_two] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_eight
      (by decide) hc14 (dist_one_four_le_two (by decide))
      (three_le_dist_zero_of_three_le (by decide)))
  · rfl
  · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_eight
      (by decide) hc14 (dist_one_four_le_two (by decide))
      (three_le_dist_one_five_or_six (by decide)))
  · exact absurd hX (not_isCompactGammaSet_pair_of_three_le_dist dominationNumber_jacoGraph_eight
      (by decide) hc14 (dist_one_four_le_two (by decide))
      (three_le_dist_one_five_or_six (by decide)))

/-- Uniqueness of the $d_{om}$-sequence `[2, 6]` of the compact $\gamma$-set `{1, 4}` on
`jacoGraph 8`. -/
theorem isDomSequence_jacoGraph_eight_one_four_iff (s : List ℕ) :
    IsDomSequence (jacoGraph 8) {1, 4} s ↔ s = [2, 6] :=
  isDomSequence_iff_eq_of_dominationNumber_eq_two dominationNumber_jacoGraph_eight
    jacoGraph_six_seven_eight_dom_compact.2.2.2.2.2.2.2.2.2 s

/-- Compact $\gamma$-sets and $d_{om}$-sequences on `jacoGraph 9`, `jacoGraph 10`, and
`jacoGraph 11`: `{1, 5}` and `{1, 6}` (1-based $\{v_2, v_6\}$ and $\{v_2, v_7\}$) are both compact
$\gamma$-sets of `jacoGraph 9` (with $d_{om}$-sequence `[3, 6]`) and `jacoGraph 10` (with
$d_{om}$-sequence `[3, 7]`), and `{1, 6}` is the unique compact $\gamma$-set of `jacoGraph 11`
(with $d_{om}$-sequence `[3, 8]`). -/
theorem jacoGraph_nine_ten_eleven_dom_compact :
    IsCompactGammaSet (jacoGraph 9) {1, 5} ∧ IsCompactGammaSet (jacoGraph 9) {1, 6} ∧
    IsDomSequence (jacoGraph 9) {1, 5} [3, 6] ∧ IsDomSequence (jacoGraph 9) {1, 6} [3, 6] ∧
    IsCompactGammaSet (jacoGraph 10) {1, 5} ∧ IsCompactGammaSet (jacoGraph 10) {1, 6} ∧
    IsDomSequence (jacoGraph 10) {1, 5} [3, 7] ∧ IsDomSequence (jacoGraph 10) {1, 6} [3, 7] ∧
    (∀ X : Finset (Fin 11), IsCompactGammaSet (jacoGraph 11) X ↔ X = {1, 6}) ∧
    IsDomSequence (jacoGraph 11) {1, 6} [3, 8] := by
  have hg9_15 : (jacoGraph 9).IsMinDominatingSet {1, 5} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_nine,
      dominatingSetsOfCard_jacoGraph_nine_two]; decide
  have hg9_16 : (jacoGraph 9).IsMinDominatingSet {1, 6} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_nine,
      dominatingSetsOfCard_jacoGraph_nine_two]; decide
  have hg10_15 : (jacoGraph 10).IsMinDominatingSet {1, 5} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_ten,
      dominatingSetsOfCard_jacoGraph_ten_two]; decide
  have hg10_16 : (jacoGraph 10).IsMinDominatingSet {1, 6} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_ten,
      dominatingSetsOfCard_jacoGraph_ten_two]; decide
  have hg11_16 : (jacoGraph 11).IsMinDominatingSet {1, 6} := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, dominationNumber_jacoGraph_eleven,
      dominatingSetsOfCard_jacoGraph_eleven_two]; decide
  have hepn_two : ∀ {n : ℕ} (hn9 : 9 ≤ n) (hn11 : n ≤ 11) (b : Fin n), (b.val = 5 ∨ b.val = 6) →
      ((jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b}).card = 2 ∧
        2 ≤ ((jacoGraph n).extPrivateNeighborFinset b {⟨1, by omega⟩, b}).card := by
    intro n hn9 hn11 b hb
    have h1 : (jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b} =
        {⟨0, by omega⟩, ⟨2, by omega⟩} := by
      ext u
      rw [mem_extPrivateNeighborFinset]
      refine ⟨fun ⟨_, hadj, _⟩ ↦ ?_, fun hu ↦ ?_⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (jacoGraph_adj_one_iff (by omega) u).mp hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · refine ⟨?_, (jacoGraph_adj_succ (i := 0) (by omega)).symm, fun y hy hne hadj ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hyb : y = b := by
          rcases Finset.mem_insert.mp hy with rfl | hyb
          · exact absurd rfl hne
          · exact Finset.mem_singleton.mp hyb
        rw [hyb] at hadj
        have hb1 := congrArg Fin.val ((jacoGraph_adj_zero_iff (by omega) b).mp hadj.symm)
        dsimp at hb1; omega
      · refine ⟨?_, jacoGraph_adj_succ (i := 1) (by omega), fun y hy hne hadj ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hyb : y = b := by
          rcases Finset.mem_insert.mp hy with rfl | hyb
          · exact absurd rfl hne
          · exact Finset.mem_singleton.mp hyb
        rw [hyb] at hadj
        have hmem := (jacoGraph_adj_nat.mp hadj.symm).2.2
        change b.val + 1 ≤ jacoReach (2 + 1) at hmem
        simp only [Nat.reduceAdd, jacoReach_three] at hmem; omega
    have hsub : ({⟨7, by omega⟩, ⟨8, by omega⟩} : Finset (Fin n)) ⊆
        (jacoGraph n).extPrivateNeighborFinset b {⟨1, by omega⟩, b} := by
      intro u hu
      have huval : u.val = 7 ∨ u.val = 8 := by
        simpa [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hu
      rw [mem_extPrivateNeighborFinset]
      refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
        jacoGraph_adj_nat.mpr ⟨Fin.ext_iff.not.mpr (by omega), ?_⟩,
        fun y hy hne hadj ↦ ?_⟩
      · rcases hb with hb5 | hb6 <;>
          [simp only [hb5, Nat.reduceAdd, jacoInDegree_six, Nat.reduceSub, jacoReach_six];
           simp only [hb6, Nat.reduceAdd, jacoInDegree_seven, Nat.reduceSub,
             jacoReach_seven]] <;>
          omega
      · have hy1 : y = ⟨1, by omega⟩ := by
          rcases Finset.mem_insert.mp hy with rfl | hyb
          · rfl
          · exact absurd (Finset.mem_singleton.mp hyb) hne
        subst hy1
        rcases (jacoGraph_adj_one_iff (by omega) u).mp hadj with hu0 | hu2 <;>
          [have h := congrArg Fin.val hu0; have h := congrArg Fin.val hu2] <;>
          (dsimp at h; omega)
    exact ⟨by rw [h1]; exact Finset.card_pair (by simp [Fin.ext_iff]),
      (Finset.card_pair (by simp [Fin.ext_iff]) :
        ({⟨7, by omega⟩, ⟨8, by omega⟩} : Finset (Fin n)).card = 2) ▸ Finset.card_le_card hsub⟩
  have hcomp_9_10 : ∀ {n : ℕ} (hn9 : 9 ≤ n) (hn10 : n ≤ 10)
      (hγ : (jacoGraph n).dominationNumber = 2) (hm : murtageNumber (jacoGraph n) = 3)
      (hdomsets : (jacoGraph n).dominatingSetsOfCard 2 =
        {{⟨1, by omega⟩, ⟨5, by omega⟩}, {⟨1, by omega⟩, ⟨6, by omega⟩}})
      (b : Fin n), (b = ⟨5, by omega⟩ ∨ b = ⟨6, by omega⟩) →
      IsCompactGammaSet (jacoGraph n) {⟨1, by omega⟩, b} := by
    intro n hn9 hn10 hγ hm hdomsets b hb
    have hbval : b.val = 5 ∨ b.val = 6 := by rcases hb with rfl | rfl <;> simp
    have hX : (jacoGraph n).IsMinDominatingSet {⟨1, by omega⟩, b} := by
      rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, hγ, hdomsets]
      rcases hb with rfl | rfl <;> simp
    have he := hepn_two hn9 (by omega) b hbval
    have hθ : murtageTheta (jacoGraph n) = 3 := le_antisymm
      ((murtageTheta_le_one_add_card_extPrivateNeighborFinset hX
        (Finset.mem_insert_self _ _)).trans_eq (by omega))
      (hm ▸ murtageNumber_le_murtageTheta _)
    have hmin : ∀ y ∈ ({⟨1, by omega⟩, b} : Finset (Fin n)),
        ((jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b}).card ≤
          ((jacoGraph n).extPrivateNeighborFinset y {⟨1, by omega⟩, b}).card := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyb
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hyb]; omega
    obtain ⟨h0, x, D, hP, hx0, hD0⟩ :=
      exists_isDomPartition_of_min_extPrivateNeighborFinset hX (Finset.mem_insert_self _ _) hmin
    have hnot1 : (⟨1, by omega⟩ : Fin n) ∉
        (jacoGraph n).extPrivateNeighborFinset ⟨1, by omega⟩ {⟨1, by omega⟩, b} :=
      Finset.disjoint_right.mp (SimpleGraph.extPrivateNeighborFinset_disjoint_self _ _ _)
        (Finset.mem_insert_self _ _)
    have hD0_θ : (D ⟨0, h0⟩).card = murtageTheta (jacoGraph n) := by
      rw [hD0, Finset.card_insert_of_notMem hnot1, Nat.add_comm, he.1, hθ]
    have hd_le3 : (jacoGraph n).dist ⟨1, by omega⟩ b ≤ 3 :=
      dist_le_three_of_walk (a := ⟨2, by omega⟩) (b := ⟨3, by omega⟩)
        (jacoGraph_adj_succ (i := 1) (by omega))
        (jacoGraph_adj_succ (i := 2) (by omega))
        (jacoGraph_adj_nat.mpr ⟨Fin.ext_iff.not.mpr (by dsimp; omega), by
          change (3 + 1) - jacoInDegree (3 + 1) ≤ b.val + 1 ∧ b.val + 1 ≤ jacoReach (3 + 1)
          simp only [Nat.reduceAdd, jacoInDegree_four, Nat.reduceSub, jacoReach_four]
          omega⟩)
    have hP_inj := ((isDomPartition_def _ _ _ _).mp hP).2.2.1
    rw [isCompactGammaSet_def]
    refine ⟨(jacoGraph n).dominationNumber, x, D,
      isCompactGammaPartition_of_forall_dist_le (jacoGraph_connected (by omega))
        h0 hP hD0_θ fun X' x' D' hP' _ i ↦ ?_⟩
    by_cases hi0 : i = ⟨0, h0⟩
    · subst hi0; simp
    · have hxi_b : x i = b := by
        have hmem := hP.apply_mem i
        have hne := hx0 ▸ hP_inj.ne hi0
        rcases Finset.mem_insert.mp hmem with h1 | hb'
        · exact absurd h1 hne
        · exact Finset.mem_singleton.mp hb'
      have hP'_def := (isDomPartition_def _ _ _ _).mp hP'
      have hX'mem : X' ∈ (jacoGraph n).dominatingSetsOfCard 2 := by
        rw [mem_dominatingSetsOfCard, ← hγ]
        exact ⟨hP'_def.1.isDominatingSet, hP'_def.1.card_eq⟩
      rw [hdomsets, Finset.mem_insert, Finset.mem_singleton] at hX'mem
      have h3le : 3 ≤ (jacoGraph n).dist (x' ⟨0, h0⟩) (x' i) := by
        have hne' : x' ⟨0, h0⟩ ≠ x' i := hP'_def.2.2.1.ne (Ne.symm hi0)
        have hm0 := hP'.apply_mem ⟨0, h0⟩
        have hmi := hP'.apply_mem i
        rcases hX'mem with rfl | rfl <;>
          (rcases Finset.mem_insert.mp hm0 with h0_1 | h0_b <;>
            rcases Finset.mem_insert.mp hmi with hi_1 | hi_b)
        · exact absurd (h0_1.trans hi_1.symm) hne'
        · rw [h0_1, Finset.mem_singleton.mp hi_b]
          exact three_le_dist_one_five_or_six (by dsimp; omega)
        · rw [Finset.mem_singleton.mp h0_b, hi_1, dist_comm]
          exact three_le_dist_one_five_or_six (by dsimp; omega)
        · exact absurd ((Finset.mem_singleton.mp h0_b).trans (Finset.mem_singleton.mp hi_b).symm)
            hne'
        · exact absurd (h0_1.trans hi_1.symm) hne'
        · rw [h0_1, Finset.mem_singleton.mp hi_b]
          exact three_le_dist_one_five_or_six (by dsimp; omega)
        · rw [Finset.mem_singleton.mp h0_b, hi_1, dist_comm]
          exact three_le_dist_one_five_or_six (by dsimp; omega)
        · exact absurd ((Finset.mem_singleton.mp h0_b).trans (Finset.mem_singleton.mp hi_b).symm)
            hne'
      rw [hx0, hxi_b]
      exact hd_le3.trans h3le
  have h11_uniq : ∀ X : Finset (Fin 11), IsCompactGammaSet (jacoGraph 11) X ↔ X = {1, 6} := by
    obtain ⟨X₀, hX₀⟩ := exists_isCompactGammaSet (jacoGraph_connected (by decide : 0 < 11))
    have hX₀_eq : X₀ = {1, 6} := by
      have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
        hX₀.isMinDominatingSet)
      rw [dominationNumber_jacoGraph_eleven, dominatingSetsOfCard_jacoGraph_eleven_two] at hm
      exact Finset.mem_singleton.mp hm
    subst hX₀_eq
    intro X
    refine ⟨fun hX ↦ ?_, fun h ↦ h ▸ hX₀⟩
    have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
      hX.isMinDominatingSet)
    rw [dominationNumber_jacoGraph_eleven, dominatingSetsOfCard_jacoGraph_eleven_two] at hm
    exact Finset.mem_singleton.mp hm
  have he9_15 : ((jacoGraph 9).extPrivateNeighborFinset 1 {1, 5}).card = 2 ∧
      2 ≤ ((jacoGraph 9).extPrivateNeighborFinset 5 {1, 5}).card :=
    hepn_two (n := 9) le_rfl (by decide) 5 (.inl rfl)
  have he9_16 : ((jacoGraph 9).extPrivateNeighborFinset 1 {1, 6}).card = 2 ∧
      2 ≤ ((jacoGraph 9).extPrivateNeighborFinset 6 {1, 6}).card :=
    hepn_two (n := 9) le_rfl (by decide) 6 (.inr rfl)
  have he10_15 : ((jacoGraph 10).extPrivateNeighborFinset 1 {1, 5}).card = 2 ∧
      2 ≤ ((jacoGraph 10).extPrivateNeighborFinset 5 {1, 5}).card :=
    hepn_two (n := 10) (by decide) (by decide) 5 (.inl rfl)
  have he10_16 : ((jacoGraph 10).extPrivateNeighborFinset 1 {1, 6}).card = 2 ∧
      2 ≤ ((jacoGraph 10).extPrivateNeighborFinset 6 {1, 6}).card :=
    hepn_two (n := 10) (by decide) (by decide) 6 (.inr rfl)
  have he11_16 : ((jacoGraph 11).extPrivateNeighborFinset 1 {1, 6}).card = 2 ∧
      2 ≤ ((jacoGraph 11).extPrivateNeighborFinset 6 {1, 6}).card :=
    hepn_two (n := 11) (by decide) le_rfl 6 (.inr rfl)
  refine ⟨hcomp_9_10 le_rfl (by decide) dominationNumber_jacoGraph_nine
      murtageNumber_jacoGraph_nine dominatingSetsOfCard_jacoGraph_nine_two 5 (.inl rfl),
    hcomp_9_10 le_rfl (by decide) dominationNumber_jacoGraph_nine
      murtageNumber_jacoGraph_nine dominatingSetsOfCard_jacoGraph_nine_two 6 (.inr rfl),
    ?_, ?_,
    hcomp_9_10 (by decide) le_rfl dominationNumber_jacoGraph_ten
      murtageNumber_jacoGraph_ten dominatingSetsOfCard_jacoGraph_ten_two 5 (.inl rfl),
    hcomp_9_10 (by decide) le_rfl dominationNumber_jacoGraph_ten
      murtageNumber_jacoGraph_ten dominatingSetsOfCard_jacoGraph_ten_two 6 (.inr rfl),
    ?_, ?_, h11_uniq, ?_⟩
  · simpa [he9_15.1] using
      isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_nine hg9_15 (by omega)
  · simpa [he9_16.1] using
      isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_nine hg9_16 (by omega)
  · simpa [he10_15.1] using
      isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_ten hg10_15 (by omega)
  · simpa [he10_16.1] using
      isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_ten hg10_16 (by omega)
  · simpa [he11_16.1] using
      isDomSequence_pair_of_epn_le dominationNumber_jacoGraph_eleven hg11_16 (by omega)

/-- Exact characterization of the compact $\gamma$-sets of `jacoGraph 9`: `X` is a compact
$\gamma$-set if and only if `X = {1, 5}` or `X = {1, 6}`
(1-based $\{v_2, v_6\}$ or $\{v_2, v_7\}$). -/
theorem isCompactGammaSet_jacoGraph_nine_iff (X : Finset (Fin 9)) :
    IsCompactGammaSet (jacoGraph 9) X ↔ X = {1, 5} ∨ X = {1, 6} := by
  have hc := jacoGraph_nine_ten_eleven_dom_compact
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
      hX.isMinDominatingSet)
    rw [dominationNumber_jacoGraph_nine, dominatingSetsOfCard_jacoGraph_nine_two] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  · rintro (rfl | rfl)
    · exact hc.1
    · exact hc.2.1

/-- Exact characterization of the compact $\gamma$-sets of `jacoGraph 10`: `X` is a compact
$\gamma$-set if and only if `X = {1, 5}` or `X = {1, 6}`
(1-based $\{v_2, v_6\}$ or $\{v_2, v_7\}$). -/
theorem isCompactGammaSet_jacoGraph_ten_iff (X : Finset (Fin 10)) :
    IsCompactGammaSet (jacoGraph 10) X ↔ X = {1, 5} ∨ X = {1, 6} := by
  have hc := jacoGraph_nine_ten_eleven_dom_compact
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hm := (mem_dominatingSetsOfCard _ _ _).mpr ((isMinDominatingSet_iff _ _).mp
      hX.isMinDominatingSet)
    rw [dominationNumber_jacoGraph_ten, dominatingSetsOfCard_jacoGraph_ten_two] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  · rintro (rfl | rfl)
    · exact hc.2.2.2.2.1
    · exact hc.2.2.2.2.2.1

/-- Exact characterization of the unique compact $\gamma$-set of `jacoGraph 11`: `X` is a compact
$\gamma$-set if and only if `X = {1, 6}` (1-based $\{v_2, v_7\}$). -/
theorem isCompactGammaSet_jacoGraph_eleven_iff (X : Finset (Fin 11)) :
    IsCompactGammaSet (jacoGraph 11) X ↔ X = {1, 6} :=
  jacoGraph_nine_ten_eleven_dom_compact.2.2.2.2.2.2.2.2.1 X

private lemma jacoGraph_twelve_thirteen_aux {n : ℕ} (hn12 : 12 ≤ n) (hn13 : n ≤ 13)
    (hγ : (jacoGraph n).dominationNumber = 3) (hm : murtageNumber (jacoGraph n) = 1) :
    IsDomSequence (jacoGraph n) {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩}
      [1, 3, n - 4] ∧
    IsDomSequence (jacoGraph n) {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨7, by omega⟩}
      [1, 3, n - 4] ∧
    IsCompactGammaSet (jacoGraph n) {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨7, by omega⟩} ∧
    ¬ IsCompactGammaSet (jacoGraph n) {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩} := by
  let X₀ : Finset (Fin n) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩}
  let X₁ : Finset (Fin n) := {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨7, by omega⟩}
  have hX₀ : (jacoGraph n).IsMinDominatingSet X₀ := by
    rw [isMinDominatingSet_iff, ← mem_dominatingSetsOfCard, hγ]
    exact (mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff hn12 hn13 (by dsimp; omega)).mpr
      (.inl rfl)
  have hX₁ : (jacoGraph n).IsMinDominatingSet X₁ := by
    rw [isMinDominatingSet_iff]
    refine ⟨?_, ?_⟩
    · have hcoe : (X₁ : Set (Fin n)) =
          ({⟨1, by omega⟩, ⟨3, by omega⟩, ⟨7, by omega⟩} : Set (Fin n)) := by simp [X₁]
      rw [hcoe, isDominatingSet_jacoGraph_triple_iff (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))]
      change (1 + 1) - jacoInDegree (1 + 1) = 1 ∧ n ≤ jacoReach (7 + 1) ∧
        (n ≤ jacoReach (1 + 1) ∨
          ((3 + 1) - jacoInDegree (3 + 1) ≤ jacoReach (1 + 1) + 1 ∧
            (n ≤ jacoReach (3 + 1) ∨
              (7 + 1) - jacoInDegree (7 + 1) ≤ jacoReach (3 + 1) + 1)))
      simp only [Nat.reduceAdd, jacoInDegree_two, Nat.reduceSub, jacoReach_eight,
        jacoReach_two, jacoInDegree_four, jacoReach_four, jacoInDegree_eight, true_and]
      exact ⟨by omega, .inr ⟨by decide, .inr (by decide)⟩⟩
    · rw [hγ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
  let tailSet : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 4 ≤ u.val
  have htail_card : tailSet.card = n - 4 := by
    refine (Finset.card_bij (fun (u : Fin n) _ ↦ u.val - 4) ?_ ?_ ?_).trans (Finset.card_range _)
    · intro u hu; have := (Finset.mem_filter.mp hu).2; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k + 4, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  let x₀ : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩]
  let D₀ : Fin 3 → Finset (Fin n) :=
    ![{⟨0, by omega⟩}, {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}, tailSet]
  have hD₀_1_card : (D₀ 1).card = 3 := by
    change ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)).card = 3
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hP₀ : IsDomPartition (jacoGraph n) X₀ x₀ D₀ := (isDomPartition_def _ _ _ _).mpr <| by
    refine ⟨hX₀, hγ.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [x₀, Fin.ext_iff] at hij ⊢
    · intro y
      simp only [X₀, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x₀, ← hi]⟩
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · intro i; fin_cases i <;> simp [x₀, D₀, tailSet]
    · intro i u hu hne; fin_cases i
      · have hu0 : u = ⟨0, by omega⟩ := Finset.mem_singleton.mp hu
        exact absurd hu0 hne
      · have huval : u.val = 1 ∨ u.val = 3 := by
          have hu' : u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd rfl hne
          · exact .inr rfl
        have hxi : x₀ 1 = ⟨2, by omega⟩ := rfl
        change _ ∧ (jacoGraph n).Adj (x₀ 1) u
        refine ⟨by simp only [X₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
          jacoGraph_adj_nat.mpr ⟨by rw [hxi]; exact Fin.ext_iff.not.mpr (by dsimp; omega), ?_⟩⟩
        rw [hxi]
        change (2 + 1) - jacoInDegree (2 + 1) ≤ u.val + 1 ∧ u.val + 1 ≤ jacoReach (2 + 1)
        simp; omega
      · have hu4 : 4 ≤ u.val := by simpa [D₀, tailSet] using hu
        have hxi : x₀ 2 = ⟨7, by omega⟩ := rfl
        change _ ∧ (jacoGraph n).Adj (x₀ 2) u
        have hne' : x₀ 2 ≠ u := hne.symm
        have hu7 : u.val ≠ 7 := by rw [hxi] at hne'; exact fun h ↦ hne' (Fin.ext h.symm)
        refine ⟨by simp only [X₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
          jacoGraph_adj_nat.mpr ⟨hne', ?_⟩⟩
        rw [hxi]
        change (7 + 1) - jacoInDegree (7 + 1) ≤ u.val + 1 ∧ u.val + 1 ≤ jacoReach (7 + 1)
        have := u.isLt; simp; omega
    · intro i j hij; rw [Finset.disjoint_left]; intro u hui huj
      have hspec : ∀ k : Fin 3, u ∈ D₀ k →
          if k = 0 then u.val = 0 else if k = 1 then 1 ≤ u.val ∧ u.val ≤ 3 else 4 ≤ u.val := by
        intro k hk; fin_cases k
        · exact congrArg Fin.val (Finset.mem_singleton.mp (by simpa [D₀] using hk))
        · have hk' : u ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk'; dsimp; omega
        · simpa [D₀, tailSet] using hk
      have h1 := hspec i hui; have h2 := hspec j huj
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp_all <;> omega
    · intro u
      by_cases h0u : u.val = 0
      · exact ⟨0, by simp [D₀, Fin.ext_iff, h0u]⟩
      · by_cases h3u : u.val ≤ 3
        · refine ⟨1, ?_⟩
          simp only [D₀, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        · exact ⟨2, by simp [D₀, tailSet]; omega⟩
    · intro i j hij
      have hc0 : (D₀ 0).card = 1 := Finset.card_singleton _
      have hc1 : (D₀ 1).card = 3 := hD₀_1_card
      have hc2 : (D₀ 2).card = n - 4 := htail_card
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hM₀ : IsMinFirstDomPartition (jacoGraph n) X₀ x₀ D₀ :=
    (isMinFirstDomPartition_def _ _ _ _).mpr ⟨hP₀, fun h0' _ _ hP' ↦ by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1le := (one_le_murtageTheta (jacoGraph n)).trans
        (murtageTheta_le_of_isDomPartition h0' hP')
      have hc0 : (D₀ ⟨0, h0'⟩).card = 1 := Finset.card_singleton _
      omega⟩
  have hseq₀ : IsDomSequence (jacoGraph n) X₀ [1, 3, n - 4] :=
    (isDomSequence_def _ _ _).mpr ⟨3, x₀, D₀, hM₀, by
      have hc0 : (D₀ 0).card = 1 := Finset.card_singleton _
      have hc2 : (D₀ 2).card = n - 4 := htail_card
      simp [List.ofFn_succ, hc0, hD₀_1_card, hc2]⟩
  let x₁ : Fin 3 → Fin n := ![⟨3, by omega⟩, ⟨1, by omega⟩, ⟨7, by omega⟩]
  let D₁ : Fin 3 → Finset (Fin n) :=
    ![{⟨3, by omega⟩}, {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, tailSet]
  have hD₁_1_card : (D₁ 1).card = 3 := by
    change ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 3
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hP₁ : IsDomPartition (jacoGraph n) X₁ x₁ D₁ := (isDomPartition_def _ _ _ _).mpr <| by
    refine ⟨hX₁, hγ.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [x₁, Fin.ext_iff] at hij ⊢
    · intro y
      simp only [X₁, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [x₁, ← hi]⟩
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro i; fin_cases i <;> simp [x₁, D₁, tailSet]
    · intro i u hu hne; fin_cases i
      · have hu3 : u = ⟨3, by omega⟩ := Finset.mem_singleton.mp hu
        exact absurd hu3 hne
      · have huval : u.val = 0 ∨ u.val = 2 := by
          have hu' : u ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd rfl hne
          · exact .inr rfl
        have hxi : x₁ 1 = ⟨1, by omega⟩ := rfl
        change _ ∧ (jacoGraph n).Adj (x₁ 1) u
        refine ⟨by simp only [X₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
          by rw [hxi, jacoGraph_adj_one_iff (by omega) u]
             rcases huval with h0 | h2
             · exact .inl (Fin.ext h0)
             · exact .inr (Fin.ext h2)⟩
      · have hu4 : 4 ≤ u.val := by simpa [D₁, tailSet] using hu
        have hxi : x₁ 2 = ⟨7, by omega⟩ := rfl
        change _ ∧ (jacoGraph n).Adj (x₁ 2) u
        have hne' : x₁ 2 ≠ u := hne.symm
        have hu7 : u.val ≠ 7 := by rw [hxi] at hne'; exact fun h ↦ hne' (Fin.ext h.symm)
        refine ⟨by simp only [X₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
          jacoGraph_adj_nat.mpr ⟨hne', ?_⟩⟩
        rw [hxi]
        change (7 + 1) - jacoInDegree (7 + 1) ≤ u.val + 1 ∧ u.val + 1 ≤ jacoReach (7 + 1)
        have := u.isLt; simp; omega
    · intro i j hij; rw [Finset.disjoint_left]; intro u hui huj
      have hspec : ∀ k : Fin 3, u ∈ D₁ k →
          if k = 0 then u.val = 3 else if k = 1 then u.val ≤ 2 else 4 ≤ u.val := by
        intro k hk; fin_cases k
        · exact congrArg Fin.val (Finset.mem_singleton.mp (by simpa [D₁] using hk))
        · have hk' : u ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk'; dsimp; omega
        · simpa [D₁, tailSet] using hk
      have h1 := hspec i hui; have h2 := hspec j huj
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp_all <;> omega
    · intro u
      by_cases h2u : u.val ≤ 2
      · refine ⟨1, ?_⟩
        simp only [D₁, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      · by_cases h3u : u.val = 3
        · exact ⟨0, by simp [D₁, Fin.ext_iff, h3u]⟩
        · exact ⟨2, by simp [D₁, tailSet]; omega⟩
    · intro i j hij
      have hc0 : (D₁ 0).card = 1 := Finset.card_singleton _
      have hc1 : (D₁ 1).card = 3 := hD₁_1_card
      have hc2 : (D₁ 2).card = n - 4 := htail_card
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hM₁ : IsMinFirstDomPartition (jacoGraph n) X₁ x₁ D₁ :=
    (isMinFirstDomPartition_def _ _ _ _).mpr ⟨hP₁, fun h0' _ _ hP' ↦ by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1le := (one_le_murtageTheta (jacoGraph n)).trans
        (murtageTheta_le_of_isDomPartition h0' hP')
      have hc0 : (D₁ ⟨0, h0'⟩).card = 1 := Finset.card_singleton _
      omega⟩
  have hseq₁ : IsDomSequence (jacoGraph n) X₁ [1, 3, n - 4] :=
    (isDomSequence_def _ _ _).mpr ⟨3, x₁, D₁, hM₁, by
      have hc0 : (D₁ 0).card = 1 := Finset.card_singleton _
      have hc2 : (D₁ 2).card = n - 4 := htail_card
      simp [List.ofFn_succ, hc0, hD₁_1_card, hc2]⟩
  have hepn_X₁_3 : ((jacoGraph n).extPrivateNeighborFinset ⟨3, by omega⟩ X₁).card = 0 := by
    have hle := hP₁.one_add_card_extPrivateNeighborFinset_le 0
    have hc0 : (D₁ 0).card = 1 := Finset.card_singleton _
    change 1 + ((jacoGraph n).extPrivateNeighborFinset ⟨3, by omega⟩ X₁).card ≤ (D₁ 0).card at hle
    omega
  have hd_X₁ : ∀ y ∈ X₁, y ≠ ⟨3, by omega⟩ → (jacoGraph n).dist ⟨3, by omega⟩ y ≤ 2 := by
    intro y hy hne
    simp only [X₁, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact dist_le_two_of_common_neighbor (w := ⟨2, by omega⟩)
        (jacoGraph_adj_succ (i := 2) (by omega)).symm
        (jacoGraph_adj_succ (i := 1) (by omega)).symm
    · exact absurd rfl hne
    · exact dist_le_two_of_common_neighbor (w := ⟨4, by omega⟩)
        (jacoGraph_adj_succ (i := 3) (by omega))
        (jacoGraph_adj_nat.mpr ⟨by simp [Fin.ext_iff], by
          change (4 + 1) - jacoInDegree (4 + 1) ≤ 7 + 1 ∧ 7 + 1 ≤ jacoReach (4 + 1)
          simp⟩)
  obtain ⟨hθ, hcomp_X₁⟩ :=
    isCompactGammaSet_of_epn_eq_murtageNumber (jacoGraph_connected (show 0 < n by omega))
      (by omega) hX₁ (y₀ := ⟨3, by omega⟩) (by simp [X₁]) (by omega) hd_X₁
  have hnot_comp_X₀ : ¬ IsCompactGammaSet (jacoGraph n) X₀ := by
    intro hc
    obtain ⟨k, x, D, hC⟩ := (isCompactGammaSet_def _ _).mp hc
    obtain ⟨_, h0, hP, hD0, hmin_dist⟩ := (isCompactGammaPartition_def _ _ _ _).mp hC
    have hk : k = 3 := ((isDomPartition_def _ _ _ _).mp hP).2.1.trans hγ
    subst hk
    have hθ1 : murtageTheta (jacoGraph n) = 1 := hθ.trans hm
    have hle4 : ∑ y ∈ X₀, (jacoGraph n).dist (x ⟨0, h0⟩) y ≤ 4 := by
      have hle := hmin_dist X₁ x₁ D₁ hP₁ (by rw [hθ1]; exact Finset.card_singleton _)
      have hx₁_0 : x₁ ⟨0, h0⟩ = ⟨3, by omega⟩ := rfl
      rw [hx₁_0] at hle
      refine hle.trans ?_
      have hsum : ∑ y ∈ X₁, (jacoGraph n).dist ⟨3, by omega⟩ y =
          (jacoGraph n).dist ⟨3, by omega⟩ ⟨1, by omega⟩ +
            ((jacoGraph n).dist ⟨3, by omega⟩ ⟨3, by omega⟩ +
              (jacoGraph n).dist ⟨3, by omega⟩ ⟨7, by omega⟩) := by
        dsimp only [X₁]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
      rw [hsum, SimpleGraph.dist_self]
      have h1 := hd_X₁ ⟨1, by omega⟩ (by simp [X₁]) (by simp [Fin.ext_iff])
      have h2 := hd_X₁ ⟨7, by omega⟩ (by simp [X₁]) (by simp [Fin.ext_iff])
      omega
    have hepn_x0 : ((jacoGraph n).extPrivateNeighborFinset (x ⟨0, h0⟩) X₀).card = 0 := by
      have hle := hP.one_add_card_extPrivateNeighborFinset_le ⟨0, h0⟩
      rw [hD0, hθ1] at hle; omega
    have hx0_mem : x ⟨0, h0⟩ ∈ X₀ := hP.apply_mem ⟨0, h0⟩
    simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at hx0_mem
    rcases hx0_mem with hx0_0 | hx0_2 | hx0_7
    · have hd02 : 2 ≤ (jacoGraph n).dist ⟨0, by omega⟩ ⟨2, by omega⟩ := by
        have h1lt : (1 : ℕ∞) < (jacoGraph n).edist ⟨0, by omega⟩ ⟨2, by omega⟩ := by
          by_contra! hle1
          rcases Order.le_one_iff.mp hle1 with h0e | h1e
          · exact absurd (edist_eq_zero_iff.mp h0e) (by simp [Fin.ext_iff])
          · have := (jacoGraph_adj_zero_iff (by omega) ⟨2, by omega⟩).mp
              (edist_eq_one_iff_adj.mp h1e)
            simp [Fin.ext_iff] at this
        have hconn := jacoGraph_connected (show 0 < n by omega) ⟨0, by omega⟩ ⟨2, by omega⟩
        rw [← hconn.coe_dist_eq_edist] at h1lt
        have hlt : 1 < (jacoGraph n).dist ⟨0, by omega⟩ ⟨2, by omega⟩ := by exact_mod_cast h1lt
        omega
      have hd07 : 3 ≤ (jacoGraph n).dist ⟨0, by omega⟩ ⟨7, by omega⟩ :=
        three_le_dist_zero_of_three_le (by dsimp; omega)
      have hsum : ∑ y ∈ X₀, (jacoGraph n).dist ⟨0, by omega⟩ y =
          (jacoGraph n).dist ⟨0, by omega⟩ ⟨0, by omega⟩ +
            ((jacoGraph n).dist ⟨0, by omega⟩ ⟨2, by omega⟩ +
              (jacoGraph n).dist ⟨0, by omega⟩ ⟨7, by omega⟩) := by
        dsimp only [X₀]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
      rw [hx0_0, hsum, SimpleGraph.dist_self] at hle4
      omega
    · have hpos : 0 < ((jacoGraph n).extPrivateNeighborFinset ⟨2, by omega⟩ X₀).card := by
        refine Finset.card_pos.mpr ⟨⟨3, by omega⟩, ?_⟩
        rw [mem_extPrivateNeighborFinset]
        refine ⟨by simp [X₀, Fin.ext_iff], jacoGraph_adj_succ (i := 2) (by omega),
          fun y hy hne hadj ↦ ?_⟩
        simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · have := (jacoGraph_adj_zero_iff (by omega) ⟨3, by omega⟩).mp hadj
          simp [Fin.ext_iff] at this
        · exact hne rfl
        · have hmem := (jacoGraph_adj_nat.mp hadj).2.1
          change (7 + 1) - jacoInDegree (7 + 1) ≤ 3 + 1 at hmem
          simp at hmem
      rw [hx0_2] at hepn_x0; omega
    · have hpos : 0 < ((jacoGraph n).extPrivateNeighborFinset ⟨7, by omega⟩ X₀).card := by
        refine Finset.card_pos.mpr ⟨⟨11, by omega⟩, ?_⟩
        rw [mem_extPrivateNeighborFinset]
        refine ⟨by simp [X₀, Fin.ext_iff],
          jacoGraph_adj_nat.mpr ⟨by simp [Fin.ext_iff], by
            change (7 + 1) - jacoInDegree (7 + 1) ≤ 11 + 1 ∧ 11 + 1 ≤ jacoReach (7 + 1)
            simp⟩,
          fun y hy hne hadj ↦ ?_⟩
        simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · have := (jacoGraph_adj_zero_iff (by omega) ⟨11, by omega⟩).mp hadj
          simp [Fin.ext_iff] at this
        · have hmem := (jacoGraph_adj_nat.mp hadj).2.2
          change 11 + 1 ≤ jacoReach (2 + 1) at hmem
          simp at hmem
        · exact hne rfl
      rw [hx0_7] at hepn_x0; omega
  exact ⟨hseq₀, hseq₁, hcomp_X₁, hnot_comp_X₀⟩

/-- $d_{om}$-sequences and compact $\gamma$-sets on `jacoGraph 12` and `jacoGraph 13`:
both `{0, 2, 7}` (1-based $\{v_1, v_3, v_8\}$) and `{1, 3, 7}` (1-based $\{v_2, v_4, v_8\}$) have
$d_{om}$-sequences `[1, 3, 8]` on `jacoGraph 12` and `[1, 3, 9]` on `jacoGraph 13`; `{1, 3, 7}` is
a compact $\gamma$-set, whereas `{0, 2, 7}` is non-compact. -/
theorem jacoGraph_twelve_thirteen_dom_compact :
    IsDomSequence (jacoGraph 12) {0, 2, 7} [1, 3, 8] ∧
    IsDomSequence (jacoGraph 12) {1, 3, 7} [1, 3, 8] ∧
    IsCompactGammaSet (jacoGraph 12) {1, 3, 7} ∧
    ¬ IsCompactGammaSet (jacoGraph 12) {0, 2, 7} ∧
    IsDomSequence (jacoGraph 13) {0, 2, 7} [1, 3, 9] ∧
    IsDomSequence (jacoGraph 13) {1, 3, 7} [1, 3, 9] ∧
    IsCompactGammaSet (jacoGraph 13) {1, 3, 7} ∧
    ¬ IsCompactGammaSet (jacoGraph 13) {0, 2, 7} := by
  have h12 := jacoGraph_twelve_thirteen_aux le_rfl (by decide)
    dominationNumber_jacoGraph_twelve murtageNumber_jacoGraph_twelve
  have h13 := jacoGraph_twelve_thirteen_aux (by decide) le_rfl
    dominationNumber_jacoGraph_thirteen murtageNumber_jacoGraph_thirteen
  exact ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2, h13.1, h13.2.1, h13.2.2.1, h13.2.2.2⟩

/-! ### 3. Spanning-Tree Witness Preserving $(\Delta, \gamma, m)$ on $J_6(1)$ -/

/-- `jacoGraph 6` is not a tree (containing cycles on $\{v_3, v_4, v_5\}$), yet admits a spanning
tree `T ≤ jacoGraph 6` simultaneously preserving maximum degree, domination number, and murtage
number. -/
theorem jacoGraph_six_spanningTree_witness :
    ¬ (jacoGraph 6).IsTree ∧
    ∃ (T : SimpleGraph (Fin 6)) (_ : DecidableRel T.Adj),
      T ≤ jacoGraph 6 ∧ T.IsTree ∧ T.maxDegree = (jacoGraph 6).maxDegree ∧
      T.dominationNumber = (jacoGraph 6).dominationNumber ∧
      murtageNumber T = murtageNumber (jacoGraph 6) := by
  refine ⟨fun htree ↦ ?_, ?_⟩
  · have hedge := htree.card_edgeFinset
    have hsum := (jacoGraph 6).sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ v : Fin 6, (jacoGraph 6).degree v = 14 := by
      simp only [Fin.sum_univ_six]
      repeat' rw [degree_jacoGraph_val]
      simp
    rw [Fintype.card_fin] at hedge
    omega
  · have hgam : (jacoGraph 6).IsMinDominatingSet {1, 3} :=
      jacoGraph_six_seven_eight_dom_compact.1.isMinDominatingSet
    have hdeg3 : (jacoGraph 6).degree 3 = 3 := by rw [degree_jacoGraph_val]; simp
    have hmax3 : (jacoGraph 6).degree 3 = (jacoGraph 6).maxDegree :=
      le_antisymm ((jacoGraph 6).degree_le_maxDegree 3)
        (((jacoGraph 6).maxDegree_le_of_forall_degree_le 3 fun x ↦ by
          fin_cases x <;> (rw [degree_jacoGraph_val]; simp)).trans_eq hdeg3.symm)
    refine exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq
      (jacoGraph_connected (by decide : 0 < 6)) (.inr ⟨{1, 3}, hgam.isDominatingSet, hgam.card_eq,
        3, by decide, 1, by decide, by decide, hmax3, ?_⟩)
    rw [← Finset.coe_erase, ncard_compl_setClosedNeighborSet_eq_card_sdiff,
      show ({1, 3} : Finset (Fin 6)).erase 1 = {3} from by decide,
      card_sdiff_closedNeighborFinset_singleton, Fintype.card_fin, hdeg3,
      murtageNumber_jacoGraph_six]

end Papers.arxiv_1410_8328
