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

public import Papers.arxiv_1410_8328.JacoDomination

/-!
# Minimum Dominating Sets ($\gamma$-Sets) of Small Jaco Graphs $J_n(1)$

This module formalizes the minimum dominating set ($\gamma$-set) enumerations of Subsection 2.4 of
Johan Kok and Susanth C, *"Contemplating some invariants of the Jaco Graph,
$J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1` (`main.tex`,
lines 139–144), establishing exact interval criteria for two-element and three-element dominating
sets of $J_n(1)$ and complete `dominatingSetsOfCard` classifications for $4 \le n \le 13$.

## Main declarations

- **2-element and 3-element dominating set interval criteria**:
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_pair_iff`,
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_triple_iff`.
- **Minimum dominating set ($\gamma$-set) classifications for $4 \le n \le 13$**:
  `Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_four_two` through
  `Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_eleven_two`,
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_eight_zero_four`,
  `Papers.«arxiv-1410.8328».mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff`,
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_one_four_seven`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.4, $\gamma$-sets for $4 \le n \le 11$ (lines 140–143):
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_pair_iff`,
    `Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_four_two` through
    `Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_eleven_two`,
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_eight_zero_four`.
  - Subsection 2.4, $\gamma$-sets for $12 \le n \le 13$ (line 144):
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_triple_iff`,
    `Papers.«arxiv-1410.8328».mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff`,
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_one_four_seven`.

## Formalization notes

In Subsection 2.4 of `arXiv:1410.8328v1` (`main.tex`, lines 141 and
144), two enumerations of $\gamma$-sets for small orders contain minor omissions or pool two
consecutive orders together (leaving all murtage numbers $m(J_n(1))$ and the compact $\gamma$-sets
of $J_6(1)$, $J_7(1)$, and $J_8(1)$ unaffected; see `JacoMurtage.lean` for compactness on
$J_{12}(1)$ and $J_{13}(1)$):

- **Line 141 ($J_6(1)$, $J_7(1)$, and $J_8(1)$)**: Pooling $J_6(1)$ and $J_7(1)$, line 141 lists
  $\{v_1, v_4\}, \{v_1, v_5\}, \{v_2, v_4\}, \{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}$; these six
  sets are the exact $\gamma$-sets of $J_7(1)$
  (`Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_seven_two`), whereas $J_6(1)$ has
  vertices $v_1, \dots, v_6$ and its exact $\gamma$-sets are the first five sets
  (`Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_six_two`). For $J_8(1)$, line 141
  lists $\{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}$, omitting the non-compact $\gamma$-set
  $\{v_1, v_5\}$ (`Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_eight_zero_four` and
  `Papers.«arxiv-1410.8328».dominatingSetsOfCard_jacoGraph_eight_two`).
- **Line 144 ($J_{12}(1)$ and $J_{13}(1)$)**: Line 144 states that
  $\{v_1, v_3, v_8\}, \{v_1, v_3, v_9\}, \{v_1, v_3, v_{10}\}$ are "the $\gamma$-sets" of
  $J_{12}(1)$ and $J_{13}(1)$. These three sets are the exact $\gamma$-sets containing
  $\{v_1, v_3\}$
  (`Papers.«arxiv-1410.8328».mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff`), whereas
  other $\gamma$-sets of cardinality $3$ not containing $v_1$ also exist, such as
  $\{v_2, v_5, v_8\}$ (`Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_one_four_seven`).
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. Two-Vertex Dominating Sets and $\gamma$-Sets for $4 \le n \le 11$ -/

private lemma isDominatingSet_iff_forall_exists_mem_closedNeighborSet {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    G.IsDominatingSet S ↔ ∀ y : V, ∃ x ∈ S, y ∈ G.closedNeighborSet x := by
  rw [G.isDominatingSet_iff_setClosedNeighborSet_eq_univ,
    G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.eq_univ_iff_forall]
  simp

private lemma sub_jacoInDegree_eq_one_iff {i : ℕ} : i - jacoInDegree i = 1 ↔ i = 1 ∨ i = 2 := by
  by_cases hi : i < 3
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp
  · have hm := monotone_sub_jacoInDegree (show 3 ≤ i by omega)
    simp only [jacoInDegree_three] at hm; omega

private lemma sub_jacoInDegree_le_three_iff {i : ℕ} : i - jacoInDegree i ≤ 3 ↔ i ≤ 5 := by
  by_cases hi : i ≤ 5
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hm := monotone_sub_jacoInDegree (show 6 ≤ i by omega)
    simp only [jacoInDegree_six] at hm; omega

private lemma sub_jacoInDegree_le_four_iff {i : ℕ} : i - jacoInDegree i ≤ 4 ↔ i ≤ 7 := by
  by_cases hi : i ≤ 7
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hm := monotone_sub_jacoInDegree (show 8 ≤ i by omega)
    simp only [jacoInDegree_eight] at hm; omega

private lemma sub_jacoInDegree_le_six_iff {i : ℕ} : i - jacoInDegree i ≤ 6 ↔ i ≤ 10 := by
  by_cases hi : i ≤ 10
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hm := monotone_sub_jacoInDegree (show 11 ≤ i by omega)
    simp only [jacoInDegree_eleven] at hm; omega

/-- Exact interval criterion for a two-vertex set `{a, b}` (`a < b`) to dominate `jacoGraph n`. -/
theorem isDominatingSet_jacoGraph_pair_iff {n : ℕ} {a b : Fin n} (hab : a < b) :
    (jacoGraph n).IsDominatingSet ({a, b} : Set (Fin n)) ↔
      (a.val + 1) - jacoInDegree (a.val + 1) = 1 ∧
        n ≤ jacoReach (b.val + 1) ∧
        (b.val + 1) - jacoInDegree (b.val + 1) ≤ jacoReach (a.val + 1) + 1 := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  have hla_pos : 1 ≤ (a.val + 1) - jacoInDegree (a.val + 1) := by
    have := jacoInDegree_lt (i := a.val + 1) (by omega); omega
  have hl_mono : (a.val + 1) - jacoInDegree (a.val + 1) ≤
      (b.val + 1) - jacoInDegree (b.val + 1) :=
    monotone_sub_jacoInDegree (by omega)
  have hr_lt : jacoReach (a.val + 1) < jacoReach (b.val + 1) :=
    strictMono_jacoReach (by omega)
  rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
  refine ⟨fun hdom ↦ ?_, fun ⟨h1, h2, h3⟩ y ↦ ?_⟩
  · have hfirst : ∃ x ∈ ({a, b} : Set (Fin n)),
        (⟨0, by omega⟩ : Fin n) ∈ (jacoGraph n).closedNeighborSet x := hdom ⟨0, by omega⟩
    have h1 : (a.val + 1) - jacoInDegree (a.val + 1) = 1 := by
      rcases hfirst with ⟨x, hx, hmem⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
      rcases hx with rfl | rfl <;> dsimp at hmem <;> omega
    have hlast : ∃ x ∈ ({a, b} : Set (Fin n)),
        (⟨n - 1, by omega⟩ : Fin n) ∈ (jacoGraph n).closedNeighborSet x := hdom ⟨n - 1, by omega⟩
    have h2 : n ≤ jacoReach (b.val + 1) := by
      rcases hlast with ⟨x, hx, hmem⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
      rcases hx with rfl | rfl <;> dsimp at hmem <;> omega
    refine ⟨h1, h2, ?_⟩
    by_contra! hgap
    have hra_lt_n : jacoReach (a.val + 1) < n := by omega
    obtain ⟨x, hx, hmem⟩ := hdom ⟨jacoReach (a.val + 1), hra_lt_n⟩
    rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
    rcases hx with rfl | rfl <;> dsimp at hmem <;> omega
  · by_cases hy : y.val + 1 ≤ jacoReach (a.val + 1)
    · refine ⟨a, .inl rfl, mem_closedNeighborSet_jacoGraph_iff_nat.mpr ⟨by omega, hy⟩⟩
    · refine ⟨b, .inr rfl, mem_closedNeighborSet_jacoGraph_iff_nat.mpr ⟨by omega, by omega⟩⟩

private def jacoGoodPair (n : ℕ) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧
    ((p.1.val = 0 ∧
        ((p.2.val = 1 ∧ n ≤ 3) ∨ (p.2.val = 2 ∧ n ≤ 5) ∨
          (p.2.val = 3 ∧ n ≤ 7) ∨ (p.2.val = 4 ∧ n ≤ 8))) ∨
      (p.1.val = 1 ∧
        ((p.2.val = 2 ∧ n ≤ 5) ∨ (p.2.val = 3 ∧ n ≤ 7) ∨ (p.2.val = 4 ∧ n ≤ 8) ∨
          (p.2.val = 5 ∧ n ≤ 10) ∨ (p.2.val = 6 ∧ n ≤ 11))))

private instance instDecidablePredJacoGoodPair (n : ℕ) : DecidablePred (jacoGoodPair n) :=
  fun p ↦ inferInstanceAs <| Decidable <|
    p.1 < p.2 ∧
      ((p.1.val = 0 ∧
          ((p.2.val = 1 ∧ n ≤ 3) ∨ (p.2.val = 2 ∧ n ≤ 5) ∨
            (p.2.val = 3 ∧ n ≤ 7) ∨ (p.2.val = 4 ∧ n ≤ 8))) ∨
        (p.1.val = 1 ∧
          ((p.2.val = 2 ∧ n ≤ 5) ∨ (p.2.val = 3 ∧ n ≤ 7) ∨ (p.2.val = 4 ∧ n ≤ 8) ∨
            (p.2.val = 5 ∧ n ≤ 10) ∨ (p.2.val = 6 ∧ n ≤ 11))))

private lemma jacoGoodPair_iff_isDominatingSet {n : ℕ} {a b : Fin n} (hab : a < b) :
    (jacoGraph n).IsDominatingSet ({a, b} : Set (Fin n)) ↔ jacoGoodPair n (a, b) := by
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  rw [isDominatingSet_jacoGraph_pair_iff hab, sub_jacoInDegree_eq_one_iff]
  simp only [jacoGoodPair, hab, true_and]
  refine ⟨fun ⟨ha, hreach, hgap⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases ha with ha0 | ha1
    · left
      rw [ha0, jacoReach_one, show 2 + 1 = 3 from rfl,
        sub_jacoInDegree_le_three_iff] at hgap
      refine ⟨by omega, ?_⟩
      rcases (show b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 by omega) with
        hb | hb | hb | hb <;> (rw [hb] at hreach ⊢; simp at hreach; omega)
    · right
      rw [ha1, jacoReach_two, show 3 + 1 = 4 from rfl, sub_jacoInDegree_le_four_iff] at hgap
      refine ⟨by omega, ?_⟩
      rcases (show b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 by omega) with
        hb | hb | hb | hb | hb <;> (rw [hb] at hreach ⊢; simp at hreach; omega)
  · rcases h with ⟨ha0, hb⟩ | ⟨ha1, hb⟩
    · refine ⟨.inl (by omega), ?_⟩
      rw [ha0]; simp only [Nat.zero_add, jacoReach_one, show 2 + 1 = 3 from rfl,
        sub_jacoInDegree_le_three_iff]
      rcases hb with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ <;> (rw [hb]; simp; omega)
    · refine ⟨.inr (by omega), ?_⟩
      rw [ha1]; simp only [Nat.reduceAdd, jacoReach_two, sub_jacoInDegree_le_four_iff]
      rcases hb with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb, hn⟩ <;>
        (rw [hb]; simp; omega)

private lemma dominatingSetsOfCard_jacoGraph_two_eq_image (n : ℕ) :
    (jacoGraph n).dominatingSetsOfCard 2 =
      ((Finset.univ.filter (jacoGoodPair n)).image fun p ↦ {p.1, p.2}) := by
  ext S
  rw [mem_dominatingSetsOfCard, Finset.mem_image]
  refine ⟨fun ⟨hdom, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (jacoGoodPair_iff_isDominatingSet hlt).mp (by simpa using hdom)
    · rw [Finset.pair_comm u v] at hdom ⊢
      refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (jacoGoodPair_iff_isDominatingSet hgt).mp (by simpa using hdom)
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    have hgood : jacoGoodPair n (a, b) := (Finset.mem_filter.mp hp).2
    have hdom := (jacoGoodPair_iff_isDominatingSet hgood.1).mpr hgood
    exact ⟨by simpa using hdom, Finset.card_pair hgood.1.ne⟩

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 4`:
in 1-based indexing, $\{\{v_1, v_3\}, \{v_1, v_4\}, \{v_2, v_3\}, \{v_2, v_4\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_four_two :
    (jacoGraph 4).dominatingSetsOfCard 2 = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 5`:
in 1-based indexing,
$\{\{v_1, v_3\}, \{v_1, v_4\}, \{v_1, v_5\}, \{v_2, v_3\}, \{v_2, v_4\}, \{v_2, v_5\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_five_two :
    (jacoGraph 5).dominatingSetsOfCard 2 = {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 6`:
in 1-based indexing,
$\{\{v_1, v_4\}, \{v_1, v_5\}, \{v_2, v_4\}, \{v_2, v_5\}, \{v_2, v_6\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_six_two :
    (jacoGraph 6).dominatingSetsOfCard 2 = {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {1, 5}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 7`:
in 1-based indexing,
$\{\{v_1, v_4\}, \{v_1, v_5\}, \{v_2, v_4\}, \{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_seven_two :
    (jacoGraph 7).dominatingSetsOfCard 2 = {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {1, 5}, {1, 6}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- In `jacoGraph 8`, `{0, 4}` (1-based $\{v_1, v_5\}$) is a dominating set of cardinality `2`. -/
theorem isDominatingSet_jacoGraph_eight_zero_four :
    (jacoGraph 8).IsDominatingSet ({0, 4} : Set (Fin 8)) := by
  rw [isDominatingSet_jacoGraph_pair_iff (by decide : (0 : Fin 8) < 4)]
  change (0 + 1) - jacoInDegree (0 + 1) = 1 ∧ 8 ≤ jacoReach (4 + 1) ∧
    (4 + 1) - jacoInDegree (4 + 1) ≤ jacoReach (0 + 1) + 1
  simp

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 8`:
in 1-based indexing, $\{\{v_1, v_5\}, \{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_eight_two :
    (jacoGraph 8).dominatingSetsOfCard 2 = {{0, 4}, {1, 4}, {1, 5}, {1, 6}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 9`:
in 1-based indexing, $\{\{v_2, v_6\}, \{v_2, v_7\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_nine_two :
    (jacoGraph 9).dominatingSetsOfCard 2 = {{1, 5}, {1, 6}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- Exact family of minimum dominating sets ($\gamma$-sets) of `jacoGraph 10`:
in 1-based indexing, $\{\{v_2, v_6\}, \{v_2, v_7\}\}$. -/
theorem dominatingSetsOfCard_jacoGraph_ten_two :
    (jacoGraph 10).dominatingSetsOfCard 2 = {{1, 5}, {1, 6}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-- `jacoGraph 11` has a unique minimum dominating set ($\gamma$-set), namely `{1, 6}`
(1-based $\{v_2, v_7\}$). -/
theorem dominatingSetsOfCard_jacoGraph_eleven_two :
    (jacoGraph 11).dominatingSetsOfCard 2 = {{1, 6}} := by
  rw [dominatingSetsOfCard_jacoGraph_two_eq_image]; decide

/-! ### 2. Three-Vertex Dominating Sets and $\gamma$-Sets for $12 \le n \le 13$ -/

/-- Exact interval criterion for a three-vertex set `{a, b, c}` (`a < b < c`) to dominate
`jacoGraph n`. -/
theorem isDominatingSet_jacoGraph_triple_iff {n : ℕ} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) :
    (jacoGraph n).IsDominatingSet ({a, b, c} : Set (Fin n)) ↔
      (a.val + 1) - jacoInDegree (a.val + 1) = 1 ∧
        n ≤ jacoReach (c.val + 1) ∧
        (n ≤ jacoReach (a.val + 1) ∨
          ((b.val + 1) - jacoInDegree (b.val + 1) ≤ jacoReach (a.val + 1) + 1 ∧
            (n ≤ jacoReach (b.val + 1) ∨
              (c.val + 1) - jacoInDegree (c.val + 1) ≤ jacoReach (b.val + 1) + 1))) := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  have hbc_val : b.val < c.val := Fin.lt_def.mp hbc
  have hla_pos : 1 ≤ (a.val + 1) - jacoInDegree (a.val + 1) := by
    have := jacoInDegree_lt (i := a.val + 1) (by omega); omega
  have hlab : (a.val + 1) - jacoInDegree (a.val + 1) ≤
      (b.val + 1) - jacoInDegree (b.val + 1) :=
    monotone_sub_jacoInDegree (by omega)
  have hlbc : (b.val + 1) - jacoInDegree (b.val + 1) ≤
      (c.val + 1) - jacoInDegree (c.val + 1) :=
    monotone_sub_jacoInDegree (by omega)
  have hrab : jacoReach (a.val + 1) < jacoReach (b.val + 1) :=
    strictMono_jacoReach (by omega)
  have hrbc : jacoReach (b.val + 1) < jacoReach (c.val + 1) :=
    strictMono_jacoReach (by omega)
  rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
  refine ⟨fun hdom ↦ ?_, fun ⟨h1, h2, h3⟩ y ↦ ?_⟩
  · have h1 : (a.val + 1) - jacoInDegree (a.val + 1) = 1 := by
      obtain ⟨x, hx, hmem⟩ := hdom ⟨0, by omega⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
      rcases hx with rfl | rfl | rfl <;> dsimp at hmem <;> omega
    have h2 : n ≤ jacoReach (c.val + 1) := by
      obtain ⟨x, hx, hmem⟩ := hdom ⟨n - 1, by omega⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
      rcases hx with rfl | rfl | rfl <;> dsimp at hmem <;> omega
    refine ⟨h1, h2, ?_⟩
    by_cases hra : n ≤ jacoReach (a.val + 1)
    · exact .inl hra
    · right
      have hgap_ab : (b.val + 1) - jacoInDegree (b.val + 1) ≤
          jacoReach (a.val + 1) + 1 := by
        obtain ⟨x, hx, hmem⟩ := hdom ⟨jacoReach (a.val + 1), by omega⟩
        rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
        rcases hx with rfl | rfl | rfl <;> dsimp at hmem <;> omega
      refine ⟨hgap_ab, ?_⟩
      by_cases hrb : n ≤ jacoReach (b.val + 1)
      · exact .inl hrb
      · right
        obtain ⟨x, hx, hmem⟩ := hdom ⟨jacoReach (b.val + 1), by omega⟩
        rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hmem
        rcases hx with rfl | rfl | rfl <;> dsimp at hmem <;> omega
  · by_cases hya : y.val + 1 ≤ jacoReach (a.val + 1)
    · exact ⟨a, .inl rfl, mem_closedNeighborSet_jacoGraph_iff_nat.mpr ⟨by omega, hya⟩⟩
    · rcases h3 with hra | ⟨hgap_ab, hrb_or⟩
      · omega
      · by_cases hyb : y.val + 1 ≤ jacoReach (b.val + 1)
        · exact ⟨b, .inr (.inl rfl),
            mem_closedNeighborSet_jacoGraph_iff_nat.mpr ⟨by omega, hyb⟩⟩
        · rcases hrb_or with hrb | hgap_bc
          · omega
          · exact ⟨c, .inr (.inr rfl),
              mem_closedNeighborSet_jacoGraph_iff_nat.mpr ⟨by omega, by omega⟩⟩

/-- In `jacoGraph n` for `12 ≤ n ≤ 13`, the 3-element dominating sets containing `{0, 2}`
(1-based $\{v_1, v_3\}$) are precisely `{0, 2, c}` with `c.val ∈ {7, 8, 9}`
(1-based $\{v_1, v_3, v_8\}, \{v_1, v_3, v_9\}, \{v_1, v_3, v_{10}\}$). -/
theorem mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff {n : ℕ} (hn12 : 12 ≤ n)
    (hn13 : n ≤ 13) {c : Fin n} (hc : 2 < c.val) :
    ({⟨0, by omega⟩, ⟨2, by omega⟩, c} : Finset (Fin n)) ∈
      (jacoGraph n).dominatingSetsOfCard 3 ↔
      c.val = 7 ∨ c.val = 8 ∨ c.val = 9 := by
  have hcard : ({⟨0, by omega⟩, ⟨2, by omega⟩, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [mem_dominatingSetsOfCard, and_iff_left hcard]
  have hab : (⟨0, by omega⟩ : Fin n) < ⟨2, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hbc : (⟨2, by omega⟩ : Fin n) < c := Fin.lt_def.mpr hc
  have hcoe : (({⟨0, by omega⟩, ⟨2, by omega⟩, c} : Finset (Fin n)) : Set (Fin n)) =
      ({⟨0, by omega⟩, ⟨2, by omega⟩, c} : Set (Fin n)) := by simp
  rw [hcoe, isDominatingSet_jacoGraph_triple_iff hab hbc]
  dsimp only; simp only [Nat.zero_add, jacoInDegree_one, Nat.sub_zero, jacoReach_one,
    Nat.reduceAdd, jacoInDegree_three, Nat.reduceSub, jacoReach_three, true_and]
  have hn_not2 : ¬ n ≤ 2 := by omega
  have hn_not5 : ¬ n ≤ 5 := by omega
  simp only [hn_not2, hn_not5, false_or, sub_jacoInDegree_le_six_iff]
  refine ⟨fun ⟨hr, hle10⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hc7 : 7 ≤ c.val := by
      by_contra! hlt
      have hm := monotone_jacoReach (show c.val + 1 ≤ 7 by omega)
      rw [jacoReach_seven] at hm; omega
    omega
  · rcases h with hc7 | hc8 | hc9 <;> [rw [hc7]; rw [hc8]; rw [hc9]] <;> simp <;> omega

/-- In `jacoGraph n` for `12 ≤ n ≤ 13`, `{1, 4, 7}` (1-based $\{v_2, v_5, v_8\}$) is a 3-element
dominating set not containing $v_1$. -/
theorem isDominatingSet_jacoGraph_one_four_seven {n : ℕ} (hn12 : 12 ≤ n) (hn13 : n ≤ 13) :
    (jacoGraph n).IsDominatingSet
      ({⟨1, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩} : Set (Fin n)) := by
  have hab : (⟨1, by omega⟩ : Fin n) < ⟨4, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hbc : (⟨4, by omega⟩ : Fin n) < ⟨7, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  rw [isDominatingSet_jacoGraph_triple_iff hab hbc]
  change (1 + 1) - jacoInDegree (1 + 1) = 1 ∧
    n ≤ jacoReach (7 + 1) ∧
    (n ≤ jacoReach (1 + 1) ∨
      ((4 + 1) - jacoInDegree (4 + 1) ≤ jacoReach (1 + 1) + 1 ∧
        (n ≤ jacoReach (4 + 1) ∨
          (7 + 1) - jacoInDegree (7 + 1) ≤ jacoReach (4 + 1) + 1)))
  simp only [Nat.reduceAdd, jacoInDegree_two, Nat.reduceSub, jacoReach_eight,
    jacoInDegree_five, jacoReach_two, jacoInDegree_eight, jacoReach_five,
    true_and]
  exact ⟨by omega, .inr ⟨by decide, .inr (by decide)⟩⟩

end Papers.arxiv_1410_8328
