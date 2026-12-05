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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Domination.Basic

/-!
# Jaco Graphs $J_\infty(1)$ and $J_n(1)$: Directed and Simple Graph Structure

This module formalizes the introductory definitions and structural properties of Section 2 of
Johan Kok and Susanth C, *"Contemplating some invariants of the Jaco Graph,
$J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1` (`main.tex`,
lines 56–57), including the 1-based Jaco in-degree and reach sequences, the infinite directed Jaco
graph $J_\infty(1)$ on `ℕ+`, its four fundamental properties, the finite directed Jaco graph
$J_n(1)$ on `Fin n`, its induced-subdigraph isomorphism with $J_\infty(1)$, and the underlying
simple Jaco graph together with connectivity, closed-neighborhood interval laws, and vertex degrees.

## Main declarations

- **1-based Jaco in-degree and reach recurrence**:
  `Papers.«arxiv-1410.8328».jacoInDegree`, `Papers.«arxiv-1410.8328».jacoReach`,
  `Papers.«arxiv-1410.8328».jacoInDegree_lt`, `Papers.«arxiv-1410.8328».succ_le_jacoReach`,
  `Papers.«arxiv-1410.8328».one_le_jacoInDegree`,
  `Papers.«arxiv-1410.8328».jacoInDegree_succ_eq_or_eq_succ`,
  `Papers.«arxiv-1410.8328».jacoReach_succ_eq_or_eq`,
  `Papers.«arxiv-1410.8328».strictMono_jacoReach`,
  `Papers.«arxiv-1410.8328».monotone_jacoInDegree`,
  `Papers.«arxiv-1410.8328».monotone_sub_jacoInDegree`,
  `Papers.«arxiv-1410.8328».le_jacoReach_iff_sub_jacoInDegree_le`.
- **Infinite and finite directed Jaco graphs**:
  `Papers.«arxiv-1410.8328».jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».finite_inNeighborSet_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».finite_outNeighborSet_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».ncard_inNeighborSet_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».ncard_outNeighborSet_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».jacoInfDigraph_adj_iff_inNeighborSet`,
  `Papers.«arxiv-1410.8328».jacoInfDigraph_lt_of_adj`,
  `Papers.«arxiv-1410.8328».isOriented_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».jacoInfDigraph_adj_of_between`,
  `Papers.«arxiv-1410.8328».exists_isLeast_inNeighborSet_jacoInfDigraph`,
  `Papers.«arxiv-1410.8328».jacoInfDigraph_totalDegree_eq`,
  `Papers.«arxiv-1410.8328».ncard_neighborSet_jacoInfDigraph_toSimpleGraphInclusive`,
  `Papers.«arxiv-1410.8328».jacoDigraph`, `Papers.«arxiv-1410.8328».jacoDigraphIsoInduce`,
  `Papers.«arxiv-1410.8328».inDegree_jacoDigraph`, `Papers.«arxiv-1410.8328».outDegree_jacoDigraph`,
  `Papers.«arxiv-1410.8328».jacoDigraph_adj_iff_inDegree`.
- **Underlying simple Jaco graph, connectivity, neighborhoods, and degrees**:
  `Papers.«arxiv-1410.8328».jacoGraph`, `Papers.«arxiv-1410.8328».jacoGraph_adj_iff`,
  `Papers.«arxiv-1410.8328».jacoGraph_connected`,
  `Papers.«arxiv-1410.8328».mem_closedNeighborSet_jacoGraph_iff`,
  `Papers.«arxiv-1410.8328».degree_jacoGraph`, `Papers.«arxiv-1410.8328».degree_jacoGraph_le`,
  `Papers.«arxiv-1410.8328».jacoGraph_adj_zero_iff`,
  `Papers.«arxiv-1410.8328».degree_jacoGraph_zero`,
  `Papers.«arxiv-1410.8328».jacoGraph_adj_one_iff`,
  `Papers.«arxiv-1410.8328».degree_jacoGraph_one`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Section 2, line 57 (definition and four fundamental properties of $J_\infty(1)$ and $J_n(1)$):
    `Papers.«arxiv-1410.8328».jacoInDegree`, `Papers.«arxiv-1410.8328».jacoInfDigraph`,
    `Papers.«arxiv-1410.8328».jacoInfDigraph_adj_iff_inNeighborSet`,
    `Papers.«arxiv-1410.8328».jacoInfDigraph_lt_of_adj`,
    `Papers.«arxiv-1410.8328».jacoInfDigraph_adj_of_between`,
    `Papers.«arxiv-1410.8328».exists_isLeast_inNeighborSet_jacoInfDigraph`,
    `Papers.«arxiv-1410.8328».jacoInfDigraph_totalDegree_eq`,
    `Papers.«arxiv-1410.8328».ncard_neighborSet_jacoInfDigraph_toSimpleGraphInclusive`,
    `Papers.«arxiv-1410.8328».jacoDigraph`, `Papers.«arxiv-1410.8328».jacoDigraphIsoInduce`,
    `Papers.«arxiv-1410.8328».jacoGraph`, `Papers.«arxiv-1410.8328».degree_jacoGraph_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. 1-Based Jaco In-Degree and Reach Sequence -/

/-- The 1-based Jaco in-degree sequence $d^-(v_j)$ of the infinite order-1 Jaco digraph:
`jacoInDegree 0 = 0`, and for `j ≥ 1`, `jacoInDegree j` counts `i ∈ [1, j - 1]` satisfying
`j ≤ 2 * i - jacoInDegree i`. -/
def jacoInDegree : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    ((Finset.Ico 1 (j + 1)).attach.filter fun i ↦
      j + 1 ≤ 2 * i.1 - jacoInDegree i.1).card
termination_by j => j
decreasing_by
  all_goals
    cases ‹↥(Finset.Ico 1 (_ + 1))› with
    | mk x hx => have := (Finset.mem_Ico.mp hx).2; omega

/-- Unattached Finset-filter characterization of `jacoInDegree` valid for all `j : ℕ`. -/
lemma jacoInDegree_def (j : ℕ) :
    jacoInDegree j = ((Finset.Ico 1 j).filter fun i ↦ j ≤ 2 * i - jacoInDegree i).card := by
  rcases j with _ | j
  · rw [jacoInDegree]; simp
  · rw [jacoInDegree]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

/-- The 1-based Jaco reach $r(i) = 2i - d^-(v_i)$, the largest 1-based vertex index reached by a
directed arc from $v_i$ in $J_\infty(1)$. -/
def jacoReach (i : ℕ) : ℕ := 2 * i - jacoInDegree i

/-- Definitional unfolding of `jacoReach`. -/
lemma jacoReach_def (i : ℕ) : jacoReach i = 2 * i - jacoInDegree i := by rfl

/-- Characterization of `jacoInDegree` in terms of `jacoReach`. -/
theorem jacoInDegree_eq_card_filter_jacoReach (j : ℕ) :
    jacoInDegree j = ((Finset.Ico 1 j).filter fun i ↦ j ≤ jacoReach i).card :=
  jacoInDegree_def j

/-- `jacoInDegree` vanishes at `0`. -/
@[simp, grind =] theorem jacoInDegree_zero : jacoInDegree 0 = 0 := by rw [jacoInDegree_def]; simp
/-- Vertex $v_1$ has Jaco in-degree `0`. -/
@[simp, grind =] theorem jacoInDegree_one : jacoInDegree 1 = 0 := by rw [jacoInDegree_def]; simp
/-- `jacoReach` vanishes at `0`. -/
@[simp, grind =] theorem jacoReach_zero : jacoReach 0 = 0 := by simp [jacoReach_def]
/-- Vertex $v_1$ has Jaco reach `2`. -/
@[simp, grind =] theorem jacoReach_one : jacoReach 1 = 2 := by simp [jacoReach_def]
/-- Vertex $v_2$ has Jaco in-degree `1`. -/
@[simp] theorem jacoInDegree_two : jacoInDegree 2 = 1 := by
  rw [jacoInDegree_eq_card_filter_jacoReach, show Finset.Ico 1 2 = {1} from by decide,
    Finset.filter_singleton]; simp
/-- Vertex $v_2$ has Jaco reach `3`. -/
@[simp] theorem jacoReach_two : jacoReach 2 = 3 := by simp [jacoReach_def]
/-- Vertex $v_3$ has Jaco in-degree `1`. -/
@[simp] theorem jacoInDegree_three : jacoInDegree 3 = 1 := by
  rw [jacoInDegree_eq_card_filter_jacoReach, show Finset.Ico 1 3 = {1, 2} from by decide,
    Finset.filter_insert, Finset.filter_singleton]; simp
/-- Vertex $v_3$ has Jaco reach `5`. -/
@[simp] theorem jacoReach_three : jacoReach 3 = 5 := by simp [jacoReach_def]
/-- Vertex $v_4$ has Jaco in-degree `1`. -/
@[simp] theorem jacoInDegree_four : jacoInDegree 4 = 1 := by
  rw [jacoInDegree_eq_card_filter_jacoReach, show Finset.Ico 1 4 = {1, 2, 3} from by decide,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]; simp
/-- Vertex $v_4$ has Jaco reach `7`. -/
@[simp] theorem jacoReach_four : jacoReach 4 = 7 := by simp [jacoReach_def]
/-- Vertex $v_5$ has Jaco in-degree `2`. -/
@[simp] theorem jacoInDegree_five : jacoInDegree 5 = 2 := by
  rw [jacoInDegree_eq_card_filter_jacoReach, show Finset.Ico 1 5 = {1, 2, 3, 4} from by decide,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]; simp
/-- Vertex $v_5$ has Jaco reach `8`. -/
@[simp] theorem jacoReach_five : jacoReach 5 = 8 := by simp [jacoReach_def]

/-- For every positive 1-based vertex index `i ≥ 1`, `jacoInDegree i < i`. -/
theorem jacoInDegree_lt {i : ℕ} (hi : 1 ≤ i) : jacoInDegree i < i := by
  rw [jacoInDegree_def]
  have hle := Finset.card_filter_le (Finset.Ico 1 i) (fun u ↦ i ≤ 2 * u - jacoInDegree u)
  rw [Nat.card_Ico] at hle
  omega

/-- Every positive 1-based vertex `i ≥ 1` reaches at least `i + 1`. -/
theorem succ_le_jacoReach {i : ℕ} (hi : 1 ≤ i) : i + 1 ≤ jacoReach i := by
  have hlt := jacoInDegree_lt hi
  rw [jacoReach_def]
  omega

/-- Every vertex `i ≥ 2` has positive Jaco in-degree (`1 ≤ jacoInDegree i`). -/
theorem one_le_jacoInDegree {i : ℕ} (hi : 2 ≤ i) : 1 ≤ jacoInDegree i := by
  rw [jacoInDegree_eq_card_filter_jacoReach]
  refine Finset.card_pos.mpr ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
    ?_⟩⟩
  have hr := succ_le_jacoReach (i := i - 1) (by omega)
  omega

private lemma jacoStep_coupled :
    ∀ j : ℕ, 1 ≤ j →
      StrictMonoOn jacoReach (Set.Icc 1 j) ∧
        ((jacoInDegree (j + 1) = jacoInDegree j ∧ jacoReach (j + 1) = jacoReach j + 2) ∨
          (jacoInDegree (j + 1) = jacoInDegree j + 1 ∧ jacoReach (j + 1) = jacoReach j + 1)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨fun a ha b hb hab ↦ ?_, .inr (by simp)⟩
    simp only [Set.mem_Icc] at ha hb; omega
  | succ j hj ih =>
    obtain ⟨hmono, hstep⟩ := ih
    have hlt_succ : jacoReach j < jacoReach (j + 1) := by
      rcases hstep with ⟨_, hr⟩ | ⟨_, hr⟩ <;> omega
    have hmono' : StrictMonoOn jacoReach (Set.Icc 1 (j + 1)) := by
      intro a ha b hb hab
      simp only [Set.mem_Icc] at ha hb
      by_cases hbj : b ≤ j
      · exact hmono ⟨ha.1, by omega⟩ ⟨hb.1, hbj⟩ hab
      · have hb_eq : b = j + 1 := by omega
        subst hb_eq
        by_cases haj : a = j
        · subst haj; exact hlt_succ
        · exact (hmono ⟨ha.1, by omega⟩ ⟨hj, le_rfl⟩ (by omega)).trans hlt_succ
    refine ⟨hmono', ?_⟩
    set k := j + 1
    have hk : 1 ≤ k := by omega
    let T := (Finset.Ico 1 k).filter fun u ↦ k + 1 ≤ jacoReach u
    let E := (Finset.Ico 1 k).filter fun u ↦ jacoReach u = k
    have hSk : jacoInDegree k = T.card + E.card := by
      rw [jacoInDegree_eq_card_filter_jacoReach, ← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [T, E, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]; omega
      · exact Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
    have hSk1 : jacoInDegree (k + 1) = T.card + 1 := by
      rw [jacoInDegree_eq_card_filter_jacoReach]
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hkr : k + 1 ≤ jacoReach k := succ_le_jacoReach hk
      have hk_notMem : k ∉ T := by simp [T]
      have hfilt : ((Finset.Ico 1 (k + 1)).filter fun u ↦ k + 1 ≤ jacoReach u) = insert k T := by
        rw [hIco, Finset.filter_insert]; simp only [hkr, ↓reduceIte]; rfl
      rw [hfilt, Finset.card_insert_of_notMem hk_notMem]
    have hE_le : E.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      obtain ⟨hm₁, hr₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hm₂, hr₂⟩ := Finset.mem_filter.mp hu₂
      exact hmono'.injOn ⟨(Finset.mem_Ico.mp hm₁).1, (Finset.mem_Ico.mp hm₁).2.le⟩
        ⟨(Finset.mem_Ico.mp hm₂).1, (Finset.mem_Ico.mp hm₂).2.le⟩ (hr₁.trans hr₂.symm)
    have hdeg_lt : jacoInDegree k < k := jacoInDegree_lt hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hE_le with hE0 | hE1
    · right
      have hdeg : jacoInDegree (k + 1) = jacoInDegree k + 1 := by omega
      exact ⟨hdeg, by simp only [jacoReach_def, hdeg]; omega⟩
    · left
      have hdeg : jacoInDegree (k + 1) = jacoInDegree k := by omega
      exact ⟨hdeg, by simp only [jacoReach_def, hdeg]; omega⟩

/-- Moving from `j ≥ 1` to `j + 1`, `jacoInDegree` either stays unchanged or increases by `1`. -/
theorem jacoInDegree_succ_eq_or_eq_succ {j : ℕ} (hj : 1 ≤ j) :
    jacoInDegree (j + 1) = jacoInDegree j ∨ jacoInDegree (j + 1) = jacoInDegree j + 1 :=
  (jacoStep_coupled j hj).2.imp And.left And.left

/-- Moving from `j ≥ 1` to `j + 1`, `jacoReach` increases by either `1` or `2`. -/
theorem jacoReach_succ_eq_or_eq {j : ℕ} (hj : 1 ≤ j) :
    jacoReach (j + 1) = jacoReach j + 1 ∨ jacoReach (j + 1) = jacoReach j + 2 := by
  rcases (jacoStep_coupled j hj).2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact .inr h
  · exact .inl h

/-- `jacoReach` is strictly monotone on `ℕ`. -/
theorem strictMono_jacoReach : StrictMono jacoReach := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | m
  · simp
  · rcases jacoReach_succ_eq_or_eq (j := m + 1) (by omega) with h | h <;> omega

/-- `jacoReach` is strictly monotone on `{i : ℕ | 1 ≤ i}`. -/
theorem strictMonoOn_jacoReach : StrictMonoOn jacoReach (Set.Ici 1) :=
  fun _ _ _ _ hab ↦ strictMono_jacoReach hab

/-- `jacoReach` is monotone on `ℕ`. -/
theorem monotone_jacoReach : Monotone jacoReach := strictMono_jacoReach.monotone

/-- `jacoInDegree` is monotone on `ℕ`. -/
theorem monotone_jacoInDegree : Monotone jacoInDegree := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | m
  · simp
  · rcases jacoInDegree_succ_eq_or_eq_succ (j := m + 1) (by omega) with h | h <;> omega

/-- The infinite Jaco out-degree sequence `i ↦ i - jacoInDegree i` is monotone on `ℕ`. -/
theorem monotone_sub_jacoInDegree : Monotone (fun i ↦ i - jacoInDegree i) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | m
  · simp
  · have hlt := jacoInDegree_lt (i := m + 1) (by omega)
    rcases jacoInDegree_succ_eq_or_eq_succ (j := m + 1) (by omega) with h | h <;> omega

private lemma filter_le_jacoReach_eq_Ico (j : ℕ) :
    ((Finset.Ico 1 j).filter fun i ↦ j ≤ jacoReach i) = Finset.Ico (j - jacoInDegree j) j := by
  set S := (Finset.Ico 1 j).filter fun i ↦ j ≤ jacoReach i
  have hcard : S.card = jacoInDegree j := (jacoInDegree_eq_card_filter_jacoReach j).symm
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_bounds : 1 ≤ m ∧ m < j := Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1
    have hm_reach : j ≤ jacoReach m := (Finset.mem_filter.mp hm_mem).2
    have hS_eq : S = Finset.Ico m j := by
      ext u; simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨⟨hu1, huj⟩, hr⟩ ↦ ⟨Finset.min'_le S u
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, huj⟩, hr⟩), huj⟩,
        fun ⟨hmu, huj⟩ ↦ ⟨⟨by omega, huj⟩, hm_reach.trans (monotone_jacoReach hmu)⟩⟩
    have hm_val : m = j - jacoInDegree j := by
      have hc : S.card = j - m := by rw [hS_eq, Nat.card_Ico]
      omega
    rw [← hm_val, hS_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hdeg0 : jacoInDegree j = 0 := by rw [← hcard, hS, Finset.card_empty]
    rw [hS, hdeg0, Nat.sub_zero, Finset.Ico_self]

/-- Contiguous tail characterization of Jaco reach: for `1 ≤ i` and `i < j`, vertex `i` reaches `j`
if and only if `j - jacoInDegree j ≤ i`. -/
theorem le_jacoReach_iff_sub_jacoInDegree_le {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    j ≤ jacoReach i ↔ j - jacoInDegree j ≤ i := by
  have hmem : i ∈ ((Finset.Ico 1 j).filter fun u ↦ j ≤ jacoReach u) ↔
      i ∈ Finset.Ico (j - jacoInDegree j) j := by rw [filter_le_jacoReach_eq_Ico j]
  simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
  exact ⟨fun h ↦ (hmem.mp ⟨⟨hi, hij⟩, h⟩).1, fun h ↦ (hmem.mpr ⟨h, hij⟩).2⟩

/-! ### 2. Infinite and Finite Directed Jaco Graphs $J_\infty(1)$ and $J_n(1)$ -/

/-- The infinite order-1 directed Jaco graph $J_\infty(1)$ on positive natural numbers `ℕ+`, where
an arc `(i, j)` exists if and only if `i < j` and `(j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i`. -/
def jacoInfDigraph : Digraph ℕ+ where
  Adj i j := i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree (i : ℕ)

/-- Definitional unfolding of `jacoInfDigraph`. -/
lemma jacoInfDigraph_def :
    jacoInfDigraph =
      ⟨fun i j : ℕ+ ↦ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree (i : ℕ)⟩ := by rfl

/-- Adjacency characterization for `jacoInfDigraph`. -/
@[simp, grind =]
theorem jacoInfDigraph_adj {i j : ℕ+} :
    jacoInfDigraph.Adj i j ↔ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree (i : ℕ) := .rfl

/-- Decidable adjacency on `jacoInfDigraph`. -/
instance instDecidableRelJacoInfDigraphAdj : DecidableRel jacoInfDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree (i : ℕ)))

private lemma image_val_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    PNat.val '' (jacoInfDigraph.inNeighborSet j) =
      (((Finset.Ico 1 (j : ℕ)).filter fun i ↦ (j : ℕ) ≤ 2 * i - jacoInDegree i : Finset ℕ) :
        Set ℕ) := by
  ext m
  simp only [Set.mem_image, mem_inNeighborSet_iff, jacoInfDigraph_adj, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Ico]
  exact ⟨by rintro ⟨i, ⟨hij, hr⟩, rfl⟩; exact ⟨⟨i.pos, hij⟩, hr⟩,
    by rintro ⟨⟨hm1, hmj⟩, hr⟩; exact ⟨⟨m, hm1⟩, ⟨hmj, hr⟩, rfl⟩⟩

private lemma image_val_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    PNat.val '' (jacoInfDigraph.outNeighborSet i) =
      (Finset.Ioc (i : ℕ) (jacoReach (i : ℕ)) : Set ℕ) := by
  ext m
  simp only [Set.mem_image, mem_outNeighborSet_iff, jacoInfDigraph_adj, jacoReach_def,
    Finset.mem_coe, Finset.mem_Ioc]
  exact ⟨by rintro ⟨j, ⟨hij, hr⟩, rfl⟩; exact ⟨hij, hr⟩,
    by rintro ⟨him, hr⟩; exact ⟨⟨m, lt_trans i.pos him⟩, ⟨him, hr⟩, rfl⟩⟩

/-- Every vertex in `jacoInfDigraph` has a finite in-neighborhood. -/
theorem finite_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    (jacoInfDigraph.inNeighborSet j).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [image_val_inNeighborSet_jacoInfDigraph]
  exact Finset.finite_toSet _

/-- Every vertex in `jacoInfDigraph` has a finite out-neighborhood. -/
theorem finite_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    (jacoInfDigraph.outNeighborSet i).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [image_val_outNeighborSet_jacoInfDigraph]
  exact Finset.finite_toSet _

/-- The `Set.ncard` of the in-neighborhood of `j` in `jacoInfDigraph` equals
`jacoInDegree (j : ℕ)`. -/
@[simp, grind =]
theorem ncard_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    (jacoInfDigraph.inNeighborSet j).ncard = jacoInDegree (j : ℕ) := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_val_inNeighborSet_jacoInfDigraph, Set.ncard_coe_finset, jacoInDegree_def]

/-- The `Set.ncard` of the out-neighborhood of `i` in `jacoInfDigraph` equals
`(i : ℕ) - jacoInDegree (i : ℕ)`. -/
@[simp, grind =]
theorem ncard_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    (jacoInfDigraph.outNeighborSet i).ncard = (i : ℕ) - jacoInDegree (i : ℕ) := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_val_outNeighborSet_jacoInfDigraph, Set.ncard_coe_finset, Nat.card_Ioc, jacoReach_def]
  have hlt := jacoInDegree_lt (i := (i : ℕ)) i.pos
  omega

/-- Self-referential defining characterization of $J_\infty(1)$: `(i, j)` is a directed arc in
`jacoInfDigraph` if and only if `i < j` and `(j : ℕ) ≤ 2 * (i : ℕ) - d^-(i)`. -/
theorem jacoInfDigraph_adj_iff_inNeighborSet {i j : ℕ+} :
    jacoInfDigraph.Adj i j ↔
      i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - (jacoInfDigraph.inNeighborSet i).ncard := by
  rw [ncard_inNeighborSet_jacoInfDigraph, jacoInfDigraph_adj]

/-- Fundamental property (1) of $J_\infty(1)$: the tail `i` of every arc `(i, j)` satisfies
`i < j`. -/
theorem jacoInfDigraph_lt_of_adj {i j : ℕ+} (h : jacoInfDigraph.Adj i j) : i < j := h.1

/-- `jacoInfDigraph` is an oriented (asymmetric) digraph. -/
theorem isOriented_jacoInfDigraph : jacoInfDigraph.IsOriented :=
  fun _ _ huv hvu ↦ lt_asymm huv.1 hvu.1

/-- Fundamental property (2) of $J_\infty(1)$: if `k` has an arc to `j` and `k < ℓ < j`, then `ℓ`
also has an arc to `j`. -/
theorem jacoInfDigraph_adj_of_between {k ℓ j : ℕ+} (hkj : jacoInfDigraph.Adj k j)
    (hkℓ : k < ℓ) (hℓj : ℓ < j) : jacoInfDigraph.Adj ℓ j := by
  refine ⟨hℓj, hkj.2.trans ?_⟩
  rw [← jacoReach_def, ← jacoReach_def]
  exact monotone_jacoReach hkℓ.le

/-- Every vertex `j ≥ 2` in $J_\infty(1)$ has a minimum incoming tail `k`, given explicitly by
`(k : ℕ) = (j : ℕ) - d^-(j)`. -/
theorem exists_isLeast_inNeighborSet_jacoInfDigraph {j : ℕ+} (hj : (2 : ℕ+) ≤ j) :
    ∃ k : ℕ+, IsLeast (jacoInfDigraph.inNeighborSet j) k ∧
      (k : ℕ) = (j : ℕ) - (jacoInfDigraph.inNeighborSet j).ncard := by
  have hj_nat : 2 ≤ (j : ℕ) := hj
  have hdeg_pos : 1 ≤ jacoInDegree (j : ℕ) := one_le_jacoInDegree hj_nat
  have hdeg_lt : jacoInDegree (j : ℕ) < (j : ℕ) := jacoInDegree_lt (by omega)
  let k : ℕ+ := ⟨(j : ℕ) - jacoInDegree (j : ℕ), by omega⟩
  refine ⟨k, ⟨?_, fun i hi ↦ ?_⟩, ?_⟩
  · rw [mem_inNeighborSet_iff, jacoInfDigraph_adj, ← jacoReach_def]
    have hkj : k < j := show (j : ℕ) - jacoInDegree (j : ℕ) < (j : ℕ) by omega
    exact ⟨hkj, (le_jacoReach_iff_sub_jacoInDegree_le k.pos hkj).mpr le_rfl⟩
  · rw [mem_inNeighborSet_iff, jacoInfDigraph_adj, ← jacoReach_def] at hi
    exact (le_jacoReach_iff_sub_jacoInDegree_le i.pos hi.1).mp hi.2
  · rw [ncard_inNeighborSet_jacoInfDigraph]; rfl

/-- Fundamental property (3) of $J_\infty(1)$: the total degree $d^-(v_k) + d^+(v_k)$ of every
vertex $v_k$ equals `k`. -/
theorem jacoInfDigraph_totalDegree_eq (k : ℕ+) :
    (jacoInfDigraph.inNeighborSet k).ncard + (jacoInfDigraph.outNeighborSet k).ncard = (k : ℕ) := by
  rw [ncard_inNeighborSet_jacoInfDigraph, ncard_outNeighborSet_jacoInfDigraph]
  have hlt := jacoInDegree_lt (i := (k : ℕ)) k.pos
  omega

/-- Undirected degree form of fundamental property (3): in the underlying simple graph
`jacoInfDigraph.toSimpleGraphInclusive` of $J_\infty(1)$, the neighborhood of every vertex `k` is
finite and has cardinality `k`. -/
theorem ncard_neighborSet_jacoInfDigraph_toSimpleGraphInclusive (k : ℕ+) :
    (jacoInfDigraph.toSimpleGraphInclusive.neighborSet k).Finite ∧
      (jacoInfDigraph.toSimpleGraphInclusive.neighborSet k).ncard = (k : ℕ) := by
  have horient : jacoInfDigraph.IsOrientationOf jacoInfDigraph.toSimpleGraphInclusive :=
    ⟨isOriented_jacoInfDigraph, rfl⟩
  have hunion : jacoInfDigraph.toSimpleGraphInclusive.neighborSet k =
      jacoInfDigraph.inNeighborSet k ∪ jacoInfDigraph.outNeighborSet k := by
    ext x
    simp only [mem_neighborSet, Set.mem_union, mem_inNeighborSet_iff, mem_outNeighborSet_iff]
    exact ⟨fun h ↦ (horient.adj_or_adj_of_adj h).symm,
      fun h ↦ h.elim (fun hxk ↦ (horient.adj_of_adj hxk).symm) horient.adj_of_adj⟩
  have hdisj : Disjoint (jacoInfDigraph.inNeighborSet k) (jacoInfDigraph.outNeighborSet k) :=
    Set.disjoint_left.mpr fun x hxin hxout ↦ isOriented_jacoInfDigraph hxin hxout
  have hfin : (jacoInfDigraph.toSimpleGraphInclusive.neighborSet k).Finite := by
    rw [hunion]
    exact (finite_inNeighborSet_jacoInfDigraph k).union (finite_outNeighborSet_jacoInfDigraph k)
  refine ⟨hfin, ?_⟩
  rw [hunion, Set.ncard_union_eq hdisj (finite_inNeighborSet_jacoInfDigraph k)
    (finite_outNeighborSet_jacoInfDigraph k), jacoInfDigraph_totalDegree_eq]

/-- The finite order-1 directed Jaco graph $J_n(1)$ on `Fin n` (with 0-based vertex `u` representing
the 1-based vertex $v_{u + 1}$). -/
def jacoDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u < v ∧ v.val + 1 ≤ 2 * (u.val + 1) - jacoInDegree (u.val + 1)

/-- Definitional unfolding of `jacoDigraph`. -/
lemma jacoDigraph_def (n : ℕ) :
    jacoDigraph n =
      ⟨fun u v : Fin n ↦
        u < v ∧ v.val + 1 ≤ 2 * (u.val + 1) - jacoInDegree (u.val + 1)⟩ := by rfl

/-- Adjacency characterization for `jacoDigraph`. -/
@[simp, grind =]
theorem jacoDigraph_adj {n : ℕ} {u v : Fin n} :
    (jacoDigraph n).Adj u v ↔
      u < v ∧ v.val + 1 ≤ 2 * (u.val + 1) - jacoInDegree (u.val + 1) := .rfl

/-- Decidable adjacency on `jacoDigraph n`. -/
instance instDecidableRelJacoDigraphAdj (n : ℕ) : DecidableRel (jacoDigraph n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u < v ∧ v.val + 1 ≤ 2 * (u.val + 1) - jacoInDegree (u.val + 1)))

/-- Every finite directed Jaco graph `jacoDigraph n` is oriented (asymmetric). -/
theorem isOriented_jacoDigraph (n : ℕ) : (jacoDigraph n).IsOriented :=
  fun _ _ huv hvu ↦ lt_asymm huv.1 hvu.1

/-- Canonical digraph isomorphism between `jacoDigraph n` on `Fin n` and the subdigraph of
`jacoInfDigraph` induced on `{k : ℕ+ | (k : ℕ) ≤ n}` (obtained by removing all vertices $v_t$
with $t > n$). -/
def jacoDigraphIsoInduce (n : ℕ) :
    (jacoDigraph n).Iso (jacoInfDigraph.induce {k : ℕ+ | (k : ℕ) ≤ n}) where
  toFun u := ⟨⟨u.val + 1, by omega⟩, show u.val + 1 ≤ n by omega⟩
  invFun k := ⟨(k.1 : ℕ) - 1, by have := k.1.pos; have hk : (k.1 : ℕ) ≤ n := k.2; omega⟩
  left_inv u := Fin.ext (by simp)
  right_inv k := Subtype.ext (PNat.eq (by have := k.1.pos; dsimp; omega))
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, Digraph.induce_adj, jacoDigraph_adj]
    exact ⟨fun ⟨hlt, hr⟩ ↦ ⟨Fin.lt_def.mpr (by change u.val + 1 < v.val + 1 at hlt; omega), hr⟩,
      fun ⟨hlt, hr⟩ ↦ ⟨show u.val + 1 < v.val + 1 by have := Fin.lt_def.mp hlt; omega, hr⟩⟩

/-- Forward evaluation of `jacoDigraphIsoInduce` in `ℕ`. -/
@[simp]
theorem coe_jacoDigraphIsoInduce_apply {n : ℕ} (u : Fin n) :
    (((jacoDigraphIsoInduce n u : {k : ℕ+ | (k : ℕ) ≤ n}).1 : ℕ+) : ℕ) = u.val + 1 := by rfl

/-- Inverse evaluation of `jacoDigraphIsoInduce` in `ℕ`. -/
@[simp]
theorem val_jacoDigraphIsoInduce_symm_apply {n : ℕ} (k : {k : ℕ+ | (k : ℕ) ≤ n}) :
    ((jacoDigraphIsoInduce n).symm k).val = (k.1 : ℕ) - 1 := by rfl

/-- In `jacoDigraph n`, the in-degree of vertex `x` equals `jacoInDegree (x.val + 1)`. -/
@[simp, grind =]
theorem inDegree_jacoDigraph {n : ℕ} (x : Fin n) :
    (jacoDigraph n).inDegree x = jacoInDegree (x.val + 1) := by
  rw [inDegree_eq_card_filter, jacoInDegree_def]
  refine Finset.card_bij (fun (u : Fin n) _ ↦ u.val + 1)
    (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun i hi ↦ ?_)
  · obtain ⟨_, hlt, hr⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
      by have := Fin.lt_def.mp hlt; omega⟩, hr⟩
  · obtain ⟨hIco, hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hix⟩ := Finset.mem_Ico.mp hIco
    have hx := x.isLt
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
    rw [jacoDigraph_adj]
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), by dsimp; rwa [Nat.sub_add_cancel hi1]⟩

/-- In `jacoDigraph n`, the out-degree of vertex `x` is
`min n (jacoReach (x.val + 1)) - (x.val + 1)`. -/
@[simp, grind =]
theorem outDegree_jacoDigraph {n : ℕ} (x : Fin n) :
    (jacoDigraph n).outDegree x = min n (jacoReach (x.val + 1)) - (x.val + 1) := by
  rw [outDegree_eq_card_filter, ← Nat.card_Ioc]
  refine Finset.card_bij (fun (v : Fin n) _ ↦ v.val + 1)
    (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun j hj ↦ ?_)
  · obtain ⟨_, hlt, hr⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_Ioc.mpr ⟨by have := Fin.lt_def.mp hlt; omega, le_min (by omega) hr⟩
  · obtain ⟨hj_gt, hj_le⟩ := Finset.mem_Ioc.mp hj
    have hj_n : j ≤ n := hj_le.trans (min_le_left _ _)
    have hj_r : j ≤ jacoReach (x.val + 1) := hj_le.trans (min_le_right _ _)
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
    rw [jacoDigraph_adj, ← jacoReach_def]
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), by dsimp; omega⟩

/-- Self-referential adjacency characterization of `jacoDigraph n` in terms of `inDegree`. -/
theorem jacoDigraph_adj_iff_inDegree {n : ℕ} {u v : Fin n} :
    (jacoDigraph n).Adj u v ↔
      u < v ∧ v.val + 1 ≤ 2 * (u.val + 1) - (jacoDigraph n).inDegree u := by
  rw [inDegree_jacoDigraph, jacoDigraph_adj]

/-- Contiguous tail characterization of adjacency in `jacoDigraph n` in terms of `inDegree v`. -/
theorem jacoDigraph_adj_iff_sub_inDegree_le {n : ℕ} {u v : Fin n} :
    (jacoDigraph n).Adj u v ↔
      u < v ∧ (v.val + 1) - (jacoDigraph n).inDegree v ≤ u.val + 1 := by
  rw [inDegree_jacoDigraph, jacoDigraph_adj, ← jacoReach_def]
  refine and_congr_right fun huv ↦ ?_
  exact le_jacoReach_iff_sub_jacoInDegree_le (by omega) (by have := Fin.lt_def.mp huv; omega)

/-- Every consecutive pair `⟨i, _⟩` and `⟨i + 1, hi⟩` forms a directed arc in `jacoDigraph n`. -/
theorem jacoDigraph_adj_succ {n i : ℕ} (hi : i + 1 < n) :
    (jacoDigraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  rw [jacoDigraph_adj, ← jacoReach_def]
  exact ⟨Fin.lt_def.mpr (Nat.lt_succ_self i), succ_le_jacoReach (by dsimp; omega)⟩

/-! ### 3. Underlying Simple Jaco Graph, Connectivity, Closed Neighborhoods, and Degrees -/

/-- The finite undirected Jaco graph $J_n(1)$ on `Fin n`, defined as the inclusive underlying simple
graph of `jacoDigraph n`. -/
def jacoGraph (n : ℕ) : SimpleGraph (Fin n) := (jacoDigraph n).toSimpleGraphInclusive

/-- Definitional unfolding of `jacoGraph`. -/
lemma jacoGraph_def (n : ℕ) : jacoGraph n = (jacoDigraph n).toSimpleGraphInclusive := by rfl

/-- `jacoDigraph n` is an orientation of `jacoGraph n`. -/
theorem isOrientationOf_jacoDigraph (n : ℕ) :
    (jacoDigraph n).IsOrientationOf (jacoGraph n) :=
  ⟨isOriented_jacoDigraph n, rfl⟩

/-- Two vertices in `jacoGraph n` are adjacent if and only if a directed arc joins them in either
direction in `jacoDigraph n`. -/
@[grind =]
theorem jacoGraph_adj_iff {n : ℕ} {u v : Fin n} :
    (jacoGraph n).Adj u v ↔ (jacoDigraph n).Adj u v ∨ (jacoDigraph n).Adj v u := by
  refine ⟨(isOrientationOf_jacoDigraph n).adj_or_adj_of_adj, fun h ↦ ?_⟩
  rcases h with huv | hvu
  · exact (isOrientationOf_jacoDigraph n).adj_of_adj huv
  · exact ((isOrientationOf_jacoDigraph n).adj_of_adj hvu).symm

/-- Explicit decidable adjacency on `jacoGraph n`. -/
instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff _ jacoGraph_adj_iff.symm

/-- Decidable membership in closed neighborhoods of `jacoGraph n`. -/
instance instDecidableMemClosedNeighborSetJacoGraph (n : ℕ) (x y : Fin n) :
    Decidable (y ∈ (jacoGraph n).closedNeighborSet x) :=
  decidable_of_iff (y = x ∨ (jacoGraph n).Adj x y) ((jacoGraph n).mem_closedNeighborSet x y).symm

/-- Consecutive vertices `⟨i, _⟩` and `⟨i + 1, hi⟩` are adjacent in `jacoGraph n`. -/
theorem jacoGraph_adj_succ {n i : ℕ} (hi : i + 1 < n) :
    (jacoGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
  jacoGraph_adj_iff.mpr (.inl (jacoDigraph_adj_succ hi))

/-- Every nonempty finite Jaco graph `jacoGraph n` (`0 < n`) is connected. -/
theorem jacoGraph_connected {n : ℕ} (hn : 0 < n) : (jacoGraph n).Connected := by
  have hreach : ∀ (k : ℕ) (hk : k < n), (jacoGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih => intro hk; exact (ih (by omega)).trans (Adj.reachable (jacoGraph_adj_succ hk))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun u v ↦ (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)⟩

/-- Closed-neighborhood interval law for `jacoGraph n`: `y` lies in the closed neighborhood of `x`
if and only if `y.val + 1` lies in `[(x.val + 1) - d^-(x), min n (2 * (x.val + 1) - d^-(x))]`. -/
theorem mem_closedNeighborSet_jacoGraph_iff {n : ℕ} {x y : Fin n} :
    y ∈ (jacoGraph n).closedNeighborSet x ↔
      (x.val + 1) - (jacoDigraph n).inDegree x ≤ y.val + 1 ∧
        y.val + 1 ≤ min n (2 * (x.val + 1) - (jacoDigraph n).inDegree x) := by
  rw [mem_closedNeighborSet, jacoGraph_adj_iff, jacoDigraph_adj_iff_inDegree,
    jacoDigraph_adj_iff_sub_inDegree_le (u := y) (v := x)]
  have hdeg_lt : (jacoDigraph n).inDegree x < x.val + 1 := by
    rw [inDegree_jacoDigraph]; exact jacoInDegree_lt (by omega)
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hyx_val := Fin.lt_def.mp hyx
    simp only [ne_of_lt hyx, not_lt_of_gt hyx, hyx, false_and, false_or, true_and]; omega
  · simp only [lt_irrefl, false_and, or_false, true_iff]; omega
  · have hxy_val := Fin.lt_def.mp hxy
    simp only [ne_of_gt hxy, hxy, not_lt_of_gt hxy, true_and, false_and, or_false, false_or]; omega

/-- Exact degree formula in `jacoGraph n`:
`degree x = min (x.val + 1) (n - (x.val + 1) + inDegree x)`. -/
theorem degree_jacoGraph {n : ℕ} (x : Fin n) :
    (jacoGraph n).degree x =
      min (x.val + 1) (n - (x.val + 1) + (jacoDigraph n).inDegree x) := by
  rw [← (isOrientationOf_jacoDigraph n).outDegree_add_inDegree x,
    outDegree_jacoDigraph, inDegree_jacoDigraph, jacoReach_def]
  have hdeg_lt : jacoInDegree (x.val + 1) < x.val + 1 := jacoInDegree_lt (by omega)
  omega

/-- For every vertex `x` of `jacoGraph n`, `(jacoGraph n).degree x ≤ x.val + 1`. -/
theorem degree_jacoGraph_le {n : ℕ} (x : Fin n) : (jacoGraph n).degree x ≤ x.val + 1 := by
  rw [degree_jacoGraph]; exact min_le_left _ _

/-- For `2 ≤ n`, the first vertex $v_1$ (`⟨0, _⟩`) in `jacoGraph n` is adjacent solely to $v_2$
(`⟨1, _⟩`). -/
theorem jacoGraph_adj_zero_iff {n : ℕ} (hn : 2 ≤ n) (z : Fin n) :
    (jacoGraph n).Adj ⟨0, by omega⟩ z ↔ z = ⟨1, by omega⟩ := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · have hmem := (mem_closedNeighborSet_jacoGraph_iff (x := ⟨0, by omega⟩) (y := z)).mp (.inr hadj)
    rw [inDegree_jacoDigraph] at hmem
    simp only [Nat.zero_add, jacoInDegree_one, Nat.sub_zero, Nat.mul_one] at hmem
    have hne : z.val ≠ 0 := fun h0 ↦ hadj.ne (Fin.ext h0.symm)
    exact Fin.ext (by dsimp; omega)
  · rintro rfl; exact jacoGraph_adj_succ (i := 0) (by omega)

/-- For `2 ≤ n`, vertex $v_1$ (`⟨0, _⟩`) is a leaf of degree `1` in `jacoGraph n`. -/
theorem degree_jacoGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [degree_jacoGraph, inDegree_jacoDigraph]
  simp only [Nat.zero_add, jacoInDegree_one, Nat.add_zero]; omega

/-- For `3 ≤ n`, vertex $v_2$ (`⟨1, _⟩`) in `jacoGraph n` is adjacent precisely to $v_1$ (`⟨0, _⟩`)
and $v_3$ (`⟨2, _⟩`). -/
theorem jacoGraph_adj_one_iff {n : ℕ} (hn : 3 ≤ n) (z : Fin n) :
    (jacoGraph n).Adj ⟨1, by omega⟩ z ↔ z = ⟨0, by omega⟩ ∨ z = ⟨2, by omega⟩ := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · have hmem := (mem_closedNeighborSet_jacoGraph_iff (x := ⟨1, by omega⟩) (y := z)).mp (.inr hadj)
    rw [inDegree_jacoDigraph] at hmem
    simp only [Nat.reduceAdd, jacoInDegree_two, Nat.reduceSub, Nat.reduceMul] at hmem
    have hne : z.val ≠ 1 := fun h1 ↦ hadj.ne (Fin.ext h1.symm)
    rcases (show z.val = 0 ∨ z.val = 2 by omega) with hz | hz
    · exact .inl (Fin.ext hz)
    · exact .inr (Fin.ext hz)
  · rcases h with rfl | rfl
    · exact (jacoGraph_adj_succ (i := 0) (by omega)).symm
    · exact jacoGraph_adj_succ (i := 1) (by omega)

/-- For `3 ≤ n`, vertex $v_2$ (`⟨1, _⟩`) has degree `2` in `jacoGraph n`. -/
theorem degree_jacoGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (jacoGraph n).degree ⟨1, by omega⟩ = 2 := by
  rw [degree_jacoGraph, inDegree_jacoDigraph]
  dsimp; simp only [jacoInDegree_two]; omega

end Papers.arxiv_1410_8328
