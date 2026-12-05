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

public import Papers.arxiv_1410_8328.JacoGraph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Combinatorics.Domination.SuperDominationGallai

/-!
# Independence, Vertex Cover, Hope Graph, and Chromatic Number of Jaco Graphs

This module formalizes Subsections 2.1 and 2.2 of Johan Kok and Susanth C, *"Contemplating some
invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1`
(`main.tex`, lines 58–92), under standard Lean axioms. It constructs
the recursive greedy maximum independent set $\mathbb{I}$ of the finite Jaco graph $J_n(1)$,
proves that $|\mathbb{I}| = \alpha(J_n(1))$ together with Gallai's vertex-cover identity
$\beta(J_n(1)) = n - \alpha(J_n(1))$, defines Jaconian vertices, the prime Jaconian vertex $v_i$,
and the Hope graph $\mathbb{H}_n(1) \simeq K_{n - i}$, and establishes the exact chromatic-number
dichotomy for $\chi(J_n(1))$.

## Main declarations

- **Greedy maximum independent set and independence number**:
  `Papers.«arxiv-1410.8328».jacoGreedyIndepList`, `Papers.«arxiv-1410.8328».jacoGreedyIndepFinset`,
  `Papers.«arxiv-1410.8328».nodup_jacoGreedyIndepList`,
  `Papers.«arxiv-1410.8328».zero_mem_jacoGreedyIndepFinset`,
  `Papers.«arxiv-1410.8328».step_mem_jacoGreedyIndepFinset`,
  `Papers.«arxiv-1410.8328».jacoGreedyIndepFinset_subset_of_closed`,
  `Papers.«arxiv-1410.8328».mem_jacoGreedyIndepFinset_iff`,
  `Papers.«arxiv-1410.8328».isIndepSet_jacoGreedyIndepFinset`,
  `Papers.«arxiv-1410.8328».card_jacoGreedyIndepFinset_eq_indepNum`,
  `Papers.«arxiv-1410.8328».indepNum_jacoGraph_zero` through
  `Papers.«arxiv-1410.8328».indepNum_jacoGraph_five`.
- **Gallai identity and vertex covering number**:
  `Papers.«arxiv-1410.8328».vertexCoverNum_eq_card_sub_indepNum`,
  `Papers.«arxiv-1410.8328».vertexCoverNum_jacoGraph`,
  `Papers.«arxiv-1410.8328».toNat_vertexCoverNum_jacoGraph`.
- **Jaconian vertices, prime Jaconian vertex, and Hope graph**:
  `Papers.«arxiv-1410.8328».IsJaconianVertex`, `Papers.«arxiv-1410.8328».primeJaconianVertex`,
  `Papers.«arxiv-1410.8328».isLeast_primeJaconianVertex`,
  `Papers.«arxiv-1410.8328».isJaconianVertex_primeJaconianVertex`,
  `Papers.«arxiv-1410.8328».primeJaconianVertex_lt_last`, `Papers.«arxiv-1410.8328».jacoHopeGraph`,
  `Papers.«arxiv-1410.8328».isClique_gt_primeJaconianVertex`,
  `Papers.«arxiv-1410.8328».jacoHopeGraphIsoComplete`.
- **Chromatic number dichotomy for $J_n(1)$**:
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_of_two_le`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_add_one_iff`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_sub_iff`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_add_one_iff_mem_closedNeighborSet`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_sub_iff_notMem_closedNeighborSet`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_one`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_two`,
  `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_four`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.1, Theorem 2.1 (lines 58–67, recursive greedy maximum independent set
    $\mathbb{I}$ and $|\mathbb{I}| = \alpha(J_n(1))$, with explicit small orders $1 \le n \le 5$):
    `Papers.«arxiv-1410.8328».jacoGreedyIndepList`,
    `Papers.«arxiv-1410.8328».jacoGreedyIndepFinset`,
    `Papers.«arxiv-1410.8328».mem_jacoGreedyIndepFinset_iff`,
    `Papers.«arxiv-1410.8328».isIndepSet_jacoGreedyIndepFinset`,
    `Papers.«arxiv-1410.8328».card_jacoGreedyIndepFinset_eq_indepNum`,
    `Papers.«arxiv-1410.8328».indepNum_jacoGraph_one` through
    `Papers.«arxiv-1410.8328».indepNum_jacoGraph_five`.
  - Subsection 2.1, Corollary 2.2 (lines 68–70, covering number
    $\beta(J_n(1)) = n - \alpha(J_n(1))$):
    `Papers.«arxiv-1410.8328».vertexCoverNum_eq_card_sub_indepNum`,
    `Papers.«arxiv-1410.8328».vertexCoverNum_jacoGraph`,
    `Papers.«arxiv-1410.8328».toNat_vertexCoverNum_jacoGraph`.
  - Subsection 2.2, line 72 (Jaconian vertices, prime Jaconian vertex $v_i$, and Hope graph
    $\mathbb{H}_n(1) \simeq K_{n - i}$):
    `Papers.«arxiv-1410.8328».IsJaconianVertex`, `Papers.«arxiv-1410.8328».primeJaconianVertex`,
    `Papers.«arxiv-1410.8328».isLeast_primeJaconianVertex`,
    `Papers.«arxiv-1410.8328».jacoHopeGraph`,
    `Papers.«arxiv-1410.8328».isClique_gt_primeJaconianVertex`,
    `Papers.«arxiv-1410.8328».jacoHopeGraphIsoComplete`.
  - Subsection 2.2, Theorem 2.3 (lines 73–92, chromatic number $\chi(J_n(1)) = (n - i) + 1$ vs.
    $n - i$, expressed both via open adjacency for $n \ge 2$ and uniformly for all $n \ge 1$ via
    closed-neighborhood membership reflecting the $n = 1$ self-connection convention on line 85):
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_of_two_le`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_add_one_iff`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_sub_iff`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_add_one_iff_mem_closedNeighborSet`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_eq_sub_iff_notMem_closedNeighborSet`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_one`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_two`,
    `Papers.«arxiv-1410.8328».chromaticNumber_jacoGraph_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. Greedy Maximum Independent Set and Vertex Cover Number -/

private noncomputable def jacoGreedyIndepListAux (n : ℕ) (m : Fin n) : List (Fin n) :=
  let next := (jacoDigraph n).outDegree m + m.val + 1
  if h : next < n then m :: jacoGreedyIndepListAux n ⟨next, h⟩ else [m]
termination_by n - m.val
decreasing_by
  have := m.isLt; omega

private lemma outDegree_add_val_add_one {n : ℕ} (m : Fin n) :
    (jacoDigraph n).outDegree m + m.val + 1 = min n (jacoReach (m.val + 1)) := by
  rw [outDegree_jacoDigraph]
  have hr := succ_le_jacoReach (i := m.val + 1) (by omega)
  omega

private lemma jacoGreedyIndepListAux_pos {n : ℕ} {m : Fin n}
    (h : (jacoDigraph n).outDegree m + m.val + 1 < n) :
    jacoGreedyIndepListAux n m =
      m :: jacoGreedyIndepListAux n ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ := by
  rw [jacoGreedyIndepListAux]; simp only [h, ↓reduceDIte]

private lemma jacoGreedyIndepListAux_neg {n : ℕ} {m : Fin n}
    (h : ¬ ((jacoDigraph n).outDegree m + m.val + 1 < n)) :
    jacoGreedyIndepListAux n m = [m] := by
  rw [jacoGreedyIndepListAux]; simp only [h, ↓reduceDIte]

/-- The recursive greedy independent vertex list of `jacoGraph n`: empty for `n = 0`, and for
`0 < n` starting at $v_1 = \langle 0, hn\rangle$ and stepping from `m` to
`⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩` while in bounds. -/
noncomputable def jacoGreedyIndepList (n : ℕ) : List (Fin n) :=
  if hn : 0 < n then jacoGreedyIndepListAux n ⟨0, hn⟩ else []

private lemma jacoGreedyIndepList_pos {n : ℕ} (hn : 0 < n) :
    jacoGreedyIndepList n = jacoGreedyIndepListAux n ⟨0, hn⟩ := by
  rw [jacoGreedyIndepList]; simp only [hn, ↓reduceDIte]

/-- `jacoGreedyIndepList 0` is the empty list. -/
@[simp, grind =]
theorem jacoGreedyIndepList_zero : jacoGreedyIndepList 0 = [] := by
  rw [jacoGreedyIndepList]; simp

/-- The recursive greedy maximum independent finset $\mathbb{I}$ of `jacoGraph n`. -/
noncomputable def jacoGreedyIndepFinset (n : ℕ) : Finset (Fin n) :=
  (jacoGreedyIndepList n).toFinset

/-- Definitional unfolding of `jacoGreedyIndepFinset`. -/
lemma jacoGreedyIndepFinset_def (n : ℕ) :
    jacoGreedyIndepFinset n = (jacoGreedyIndepList n).toFinset := by rfl

/-- Membership in `jacoGreedyIndepFinset n` coincides with membership in `jacoGreedyIndepList n`.
-/
@[simp, grind =]
theorem mem_jacoGreedyIndepFinset_iff_mem_list {n : ℕ} {x : Fin n} :
    x ∈ jacoGreedyIndepFinset n ↔ x ∈ jacoGreedyIndepList n := List.mem_toFinset

/-- `jacoGreedyIndepFinset 0` is empty. -/
@[simp, grind =]
theorem jacoGreedyIndepFinset_zero : jacoGreedyIndepFinset 0 = ∅ := by
  simp [jacoGreedyIndepFinset_def]

private lemma le_of_mem_jacoGreedyIndepListAux {n : ℕ} (m : Fin n) :
    ∀ x ∈ jacoGreedyIndepListAux n m, m ≤ x := by
  induction m using jacoGreedyIndepListAux.induct (n := n) with
  | case1 m next h ih =>
    rw [jacoGreedyIndepListAux_pos h]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · have hle := Fin.le_def.mp (ih x hx'); dsimp [next] at hle; exact Fin.le_def.mpr (by omega)
  | case2 m next h =>
    rw [jacoGreedyIndepListAux_neg h]
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact le_rfl

private lemma pairwise_lt_jacoGreedyIndepListAux {n : ℕ} (m : Fin n) :
    (jacoGreedyIndepListAux n m).Pairwise (· < ·) := by
  induction m using jacoGreedyIndepListAux.induct (n := n) with
  | case1 m next h ih =>
    rw [jacoGreedyIndepListAux_pos h]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih⟩
    have hle := Fin.le_def.mp (le_of_mem_jacoGreedyIndepListAux ⟨next, h⟩ x hx)
    dsimp [next] at hle; exact Fin.lt_def.mpr (by omega)
  | case2 m next h =>
    rw [jacoGreedyIndepListAux_neg h]; exact List.pairwise_singleton _ _

/-- `jacoGreedyIndepList n` is strictly increasing and therefore duplicate-free. -/
theorem nodup_jacoGreedyIndepList (n : ℕ) : (jacoGreedyIndepList n).Nodup := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [jacoGreedyIndepList_pos hn]
    exact (pairwise_lt_jacoGreedyIndepListAux ⟨0, hn⟩).imp ne_of_lt

/-- For `0 < n`, the initial vertex $v_1 = \langle 0, hn\rangle$ belongs to
`jacoGreedyIndepFinset n`. -/
theorem zero_mem_jacoGreedyIndepFinset {n : ℕ} (hn : 0 < n) :
    ⟨0, hn⟩ ∈ jacoGreedyIndepFinset n := by
  rw [mem_jacoGreedyIndepFinset_iff_mem_list, jacoGreedyIndepList_pos hn]
  by_cases h : (jacoDigraph n).outDegree ⟨0, hn⟩ + 0 + 1 < n
  · rw [jacoGreedyIndepListAux_pos h]; exact List.mem_cons_self
  · rw [jacoGreedyIndepListAux_neg h]; exact List.mem_singleton_self _

private lemma step_mem_jacoGreedyIndepListAux {n : ℕ} (u : Fin n) :
    ∀ m ∈ jacoGreedyIndepListAux n u,
      ∀ h : (jacoDigraph n).outDegree m + m.val + 1 < n,
        ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ ∈ jacoGreedyIndepListAux n u := by
  induction u using jacoGreedyIndepListAux.induct (n := n) with
  | case1 u next hu ih =>
    rw [jacoGreedyIndepListAux_pos hu]
    intro m hm h
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine List.mem_cons_of_mem _ ?_
      by_cases h2 : (jacoDigraph n).outDegree ⟨next, hu⟩ + next + 1 < n
      · rw [jacoGreedyIndepListAux_pos (m := ⟨next, hu⟩) h2]; exact List.mem_cons_self
      · rw [jacoGreedyIndepListAux_neg (m := ⟨next, hu⟩) h2]; exact List.mem_singleton_self _
    · exact List.mem_cons_of_mem _ (ih m hm' h)
  | case2 u next hu =>
    rw [jacoGreedyIndepListAux_neg hu]
    intro m hm h; rcases List.mem_singleton.mp hm with rfl; exact (hu h).elim

/-- Recursive closure of `jacoGreedyIndepFinset n`: if `m ∈ jacoGreedyIndepFinset n` and
`(jacoDigraph n).outDegree m + m.val + 1 < n`, then the successor step belongs to
`jacoGreedyIndepFinset n`. -/
theorem step_mem_jacoGreedyIndepFinset {n : ℕ} {m : Fin n}
    (hm : m ∈ jacoGreedyIndepFinset n)
    (h : (jacoDigraph n).outDegree m + m.val + 1 < n) :
    ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ ∈ jacoGreedyIndepFinset n := by
  have hn : 0 < n := by have := m.isLt; omega
  rw [mem_jacoGreedyIndepFinset_iff_mem_list, jacoGreedyIndepList_pos hn] at hm ⊢
  exact step_mem_jacoGreedyIndepListAux ⟨0, hn⟩ m hm h

/-- Minimality of `jacoGreedyIndepFinset n`: any set containing `⟨0, hn⟩` (when `0 < n`) and
closed under the greedy Jaco step contains `jacoGreedyIndepFinset n`. -/
theorem jacoGreedyIndepFinset_subset_of_closed {n : ℕ} (S : Set (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ S)
    (hstep : ∀ m ∈ S, ∀ h : (jacoDigraph n).outDegree m + m.val + 1 < n,
      ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ ∈ S) :
    (jacoGreedyIndepFinset n : Set (Fin n)) ⊆ S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · intro x hx
    rw [Finset.mem_coe, mem_jacoGreedyIndepFinset_iff_mem_list, jacoGreedyIndepList_pos hn] at hx
    suffices ∀ u : Fin n, u ∈ S → ∀ y ∈ jacoGreedyIndepListAux n u, y ∈ S from
      this ⟨0, hn⟩ (h0 hn) x hx
    intro u
    induction u using jacoGreedyIndepListAux.induct (n := n) with
    | case1 u next hu ih =>
      intro huS y hy; rw [jacoGreedyIndepListAux_pos hu] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact huS
      · exact ih (hstep u huS hu) y hy'
    | case2 u next hu =>
      intro huS y hy; rw [jacoGreedyIndepListAux_neg hu] at hy
      rcases List.mem_singleton.mp hy with rfl; exact huS

private lemma mem_jacoGreedyIndepListAux_cases {n : ℕ} (u : Fin n) :
    ∀ x ∈ jacoGreedyIndepListAux n u,
      x = u ∨ ∃ m ∈ jacoGreedyIndepListAux n u,
        ∃ h : (jacoDigraph n).outDegree m + m.val + 1 < n,
          x = ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ := by
  induction u using jacoGreedyIndepListAux.induct (n := n) with
  | case1 u next hu ih =>
    intro x hx; rw [jacoGreedyIndepListAux_pos hu] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .inl rfl
    · rcases ih x hx' with rfl | ⟨m, hm, h, rfl⟩
      · exact .inr ⟨u, List.mem_cons_self, hu, rfl⟩
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h, rfl⟩
  | case2 u next hu =>
    intro x hx; rw [jacoGreedyIndepListAux_neg hu] at hx
    exact .inl (List.mem_singleton.mp hx)

/-- Exact fixed-point characterization of `jacoGreedyIndepFinset n` for `0 < n`:
$\mathbb{I} = \{v_1\} \cup \{v_{d^+(v_m) + m + 1} \mid v_m \in \mathbb{I}\}$. -/
theorem mem_jacoGreedyIndepFinset_iff {n : ℕ} (hn : 0 < n) (x : Fin n) :
    x ∈ jacoGreedyIndepFinset n ↔
      x = ⟨0, hn⟩ ∨
        ∃ m ∈ jacoGreedyIndepFinset n,
          ∃ h : (jacoDigraph n).outDegree m + m.val + 1 < n,
            x = ⟨(jacoDigraph n).outDegree m + m.val + 1, h⟩ := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_jacoGreedyIndepFinset_iff_mem_list, jacoGreedyIndepList_pos hn] at hx
    rcases mem_jacoGreedyIndepListAux_cases ⟨0, hn⟩ x hx with rfl | ⟨m, hm, h, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨m, ?_, h, rfl⟩
      rwa [mem_jacoGreedyIndepFinset_iff_mem_list, jacoGreedyIndepList_pos hn]
  · rcases h with rfl | ⟨m, hm, h, rfl⟩
    · exact zero_mem_jacoGreedyIndepFinset hn
    · exact step_mem_jacoGreedyIndepFinset hm h

private lemma not_adj_of_mem_jacoGreedyIndepListAux {n : ℕ} (m : Fin n) :
    ∀ x ∈ jacoGreedyIndepListAux n m, ∀ y ∈ jacoGreedyIndepListAux n m,
      x ≠ y → ¬ (jacoGraph n).Adj x y := by
  induction m using jacoGreedyIndepListAux.induct (n := n) with
  | case1 m next h ih =>
    rw [jacoGreedyIndepListAux_pos h]
    have hnext_eq : next = jacoReach (m.val + 1) := by
      have hm_eq : next = min n (jacoReach (m.val + 1)) := outDegree_add_val_add_one m
      omega
    have hnot_adj_head : ∀ z ∈ jacoGreedyIndepListAux n ⟨next, h⟩, ¬ (jacoGraph n).Adj m z := by
      intro z hz hadj
      have hz_ge : next ≤ z.val := Fin.le_def.mp (le_of_mem_jacoGreedyIndepListAux ⟨next, h⟩ z hz)
      rw [jacoGraph_adj_iff, jacoDigraph_adj, jacoDigraph_adj, ← jacoReach_def] at hadj
      rcases hadj with ⟨_, hreach⟩ | ⟨hzm, _⟩
      · omega
      · have hzm_val := Fin.lt_def.mp hzm
        have hr := succ_le_jacoReach (i := m.val + 1) (by omega)
        omega
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hnot_adj_head y hy'
    · exact fun hadj ↦ hnot_adj_head x hx' hadj.symm
    · exact ih x hx' y hy' hxy
  | case2 m next h =>
    rw [jacoGreedyIndepListAux_neg h]
    intro x hx y hy hxy
    rcases List.mem_singleton.mp hx with rfl; rcases List.mem_singleton.mp hy with rfl
    exact (hxy rfl).elim

/-- The greedy set `jacoGreedyIndepFinset n` is an independent set in `jacoGraph n`. -/
theorem isIndepSet_jacoGreedyIndepFinset (n : ℕ) :
    (jacoGraph n).IsIndepSet (jacoGreedyIndepFinset n : Set (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsIndepSet]
  · intro x hx y hy hxy
    rw [Finset.mem_coe, mem_jacoGreedyIndepFinset_iff_mem_list,
      jacoGreedyIndepList_pos hn] at hx hy
    exact not_adj_of_mem_jacoGreedyIndepListAux ⟨0, hn⟩ x hx y hy hxy

private lemma isClique_jacoBlock {n : ℕ} (m : Fin n) :
    (jacoGraph n).IsClique
      {z : Fin n | m.val ≤ z.val ∧ z.val < (jacoDigraph n).outDegree m + m.val + 1} := by
  have hnext := outDegree_add_val_add_one m
  intro u hu v hv huv
  simp only [Set.mem_ofPred_eq, hnext] at hu hv
  have hu_r : u.val < jacoReach (m.val + 1) := lt_of_lt_of_le hu.2 (min_le_right _ _)
  have hv_r : v.val < jacoReach (m.val + 1) := lt_of_lt_of_le hv.2 (min_le_right _ _)
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine jacoGraph_adj_iff.mpr (.inl ?_)
    rw [jacoDigraph_adj, ← jacoReach_def]
    have hm_mono := monotone_jacoReach (show m.val + 1 ≤ u.val + 1 by omega)
    exact ⟨hlt, by omega⟩
  · refine jacoGraph_adj_iff.mpr (.inr ?_)
    rw [jacoDigraph_adj, ← jacoReach_def]
    have hm_mono := monotone_jacoReach (show m.val + 1 ≤ v.val + 1 by omega)
    exact ⟨hgt, by omega⟩

private lemma card_filter_le_length_jacoGreedyIndepListAux {n : ℕ} (m : Fin n)
    {I : Finset (Fin n)} (hI : (jacoGraph n).IsIndepSet (I : Set (Fin n))) :
    (I.filter fun z ↦ m ≤ z).card ≤ (jacoGreedyIndepListAux n m).length := by
  induction m using jacoGreedyIndepListAux.induct (n := n) with
  | case1 m next h ih =>
    rw [jacoGreedyIndepListAux_pos h, List.length_cons]
    let B := I.filter fun z ↦ m.val ≤ z.val ∧ z.val < next
    let R := I.filter fun z ↦ ⟨next, h⟩ ≤ z
    have hB_le : B.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra huv
      obtain ⟨huI, hum⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvI, hvm⟩ := Finset.mem_filter.mp hv
      exact hI huI hvI huv (isClique_jacoBlock m hum hvm huv)
    have hunion : (I.filter fun z ↦ m ≤ z) ⊆ B ∪ R := fun z hz ↦ by
      obtain ⟨hzI, hmz⟩ := Finset.mem_filter.mp hz
      rw [Finset.mem_union]
      by_cases hzn : z.val < next
      · exact .inl (Finset.mem_filter.mpr ⟨hzI, Fin.le_def.mp hmz, hzn⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨hzI, Fin.le_def.mpr (by dsimp; omega)⟩)
    calc
      (I.filter fun z ↦ m ≤ z).card ≤ (B ∪ R).card := Finset.card_le_card hunion
      _ ≤ B.card + R.card := Finset.card_union_le B R
      _ ≤ 1 + (jacoGreedyIndepListAux n ⟨next, h⟩).length := Nat.add_le_add hB_le ih
      _ = (jacoGreedyIndepListAux n ⟨next, h⟩).length + 1 := Nat.add_comm _ _
  | case2 m next h =>
    rw [jacoGreedyIndepListAux_neg h, List.length_singleton]
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra huv
    obtain ⟨huI, hum⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvI, hvm⟩ := Finset.mem_filter.mp hv
    exact hI huI hvI huv (isClique_jacoBlock m ⟨Fin.le_def.mp hum, by omega⟩
      ⟨Fin.le_def.mp hvm, by omega⟩ huv)

/-- The cardinality of the greedy set `jacoGreedyIndepFinset n` equals the independence number
`(jacoGraph n).indepNum`. -/
theorem card_jacoGreedyIndepFinset_eq_indepNum (n : ℕ) :
    (jacoGreedyIndepFinset n).card = (jacoGraph n).indepNum := by
  refine le_antisymm (isIndepSet_jacoGreedyIndepFinset n).card_le_indepNum ?_
  obtain ⟨I, hI⟩ := (jacoGraph n).exists_isNIndepSet_indepNum
  rw [← hI.card_eq, jacoGreedyIndepFinset_def,
    List.toFinset_card_of_nodup (nodup_jacoGreedyIndepList n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.eq_empty_of_isEmpty I]
  · rw [jacoGreedyIndepList_pos hn]
    have hfilt : (I.filter fun z : Fin n ↦ ⟨0, hn⟩ ≤ z) = I :=
      Finset.filter_true_of_mem fun z _ ↦ Fin.le_def.mpr (Nat.zero_le z.val)
    rw [← hfilt]
    exact card_filter_le_length_jacoGreedyIndepListAux ⟨0, hn⟩ hI.isIndepSet

/-- `jacoGraph 0` has independence number `0`. -/
@[simp]
theorem indepNum_jacoGraph_zero : (jacoGraph 0).indepNum = 0 := by
  rw [← card_jacoGreedyIndepFinset_eq_indepNum, jacoGreedyIndepFinset_zero, Finset.card_empty]

private lemma indepNum_jacoGraph_eq_length_aux {n : ℕ} (hn : 0 < n) :
    (jacoGraph n).indepNum = (jacoGreedyIndepListAux n ⟨0, hn⟩).length := by
  rw [← card_jacoGreedyIndepFinset_eq_indepNum, jacoGreedyIndepFinset_def,
    List.toFinset_card_of_nodup (nodup_jacoGreedyIndepList n), jacoGreedyIndepList_pos hn]

private lemma indepNum_jacoGraph_eq_two_of_three_le_le_five {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    (jacoGraph n).indepNum = 2 := by
  have h0 : (jacoDigraph n).outDegree ⟨0, by omega⟩ +
      (⟨0, by omega⟩ : Fin n).val + 1 < n := by
    rw [outDegree_add_val_add_one]; dsimp; rw [jacoReach_one]; omega
  rw [indepNum_jacoGraph_eq_length_aux (by omega), jacoGreedyIndepListAux_pos h0,
    List.length_cons, jacoGreedyIndepListAux_neg]
  · rfl
  · rw [outDegree_add_val_add_one]; dsimp
    rw [outDegree_jacoDigraph]; dsimp
    have hmin : min n 2 = 2 := by omega
    rw [jacoReach_one, hmin, show 2 - 1 + 1 + 1 = 3 from rfl, jacoReach_three]; omega

/-- The independence number of `jacoGraph 1` is `1`. -/
theorem indepNum_jacoGraph_one : (jacoGraph 1).indepNum = 1 := by
  rw [indepNum_jacoGraph_eq_length_aux (by decide), jacoGreedyIndepListAux_neg]
  · rfl
  · rw [outDegree_add_val_add_one]; simp

/-- The independence number of `jacoGraph 2` is `1`. -/
theorem indepNum_jacoGraph_two : (jacoGraph 2).indepNum = 1 := by
  rw [indepNum_jacoGraph_eq_length_aux (by decide), jacoGreedyIndepListAux_neg]
  · rfl
  · rw [outDegree_add_val_add_one]; simp

/-- The independence number of `jacoGraph 3` is `2`. -/
theorem indepNum_jacoGraph_three : (jacoGraph 3).indepNum = 2 :=
  indepNum_jacoGraph_eq_two_of_three_le_le_five (by decide) (by decide)

/-- The independence number of `jacoGraph 4` is `2`. -/
theorem indepNum_jacoGraph_four : (jacoGraph 4).indepNum = 2 :=
  indepNum_jacoGraph_eq_two_of_three_le_le_five (by decide) (by decide)

/-- The independence number of `jacoGraph 5` is `2`. -/
theorem indepNum_jacoGraph_five : (jacoGraph 5).indepNum = 2 :=
  indepNum_jacoGraph_eq_two_of_three_le_le_five (by decide) (by decide)

/-- Gallai's identity on any finite simple graph `G`:
`G.vertexCoverNum = Fintype.card V - G.indepNum` in `ℕ∞`. -/
theorem vertexCoverNum_eq_card_sub_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
  have h := G.indepNum_add_vertexCoverNum
  rw [← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite]
  exact congrArg Nat.cast (by omega)

/-- Vertex covering number of `jacoGraph n`:
`(jacoGraph n).vertexCoverNum = ((n - (jacoGraph n).indepNum : ℕ) : ℕ∞)`. -/
theorem vertexCoverNum_jacoGraph (n : ℕ) :
    (jacoGraph n).vertexCoverNum = ((n - (jacoGraph n).indepNum : ℕ) : ℕ∞) := by
  rw [vertexCoverNum_eq_card_sub_indepNum, Fintype.card_fin]

/-- Natural-number form of the vertex covering number of `jacoGraph n`:
`((jacoGraph n).vertexCoverNum).toNat = n - (jacoGraph n).indepNum`. -/
theorem toNat_vertexCoverNum_jacoGraph (n : ℕ) :
    (jacoGraph n).vertexCoverNum.toNat = n - (jacoGraph n).indepNum := by
  rw [vertexCoverNum_jacoGraph, ENat.toNat_natCast]

/-! ### 2. Jaconian Vertices, Hope Graph, and Chromatic Number -/

/-- A vertex `x` of `jacoGraph n` is a Jaconian vertex if its degree equals the maximum degree
$\Delta(J_n(1))$. -/
def IsJaconianVertex {n : ℕ} (x : Fin n) : Prop :=
  (jacoGraph n).degree x = (jacoGraph n).maxDegree

/-- Definitional unfolding of `IsJaconianVertex`. -/
lemma isJaconianVertex_def {n : ℕ} (x : Fin n) :
    IsJaconianVertex x = ((jacoGraph n).degree x = (jacoGraph n).maxDegree) := by rfl

/-- Characterization of `IsJaconianVertex`. -/
@[simp, grind =]
theorem isJaconianVertex_iff {n : ℕ} {x : Fin n} :
    IsJaconianVertex x ↔ (jacoGraph n).degree x = (jacoGraph n).maxDegree := .rfl

/-- The prime Jaconian vertex $v_i$ of `jacoGraph n` (`0 < n`), defined as the minimum-index
vertex achieving maximum degree `(jacoGraph n).maxDegree`. -/
noncomputable def primeJaconianVertex {n : ℕ} (hn : 0 < n) : Fin n := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter IsJaconianVertex
  have hS : S.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, hv⟩ := (jacoGraph n).exists_maximal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm⟩⟩
  exact S.min' hS

/-- `primeJaconianVertex hn` is the least element of `{x : Fin n | IsJaconianVertex x}`. -/
theorem isLeast_primeJaconianVertex {n : ℕ} (hn : 0 < n) :
    IsLeast {x : Fin n | IsJaconianVertex x} (primeJaconianVertex hn) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter IsJaconianVertex
  have hS : S.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, hv⟩ := (jacoGraph n).exists_maximal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm⟩⟩
  have heq : primeJaconianVertex hn = S.min' hS := rfl
  rw [heq]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
    fun y hy ↦ Finset.min'_le S y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)⟩

/-- `primeJaconianVertex hn` is a Jaconian vertex of `jacoGraph n`. -/
theorem isJaconianVertex_primeJaconianVertex {n : ℕ} (hn : 0 < n) :
    IsJaconianVertex (primeJaconianVertex hn) := (isLeast_primeJaconianVertex hn).1

private noncomputable def jacoMaxFullIndex {n : ℕ} (hn : 2 ≤ n) : ℕ :=
  let S := (Finset.range n).filter fun u ↦ jacoReach (u + 1) ≤ n
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hn]⟩⟩
  S.max' hS

private lemma jacoMaxFullIndex_spec {n : ℕ} (hn : 2 ≤ n) :
    jacoMaxFullIndex hn + 1 < n ∧
      jacoReach (jacoMaxFullIndex hn + 1) ≤ n ∧
      n < jacoReach (jacoMaxFullIndex hn + 2) := by
  let S := (Finset.range n).filter fun u ↦ jacoReach (u + 1) ≤ n
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hn]⟩⟩
  have hmem : jacoMaxFullIndex hn ∈ S := Finset.max'_mem S hS
  obtain ⟨_, hle⟩ := Finset.mem_filter.mp hmem
  have hsucc_le := succ_le_jacoReach (i := jacoMaxFullIndex hn + 1) (by omega)
  have hlt_n : jacoMaxFullIndex hn + 1 < n := by omega
  refine ⟨hlt_n, hle, ?_⟩
  by_contra! hle2
  have hbad : jacoMaxFullIndex hn + 1 ≤ jacoMaxFullIndex hn := Finset.le_max' S
    (jacoMaxFullIndex hn + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_n, hle2⟩)
  omega

private lemma primeJaconianVertex_eq_jacoMaxFullIndex {n : ℕ} (hn : 2 ≤ n) :
    primeJaconianVertex (n := n) (by omega) =
      ⟨jacoMaxFullIndex hn, by have := (jacoMaxFullIndex_spec hn).1; omega⟩ := by
  obtain ⟨hlt_n, hreach_le, hreach_gt⟩ := jacoMaxFullIndex_spec hn
  set u₀ := jacoMaxFullIndex hn
  let x₀ : Fin n := ⟨u₀, by omega⟩
  have hdeg_x₀ : (jacoGraph n).degree x₀ = u₀ + 1 := by
    rw [degree_jacoGraph, inDegree_jacoDigraph]
    rw [jacoReach_def] at hreach_le
    have hd_lt := jacoInDegree_lt (i := u₀ + 1) (by omega)
    dsimp [x₀]; omega
  have hdeg_all : ∀ x : Fin n, (jacoGraph n).degree x ≤ u₀ + 1 := by
    intro x
    by_cases hxu : x.val ≤ u₀
    · exact (degree_jacoGraph_le x).trans (by omega)
    · rw [degree_jacoGraph, inDegree_jacoDigraph]
      refine (min_le_right _ _).trans ?_
      have hsub : (u₀ + 2) - jacoInDegree (u₀ + 2) ≤
          (x.val + 1) - jacoInDegree (x.val + 1) :=
        monotone_sub_jacoInDegree (by omega)
      have hd1 := jacoInDegree_lt (i := u₀ + 2) (by omega)
      have hd2 := jacoInDegree_lt (i := x.val + 1) (by omega)
      rw [jacoReach_def] at hreach_gt
      omega
  have hmax : (jacoGraph n).maxDegree = u₀ + 1 :=
    le_antisymm ((jacoGraph n).maxDegree_le_of_forall_degree_le _ hdeg_all)
      (hdeg_x₀ ▸ (jacoGraph n).degree_le_maxDegree x₀)
  have hx₀_jac : IsJaconianVertex x₀ := by rw [isJaconianVertex_iff, hdeg_x₀, hmax]
  obtain ⟨hp_jac, hp_le⟩ := isLeast_primeJaconianVertex (n := n) (by omega)
  have hp_le_x₀ : (primeJaconianVertex (n := n) (by omega)).val ≤ u₀ :=
    Fin.le_def.mp (hp_le hx₀_jac)
  have hp_deg : (jacoGraph n).degree (primeJaconianVertex (n := n) (by omega)) = u₀ + 1 := by
    rw [isJaconianVertex_iff.mp hp_jac, hmax]
  have hp_ge : u₀ + 1 ≤ (primeJaconianVertex (n := n) (by omega)).val + 1 := by
    rw [← hp_deg]; exact degree_jacoGraph_le _
  exact Fin.ext (by dsimp [x₀]; omega)

/-- For `2 ≤ n`, the prime Jaconian vertex of `jacoGraph n` is strictly smaller than the last
vertex `⟨n - 1, _⟩`. -/
theorem primeJaconianVertex_lt_last {n : ℕ} (hn : 2 ≤ n) :
    primeJaconianVertex (n := n) (by omega) < ⟨n - 1, by omega⟩ := by
  rw [primeJaconianVertex_eq_jacoMaxFullIndex hn, Fin.lt_def]
  have hlt := (jacoMaxFullIndex_spec hn).1
  dsimp; omega

/-- The Hope graph $\mathbb{H}_n(1)$ of `jacoGraph n` (`0 < n`), defined as the induced subgraph
on all vertices strictly greater than the prime Jaconian vertex. -/
noncomputable def jacoHopeGraph {n : ℕ} (hn : 0 < n) :
    SimpleGraph {x : Fin n // primeJaconianVertex hn < x} :=
  (jacoGraph n).induce {x : Fin n | primeJaconianVertex hn < x}

/-- Definitional unfolding of `jacoHopeGraph`. -/
lemma jacoHopeGraph_def {n : ℕ} (hn : 0 < n) :
    jacoHopeGraph hn = (jacoGraph n).induce {x : Fin n | primeJaconianVertex hn < x} := by rfl

/-- The vertex set `{x : Fin n | primeJaconianVertex hn < x}` of the Hope graph forms a clique in
`jacoGraph n`. -/
theorem isClique_gt_primeJaconianVertex {n : ℕ} (hn : 0 < n) :
    (jacoGraph n).IsClique {x : Fin n | primeJaconianVertex hn < x} := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · intro x hx; have := x.isLt; have := Fin.lt_def.mp hx; omega
  · obtain ⟨_, _, hreach_gt⟩ := jacoMaxFullIndex_spec hn2
    intro x hx y hy hxy
    rw [Set.mem_ofPred_eq, primeJaconianVertex_eq_jacoMaxFullIndex hn2, Fin.lt_def] at hx hy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine jacoGraph_adj_iff.mpr (.inl ?_)
      rw [jacoDigraph_adj, ← jacoReach_def]
      have hm := monotone_jacoReach
        (show jacoMaxFullIndex hn2 + 2 ≤ x.val + 1 by dsimp at hx; omega)
      exact ⟨hlt, by omega⟩
    · refine jacoGraph_adj_iff.mpr (.inr ?_)
      rw [jacoDigraph_adj, ← jacoReach_def]
      have hm := monotone_jacoReach
        (show jacoMaxFullIndex hn2 + 2 ≤ y.val + 1 by dsimp at hy; omega)
      exact ⟨hgt, by omega⟩

/-- Graph isomorphism $\mathbb{H}_n(1) \simeq K_{n - i}$ between the Hope graph `jacoHopeGraph hn`
and `completeGraph (Fin (n - ((primeJaconianVertex hn).val + 1)))`. -/
noncomputable def jacoHopeGraphIsoComplete {n : ℕ} (hn : 0 < n) :
    jacoHopeGraph hn ≃g completeGraph (Fin (n - ((primeJaconianVertex hn).val + 1))) where
  toFun x := ⟨x.1.val - ((primeJaconianVertex hn).val + 1), by
    have := Fin.lt_def.mp x.2; omega⟩
  invFun k := ⟨⟨(primeJaconianVertex hn).val + 1 + k.val, by omega⟩,
    Fin.lt_def.mpr (by dsimp; omega)⟩
  left_inv x := Subtype.ext (Fin.ext (by have := Fin.lt_def.mp x.2; dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.top_adj, jacoHopeGraph_def, SimpleGraph.induce_adj,
      ne_eq]
    have hinj : (⟨x.1.val - ((primeJaconianVertex hn).val + 1), by
          have := Fin.lt_def.mp x.2; omega⟩ :
        Fin (n - ((primeJaconianVertex hn).val + 1))) =
      ⟨y.1.val - ((primeJaconianVertex hn).val + 1), by
          have := Fin.lt_def.mp y.2; omega⟩ ↔ x = y := by
      refine ⟨fun h ↦ Subtype.ext (Fin.ext ?_), fun h ↦ by subst h; rfl⟩
      have heq := congrArg Fin.val h
      have hx := Fin.lt_def.mp x.2
      have hy := Fin.lt_def.mp y.2
      dsimp at heq; omega
    rw [hinj]
    exact ⟨fun hne ↦ isClique_gt_primeJaconianVertex hn x.2 y.2 (Subtype.coe_ne_coe.mpr hne),
      fun hadj hxy ↦ hadj.ne (congrArg Subtype.val hxy)⟩

/-- Forward coordinate formula for `jacoHopeGraphIsoComplete`. -/
@[simp]
theorem val_jacoHopeGraphIsoComplete_apply {n : ℕ} (hn : 0 < n)
    (x : {z : Fin n // primeJaconianVertex hn < z}) :
    (jacoHopeGraphIsoComplete hn x).val = x.1.val - ((primeJaconianVertex hn).val + 1) := by rfl

/-- Inverse coordinate formula for `jacoHopeGraphIsoComplete`. -/
@[simp]
theorem val_jacoHopeGraphIsoComplete_symm_apply {n : ℕ} (hn : 0 < n)
    (k : Fin (n - ((primeJaconianVertex hn).val + 1))) :
    (((jacoHopeGraphIsoComplete hn).symm k).1).val =
      (primeJaconianVertex hn).val + 1 + k.val := by rfl

private lemma colorable_jacoGraph_of_span_lt {n k : ℕ} (hk : 0 < k)
    (hspan : ∀ u v : Fin n, (jacoDigraph n).Adj u v → v.val - u.val < k) :
    (jacoGraph n).Colorable k := by
  refine ⟨Coloring.mk (fun x : Fin n ↦ (⟨x.val % k, Nat.mod_lt x.val hk⟩ : Fin k)) ?_⟩
  intro x y hadj heq
  have hmod : x.val % k = y.val % k := congrArg Fin.val heq
  have key : ∀ a b : Fin n, (jacoDigraph n).Adj a b → a.val % k = b.val % k → False := by
    intro a b hab hm
    have hab_lt : a.val < b.val := Fin.lt_def.mp (jacoDigraph_adj.mp hab).1
    have hdiff_lt : b.val - a.val < k := hspan a b hab
    have hdvd : k ∣ b.val - a.val := by
      have hb_eq : b.val = k * (b.val / k) + b.val % k := (Nat.div_add_mod b.val k).symm
      have ha_eq : a.val = k * (a.val / k) + a.val % k := (Nat.div_add_mod a.val k).symm
      have hq : a.val / k ≤ b.val / k := Nat.div_le_div_right hab_lt.le
      refine ⟨b.val / k - a.val / k, ?_⟩
      rw [Nat.mul_sub]; omega
    have hge : k ≤ b.val - a.val := Nat.le_of_dvd (by omega) hdvd
    omega
  rcases jacoGraph_adj_iff.mp hadj with hxy | hyx
  · exact key x y hxy hmod
  · exact key y x hyx hmod.symm

private lemma colorable_jacoGraph_of_jacoMaxFullIndex {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hbound : jacoReach (jacoMaxFullIndex hn + 1) - (jacoMaxFullIndex hn + 1) < k)
    (hnk : n - (jacoMaxFullIndex hn + 1) ≤ k) :
    (jacoGraph n).Colorable k := by
  refine colorable_jacoGraph_of_span_lt hk fun u v huv ↦ ?_
  rw [jacoDigraph_adj, ← jacoReach_def] at huv
  obtain ⟨huv_lt, huv_r⟩ := huv
  set u₀ := jacoMaxFullIndex hn
  by_cases hu_le : u.val ≤ u₀
  · have hsub : (u.val + 1) - jacoInDegree (u.val + 1) ≤
        (u₀ + 1) - jacoInDegree (u₀ + 1) :=
      monotone_sub_jacoInDegree (by omega)
    have hd_u := jacoInDegree_lt (i := u.val + 1) (by omega)
    have hd_u0 := jacoInDegree_lt (i := u₀ + 1) (by omega)
    rw [jacoReach_def] at huv_r hbound
    omega
  · omega

/-- Exact chromatic number of `jacoGraph n` for `2 ≤ n`: if `v_i` denotes the prime Jaconian
vertex, then $\chi(J_n(1)) = (n - i) + 1$ when the edge $v_i v_n$ exists, and
$\chi(J_n(1)) = n - i$ otherwise. -/
theorem chromaticNumber_jacoGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).chromaticNumber =
      if (jacoGraph n).Adj (primeJaconianVertex (n := n) (by omega)) ⟨n - 1, by omega⟩ then
        (((n - ((primeJaconianVertex (n := n) (by omega)).val + 1)) + 1 : ℕ) : ℕ∞)
      else
        ((n - ((primeJaconianVertex (n := n) (by omega)).val + 1) : ℕ) : ℕ∞) := by
  have hn0 : 0 < n := by omega
  set p := primeJaconianVertex hn0
  have hp_eq := primeJaconianVertex_eq_jacoMaxFullIndex hn
  obtain ⟨hlt_n, hreach_le, _⟩ := jacoMaxFullIndex_spec hn
  set u₀ := jacoMaxFullIndex hn
  have hp_val : p.val = u₀ := congrArg Fin.val hp_eq
  have hstep := jacoReach_succ_eq_or_eq (j := u₀ + 1) (by omega)
  have hreach_cases : jacoReach (u₀ + 1) = n ∨ jacoReach (u₀ + 1) = n - 1 := by
    have hreach_gt : n < jacoReach (u₀ + 1 + 1) := (jacoMaxFullIndex_spec hn).2.2
    rcases hstep with hs | hs <;> omega
  let last : Fin n := ⟨n - 1, by omega⟩
  have hp_lt_last : p < last := primeJaconianVertex_lt_last hn
  have hadj_iff : (jacoGraph n).Adj p last ↔ jacoReach (u₀ + 1) = n := by
    rw [jacoGraph_adj_iff, jacoDigraph_adj, jacoDigraph_adj, ← jacoReach_def]
    simp only [hp_lt_last, not_lt_of_gt hp_lt_last, true_and, false_and, or_false]
    have hlast : last.val + 1 = n := by dsimp [last]; omega
    rw [hlast, hp_val]; omega
  split_ifs with hadj
  · have hr_eq : jacoReach (u₀ + 1) = n := hadj_iff.mp hadj
    set k := (n - (p.val + 1)) + 1
    refine le_antisymm ?_ ?_
    · exact (colorable_jacoGraph_of_jacoMaxFullIndex hn (by omega)
        (by rw [hr_eq]; dsimp [k]; omega) (by dsimp [k]; omega)).chromaticNumber_le
    · let C : Finset (Fin n) := Finset.univ.filter fun x ↦ p ≤ x
      have hC_clique : (jacoGraph n).IsClique (C : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        by_cases hpx : x = p
        · subst hpx
          refine jacoGraph_adj_iff.mpr (.inl ?_)
          rw [jacoDigraph_adj, ← jacoReach_def, hp_val, hr_eq]
          exact ⟨lt_of_le_of_ne hy hxy, by omega⟩
        · by_cases hpy : y = p
          · subst hpy
            refine jacoGraph_adj_iff.mpr (.inr ?_)
            rw [jacoDigraph_adj, ← jacoReach_def, hp_val, hr_eq]
            exact ⟨lt_of_le_of_ne hx (Ne.symm hxy), by omega⟩
          · exact isClique_gt_primeJaconianVertex hn0
              (lt_of_le_of_ne hx (Ne.symm hpx)) (lt_of_le_of_ne hy (Ne.symm hpy)) hxy
      have hC_card : C.card = k := by
        refine (Finset.card_bij (fun (x : Fin n) _ ↦ x.val)
          (fun x hx ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_filter.mp hx).2, x.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Finset.mem_Ico.mp hm).1⟩,
            rfl⟩)).trans ?_
        rw [Nat.card_Ico]; dsimp [k]; omega
      rw [← hC_card]; exact hC_clique.card_le_chromaticNumber
  · have hr_eq : jacoReach (u₀ + 1) = n - 1 :=
      hreach_cases.resolve_left (hadj_iff.not.mp hadj)
    set k := n - (p.val + 1)
    refine le_antisymm ?_ ?_
    · exact (colorable_jacoGraph_of_jacoMaxFullIndex hn (by dsimp [k]; omega)
        (by rw [hr_eq]; dsimp [k]; omega) (by dsimp [k]; omega)).chromaticNumber_le
    · let C : Finset (Fin n) := Finset.univ.filter fun x ↦ p < x
      have hC_clique : (jacoGraph n).IsClique (C : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact isClique_gt_primeJaconianVertex hn0 hx hy hxy
      have hC_card : C.card = k := by
        refine (Finset.card_bij (fun (x : Fin n) _ ↦ x.val)
          (fun x hx ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_filter.mp hx).2, x.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ico.mp hm).1⟩,
            rfl⟩)).trans ?_
        rw [Nat.card_Ico]
      rw [← hC_card]; exact hC_clique.card_le_chromaticNumber

/-- For `2 ≤ n`, the chromatic number of `jacoGraph n` equals `(n - i) + 1` (with
`i = (primeJaconianVertex _).val + 1`) if and only if the prime Jaconian vertex is adjacent to the
last vertex `⟨n - 1, _⟩`. -/
theorem chromaticNumber_jacoGraph_eq_add_one_iff {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).chromaticNumber =
      (((n - ((primeJaconianVertex (n := n) (by omega)).val + 1)) + 1 : ℕ) : ℕ∞) ↔
      (jacoGraph n).Adj (primeJaconianVertex (n := n) (by omega)) ⟨n - 1, by omega⟩ := by
  rw [chromaticNumber_jacoGraph_of_two_le hn]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false, Nat.cast_inj]; omega

/-- For `2 ≤ n`, the chromatic number of `jacoGraph n` equals `n - i` (with
`i = (primeJaconianVertex _).val + 1`) if and only if the prime Jaconian vertex is not adjacent to
the last vertex `⟨n - 1, _⟩`. -/
theorem chromaticNumber_jacoGraph_eq_sub_iff {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).chromaticNumber =
      ((n - ((primeJaconianVertex (n := n) (by omega)).val + 1) : ℕ) : ℕ∞) ↔
      ¬ (jacoGraph n).Adj (primeJaconianVertex (n := n) (by omega)) ⟨n - 1, by omega⟩ := by
  rw [chromaticNumber_jacoGraph_of_two_le hn]
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false, Nat.cast_inj]; omega
  · simp [h]

/-- Exact chromatic number of `jacoGraph n` for all `0 < n` (including `n = 1` via closed
neighborhood membership `⟨n - 1, _⟩ ∈ closedNeighborSet (primeJaconianVertex hn)`). -/
theorem chromaticNumber_jacoGraph {n : ℕ} (hn : 0 < n) :
    (jacoGraph n).chromaticNumber =
      if ⟨n - 1, by omega⟩ ∈ (jacoGraph n).closedNeighborSet (primeJaconianVertex hn) then
        (((n - ((primeJaconianVertex hn).val + 1)) + 1 : ℕ) : ℕ∞)
      else
        ((n - ((primeJaconianVertex hn).val + 1) : ℕ) : ℕ∞) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hp0 : primeJaconianVertex hn = 0 := Subsingleton.elim _ _
    have hmem : (⟨0, by omega⟩ : Fin 1) ∈
        (jacoGraph 1).closedNeighborSet (primeJaconianVertex hn) :=
      hp0 ▸ self_mem_closedNeighborSet _ _
    have hchi : (jacoGraph 1).chromaticNumber = 1 := by
      rw [Subsingleton.elim (jacoGraph 1) ⊤, chromaticNumber_top, Fintype.card_fin]; rfl
    rw [hchi]
    split_ifs with hm
    · simp [hp0]
    · exact (hm hmem).elim
  · have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ primeJaconianVertex hn :=
      (primeJaconianVertex_lt_last hn2).ne'
    have hmem_iff : (⟨n - 1, by omega⟩ : Fin n) ∈
        (jacoGraph n).closedNeighborSet (primeJaconianVertex hn) ↔
        (jacoGraph n).Adj (primeJaconianVertex hn) ⟨n - 1, by omega⟩ := by
      rw [mem_closedNeighborSet, or_iff_right hne]
    rw [chromaticNumber_jacoGraph_of_two_le hn2]
    by_cases hadj : (jacoGraph n).Adj (primeJaconianVertex hn) ⟨n - 1, by omega⟩
    · have hm := hmem_iff.mpr hadj; simp only [hadj, hm, ↓reduceIte]
    · have hm := hmem_iff.not.mpr hadj; simp only [hadj, hm, ↓reduceIte]

/-- For all `0 < n`, the chromatic number of `jacoGraph n` equals `(n - i) + 1` (with
`i = (primeJaconianVertex hn).val + 1`) if and only if the last vertex `⟨n - 1, _⟩` belongs to the
closed neighborhood of `primeJaconianVertex hn`. -/
theorem chromaticNumber_jacoGraph_eq_add_one_iff_mem_closedNeighborSet {n : ℕ} (hn : 0 < n) :
    (jacoGraph n).chromaticNumber =
      (((n - ((primeJaconianVertex hn).val + 1)) + 1 : ℕ) : ℕ∞) ↔
      ⟨n - 1, by omega⟩ ∈ (jacoGraph n).closedNeighborSet (primeJaconianVertex hn) := by
  rw [chromaticNumber_jacoGraph hn]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false, Nat.cast_inj]; omega

/-- For all `0 < n`, the chromatic number of `jacoGraph n` equals `n - i` (with
`i = (primeJaconianVertex hn).val + 1`) if and only if the last vertex `⟨n - 1, _⟩` does not
belong to the closed neighborhood of `primeJaconianVertex hn`. -/
theorem chromaticNumber_jacoGraph_eq_sub_iff_notMem_closedNeighborSet {n : ℕ} (hn : 0 < n) :
    (jacoGraph n).chromaticNumber =
      ((n - ((primeJaconianVertex hn).val + 1) : ℕ) : ℕ∞) ↔
      ⟨n - 1, by omega⟩ ∉ (jacoGraph n).closedNeighborSet (primeJaconianVertex hn) := by
  rw [chromaticNumber_jacoGraph hn]
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false, Nat.cast_inj]; omega
  · simp [h]

/-- The chromatic number of `jacoGraph 1` is `1`. -/
theorem chromaticNumber_jacoGraph_one : (jacoGraph 1).chromaticNumber = 1 := by
  rw [chromaticNumber_jacoGraph (by decide : 0 < 1)]
  have hp : primeJaconianVertex (by decide : 0 < 1) = 0 := Subsingleton.elim _ _
  simp [hp]

/-- The chromatic number of `jacoGraph 2` is `2` (attaining `(n - i) + 1` with $v_1 v_2$ present).
-/
theorem chromaticNumber_jacoGraph_two : (jacoGraph 2).chromaticNumber = 2 := by
  have hp : primeJaconianVertex (by decide : 0 < 2) = 0 := by
    rw [primeJaconianVertex_eq_jacoMaxFullIndex (by decide : 2 ≤ 2)]
    ext; have := (jacoMaxFullIndex_spec (by decide : 2 ≤ 2)).1; dsimp; omega
  have hadj : (jacoGraph 2).Adj 0 1 := jacoGraph_adj_succ (i := 0) (by decide)
  rw [chromaticNumber_jacoGraph_of_two_le (by decide : 2 ≤ 2)]
  simp only [hp, show (⟨2 - 1, by decide⟩ : Fin 2) = 1 from rfl, hadj, ↓reduceIte]
  rfl

/-- The chromatic number of `jacoGraph 4` is `2` (attaining `n - i` with $v_2 v_4$ absent). -/
theorem chromaticNumber_jacoGraph_four : (jacoGraph 4).chromaticNumber = 2 := by
  have hu : jacoMaxFullIndex (by decide : 2 ≤ 4) = 1 := by
    obtain ⟨hlt, _, hgt⟩ := jacoMaxFullIndex_spec (by decide : 2 ≤ 4)
    by_contra hne
    rcases (show jacoMaxFullIndex (by decide : 2 ≤ 4) = 0 ∨
        2 ≤ jacoMaxFullIndex (by decide : 2 ≤ 4) by omega) with h0 | h2
    · rw [h0] at hgt; simp at hgt
    · have hm := monotone_jacoReach (show 3 ≤ jacoMaxFullIndex (by decide : 2 ≤ 4) + 1 by omega)
      simp at hm; omega
  have hp : primeJaconianVertex (by decide : 0 < 4) = 1 := by
    rw [primeJaconianVertex_eq_jacoMaxFullIndex (by decide : 2 ≤ 4)]; exact Fin.ext hu
  have hnadj : ¬ (jacoGraph 4).Adj 1 3 := by
    change ¬ (jacoGraph 4).Adj ⟨1, by decide⟩ 3
    rw [jacoGraph_adj_one_iff (by decide : 3 ≤ 4)]; decide
  rw [chromaticNumber_jacoGraph_of_two_le (by decide : 2 ≤ 4)]
  simp only [hp, show (⟨4 - 1, by decide⟩ : Fin 4) = 3 from rfl, hnadj, ↓reduceIte]
  rfl

end Papers.arxiv_1410_8328
