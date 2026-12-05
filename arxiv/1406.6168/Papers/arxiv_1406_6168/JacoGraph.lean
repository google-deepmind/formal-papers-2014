module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Total Irregularity and
   $f_t$-Irregularity of Linear Jaco Graphs", arXiv:1406.6168 (submitted 2014-06-24; revised
   2016-01-12), https://arxiv.org/abs/1406.6168. Original paper copyright (c) 2014-2016 Johan Kok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Linear Jaco Digraphs and Underlying Jaco Graphs

This module constructs the infinite linear Jaco root digraph $J_\infty(x)$ on `ℕ+`, the finite
induced Jaco digraphs $J_n(x)$ on `Fin n`, and their underlying undirected Jaco graphs $J^*_n(x)$,
together with the recursive degree sequences, Fisher-algorithm degree split, maximum-degree and
prime Jaconian vertex characterizations, step transition $J^*_n(x) \to J^*_{n+1}(x)$, and
connectivity.

1. **Recursive Jaco degree sequence (`jacoInDegree`, `jacoReach`, `jacoOutDegree`)**:
   computable strong recursion $d^-(v_j) = |\{i \in [1, j) : j \le 2i - d^-(v_i)\}|$, strict
   monotonicity of `jacoReach`, unit-step bounds and monotonicity of `jacoInDegree` and
   `jacoOutDegree`, $d^-(v_i) + d^+(v_i) = i$, and the contiguous-tail identity
   $\{i \in [1, j) : j \le \mathrm{jacoReach}(i)\} = [j - d^-(v_j), j)$.
2. **Infinite linear Jaco digraph (`jacoInfDigraph`)**:
   computable adjacency on `ℕ+`, finiteness and exact `Set.ncard` evaluations of in- and
   out-neighborhoods, the self-referential fixed-point characterization and its uniqueness
   `existsUnique_jacoInfDigraph`, and the four root-digraph properties.
3. **Finite Jaco digraph and underlying simple graph (`jacoDigraph`, `jacoGraph`)**:
   1-based vertex embedding `jacoVertexEmb : Fin n ↪ ℕ+`, orientation relation
   `isOrientationOf_jacoGraph`, closed-form directed and undirected vertex degrees, the
   maximum-degree formula $\Delta(J^*_n(x)) = n - d^-(v_{n+1})$ and prime Jaconian vertex
   minimality, step-transition laws from $n$ to $n + 1$, positive degrees for $n \ge 2$, and
   connectivity for $n \ge 1$.

## Main declarations

- `jacoInDegree`, `jacoReach`, `jacoOutDegree`, `jacoReach_strictMono`, `jacoInDegree_mono`,
  `jacoOutDegree_mono`, `filter_le_jacoReach_eq_Ico`, `le_jacoReach_iff_sub_jacoInDegree_le`
- `jacoInfDigraph`, `ncard_inNeighborSet_jacoInfDigraph`, `ncard_outNeighborSet_jacoInfDigraph`,
  `jacoInfDigraph_adj_iff_inNeighborSet`, `existsUnique_jacoInfDigraph`
- `jacoVertexEmb`, `jacoDigraph`, `jacoGraph`, `isOrientationOf_jacoGraph`,
  `inDegree_jacoDigraph`, `outDegree_jacoDigraph`
- `degree_jacoGraph`, `maxDegree_jacoGraph`, `degree_jacoGraph_primeJaconian`,
  `maxDegree_jacoGraph_sub_one_le_of_degree_eq`, `degree_jacoGraph_succ_last`,
  `degree_jacoGraph_succ_castSucc_of_lt`, `degree_jacoGraph_succ_castSucc_of_le`,
  `connected_jacoGraph`

## Source correspondence

- `main.tex`:
  - Section 2, Definition 2.1 (lines 51–53) and root-digraph properties (line 50):
    `jacoInDegree`, `jacoReach`, `jacoOutDegree`, `jacoInfDigraph`,
    `jacoInfDigraph_adj_iff_inNeighborSet`, `existsUnique_jacoInfDigraph`,
    `lt_of_jacoInfDigraph_adj`, `jacoInfDigraph_adj_of_lt_of_lt`,
    `ncard_inNeighborSet_add_outNeighborSet_jacoInfDigraph`.
  - Section 2, Definition 2.2 (lines 54–56), Table 1 (lines 58–87), and Fisher/Bettina degree
    discussion (line 88): `jacoDigraph`, `jacoGraph`, `isOrientationOf_jacoGraph`,
    `degree_jacoGraph`, `degree_jacoGraph_eq_of_jacoReach_le`,
    `degree_jacoGraph_eq_of_lt_jacoReach`, `map_degree_jacoGraph_twelve`.
  - Section 2, proof of Theorem 2.1 (lines 97–102) and Section 3, proof of Theorem 3.1 (line 150)
    and Lemma 3.4 (line 253): `maxDegree_jacoGraph`, `degree_jacoGraph_primeJaconian`,
    `maxDegree_jacoGraph_sub_one_le_of_degree_eq`, `jacoGraph_succ_adj_castSucc`,
    `jacoGraph_succ_adj_last`, `degree_jacoGraph_succ_last`,
    `degree_jacoGraph_succ_castSucc_of_lt`, `degree_jacoGraph_succ_castSucc_of_le`,
    `degree_jacoGraph_one_zero`, `degree_jacoGraph_zero_of_two_le`, `one_le_degree_jacoGraph`,
    `connected_jacoGraph`.

## Formalization notes

Two notational conventions in `main.tex` are clarified here:
- Kok uses $\mathbb{N} = \{1, 2, 3, \dots\}$ throughout (formalized via `ℕ+` on $J_\infty$ and
  `Fin n` with 1-based embedding `u ↦ (u : ℕ) + 1` on $J_n$ and $J^*_n$), and in Definition 2.1
  the unifying linear arc condition $2i - d^-(v_i) \ge j$ does not depend on the label $x$.
- In Section 2 (line 88), the inline prose equation $d^-(v_i) = n - d^+(v_i)$ is a typographical
  slip for $d^-(v_i) = i - d^+(v_i)$ (matching the column header $d^+(v_i) = i - d^-(v_i)$ of
  Table 1).
-/

public section

namespace Papers.arxiv_1406_6168

/-! ### 1. Recursive Jaco Degree Sequence -/

section RecursiveSequence

/-- Recursive indegree sequence $d^-(v_j)$ of the infinite linear Jaco digraph, with `0 ↦ 0` and,
for $j \ge 1$, counting indices $i \in [1, j)$ satisfying $j \le 2i - d^-(v_i)$. -/
@[expose] def jacoInDegree : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    ((Finset.Ico 1 (j + 1)).attach.filter
      fun (i : ↥(Finset.Ico 1 (j + 1))) ↦
        j + 1 ≤ 2 * i.1 - jacoInDegree i.1).card
termination_by j => j
decreasing_by
  all_goals
    cases ‹↥(Finset.Ico 1 (j + 1))› with
    | mk x hx =>
      have := (Finset.mem_Ico.mp hx).2
      omega

/-- Forward reach $2i - d^-(v_i)$ of vertex $v_i$ in the infinite linear Jaco digraph. -/
@[expose] def jacoReach (i : ℕ) : ℕ := 2 * i - jacoInDegree i

/-- Definitional unfolding of `jacoReach`. -/
lemma jacoReach_def (i : ℕ) : jacoReach i = 2 * i - jacoInDegree i := rfl

/-- Outdegree sequence $d^+(v_i) = i - d^-(v_i)$ of the infinite linear Jaco digraph. -/
@[expose] def jacoOutDegree (i : ℕ) : ℕ := i - jacoInDegree i

/-- Definitional unfolding of `jacoOutDegree`. -/
lemma jacoOutDegree_def (i : ℕ) : jacoOutDegree i = i - jacoInDegree i := rfl

/-- The sentinel value `jacoInDegree 0` equals `0`. -/
@[simp] theorem jacoInDegree_zero : jacoInDegree 0 = 0 := by
  rw [jacoInDegree]

/-- For every `j : ℕ`, `jacoInDegree j` counts `i ∈ Finset.Ico 1 j` with `j ≤ jacoReach i`. -/
theorem jacoInDegree_eq_card_filter (j : ℕ) :
    jacoInDegree j = ((Finset.Ico 1 j).filter fun i ↦ j ≤ jacoReach i).card := by
  cases j with
  | zero => simp
  | succ k =>
    rw [jacoInDegree]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ ?_)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hi ⊢
      exact ⟨i.2, hi⟩
    · simp only [Finset.mem_filter] at hi
      exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi.2⟩, rfl⟩

/-- The initial vertex $v_1$ has indegree `0`. -/
@[simp] theorem jacoInDegree_one : jacoInDegree 1 = 0 := by
  simp [jacoInDegree_eq_card_filter]

/-- The sentinel reach `jacoReach 0` equals `0`. -/
@[simp] theorem jacoReach_zero : jacoReach 0 = 0 := by
  simp [jacoReach_def]

/-- The initial vertex $v_1$ has forward reach `2`. -/
@[simp] theorem jacoReach_one : jacoReach 1 = 2 := by
  simp [jacoReach_def]

/-- The sentinel outdegree `jacoOutDegree 0` equals `0`. -/
@[simp] theorem jacoOutDegree_zero : jacoOutDegree 0 = 0 := by
  simp [jacoOutDegree_def]

/-- The initial vertex $v_1$ has outdegree `1`. -/
@[simp] theorem jacoOutDegree_one : jacoOutDegree 1 = 1 := by
  simp [jacoOutDegree_def]

private lemma jacoInDegree_two : jacoInDegree 2 = 1 := by
  rw [jacoInDegree_eq_card_filter, show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton]
  simp

/-- Every positive index `i ≥ 1` has `jacoInDegree i < i`. -/
theorem jacoInDegree_lt {i : ℕ} (hi : 1 ≤ i) : jacoInDegree i < i := by
  rw [jacoInDegree_eq_card_filter]
  have hle : ((Finset.Ico 1 i).filter fun k ↦ i ≤ jacoReach k).card ≤ (Finset.Ico 1 i).card :=
    Finset.card_filter_le _ _
  rw [Nat.card_Ico] at hle
  omega

/-- Every positive index `i ≥ 1` satisfies `i < jacoReach i`. -/
theorem lt_jacoReach {i : ℕ} (hi : 1 ≤ i) : i < jacoReach i := by
  have hlt := jacoInDegree_lt hi
  rw [jacoReach_def]
  omega

/-- Advancing from `i` to `i + 1` increases `jacoInDegree` by at most `1`. -/
theorem jacoInDegree_succ_le (i : ℕ) : jacoInDegree (i + 1) ≤ jacoInDegree i + 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [jacoInDegree_eq_card_filter (i + 1), jacoInDegree_eq_card_filter i]
    have hsub : ((Finset.Ico 1 (i + 1)).filter fun k ↦ i + 1 ≤ jacoReach k) ⊆
        insert i ((Finset.Ico 1 i).filter fun k ↦ i ≤ jacoReach k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert] at hk ⊢
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk.1.2) with hk_eq | hlt
      · exact .inl hk_eq
      · exact .inr ⟨⟨hk.1.1, hlt⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The reach sequence `jacoReach` is strictly increasing on `ℕ`. -/
theorem jacoReach_strictMono : StrictMono jacoReach := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hlt := jacoInDegree_lt (Nat.pos_of_ne_zero hi0)
    have hsucc := jacoInDegree_succ_le i
    rw [jacoReach_def, jacoReach_def]
    omega

/-- For `i ≥ 1`, `jacoInDegree (i + 1)` equals either `jacoInDegree i` or `jacoInDegree i + 1`. -/
theorem jacoInDegree_succ_eq_or {i : ℕ} (hi : 1 ≤ i) :
    jacoInDegree (i + 1) = jacoInDegree i ∨ jacoInDegree (i + 1) = jacoInDegree i + 1 := by
  let A := (Finset.Ico 1 i).filter fun k ↦ i + 1 ≤ jacoReach k
  let S := (Finset.Ico 1 i).filter fun k ↦ i ≤ jacoReach k
  have hS_succ : ((Finset.Ico 1 (i + 1)).filter fun k ↦ i + 1 ≤ jacoReach k) = insert i A := by
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    refine ⟨fun ⟨⟨hk1, hk2⟩, hreach⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk2) with hk_eq | hlt
      · exact .inl hk_eq
      · exact .inr ⟨⟨hk1, hlt⟩, hreach⟩
    · rcases h with hk_eq | ⟨⟨hk1, hk2⟩, hreach⟩
      · rw [hk_eq]
        exact ⟨⟨hi, Nat.lt_succ_self i⟩, lt_jacoReach hi⟩
      · exact ⟨⟨hk1, Nat.lt_succ_of_lt hk2⟩, hreach⟩
  have hiA : i ∉ A := by simp [A]
  have hcard_succ : jacoInDegree (i + 1) = A.card + 1 := by
    rw [jacoInDegree_eq_card_filter, hS_succ, Finset.card_insert_of_notMem hiA]
  have hA_eq : S.filter (fun k ↦ i + 1 ≤ jacoReach k) = A := by
    ext k
    simp only [S, A, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_of_lt h.2⟩, h.2⟩⟩
  let B := S.filter fun k ↦ ¬ (i + 1 ≤ jacoReach k)
  have hsplit : A.card + B.card = S.card := by
    rw [← hA_eq]
    exact Finset.card_filter_add_card_filter_not _
  have hB_le : B.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [B, S, Finset.mem_filter] at hx hy
    exact jacoReach_strictMono.injective (by omega)
  have hcard_i : jacoInDegree i = S.card := jacoInDegree_eq_card_filter i
  omega

/-- The Jaco indegree sequence `jacoInDegree` is monotone on `ℕ`. -/
theorem jacoInDegree_mono : Monotone jacoInDegree := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases jacoInDegree_succ_eq_or (Nat.pos_of_ne_zero hi0) with h | h <;> omega

private lemma one_le_jacoInDegree {j : ℕ} (hj : 2 ≤ j) : 1 ≤ jacoInDegree j := by
  simpa [jacoInDegree_two] using jacoInDegree_mono hj

private lemma jacoInDegree_succ_lt {n : ℕ} (hn : 2 ≤ n) : jacoInDegree (n + 1) < n := by
  rw [jacoInDegree_eq_card_filter]
  have hsub : ((Finset.Ico 1 (n + 1)).filter fun i ↦ n + 1 ≤ jacoReach i) ⊆
      Finset.Ico 2 (n + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    rcases eq_or_lt_of_le hi.1.1 with rfl | hi2
    · simp only [jacoReach_one] at hi; omega
    · exact ⟨hi2, hi.1.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

/-- The Jaco outdegree sequence `jacoOutDegree` is monotone on `ℕ`. -/
theorem jacoOutDegree_mono : Monotone jacoOutDegree := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hlt := jacoInDegree_lt (Nat.pos_of_ne_zero hi0)
    have hsucc := jacoInDegree_succ_le i
    rw [jacoOutDegree_def, jacoOutDegree_def]
    omega

/-- In the infinite linear Jaco digraph, indegree plus outdegree at index `i` equals `i`. -/
theorem jacoInDegree_add_jacoOutDegree (i : ℕ) : jacoInDegree i + jacoOutDegree i = i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hlt := jacoInDegree_lt (Nat.pos_of_ne_zero hi0)
    rw [jacoOutDegree_def]
    omega

/-- Contiguous-tail law: for `j ≥ 1`, the indices `i ∈ [1, j)` reaching `j` form the exact
interval `Finset.Ico (j - jacoInDegree j) j`. -/
theorem filter_le_jacoReach_eq_Ico {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Ico 1 j).filter (fun i ↦ j ≤ jacoReach i) = Finset.Ico (j - jacoInDegree j) j := by
  let S := (Finset.Ico 1 j).filter fun i ↦ j ≤ jacoReach i
  have hcardS : S.card = jacoInDegree j := (jacoInDegree_eq_card_filter j).symm
  have hlt : jacoInDegree j < j := jacoInDegree_lt hj
  have hsub : S ⊆ Finset.Ico (j - jacoInDegree j) j := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hi_mem := Finset.mem_Ico.mp hi'.1
    have htail : Finset.Ico i j ⊆ S := by
      intro k hk
      have hk_mem := Finset.mem_Ico.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hk_mem.2⟩,
        hi'.2.trans (jacoReach_strictMono.monotone hk_mem.1)⟩
    have hcard_tail : j - i ≤ jacoInDegree j := by
      simpa [Nat.card_Ico, hcardS] using Finset.card_le_card htail
    exact Finset.mem_Ico.mpr ⟨by omega, hi_mem.2⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Nat.card_Ico, hcardS]
  omega

/-- For `1 ≤ i < j`, vertex `i` reaches `j` if and only if `j - jacoInDegree j ≤ i`. -/
theorem le_jacoReach_iff_sub_jacoInDegree_le {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    j ≤ jacoReach i ↔ j - jacoInDegree j ≤ i := by
  have heq := Finset.ext_iff.mp (filter_le_jacoReach_eq_Ico (by omega : 1 ≤ j)) i
  simp only [Finset.mem_filter, Finset.mem_Ico] at heq
  exact ⟨fun h ↦ (heq.mp ⟨⟨hi, hij⟩, h⟩).1, fun h ↦ (heq.mpr ⟨h, hij⟩).2⟩

/-- Exact step recurrence for `jacoInDegree`: for `i ≥ 1`, `jacoInDegree (i + 1)` increments
`jacoInDegree i` if and only if `i - jacoInDegree i` reaches `i + 1`. -/
theorem jacoInDegree_succ {i : ℕ} (hi : 1 ≤ i) :
    jacoInDegree (i + 1) =
      if i + 1 ≤ jacoReach (i - jacoInDegree i) then jacoInDegree i + 1 else jacoInDegree i := by
  have hd_lt := jacoInDegree_lt hi
  have hor := jacoInDegree_succ_eq_or hi
  have hiff := le_jacoReach_iff_sub_jacoInDegree_le
    (by omega : 1 ≤ i - jacoInDegree i) (by omega : i - jacoInDegree i < i + 1)
  split_ifs with h
  · have := hiff.mp h; omega
  · have := hiff.not.mp h; omega

/-- Explicit evaluation of `jacoInDegree` and `jacoOutDegree` on `1, ..., 12`. -/
theorem map_jacoInDegree_and_jacoOutDegree_twelve :
    List.map jacoInDegree [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
        [0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] ∧
      List.map jacoOutDegree [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
        [1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8] := by
  have h1 : jacoInDegree 1 = 0 := jacoInDegree_one
  have h2 : jacoInDegree 2 = 1 := by simp [jacoInDegree_succ (i := 1), h1]
  have h3 : jacoInDegree 3 = 1 := by simp [jacoInDegree_succ (i := 2), h2]
  have h4 : jacoInDegree 4 = 1 := by simp [jacoInDegree_succ (i := 3), jacoReach_def, h2, h3]
  have h5 : jacoInDegree 5 = 2 := by simp [jacoInDegree_succ (i := 4), jacoReach_def, h3, h4]
  have h6 : jacoInDegree 6 = 2 := by simp [jacoInDegree_succ (i := 5), jacoReach_def, h3, h5]
  have h7 : jacoInDegree 7 = 3 := by simp [jacoInDegree_succ (i := 6), jacoReach_def, h4, h6]
  have h8 : jacoInDegree 8 = 3 := by simp [jacoInDegree_succ (i := 7), jacoReach_def, h4, h7]
  have h9 : jacoInDegree 9 = 3 := by simp [jacoInDegree_succ (i := 8), jacoReach_def, h5, h8]
  have h10 : jacoInDegree 10 = 4 := by simp [jacoInDegree_succ (i := 9), jacoReach_def, h6, h9]
  have h11 : jacoInDegree 11 = 4 := by simp [jacoInDegree_succ (i := 10), jacoReach_def, h6, h10]
  have h12 : jacoInDegree 12 = 4 := by simp [jacoInDegree_succ (i := 11), jacoReach_def, h7, h11]
  simp [jacoOutDegree_def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

end RecursiveSequence

/-! ### 2. Infinite and Finite Linear Jaco Digraphs -/

section JacoDigraph

open Digraph

/-- The infinite linear Jaco root digraph $J_\infty(x)$ on `ℕ+`, with an arc `(i, j)` precisely
when `i < j` and `(j : ℕ) ≤ jacoReach i`. -/
@[expose] def jacoInfDigraph : Digraph ℕ+ where
  Adj i j := i < j ∧ (j : ℕ) ≤ jacoReach i

/-- Definitional unfolding of `jacoInfDigraph`. -/
lemma jacoInfDigraph_def :
    jacoInfDigraph = ⟨fun i j ↦ i < j ∧ (j : ℕ) ≤ jacoReach i⟩ := rfl

/-- Computable decidability of adjacency in `jacoInfDigraph`. -/
instance instDecidableRelJacoInfDigraphAdj : DecidableRel jacoInfDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j ∧ (j : ℕ) ≤ jacoReach i))

/-- Adjacency characterization of `jacoInfDigraph`. -/
@[simp, grind =] theorem jacoInfDigraph_adj (i j : ℕ+) :
    jacoInfDigraph.Adj i j ↔ i < j ∧ (j : ℕ) ≤ jacoReach i := .rfl

private lemma image_coe_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    (PNat.val : ℕ+ → ℕ) '' (jacoInfDigraph.inNeighborSet j) =
      (((Finset.Ico 1 (j : ℕ)).filter fun i ↦ (j : ℕ) ≤ jacoReach i) : Set ℕ) := by
  ext m
  simp only [Set.mem_image, mem_inNeighborSet_iff, jacoInfDigraph_adj, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨i, ⟨hij, hreach⟩, hm⟩ ↦ ?_, fun ⟨⟨hm1, hmj⟩, hreach⟩ ↦ ?_⟩
  · subst hm
    exact ⟨⟨i.2, hij⟩, hreach⟩
  · exact ⟨⟨m, hm1⟩, ⟨hmj, hreach⟩, rfl⟩

/-- Every vertex of `jacoInfDigraph` has finite in-neighborhood. -/
theorem finite_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    (jacoInfDigraph.inNeighborSet j).Finite :=
  Set.Finite.of_finite_image
    ((image_coe_inNeighborSet_jacoInfDigraph j) ▸ Finset.finite_toSet _)
    PNat.coe_injective.injOn

/-- The indegree `(jacoInfDigraph.inNeighborSet j).ncard` at vertex `j : ℕ+` equals
`jacoInDegree j`. -/
theorem ncard_inNeighborSet_jacoInfDigraph (j : ℕ+) :
    (jacoInfDigraph.inNeighborSet j).ncard = jacoInDegree j := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_coe_inNeighborSet_jacoInfDigraph, Set.ncard_coe_finset,
    ← jacoInDegree_eq_card_filter]

private lemma image_coe_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    (PNat.val : ℕ+ → ℕ) '' (jacoInfDigraph.outNeighborSet i) =
      (Finset.Ico ((i : ℕ) + 1) (jacoReach i + 1) : Set ℕ) := by
  ext m
  simp only [Set.mem_image, mem_outNeighborSet_iff, jacoInfDigraph_adj, Finset.mem_coe,
    Finset.mem_Ico]
  refine ⟨fun ⟨j, ⟨hij, hreach⟩, hm⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · subst hm
    have hij' : (i : ℕ) < (j : ℕ) := hij
    omega
  · refine ⟨⟨m, by omega⟩, ⟨?_, ?_⟩, rfl⟩
    · change (i : ℕ) < m
      omega
    · change m ≤ jacoReach i
      omega

/-- Every vertex of `jacoInfDigraph` has finite out-neighborhood. -/
theorem finite_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    (jacoInfDigraph.outNeighborSet i).Finite :=
  Set.Finite.of_finite_image
    ((image_coe_outNeighborSet_jacoInfDigraph i) ▸ Finset.finite_toSet _)
    PNat.coe_injective.injOn

/-- The outdegree `(jacoInfDigraph.outNeighborSet i).ncard` at vertex `i : ℕ+` equals
`jacoOutDegree i`. -/
theorem ncard_outNeighborSet_jacoInfDigraph (i : ℕ+) :
    (jacoInfDigraph.outNeighborSet i).ncard = jacoOutDegree i := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective,
    image_coe_outNeighborSet_jacoInfDigraph, Set.ncard_coe_finset, Nat.card_Ico]
  have hlt := jacoInDegree_lt i.2
  rw [jacoReach_def, jacoOutDegree_def]
  omega

/-- Self-referential characterization of `jacoInfDigraph`: `(i, j)` is an arc if and only if
`i < j` and `(j : ℕ) ≤ 2 * (i : ℕ) - (jacoInfDigraph.inNeighborSet i).ncard`. -/
theorem jacoInfDigraph_adj_iff_inNeighborSet (i j : ℕ+) :
    jacoInfDigraph.Adj i j ↔
      i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - (jacoInfDigraph.inNeighborSet i).ncard := by
  rw [jacoInfDigraph_adj, ncard_inNeighborSet_jacoInfDigraph, jacoReach_def]

/-- `jacoInfDigraph` is the unique digraph `D` on `ℕ+` satisfying the defining Jaco arc fixed-point
equivalence `D.Adj i j ↔ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - (D.inNeighborSet i).ncard`. -/
theorem existsUnique_jacoInfDigraph :
    ∃! D : Digraph ℕ+, ∀ i j : ℕ+,
      D.Adj i j ↔ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - (D.inNeighborSet i).ncard := by
  refine ⟨jacoInfDigraph, jacoInfDigraph_adj_iff_inNeighborSet, fun D hD ↦ ?_⟩
  have hin : ∀ n : ℕ, ∀ j : ℕ+, (j : ℕ) = n →
      D.inNeighborSet j = jacoInfDigraph.inNeighborSet j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro j rfl
      ext k
      rw [mem_inNeighborSet_iff, mem_inNeighborSet_iff, hD, jacoInfDigraph_adj_iff_inNeighborSet]
      refine and_congr_right fun hkj ↦ ?_
      rw [ih (k : ℕ) hkj k rfl]
  ext i j
  rw [hD, jacoInfDigraph_adj_iff_inNeighborSet, hin (i : ℕ) i rfl]

/-- Every arc of `jacoInfDigraph` is directed from a smaller index to a larger index. -/
theorem lt_of_jacoInfDigraph_adj {i j : ℕ+} : jacoInfDigraph.Adj i j → i < j := And.left

/-- Contiguous-tail root-digraph property: if `(k, j)` is an arc in `jacoInfDigraph` and
`k < ℓ < j`, then `(ℓ, j)` is also an arc. -/
theorem jacoInfDigraph_adj_of_lt_of_lt {k ℓ j : ℕ+} (hkj : jacoInfDigraph.Adj k j)
    (hkℓ : k < ℓ) (hℓj : ℓ < j) : jacoInfDigraph.Adj ℓ j :=
  ⟨hℓj, hkj.2.trans (jacoReach_strictMono.monotone (le_of_lt hkℓ))⟩

/-- Total degree law in `jacoInfDigraph`: at every vertex `k : ℕ+`, the sum of in-degree and
out-degree equals `k`. -/
theorem ncard_inNeighborSet_add_outNeighborSet_jacoInfDigraph (k : ℕ+) :
    (jacoInfDigraph.inNeighborSet k).ncard + (jacoInfDigraph.outNeighborSet k).ncard = (k : ℕ) := by
  rw [ncard_inNeighborSet_jacoInfDigraph, ncard_outNeighborSet_jacoInfDigraph,
    jacoInDegree_add_jacoOutDegree]

/-- Canonical 1-based vertex embedding `Fin n ↪ ℕ+` sending `u` to `(u : ℕ) + 1`. -/
@[expose] def jacoVertexEmb (n : ℕ) : Fin n ↪ ℕ+ where
  toFun u := ⟨(u : ℕ) + 1, Nat.succ_pos _⟩
  inj' _ _ h := Fin.ext (Nat.succ.inj (congrArg PNat.val h))

/-- Definitional unfolding of `jacoVertexEmb`. -/
lemma jacoVertexEmb_def (n : ℕ) :
    jacoVertexEmb n =
      ⟨fun u ↦ ⟨(u : ℕ) + 1, Nat.succ_pos _⟩,
        fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩ := rfl

/-- Numeric value of `jacoVertexEmb n u`. -/
@[simp, grind =] theorem coe_jacoVertexEmb_apply {n : ℕ} (u : Fin n) :
    ((jacoVertexEmb n u : ℕ+) : ℕ) = (u : ℕ) + 1 := rfl

/-- The finite linear Jaco digraph $J_n(x)$ on `Fin n`, induced from `jacoInfDigraph` along
`jacoVertexEmb n`. -/
@[expose] def jacoDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := jacoInfDigraph.Adj (jacoVertexEmb n u) (jacoVertexEmb n v)

/-- Definitional unfolding of `jacoDigraph`. -/
lemma jacoDigraph_def (n : ℕ) :
    jacoDigraph n = ⟨fun u v ↦ jacoInfDigraph.Adj (jacoVertexEmb n u) (jacoVertexEmb n v)⟩ := rfl

/-- Computable decidability of adjacency in `jacoDigraph n`. -/
instance instDecidableRelJacoDigraphAdj (n : ℕ) : DecidableRel (jacoDigraph n).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (jacoInfDigraph.Adj (jacoVertexEmb n u) (jacoVertexEmb n v)))

/-- Adjacency characterization of `jacoDigraph n`. -/
@[simp, grind =] theorem jacoDigraph_adj {n : ℕ} (u v : Fin n) :
    (jacoDigraph n).Adj u v ↔ u < v ∧ (v : ℕ) + 1 ≤ jacoReach ((u : ℕ) + 1) := by
  simp only [jacoDigraph_def, jacoInfDigraph_adj, ← PNat.coe_lt_coe, coe_jacoVertexEmb_apply,
    Fin.lt_def]
  omega

/-- In `jacoDigraph n`, the indegree of `u : Fin n` equals `jacoInDegree ((u : ℕ) + 1)`
(untruncated by `n`). -/
theorem inDegree_jacoDigraph {n : ℕ} (u : Fin n) :
    (jacoDigraph n).inDegree u = jacoInDegree ((u : ℕ) + 1) := by
  rw [inDegree_eq_card_filter, jacoInDegree_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ (w : ℕ) + 1)
    (fun w hw ↦ ?_)
    (fun w₁ _ w₂ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj, Fin.lt_def] at hw
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hw.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    refine ⟨⟨i - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj, Fin.lt_def]
    exact ⟨by omega, by simpa [show i - 1 + 1 = i by omega] using hi.2⟩

/-- In `jacoDigraph n`, the outdegree of `u : Fin n` equals
`min n (jacoReach ((u : ℕ) + 1)) - ((u : ℕ) + 1)`. -/
theorem outDegree_jacoDigraph {n : ℕ} (u : Fin n) :
    (jacoDigraph n).outDegree u = min n (jacoReach ((u : ℕ) + 1)) - ((u : ℕ) + 1) := by
  rw [outDegree_eq_card_filter, ← Nat.card_Ico]
  refine Finset.card_bij (fun v _ ↦ (v : ℕ))
    (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj, Fin.lt_def] at hv
    simp only [Finset.mem_Ico, lt_inf_iff]
    exact ⟨by omega, v.isLt, by omega⟩
  · simp only [Finset.mem_Ico, lt_inf_iff] at hm
    refine ⟨⟨m, hm.2.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj, Fin.lt_def]
    omega

end JacoDigraph

/-! ### 3. Underlying Finite Linear Jaco Simple Graph -/

section JacoSimpleGraph

open SimpleGraph

/-- The finite underlying undirected Jaco graph $J^*_n(x)$ on `Fin n`, defined as the inclusive
underlying simple graph of `jacoDigraph n`. -/
@[expose] def jacoGraph (n : ℕ) : SimpleGraph (Fin n) := (jacoDigraph n).toSimpleGraphInclusive

/-- Definitional unfolding of `jacoGraph`. -/
lemma jacoGraph_def (n : ℕ) : jacoGraph n = (jacoDigraph n).toSimpleGraphInclusive := rfl

/-- Adjacency characterization of `jacoGraph n`. -/
@[simp, grind =] theorem jacoGraph_adj {n : ℕ} (u v : Fin n) :
    (jacoGraph n).Adj u v ↔
      (u < v ∧ (v : ℕ) + 1 ≤ jacoReach ((u : ℕ) + 1)) ∨
        (v < u ∧ (u : ℕ) + 1 ≤ jacoReach ((v : ℕ) + 1)) := by
  simp only [jacoGraph_def, Digraph.toSimpleGraphInclusive, fromRel_adj, jacoDigraph_adj, ne_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 ↦ ne_of_lt h1.1) (fun h2 ↦ ne_of_gt h2.1), h⟩⟩

/-- Computable decidability of adjacency in `jacoGraph n`. -/
instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff' _ (jacoGraph_adj u v)

/-- `jacoDigraph n` is an asymmetric orientation of `jacoGraph n`. -/
theorem isOrientationOf_jacoGraph (n : ℕ) :
    (jacoDigraph n).IsOrientationOf (jacoGraph n) := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u v huv hvu ↦ ?_, (jacoGraph_def n).symm⟩
  rw [jacoDigraph_adj] at huv hvu
  exact lt_asymm huv.1 hvu.1

/-- At every vertex `u : Fin n`, the degree in `jacoGraph n` equals the sum of its outdegree and
indegree in `jacoDigraph n`. -/
theorem degree_jacoGraph_eq_outDegree_add_inDegree {n : ℕ} (u : Fin n) :
    (jacoGraph n).degree u = (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u :=
  ((isOrientationOf_jacoGraph n).outDegree_add_inDegree u).symm

/-- Closed-form vertex degree in `jacoGraph n`: for `u : Fin n` (representing 1-based vertex
$v_{u+1}$), $d_{J^*_n}(v_{u+1}) = \min(u + 1,\; n - (u + 1) + d^-(v_{u+1}))$. -/
theorem degree_jacoGraph {n : ℕ} (u : Fin n) :
    (jacoGraph n).degree u =
      min ((u : ℕ) + 1) (n - ((u : ℕ) + 1) + jacoInDegree ((u : ℕ) + 1)) := by
  rw [degree_jacoGraph_eq_outDegree_add_inDegree, outDegree_jacoDigraph, inDegree_jacoDigraph,
    jacoReach_def]
  have hlt := jacoInDegree_lt (by omega : 1 ≤ (u : ℕ) + 1)
  have hu := u.isLt
  omega

/-- Every vertex `u : Fin n` in `jacoGraph n` has degree at most `(u : ℕ) + 1`. -/
theorem degree_jacoGraph_le {n : ℕ} (u : Fin n) : (jacoGraph n).degree u ≤ (u : ℕ) + 1 := by
  rw [degree_jacoGraph]
  exact Nat.min_le_left _ _

/-- Large-graph degree regime: when `jacoReach ((u : ℕ) + 1) ≤ n`, vertex `u` realizes its full
root-digraph degree `(u : ℕ) + 1`. -/
theorem degree_jacoGraph_eq_of_jacoReach_le {n : ℕ} {u : Fin n}
    (h : jacoReach ((u : ℕ) + 1) ≤ n) : (jacoGraph n).degree u = (u : ℕ) + 1 := by
  rw [degree_jacoGraph]
  rw [jacoReach_def] at h
  have hlt := jacoInDegree_lt (by omega : 1 ≤ (u : ℕ) + 1)
  omega

/-- Small-graph (truncated) degree regime: when `n < jacoReach ((u : ℕ) + 1)`, the degree of
vertex `u` in `jacoGraph n` equals `jacoInDegree ((u : ℕ) + 1) + (n - (u + 1))`. -/
theorem degree_jacoGraph_eq_of_lt_jacoReach {n : ℕ} {u : Fin n}
    (h : n < jacoReach ((u : ℕ) + 1)) :
    (jacoGraph n).degree u = jacoInDegree ((u : ℕ) + 1) + (n - ((u : ℕ) + 1)) := by
  rw [degree_jacoGraph]
  rw [jacoReach_def] at h
  have hlt := jacoInDegree_lt (by omega : 1 ≤ (u : ℕ) + 1)
  have hu := u.isLt
  omega

private lemma degree_jacoGraph_le_sub_jacoInDegree {n : ℕ} (u : Fin n) :
    (jacoGraph n).degree u ≤ n - jacoInDegree (n + 1) := by
  let M := n - jacoInDegree (n + 1)
  have hd_succ : jacoInDegree (n + 1) < n + 1 := jacoInDegree_lt (by omega)
  rcases lt_or_ge (u : ℕ) M with huM | huM
  · exact (degree_jacoGraph_le u).trans (by omega)
  · have hreach : n < jacoReach ((u : ℕ) + 1) := by
      have hiff := le_jacoReach_iff_sub_jacoInDegree_le (by omega : 1 ≤ (u : ℕ) + 1)
        (by have := u.isLt; omega : (u : ℕ) + 1 < n + 1)
      have hle : n + 1 ≤ jacoReach ((u : ℕ) + 1) := hiff.mpr (by omega)
      omega
    rw [degree_jacoGraph_eq_of_lt_jacoReach hreach]
    have hi0_reach : n + 1 ≤ jacoReach (M + 1) :=
      (le_jacoReach_iff_sub_jacoInDegree_le (by omega : 1 ≤ M + 1)
        (by have := u.isLt; omega)).mpr (by omega)
    have hd_i0 : jacoInDegree (M + 1) < M + 1 := jacoInDegree_lt (by omega)
    have hout_i0 : jacoInDegree (n + 1) ≤ jacoOutDegree (M + 1) := by
      rw [jacoReach_def] at hi0_reach
      rw [jacoOutDegree_def]
      omega
    have hout_le : jacoInDegree (n + 1) ≤ jacoOutDegree ((u : ℕ) + 1) :=
      hout_i0.trans (jacoOutDegree_mono (by omega))
    have hd_u : jacoInDegree ((u : ℕ) + 1) < (u : ℕ) + 1 := jacoInDegree_lt (by omega)
    rw [jacoOutDegree_def] at hout_le
    have hu_lt := u.isLt
    omega

/-- The maximum degree of `jacoGraph n` equals `n - jacoInDegree (n + 1)`. -/
theorem maxDegree_jacoGraph (n : ℕ) : (jacoGraph n).maxDegree = n - jacoInDegree (n + 1) := by
  rcases n with _ | _ | m
  · simp [maxDegree_of_subsingleton]
  · simp [maxDegree_of_subsingleton, jacoInDegree_two]
  · set N := m + 2
    have hle : (jacoGraph N).maxDegree ≤ N - jacoInDegree (N + 1) :=
      maxDegree_le_of_forall_degree_le _ _ degree_jacoGraph_le_sub_jacoInDegree
    have hd_lt_N : jacoInDegree (N + 1) < N := jacoInDegree_succ_lt (by omega)
    have hd_pos : 1 ≤ jacoInDegree (N + 1) := one_le_jacoInDegree (by omega)
    let u₀ : Fin N := ⟨N - jacoInDegree (N + 1) - 1, by omega⟩
    have hu₀_reach : jacoReach ((u₀ : ℕ) + 1) ≤ N := by
      by_contra hlt
      have hge : N + 1 ≤ jacoReach ((u₀ : ℕ) + 1) := by omega
      have hiff := (le_jacoReach_iff_sub_jacoInDegree_le (by omega : 1 ≤ (u₀ : ℕ) + 1)
        (by have := u₀.isLt; omega)).mp hge
      change N + 1 - jacoInDegree (N + 1) ≤ N - jacoInDegree (N + 1) - 1 + 1 at hiff
      omega
    have hdeg_u₀ : (jacoGraph N).degree u₀ = N - jacoInDegree (N + 1) := by
      rw [degree_jacoGraph_eq_of_jacoReach_le hu₀_reach]
      change N - jacoInDegree (N + 1) - 1 + 1 = N - jacoInDegree (N + 1)
      omega
    exact le_antisymm hle (hdeg_u₀ ▸ degree_le_maxDegree (jacoGraph N) u₀)

/-- For `n ≥ 1`, the maximum degree of `jacoGraph n` is strictly less than `n`. -/
theorem maxDegree_jacoGraph_lt {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).maxDegree < n := by
  rw [maxDegree_jacoGraph]
  have hd_pos := one_le_jacoInDegree (by omega : 2 ≤ n + 1)
  omega

/-- For every `n : ℕ`, the maximum degree of `jacoGraph n` is at most `n`. -/
theorem maxDegree_jacoGraph_le (n : ℕ) : (jacoGraph n).maxDegree ≤ n := by
  rw [maxDegree_jacoGraph]
  omega

/-- For `n ≥ 2`, the maximum degree of `jacoGraph n` is at least `1`. -/
theorem one_le_maxDegree_jacoGraph {n : ℕ} (hn : 2 ≤ n) : 1 ≤ (jacoGraph n).maxDegree := by
  rw [maxDegree_jacoGraph]
  have hlt := jacoInDegree_succ_lt hn
  omega

/-- Maximum degree `n ↦ (jacoGraph n).maxDegree` is monotone in `n`. -/
theorem maxDegree_jacoGraph_mono : Monotone fun n ↦ (jacoGraph n).maxDegree := by
  intro a b hab
  dsimp only
  have ha : (jacoGraph a).maxDegree = jacoOutDegree (a + 1) - 1 := by
    have hlt := jacoInDegree_lt (by omega : 1 ≤ a + 1)
    rw [maxDegree_jacoGraph, jacoOutDegree_def]
    omega
  have hb : (jacoGraph b).maxDegree = jacoOutDegree (b + 1) - 1 := by
    have hlt := jacoInDegree_lt (by omega : 1 ≤ b + 1)
    rw [maxDegree_jacoGraph, jacoOutDegree_def]
    omega
  rw [ha, hb]
  exact Nat.sub_le_sub_right (jacoOutDegree_mono (by omega)) 1

/-- Every vertex `u : Fin n` preceding `(jacoGraph n).maxDegree` has full degree `(u : ℕ) + 1`. -/
theorem degree_jacoGraph_eq_of_lt_maxDegree {n : ℕ} {u : Fin n}
    (hu : (u : ℕ) < (jacoGraph n).maxDegree) : (jacoGraph n).degree u = (u : ℕ) + 1 := by
  refine degree_jacoGraph_eq_of_jacoReach_le ?_
  by_contra hlt
  have hge : n + 1 ≤ jacoReach ((u : ℕ) + 1) := by omega
  have hiff := (le_jacoReach_iff_sub_jacoInDegree_le (by omega : 1 ≤ (u : ℕ) + 1)
    (by have := u.isLt; omega)).mp hge
  have hd_lt := jacoInDegree_lt (by omega : 1 ≤ n + 1)
  rw [maxDegree_jacoGraph] at hu
  omega

/-- For `n ≥ 2`, the 0-based vertex `(jacoGraph n).maxDegree - 1` (1-based vertex $v_\Delta$)
attains the maximum degree `(jacoGraph n).maxDegree`. -/
theorem degree_jacoGraph_primeJaconian {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).degree
        ⟨(jacoGraph n).maxDegree - 1, by
          have := maxDegree_jacoGraph_lt (by omega : 1 ≤ n)
          have := one_le_maxDegree_jacoGraph hn
          omega⟩ =
      (jacoGraph n).maxDegree := by
  have hpos := one_le_maxDegree_jacoGraph hn
  rw [degree_jacoGraph_eq_of_lt_maxDegree (by simp; omega)]
  simp
  omega

/-- Minimality of the prime Jaconian vertex: any vertex `u : Fin n` attaining
`(jacoGraph n).maxDegree` satisfies `(jacoGraph n).maxDegree - 1 ≤ (u : ℕ)`. -/
theorem maxDegree_jacoGraph_sub_one_le_of_degree_eq {n : ℕ} {u : Fin n}
    (hu : (jacoGraph n).degree u = (jacoGraph n).maxDegree) :
    (jacoGraph n).maxDegree - 1 ≤ (u : ℕ) := by
  rcases lt_or_ge (u : ℕ) (jacoGraph n).maxDegree with hlt | hge
  · have hdeg := degree_jacoGraph_eq_of_lt_maxDegree hlt
    omega
  · omega

/-- Adjacency among the first `n` vertices of `jacoGraph (n + 1)` coincides with adjacency in
`jacoGraph n`. -/
theorem jacoGraph_succ_adj_castSucc {n : ℕ} (u v : Fin n) :
    (jacoGraph (n + 1)).Adj u.castSucc v.castSucc ↔ (jacoGraph n).Adj u v := by
  simp [jacoGraph_adj, Fin.castSucc_lt_castSucc_iff]

/-- A vertex `u.castSucc` is adjacent to `Fin.last n` in `jacoGraph (n + 1)` if and only if
`(jacoGraph n).maxDegree ≤ (u : ℕ)`. -/
theorem jacoGraph_succ_adj_last {n : ℕ} (u : Fin n) :
    (jacoGraph (n + 1)).Adj u.castSucc (Fin.last n) ↔ (jacoGraph n).maxDegree ≤ (u : ℕ) := by
  rw [jacoGraph_adj, maxDegree_jacoGraph]
  have hlt : u.castSucc < Fin.last n := Fin.castSucc_lt_last u
  have hnlt : ¬ Fin.last n < u.castSucc := not_lt_of_gt hlt
  simp only [hlt, hnlt, true_and, false_and, or_false, Fin.val_castSucc, Fin.val_last]
  rw [le_jacoReach_iff_sub_jacoInDegree_le (by omega : 1 ≤ (u : ℕ) + 1)
    (by have := u.isLt; omega)]
  have hd_lt := jacoInDegree_lt (by omega : 1 ≤ n + 1)
  omega

/-- Symmetric form of `jacoGraph_succ_adj_last` with `Fin.last n` on the left. -/
theorem jacoGraph_succ_adj_last_left {n : ℕ} (u : Fin n) :
    (jacoGraph (n + 1)).Adj (Fin.last n) u.castSucc ↔ (jacoGraph n).maxDegree ≤ (u : ℕ) := by
  rw [adj_comm, jacoGraph_succ_adj_last]

/-- Adding vertex $v_{n+1}$ (`Fin.last n`) to form `jacoGraph (n + 1)` gives `Fin.last n` degree
`n - (jacoGraph n).maxDegree`. -/
theorem degree_jacoGraph_succ_last (n : ℕ) :
    (jacoGraph (n + 1)).degree (Fin.last n) = n - (jacoGraph n).maxDegree := by
  rw [degree_jacoGraph, maxDegree_jacoGraph, Fin.val_last]
  have hd_lt := jacoInDegree_lt (by omega : 1 ≤ n + 1)
  omega

private lemma degree_jacoGraph_succ_castSucc_eq {n : ℕ} (u : Fin n) :
    (jacoGraph (n + 1)).degree u.castSucc =
      (jacoGraph n).degree u + if (jacoGraph n).maxDegree ≤ (u : ℕ) then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    neighborFinset_eq_filter, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [jacoGraph_succ_adj_castSucc, jacoGraph_succ_adj_last]

/-- Vertices `u : Fin n` with `(u : ℕ) < (jacoGraph n).maxDegree` keep the same degree in
`jacoGraph (n + 1)` as in `jacoGraph n`. -/
theorem degree_jacoGraph_succ_castSucc_of_lt {n : ℕ} {u : Fin n}
    (hu : (u : ℕ) < (jacoGraph n).maxDegree) :
    (jacoGraph (n + 1)).degree u.castSucc = (jacoGraph n).degree u := by
  rw [degree_jacoGraph_succ_castSucc_eq]
  simp [not_le_of_gt hu]

/-- Vertices `u : Fin n` with `(jacoGraph n).maxDegree ≤ (u : ℕ)` gain exactly one edge (to
`Fin.last n`) in passing from `jacoGraph n` to `jacoGraph (n + 1)`. -/
theorem degree_jacoGraph_succ_castSucc_of_le {n : ℕ} {u : Fin n}
    (hu : (jacoGraph n).maxDegree ≤ (u : ℕ)) :
    (jacoGraph (n + 1)).degree u.castSucc = (jacoGraph n).degree u + 1 := by
  rw [degree_jacoGraph_succ_castSucc_eq]
  simp [hu]

/-- The unique vertex `0 : Fin 1` of `jacoGraph 1` has degree `0`. -/
theorem degree_jacoGraph_one_zero : (jacoGraph 1).degree 0 = 0 := by
  simp

/-- For `n ≥ 2`, the initial vertex `0 : Fin n` ($v_1$) has degree `1` in `jacoGraph n`. -/
theorem degree_jacoGraph_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).degree ⟨0, by omega⟩ = 1 :=
  degree_jacoGraph_eq_of_jacoReach_le (by simpa using hn)

/-- Every vertex of `jacoGraph n` has degree at least `1` whenever `2 ≤ n`. -/
theorem one_le_degree_jacoGraph {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    1 ≤ (jacoGraph n).degree u := by
  rw [degree_jacoGraph]
  rcases eq_or_ne (u : ℕ) 0 with hu0 | hu0
  · rw [hu0]; simp; omega
  · have hd_pos := one_le_jacoInDegree (by omega : 2 ≤ (u : ℕ) + 1)
    omega

/-- Every underlying linear Jaco graph `jacoGraph n` with `1 ≤ n` is connected. -/
theorem connected_jacoGraph {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun v ↦ ?_⟩
  suffices ∀ k (hk : k < n), (jacoGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ from this v.1 v.2
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl _
  | succ m ih =>
    intro hm
    have hadj : (jacoGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
      rw [jacoGraph_adj]
      refine .inl ⟨by simp [Fin.lt_def], ?_⟩
      have hlt := lt_jacoReach (by omega : 1 ≤ m + 1)
      change m + 2 ≤ jacoReach (m + 1)
      omega
    exact (ih (by omega)).trans hadj.reachable

/-- Explicit evaluation of the vertex degree sequence of `jacoGraph 12`. -/
theorem map_degree_jacoGraph_twelve :
    List.ofFn (fun u : Fin 12 ↦ (jacoGraph 12).degree u) =
      [1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 5, 4] := by
  have hd := map_jacoInDegree_and_jacoOutDegree_twelve.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  simp [List.ofFn_succ, degree_jacoGraph, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

end JacoSimpleGraph

end Papers.arxiv_1406_6168
