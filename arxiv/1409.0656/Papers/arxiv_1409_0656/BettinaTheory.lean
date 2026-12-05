module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Vivian Mukungunugwa,
   "A note on the number of edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$",
   arXiv:1409.0656 (v1), https://arxiv.org/abs/1409.0656. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1409_0656.JacoGraph
public import Papers.arxiv_1409_0656.ZeckendorfShift

/-!
# Bettina's Theorem, Maximum Degree, Hope Graph, and Fisher's Identity

This module establishes the Zeckendorf characterization of vertex degrees and neighborhoods in the
infinite order-1 Jaco digraph $J_\infty(1)$ and its finite truncations $J_n(1)$, formalizing
Bettina's theorem, the interval structure of in-neighborhoods, closed formulas for finite vertex
degrees and the maximum degree $\Delta(J_n(1))$, the induced Hope graph $\mathbb{H}_n(1)$, and
Fisher's recursive identities.

## Main declarations (in `namespace Papers.arxiv_1409_0656`)

- `jacoInfInDegree_eq_sub_fibPredShift`, `jacoInfOutDegree_eq_fibPredShift`,
  `add_jacoInfOutDegree_eq_fibSuccShift`,
  `two_mul_sub_jacoInfInDegree_eq_fibSuccShift`: Bettina's theorem identifying
  $d^+(v_k) = \mathrm{fibPredShift}(k)$, $d^-(v_k) = k - \mathrm{fibPredShift}(k)$, and
  $k + d^+(v_k) = 2k - d^-(v_k) = \mathrm{fibSuccShift}(k)$, together with evaluations at Fibonacci
  vertices (`jacoInfOutDegree_fib`, `jacoInfInDegree_fib`) and monotonicity
  (`jacoInfOutDegree_monotone`, `jacoInfInDegree_monotone`).
- `infiniteJacoGraph_adj_iff_fibSuccShift`,
  `infiniteJacoGraph_adj_iff_fibPredShift`,
  `infiniteJacoGraph_adj_of_lt_of_lt`,
  `isLeast_inNeighborSet_infiniteJacoGraph`,
  `infiniteJacoGraph_adj_of_isLeast_inNeighborSet`: interval characterizations of directed
  adjacency in $J_\infty(1)$ and identification of the least incoming neighbor
  $\mathrm{fibPredShift}(j)$ for $j \ge 2$.
- `degree_jacoGraph_eq_min_sub`, `degree_jacoGraph_of_fibSuccShift_le`,
  `degree_jacoGraph_of_lt_fibSuccShift`, `degree_jacoGraph_eq_coe_iff`: exact
  undirected degree formulas for vertices of $J_n(1)$ and the saturation criterion
  $d_{J_n(1)}(v_i) = i \iff \mathrm{fibSuccShift}(i) \le n$.
- `maxDegree_jacoGraph`, `maxDegree_jacoGraph_lt`,
  `maxDegree_jacoGraph_le`: closed formula
  $\Delta(J_n(1)) = \mathrm{fibPredShift}(n + 1) - 1$ and upper bounds.
- `jacoHopeVertices`, `jacoHopeGraph`, `jacoHopeGraph_adj`,
  `toSimpleGraphInclusive_jacoHopeGraph`, `ncard_jacoHopeVertices`,
  `arcCount_jacoHopeGraph`: the Hope graph $\mathbb{H}_n(1)$ induced on vertices exceeding
  $\Delta(J_n(1))$, its transitive-tournament / complete-graph structure, order
  $n - \Delta(J_n(1))$, and arc count $\binom{\nu(\mathbb{H}_n(1))}{2}$.
- `jacoInfInDegree_eq_pred_sub_maxDegree`,
  `jacoInfInDegree_eq_ncard_jacoHopeVertices`, `maxDegree_jacoGraph_succ`: Fisher's
  identity $d^-(v_i) = \nu(\mathbb{H}_{i - 1}(1)) = (i - 1) - \Delta(J_{i - 1}(1))$ and the local
  step recurrence for $\Delta(J_{n + 1}(1))$.

## Source correspondence

- `main.tex` (`arXiv:1409.0656v1`):
  - Section 1 (`main.tex` line 47): contiguous tail-interval property of $J_\infty(1)$
    (`infiniteJacoGraph_adj_iff_fibSuccShift`,
    `infiniteJacoGraph_adj_iff_fibPredShift`, `infiniteJacoGraph_adj_of_lt_of_lt`,
    `isLeast_inNeighborSet_infiniteJacoGraph`,
    `infiniteJacoGraph_adj_of_isLeast_inNeighborSet`).
  - Section 2.1 (`main.tex` lines 58–70): adapted Fisher algorithm identities
    $d^-(v_i) = \nu(\mathbb{H}_{i - 1}(1)) = (i - 1) - \Delta(J_{i - 1}(1))$ and step update for
    $\Delta(J_i(1))$ (`maxDegree_jacoGraph`, `maxDegree_jacoGraph_lt`,
    `maxDegree_jacoGraph_le`, `jacoInfInDegree_eq_pred_sub_maxDegree`,
    `jacoInfInDegree_eq_ncard_jacoHopeVertices`, `maxDegree_jacoGraph_succ`).
  - Section 2.1, Bettina's theorem and Example 1 (`main.tex` lines 144–147): Zeckendorf predecessor
    shift formula for $d^+(v_i)$ and $d^-(v_i)$ (`jacoInfInDegree_eq_sub_fibPredShift`,
    `jacoInfOutDegree_eq_fibPredShift`, `add_jacoInfOutDegree_eq_fibSuccShift`,
    `two_mul_sub_jacoInfInDegree_eq_fibSuccShift`, `jacoInfOutDegree_fib`,
    `jacoInfInDegree_fib`, `jacoInfOutDegree_monotone`,
    `jacoInfInDegree_monotone`).
  - Section 2.1, Third formula proof (`main.tex` lines 155–160): finite vertex degree saturation
    and the Hope graph $\mathbb{H}_n(1)$ (`inDegree_jacoGraph_eq_sub_fibPredShift`,
    `outDegree_jacoGraph_eq_min_sub`, `degree_jacoGraph_eq_min_sub`,
    `degree_jacoGraph_of_fibSuccShift_le`, `degree_jacoGraph_of_lt_fibSuccShift`,
    `degree_jacoGraph_eq_coe_iff`, `jacoHopeVertices`, `jacoHopeGraph`,
    `jacoHopeGraph_adj`, `isOriented_jacoHopeGraph`,
    `toSimpleGraphInclusive_jacoHopeGraph`, `isOrientationOf_jacoHopeGraph`,
    `ncard_jacoHopeVertices`, `arcCount_jacoHopeGraph`).
-/

public section

namespace Papers.arxiv_1409_0656

open Digraph Finset Function

/-! ### Bettina's theorem and interval adjacency in $J_\infty(1)$ -/

/-- **Bettina's theorem (indegree form)**: for every vertex `v : ℕ+` of `infiniteJacoGraph`,
`jacoInfInDegree v = (v : ℕ) - fibPredShift v`. -/
theorem jacoInfInDegree_eq_sub_fibPredShift (v : ℕ+) :
    jacoInfInDegree v = (v : ℕ) - fibPredShift v := by
  induction hk : (v : ℕ) using Nat.strongRecOn generalizing v with
  | ind k ih =>
    subst hk
    have himg : ((↑) : ℕ+ → ℕ) '' infiniteJacoGraph.inNeighborSet v =
        ↑(Finset.Ico (fibPredShift v) (v : ℕ)) := by
      ext i
      simp only [Set.mem_image, mem_inNeighborSet_iff, infiniteJacoGraph_adj, Finset.mem_coe,
        Finset.mem_Ico]
      constructor
      · rintro ⟨u, ⟨huv, hle⟩, rfl⟩
        have hu_ih : jacoInfInDegree u = (u : ℕ) - fibPredShift u := ih u huv u rfl
        have hu_pred : fibPredShift u ≤ (u : ℕ) := fibPredShift_le_self u
        have hu_succ : 2 * (u : ℕ) - jacoInfInDegree u = Nat.fibSuccShift u := by
          rw [hu_ih, fibSuccShift_eq_add_fibPredShift]
          omega
        rw [hu_succ, ← fibPredShift_le_iff_le_fibSuccShift] at hle
        exact ⟨hle, huv⟩
      · rintro ⟨hpred_le, hiv⟩
        have hi_pos : 0 < i := lt_of_lt_of_le (fibPredShift_pos v.pos) hpred_le
        let u : ℕ+ := ⟨i, hi_pos⟩
        have hu_ih : jacoInfInDegree u = i - fibPredShift i := ih i hiv u rfl
        have hu_pred : fibPredShift i ≤ i := fibPredShift_le_self i
        have hu_succ : 2 * i - jacoInfInDegree u = Nat.fibSuccShift i := by
          rw [hu_ih, fibSuccShift_eq_add_fibPredShift]
          omega
        refine ⟨u, ⟨hiv, ?_⟩, rfl⟩
        change (v : ℕ) ≤ 2 * i - jacoInfInDegree u
        rw [hu_succ, ← fibPredShift_le_iff_le_fibSuccShift]
        exact hpred_le
    rw [jacoInfInDegree_def, ← Set.ncard_image_of_injective _ PNat.coe_injective, himg,
      Set.ncard_coe_finset, Nat.card_Ico]

/-- **Bettina's theorem (outdegree form)**: for every vertex `v : ℕ+` of `infiniteJacoGraph`, the
outdegree `jacoInfOutDegree v` equals the Carlitz–Knuth Fibonacci predecessor shift
`fibPredShift v`. -/
theorem jacoInfOutDegree_eq_fibPredShift (v : ℕ+) :
    jacoInfOutDegree v = fibPredShift v := by
  have hle : fibPredShift v ≤ (v : ℕ) := fibPredShift_le_self v
  rw [jacoInfOutDegree_eq_sub, jacoInfInDegree_eq_sub_fibPredShift]
  omega

/-- Adding `jacoInfOutDegree v` to `(v : ℕ)` yields the Fibonacci successor shift
`Nat.fibSuccShift v`. -/
theorem add_jacoInfOutDegree_eq_fibSuccShift (v : ℕ+) :
    (v : ℕ) + jacoInfOutDegree v = Nat.fibSuccShift v := by
  rw [jacoInfOutDegree_eq_fibPredShift, ← fibSuccShift_eq_add_fibPredShift]

/-- For every vertex `v : ℕ+`, the upper out-neighborhood endpoint `2 * (v : ℕ) - jacoInfInDegree v`
equals `Nat.fibSuccShift v`. -/
theorem two_mul_sub_jacoInfInDegree_eq_fibSuccShift (v : ℕ+) :
    2 * (v : ℕ) - jacoInfInDegree v = Nat.fibSuccShift v := by
  have hle : fibPredShift v ≤ (v : ℕ) := fibPredShift_le_self v
  rw [jacoInfInDegree_eq_sub_fibPredShift, fibSuccShift_eq_add_fibPredShift]
  omega

/-- At a Fibonacci-indexed vertex `v = fib k` (`2 ≤ k`), the outdegree in `infiniteJacoGraph` is
`fib (k - 1)`. -/
theorem jacoInfOutDegree_fib {k : ℕ} (hk : 2 ≤ k) :
    jacoInfOutDegree ⟨Nat.fib k, Nat.fib_pos.mpr (by omega)⟩ = Nat.fib (k - 1) :=
  (jacoInfOutDegree_eq_fibPredShift ⟨Nat.fib k, Nat.fib_pos.mpr (by omega)⟩).trans
    (fibPredShift_fib hk)

/-- At a Fibonacci-indexed vertex `v = fib k` (`2 ≤ k`), the indegree in `infiniteJacoGraph` is
`fib (k - 2)`. -/
theorem jacoInfInDegree_fib {k : ℕ} (hk : 2 ≤ k) :
    jacoInfInDegree ⟨Nat.fib k, Nat.fib_pos.mpr (by omega)⟩ = Nat.fib (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := jacoInfInDegree_eq_sub_fibPredShift ⟨Nat.fib (m + 2), Nat.fib_pos.mpr (by omega)⟩
  rw [h]
  change Nat.fib (m + 2) - fibPredShift (Nat.fib (m + 2)) = Nat.fib m
  rw [fibPredShift_fib (by omega), show m + 2 - 1 = m + 1 from rfl, Nat.fib_add_two,
    Nat.add_sub_cancel_right]

/-- Vertex outdegree `jacoInfOutDegree` is monotone on `ℕ+`. -/
theorem jacoInfOutDegree_monotone : Monotone jacoInfOutDegree := by
  intro u v huv
  rw [jacoInfOutDegree_eq_fibPredShift, jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_monotone huv

private lemma sub_fibPredShift_monotone : Monotone fun n : ℕ ↦ n - fibPredShift n := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hstep := fibPredShift_add_one n
  have hle := fibPredShift_le_self n
  split_ifs at hstep <;> omega

/-- Vertex indegree `jacoInfInDegree` is monotone on `ℕ+`. -/
theorem jacoInfInDegree_monotone : Monotone jacoInfInDegree := by
  intro u v huv
  rw [jacoInfInDegree_eq_sub_fibPredShift, jacoInfInDegree_eq_sub_fibPredShift]
  exact sub_fibPredShift_monotone huv

/-- Out-neighborhood characterization of directed adjacency in `infiniteJacoGraph`: an arc runs
from `u` to `v` if and only if `u < v` and `(v : ℕ) ≤ Nat.fibSuccShift u`. -/
theorem infiniteJacoGraph_adj_iff_fibSuccShift {u v : ℕ+} :
    infiniteJacoGraph.Adj u v ↔ u < v ∧ (v : ℕ) ≤ Nat.fibSuccShift u := by
  rw [infiniteJacoGraph_adj, two_mul_sub_jacoInfInDegree_eq_fibSuccShift]

/-- In-neighborhood interval characterization of directed adjacency in `infiniteJacoGraph`: an arc
runs from `u` to `v` if and only if `fibPredShift v ≤ (u : ℕ)` and `u < v`. -/
theorem infiniteJacoGraph_adj_iff_fibPredShift {u v : ℕ+} :
    infiniteJacoGraph.Adj u v ↔ fibPredShift v ≤ (u : ℕ) ∧ u < v := by
  rw [infiniteJacoGraph_adj_iff_fibSuccShift, ← fibPredShift_le_iff_le_fibSuccShift, and_comm]

/-- Contiguous tail-interval property of `infiniteJacoGraph`: if `(k, j)` is a directed arc and
`k < ℓ < j`, then `(ℓ, j)` is also a directed arc. -/
theorem infiniteJacoGraph_adj_of_lt_of_lt {k ℓ j : ℕ+} (hkj : infiniteJacoGraph.Adj k j)
    (hkℓ : k < ℓ) (hℓj : ℓ < j) : infiniteJacoGraph.Adj ℓ j := by
  rw [infiniteJacoGraph_adj_iff_fibPredShift] at hkj ⊢
  exact ⟨hkj.1.trans (Nat.le_of_lt hkℓ), hℓj⟩

/-- For every vertex `j : ℕ+` with `2 ≤ (j : ℕ)`, the incoming neighborhood
`infiniteJacoGraph.inNeighborSet j` has least element `fibPredShift j`. -/
theorem isLeast_inNeighborSet_infiniteJacoGraph {j : ℕ+} (hj : 2 ≤ (j : ℕ)) :
    IsLeast (infiniteJacoGraph.inNeighborSet j)
      ⟨fibPredShift j, fibPredShift_pos j.pos⟩ := by
  set u : ℕ+ := ⟨fibPredShift j, fibPredShift_pos j.pos⟩
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [mem_inNeighborSet_iff, infiniteJacoGraph_adj_iff_fibPredShift]
    exact ⟨le_rfl, fibPredShift_lt_self hj⟩
  · rw [mem_inNeighborSet_iff, infiniteJacoGraph_adj_iff_fibPredShift] at hw
    exact hw.1

/-- If `k` is the least incoming neighbor of `j` in `infiniteJacoGraph`, then every intermediate
vertex `ℓ` with `k < ℓ < j` has a directed arc to `j`. -/
theorem infiniteJacoGraph_adj_of_isLeast_inNeighborSet {k ℓ j : ℕ+}
    (hk : IsLeast (infiniteJacoGraph.inNeighborSet j) k) (hkℓ : k < ℓ) (hℓj : ℓ < j) :
    infiniteJacoGraph.Adj ℓ j :=
  infiniteJacoGraph_adj_of_lt_of_lt hk.1 hkℓ hℓj

/-! ### Finite vertex degrees and maximum degree $\Delta(J_n(1))$ -/

/-- Closed formula for the indegree of vertex `x` in `jacoGraph n`. -/
theorem inDegree_jacoGraph_eq_sub_fibPredShift {n : ℕ} (x : Fin n) :
    (jacoGraph n).inDegree x = (jacoVertex x : ℕ) - fibPredShift (jacoVertex x) := by
  rw [inDegree_jacoGraph, jacoInfInDegree_eq_sub_fibPredShift]

/-- Closed formula for the outdegree of vertex `x` in `jacoGraph n`. -/
theorem outDegree_jacoGraph_eq_min_sub {n : ℕ} (x : Fin n) :
    (jacoGraph n).outDegree x = min n (Nat.fibSuccShift (jacoVertex x)) - (jacoVertex x : ℕ) := by
  rw [outDegree_jacoGraph, ← coe_jacoVertex, add_jacoInfOutDegree_eq_fibSuccShift]

/-- Closed formula for the underlying undirected degree of vertex `x` in `jacoGraph n`. -/
theorem degree_jacoGraph_eq_min_sub {n : ℕ} (x : Fin n) :
    (jacoGraph n).toSimpleGraphInclusive.degree x =
      min n (Nat.fibSuccShift (jacoVertex x)) - fibPredShift (jacoVertex x) := by
  have hv_le_n : (jacoVertex x : ℕ) ≤ n := Nat.succ_le_of_lt x.isLt
  have hv_le_succ : (jacoVertex x : ℕ) ≤ Nat.fibSuccShift (jacoVertex x) :=
    Nat.le_fibSuccShift (jacoVertex x)
  have hpred_le : fibPredShift (jacoVertex x) ≤ (jacoVertex x : ℕ) :=
    fibPredShift_le_self (jacoVertex x)
  rw [degree_jacoGraph_eq, outDegree_jacoGraph_eq_min_sub, inDegree_jacoGraph_eq_sub_fibPredShift]
  omega

/-- When `Nat.fibSuccShift (jacoVertex x) ≤ n`, vertex `x` retains its full infinite-graph degree
`(jacoVertex x : ℕ)` in `jacoGraph n`. -/
theorem degree_jacoGraph_of_fibSuccShift_le {n : ℕ} {x : Fin n}
    (h : Nat.fibSuccShift (jacoVertex x) ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.degree x = (jacoVertex x : ℕ) := by
  rw [degree_jacoGraph_eq_min_sub, min_eq_right h, fibSuccShift_eq_add_fibPredShift,
    Nat.add_sub_cancel]

/-- When `n < Nat.fibSuccShift (jacoVertex x)`, the undirected degree of `x` in `jacoGraph n` is
truncated to `n - fibPredShift (jacoVertex x)`. -/
theorem degree_jacoGraph_of_lt_fibSuccShift {n : ℕ} {x : Fin n}
    (h : n < Nat.fibSuccShift (jacoVertex x)) :
    (jacoGraph n).toSimpleGraphInclusive.degree x = n - fibPredShift (jacoVertex x) := by
  rw [degree_jacoGraph_eq_min_sub, min_eq_left h.le]

/-- A vertex `x` of `jacoGraph n` achieves its full infinite-graph degree `(jacoVertex x : ℕ)` if
and only if `Nat.fibSuccShift (jacoVertex x) ≤ n`. -/
theorem degree_jacoGraph_eq_coe_iff {n : ℕ} (x : Fin n) :
    (jacoGraph n).toSimpleGraphInclusive.degree x = (jacoVertex x : ℕ) ↔
      Nat.fibSuccShift (jacoVertex x) ≤ n := by
  refine ⟨fun hdeg ↦ ?_, degree_jacoGraph_of_fibSuccShift_le⟩
  by_contra hlt
  push Not at hlt
  rw [degree_jacoGraph_of_lt_fibSuccShift hlt] at hdeg
  rw [fibSuccShift_eq_add_fibPredShift] at hlt
  have hv_pos : 0 < (jacoVertex x : ℕ) := (jacoVertex x).pos
  omega

/-- Closed Zeckendorf formula for the maximum undirected degree $\Delta(J_n(1))$ of the finite Jaco
graph: `(jacoGraph n).toSimpleGraphInclusive.maxDegree = fibPredShift (n + 1) - 1`. -/
theorem maxDegree_jacoGraph (n : ℕ) :
    (jacoGraph n).toSimpleGraphInclusive.maxDegree = fibPredShift (n + 1) - 1 := by
  set k := fibPredShift (n + 1)
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (k - 1) fun x ↦ ?_
    rcases le_or_gt (Nat.fibSuccShift (jacoVertex x)) n with hle | hgt
    · rw [degree_jacoGraph_of_fibSuccShift_le hle]
      have hlt : (jacoVertex x : ℕ) < k :=
        lt_fibPredShift_iff_fibSuccShift_lt.mpr (Nat.lt_succ_of_le hle)
      omega
    · rw [degree_jacoGraph_of_lt_fibSuccShift hgt]
      have hk_le_x : k ≤ (jacoVertex x : ℕ) :=
        fibPredShift_le_iff_le_fibSuccShift.mpr (Nat.succ_le_of_lt hgt)
      have hpred_mono : fibPredShift k ≤ fibPredShift (jacoVertex x) :=
        fibPredShift_monotone hk_le_x
      have hunit : n + 1 ≤ k + fibPredShift k := by
        rw [← fibSuccShift_eq_add_fibPredShift]
        exact le_fibSuccShift_fibPredShift (n + 1)
      omega
  · rcases le_or_gt k 1 with hk1 | hk2
    · omega
    · have hk_le_succ : k ≤ n + 1 := fibPredShift_le_self (n + 1)
      have hk_lt_succ : k < n + 1 := fibPredShift_lt_self (by omega)
      let x₀ : Fin n := ⟨k - 2, by omega⟩
      have hx₀_coe : (jacoVertex x₀ : ℕ) = k - 1 := by
        rw [coe_jacoVertex]
        dsimp only [x₀]
        omega
      have hx₀_succ : Nat.fibSuccShift (jacoVertex x₀) ≤ n := by
        have hlt : Nat.fibSuccShift (jacoVertex x₀) < n + 1 :=
          lt_fibPredShift_iff_fibSuccShift_lt.mp (by rw [hx₀_coe]; omega)
        omega
      calc
        k - 1 = (jacoGraph n).toSimpleGraphInclusive.degree x₀ := by
          rw [degree_jacoGraph_of_fibSuccShift_le hx₀_succ, hx₀_coe]
        _ ≤ (jacoGraph n).toSimpleGraphInclusive.maxDegree :=
          SimpleGraph.degree_le_maxDegree _ x₀

/-- For every `1 ≤ n`, the maximum degree of `jacoGraph n` is strictly less than `n`. -/
theorem maxDegree_jacoGraph_lt {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.maxDegree < n := by
  rw [maxDegree_jacoGraph]
  have hlt : fibPredShift (n + 1) < n + 1 := fibPredShift_lt_self (by omega)
  omega

/-- The maximum degree of `jacoGraph n` never exceeds `n`. -/
theorem maxDegree_jacoGraph_le (n : ℕ) :
    (jacoGraph n).toSimpleGraphInclusive.maxDegree ≤ n := by
  rw [maxDegree_jacoGraph]
  have hle : fibPredShift (n + 1) ≤ n + 1 := fibPredShift_le_self (n + 1)
  omega

/-! ### Hope graph $\mathbb{H}_n(1)$ and complete-tournament structure -/

/-- The vertex set of the Hope graph $\mathbb{H}_n(1)$, consisting of all vertices `x : Fin n` of
`jacoGraph n` whose `1`-indexed label `(jacoVertex x : ℕ)` strictly exceeds the maximum degree
`(jacoGraph n).toSimpleGraphInclusive.maxDegree`. -/
@[expose] def jacoHopeVertices (n : ℕ) : Set (Fin n) :=
  {x : Fin n | (jacoGraph n).toSimpleGraphInclusive.maxDegree < (jacoVertex x : ℕ)}

/-- Definitional unfolding of `jacoHopeVertices`. -/
lemma jacoHopeVertices_def (n : ℕ) :
    jacoHopeVertices n =
      {x : Fin n | (jacoGraph n).toSimpleGraphInclusive.maxDegree < (jacoVertex x : ℕ)} := rfl

/-- Membership characterization for `jacoHopeVertices`. -/
@[simp, grind =] theorem mem_jacoHopeVertices_iff {n : ℕ} {x : Fin n} :
    x ∈ jacoHopeVertices n ↔
      (jacoGraph n).toSimpleGraphInclusive.maxDegree < (jacoVertex x : ℕ) := .rfl

/-- Decidability of membership in `jacoHopeVertices n`. -/
scoped instance instDecidablePredMemJacoHopeVertices (n : ℕ) :
    DecidablePred (· ∈ jacoHopeVertices n) := fun x ↦
  decidable_of_iff ((jacoGraph n).toSimpleGraphInclusive.maxDegree < (jacoVertex x : ℕ))
    mem_jacoHopeVertices_iff.symm

/-- Zeckendorf threshold criterion for membership in `jacoHopeVertices n`: a vertex `x : Fin n`
belongs to `jacoHopeVertices n` if and only if `fibPredShift (n + 1) ≤ (jacoVertex x : ℕ)`. -/
theorem mem_jacoHopeVertices_iff_fibPredShift_le {n : ℕ} {x : Fin n} :
    x ∈ jacoHopeVertices n ↔ fibPredShift (n + 1) ≤ (jacoVertex x : ℕ) := by
  have hpos : 0 < fibPredShift (n + 1) := fibPredShift_pos (Nat.succ_pos n)
  rw [mem_jacoHopeVertices_iff, maxDegree_jacoGraph]
  omega

/-- The Hope graph $\mathbb{H}_n(1)$, defined as the subdigraph of `jacoGraph n` induced on
`jacoHopeVertices n`. -/
@[expose] def jacoHopeGraph (n : ℕ) : Digraph (jacoHopeVertices n) :=
  (jacoGraph n).induce (jacoHopeVertices n)

/-- Definitional unfolding of `jacoHopeGraph`. -/
lemma jacoHopeGraph_def (n : ℕ) :
    jacoHopeGraph n = (jacoGraph n).induce (jacoHopeVertices n) := rfl

/-- Complete transitive-tournament adjacency law of the Hope graph: in `jacoHopeGraph n`, a
directed arc runs from `u` to `v` if and only if `u.1 < v.1`. -/
@[simp, grind =] theorem jacoHopeGraph_adj {n : ℕ} {u v : jacoHopeVertices n} :
    (jacoHopeGraph n).Adj u v ↔ u.1 < v.1 := by
  rw [jacoHopeGraph_def, induce_adj, jacoGraph_adj, infiniteJacoGraph_adj_iff_fibSuccShift,
    jacoVertex_lt_iff]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  have hu : fibPredShift (n + 1) ≤ (jacoVertex u.1 : ℕ) :=
    mem_jacoHopeVertices_iff_fibPredShift_le.mp u.2
  have hsucc : n + 1 ≤ Nat.fibSuccShift (jacoVertex u.1) :=
    fibPredShift_le_iff_le_fibSuccShift.mp hu
  have hv : (jacoVertex v.1 : ℕ) ≤ n := Nat.succ_le_of_lt v.1.isLt
  omega

/-- Decidability of directed adjacency in `jacoHopeGraph n`. -/
scoped instance instDecidableRelJacoHopeGraphAdj (n : ℕ) :
    DecidableRel (jacoHopeGraph n).Adj := fun u v ↦
  decidable_of_iff (u.1 < v.1) jacoHopeGraph_adj.symm

/-- The Hope digraph `jacoHopeGraph n` is asymmetric (`IsOriented`). -/
theorem isOriented_jacoHopeGraph (n : ℕ) : (jacoHopeGraph n).IsOriented := by
  rw [jacoHopeGraph_def]
  exact (isOriented_jacoGraph n).induce (jacoHopeVertices n)

/-- The inclusive underlying simple graph of `jacoHopeGraph n` is the complete simple graph `⊤`. -/
theorem toSimpleGraphInclusive_jacoHopeGraph (n : ℕ) :
    (jacoHopeGraph n).toSimpleGraphInclusive = ⊤ := by
  ext u v
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, jacoHopeGraph_adj,
    SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, lt_or_gt_of_ne hne⟩⟩

/-- `jacoHopeGraph n` is a directed orientation of the complete simple graph on
`jacoHopeVertices n`. -/
theorem isOrientationOf_jacoHopeGraph (n : ℕ) :
    (jacoHopeGraph n).IsOrientationOf ⊤ :=
  isOrientationOf_iff.mpr ⟨isOriented_jacoHopeGraph n, toSimpleGraphInclusive_jacoHopeGraph n⟩

/-- The number of vertices of the Hope graph $\mathbb{H}_n(1)$ equals
`n - (jacoGraph n).toSimpleGraphInclusive.maxDegree`. -/
theorem ncard_jacoHopeVertices (n : ℕ) :
    (jacoHopeVertices n).ncard = n - (jacoGraph n).toSimpleGraphInclusive.maxDegree := by
  set d := (jacoGraph n).toSimpleGraphInclusive.maxDegree
  have himg : Fin.val '' jacoHopeVertices n = ↑(Finset.Ico d n) := by
    ext k
    simp only [Set.mem_image, mem_jacoHopeVertices_iff, coe_jacoVertex, Finset.mem_coe,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, hdx, rfl⟩
      exact ⟨by omega, x.isLt⟩
    · rintro ⟨hdk, hkn⟩
      exact ⟨⟨k, hkn⟩, by dsimp only; omega, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, himg, Set.ncard_coe_finset, Nat.card_Ico]

/-- Because `jacoHopeGraph n` is a tournament on `jacoHopeVertices n`, its arc count equals
`(jacoHopeVertices n).ncard * ((jacoHopeVertices n).ncard - 1) / 2`. -/
theorem arcCount_jacoHopeGraph (n : ℕ) :
    (jacoHopeGraph n).arcCount =
      (jacoHopeVertices n).ncard * ((jacoHopeVertices n).ncard - 1) / 2 := by
  have hor : (jacoHopeGraph n).IsOrientationOf ⊤ := isOrientationOf_jacoHopeGraph n
  have hcard : Fintype.card (jacoHopeVertices n) = (jacoHopeVertices n).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hdeg_top (v : jacoHopeVertices n) :
      (⊤ : SimpleGraph (jacoHopeVertices n)).degree v =
        Fintype.card (jacoHopeVertices n) - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfin : (⊤ : SimpleGraph (jacoHopeVertices n)).neighborFinset v =
        Finset.univ.erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, ne_eq, Finset.mem_erase,
        Finset.mem_univ, and_true, eq_comm]
    rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have htwice :
      2 * (jacoHopeGraph n).arcCount =
        Fintype.card (jacoHopeVertices n) * (Fintype.card (jacoHopeVertices n) - 1) := by
    calc
      2 * (jacoHopeGraph n).arcCount
          = (jacoHopeGraph n).arcCount + (jacoHopeGraph n).arcCount := two_mul _
      _ = ∑ v : jacoHopeVertices n, (jacoHopeGraph n).outDegree v +
            ∑ v : jacoHopeVertices n, (jacoHopeGraph n).inDegree v := by
          rw [sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount]
      _ = ∑ v : jacoHopeVertices n,
            ((jacoHopeGraph n).outDegree v + (jacoHopeGraph n).inDegree v) :=
          Finset.sum_add_distrib.symm
      _ = ∑ v : jacoHopeVertices n, (⊤ : SimpleGraph (jacoHopeVertices n)).degree v :=
          Finset.sum_congr rfl fun v _ ↦ hor.outDegree_add_inDegree v
      _ = ∑ _v : jacoHopeVertices n, (Fintype.card (jacoHopeVertices n) - 1) :=
          Finset.sum_congr rfl fun v _ ↦ hdeg_top v
      _ = Fintype.card (jacoHopeVertices n) * (Fintype.card (jacoHopeVertices n) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hcard]
  omega

/-! ### Fisher's fundamental identity and local maximum-degree recurrence -/

/-- **Fisher's identity**: for every positive integer `i : ℕ+`, the indegree of vertex `i` in
`infiniteJacoGraph` satisfies
`jacoInfInDegree i = ((i : ℕ) - 1) - (jacoGraph ((i : ℕ) - 1)).toSimpleGraphInclusive.maxDegree`. -/
theorem jacoInfInDegree_eq_pred_sub_maxDegree (i : ℕ+) :
    jacoInfInDegree i =
      ((i : ℕ) - 1) - (jacoGraph ((i : ℕ) - 1)).toSimpleGraphInclusive.maxDegree := by
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hp : 1 ≤ fibPredShift i := fibPredShift_pos i.pos
  rw [jacoInfInDegree_eq_sub_fibPredShift, maxDegree_jacoGraph, Nat.sub_add_cancel hi]
  omega

/-- The indegree of vertex `i : ℕ+` in `infiniteJacoGraph` equals the order of the preceding Hope
graph `(jacoHopeVertices ((i : ℕ) - 1)).ncard`. -/
theorem jacoInfInDegree_eq_ncard_jacoHopeVertices (i : ℕ+) :
    jacoInfInDegree i = (jacoHopeVertices ((i : ℕ) - 1)).ncard := by
  rw [ncard_jacoHopeVertices, jacoInfInDegree_eq_pred_sub_maxDegree]

/-- Local step recurrence for the maximum degree $\Delta(J_{n + 1}(1))$: advancing from `n` to
`n + 1` increments `(jacoGraph n).toSimpleGraphInclusive.maxDegree` by `1` when
`jacoInfInDegree (n + 1) = jacoInfOutDegree (maxDegree (jacoGraph n) + 1)`, and leaves it unchanged
otherwise. -/
theorem maxDegree_jacoGraph_succ (n : ℕ) :
    (jacoGraph (n + 1)).toSimpleGraphInclusive.maxDegree =
      if jacoInfInDegree ⟨n + 1, Nat.succ_pos n⟩ =
          jacoInfOutDegree ⟨(jacoGraph n).toSimpleGraphInclusive.maxDegree + 1, Nat.succ_pos _⟩
      then (jacoGraph n).toSimpleGraphInclusive.maxDegree + 1
      else (jacoGraph n).toSimpleGraphInclusive.maxDegree := by
  set k := fibPredShift (n + 1)
  have hk_pos : 1 ≤ k := fibPredShift_pos (Nat.succ_pos n)
  have hk_le : k ≤ n + 1 := fibPredShift_le_self (n + 1)
  have hd_n : (jacoGraph n).toSimpleGraphInclusive.maxDegree = k - 1 := maxDegree_jacoGraph n
  have hd_succ :
      (jacoGraph (n + 1)).toSimpleGraphInclusive.maxDegree =
        (if 2 ∈ (n + 1).zeckendorf then k else k + 1) - 1 := by
    rw [maxDegree_jacoGraph (n + 1), show n + 1 + 1 = (n + 1) + 1 from rfl,
      fibPredShift_add_one (n + 1)]
  have hin : jacoInfInDegree ⟨n + 1, Nat.succ_pos n⟩ = (n + 1) - k :=
    jacoInfInDegree_eq_sub_fibPredShift ⟨n + 1, Nat.succ_pos n⟩
  have hout :
      jacoInfOutDegree ⟨(jacoGraph n).toSimpleGraphInclusive.maxDegree + 1, Nat.succ_pos _⟩ =
        fibPredShift k := by
    have h := jacoInfOutDegree_eq_fibPredShift
      ⟨(jacoGraph n).toSimpleGraphInclusive.maxDegree + 1, Nat.succ_pos _⟩
    rw [h]
    change fibPredShift ((jacoGraph n).toSimpleGraphInclusive.maxDegree + 1) =
      fibPredShift k
    congr 1
    omega
  have hcond :
      ((n + 1) - k = fibPredShift k) ↔ 2 ∉ (n + 1).zeckendorf := by
    rw [← fibSuccShift_fibPredShift_eq_self_iff, show fibPredShift (n + 1) = k from rfl,
      fibSuccShift_eq_add_fibPredShift]
    omega
  rw [hd_succ, hin, hout]
  by_cases h2 : 2 ∈ (n + 1).zeckendorf
  · have hneq : ¬ ((n + 1) - k = fibPredShift k) := fun heq ↦ (hcond.mp heq) h2
    simp only [h2, hneq, ↓reduceIte, hd_n]
  · have heq : (n + 1) - k = fibPredShift k := hcond.mpr h2
    simp only [h2, heq, ↓reduceIte, hd_n]
    omega

end Papers.arxiv_1409_0656
