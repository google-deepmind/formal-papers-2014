module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Jaco Graphs, $J_\infty(a), a \in
   \Bbb N$", arXiv:1404.1714 (v1), https://arxiv.org/abs/1404.1714v1. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.PNat.Interval

/-!
# Definitions and Basic API for Jaco Graphs

This module introduces the core definitions for the family of infinite and finite Jaco graphs
`J_∞(a)` and `J_n(a)` (`a, n : ℕ+`), the companion series `c_{a, n}`, the generalized Lucas
sequence `U_n(a, -1)`, the Liz sequence `B_i`, Jaconian vertices, the Hope subgraph, distance-root
vertices, and shortest-path counts `ψ`, together with definitional and decidability APIs.

## Main declarations

* `Papers.arxiv_1404_1714.infiniteJacoGraph`, `infOutNeighborSet`, `infInNeighborSet`,
  `infOutDegree`, `infInDegree`: the infinite `a`-root Jaco digraph `J_∞(a)` on `ℕ+` and its
  out- and in-neighborhoods and degrees.
* `Papers.arxiv_1404_1714.jacoSeq`: the recursive sequence `(c_{a, n})_{n ≥ 0}`.
* `Papers.arxiv_1404_1714.genLucas`, `lizSeq`: the generalized Lucas sequence `U_n(a, -1)` and
  the Liz sequence `B_n`.
* `Papers.arxiv_1404_1714.finiteJacoGraph`, `underlyingJacoGraph`: the finite induced Jaco
  digraph `J_n(a)` on `Set.Icc (1 : ℕ+) n` and its underlying simple graph.
* `Papers.arxiv_1404_1714.jaconianVertices`, `primeJaconianVertex`, `hopeSubgraph`: vertices
  of maximum degree, the lowest-indexed Jaconian vertex, and the Hope subgraph.
* `Papers.arxiv_1404_1714.distanceRootVertices`, `numShortestPaths`, `psi`: distance-root
  vertices and shortest-path counts from `v_1` in `J_n(1)`.

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Section 1, Definition 1.1 (`main.tex:55-57`): `infiniteJacoGraph`.
  * Section 1, Definition 1.2 (`main.tex:58-62`): `jacoSeq`.
  * Section 1, Generalized Lucas sequence (`main.tex:88-91`): `genLucas`.
  * Section 2, Definitions 2.1–2.4 (`main.tex:131-143`): `finiteJacoGraph`,
    `underlyingJacoGraph`, `jaconianVertices`, `primeJaconianVertex`, `hopeSubgraph`.
  * Section 4, Definitions 4.1–4.3 (`main.tex:248-254`, `264-266`): `lizSeq`,
    `distanceRootVertices`, `numShortestPaths`, `psi`.

## Implementation notes

None in this definitions module. See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`)
for downstream statement discrepancies.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

/-! ### Auxiliary recursive in-degree for `J_∞(a)` -/

/-- Recursive helper computing the in-degree of vertex `v_i` in `J_∞(a)`. -/
def jacoInDegAux (a : ℕ+) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    ∑ k ∈ Finset.Ico 1 (i + 1),
      if _hk : k < i + 1 then
        if i + 1 ≤ ((a : ℕ) + 1) * k - jacoInDegAux a k then 1 else 0
      else 0
termination_by n => n
decreasing_by
  exact ‹k < i + 1›

/-- Base value `jacoInDegAux a 0 = 0`. -/
@[simp]
theorem jacoInDegAux_zero (a : ℕ+) : jacoInDegAux a 0 = 0 := by
  rw [jacoInDegAux]

/-- Recursive formula for `jacoInDegAux a (i + 1)`. -/
theorem jacoInDegAux_succ (a : ℕ+) (i : ℕ) :
    jacoInDegAux a (i + 1) =
      ((Finset.Ico 1 (i + 1)).filter fun k ↦
        i + 1 ≤ ((a : ℕ) + 1) * k - jacoInDegAux a k).card := by
  rw [jacoInDegAux, Finset.card_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < i + 1 := (Finset.mem_Ico.mp hk).2
  split_ifs <;> simp_all

/-- Base value `jacoInDegAux a 1 = 0`. -/
@[simp]
theorem jacoInDegAux_one (a : ℕ+) : jacoInDegAux a 1 = 0 := by
  simp [jacoInDegAux_succ]

/-! ### Infinite Jaco Graph `J_∞(a)` and Companion Sequence `c_{a, n}` -/

/-- The infinite Jaco graph `J_∞(a)` (`a : ℕ+`) as a directed graph on `ℕ+`, where an arc
`(v_i, v_j)` is present iff `i < j` and `j ≤ (a + 1) * i - d^-(v_i)`. -/
def infiniteJacoGraph (a : ℕ+) : Digraph ℕ+ where
  Adj i j := (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ ((a : ℕ) + 1) * (i : ℕ) - jacoInDegAux a i

/-- Decidable adjacency on `infiniteJacoGraph a`. -/
instance instDecidableRelInfiniteJacoGraph (a : ℕ+) :
    DecidableRel (infiniteJacoGraph a).Adj := fun i j ↦
  inferInstanceAs <|
    Decidable ((i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ ((a : ℕ) + 1) * (i : ℕ) - jacoInDegAux a i)

/-- Raw adjacency characterization of `infiniteJacoGraph a` in terms of `jacoInDegAux`. -/
theorem infiniteJacoGraph_adj_aux_iff (a : ℕ+) (i j : ℕ+) :
    (infiniteJacoGraph a).Adj i j ↔
      (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ ((a : ℕ) + 1) * (i : ℕ) - jacoInDegAux a i := by
  rfl

/-- Out-neighborhood of `v_i` in `J_∞(a)`. -/
def infOutNeighborSet (a : ℕ+) (i : ℕ+) : Set ℕ+ :=
  (infiniteJacoGraph a).outNeighborSet i

/-- Definitional unfolding of `infOutNeighborSet`. -/
lemma infOutNeighborSet_def (a i : ℕ+) :
    infOutNeighborSet a i = (infiniteJacoGraph a).outNeighborSet i := by
  rfl

/-- Membership in `infOutNeighborSet`. -/
@[simp, grind =]
theorem mem_infOutNeighborSet_iff (a i j : ℕ+) :
    j ∈ infOutNeighborSet a i ↔ (infiniteJacoGraph a).Adj i j := by
  rfl

/-- In-neighborhood of `v_i` in `J_∞(a)`. -/
def infInNeighborSet (a : ℕ+) (i : ℕ+) : Set ℕ+ :=
  (infiniteJacoGraph a).inNeighborSet i

/-- Definitional unfolding of `infInNeighborSet`. -/
lemma infInNeighborSet_def (a i : ℕ+) :
    infInNeighborSet a i = (infiniteJacoGraph a).inNeighborSet i := by
  rfl

/-- Membership in `infInNeighborSet`. -/
@[simp, grind =]
theorem mem_infInNeighborSet_iff (a i k : ℕ+) :
    k ∈ infInNeighborSet a i ↔ (infiniteJacoGraph a).Adj k i := by
  rfl

/-- Every vertex in `infOutNeighborSet a i` lies in `Set.Iic (((a : ℕ) + 1) * i)`. -/
theorem infOutNeighborSet_finite (a i : ℕ+) : (infOutNeighborSet a i).Finite := by
  refine (Set.finite_Iic (⟨((a : ℕ) + 1) * (i : ℕ),
    Nat.mul_pos (Nat.succ_pos _) i.pos⟩ : ℕ+)).subset ?_
  intro (j : ℕ+) hj
  have hadj : (infiniteJacoGraph a).Adj i j := (mem_infOutNeighborSet_iff a i j).mp hj
  rw [infiniteJacoGraph_adj_aux_iff] at hadj
  exact Subtype.coe_le_coe.mp (hadj.2.trans (Nat.sub_le _ _))

/-- Every vertex in `infInNeighborSet a i` is strictly less than `i`, hence `infInNeighborSet`
is finite. -/
theorem infInNeighborSet_finite (a i : ℕ+) : (infInNeighborSet a i).Finite := by
  refine (Set.finite_Iio i).subset ?_
  intro (k : ℕ+) hk
  have hadj : (infiniteJacoGraph a).Adj k i := (mem_infInNeighborSet_iff a i k).mp hk
  rw [infiniteJacoGraph_adj_aux_iff] at hadj
  exact Subtype.coe_lt_coe.mp hadj.1

/-- Out-degree `d^+(v_i)` in `J_∞(a)`. -/
noncomputable def infOutDegree (a : ℕ+) (i : ℕ+) : ℕ :=
  (infOutNeighborSet a i).ncard

/-- Definitional unfolding of `infOutDegree`. -/
lemma infOutDegree_def (a i : ℕ+) : infOutDegree a i = (infOutNeighborSet a i).ncard := by
  rfl

/-- In-degree `d^-(v_i)` in `J_∞(a)`. -/
noncomputable def infInDegree (a : ℕ+) (i : ℕ+) : ℕ :=
  (infInNeighborSet a i).ncard

/-- Definitional unfolding of `infInDegree`. -/
lemma infInDegree_def (a i : ℕ+) : infInDegree a i = (infInNeighborSet a i).ncard := by
  rfl

/-- The in-degree of `v_i` in `J_∞(a)` equals `jacoInDegAux a i`. -/
lemma infInDegree_eq_jacoInDegAux (a i : ℕ+) : infInDegree a i = jacoInDegAux a i := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero i.ne_zero
  rw [infInDegree_def, hm, jacoInDegAux_succ]
  have hfin_set := infInNeighborSet_finite a i
  have hfin : (Finset.Ico 1 (m + 1)).filter
      (fun k ↦ m + 1 ≤ ((a : ℕ) + 1) * k - jacoInDegAux a k) =
      hfin_set.toFinset.map ⟨PNat.val, PNat.coe_injective⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, Set.Finite.mem_toFinset,
      mem_infInNeighborSet_iff, infiniteJacoGraph_adj_aux_iff, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, hle⟩
      refine ⟨⟨k, hk1⟩, ⟨?_, ?_⟩, rfl⟩
      · change k < (i : ℕ); omega
      · change (i : ℕ) ≤ ((a : ℕ) + 1) * k - jacoInDegAux a k; omega
    · rintro ⟨k', ⟨hklt, hkle⟩, rfl⟩
      exact ⟨⟨k'.pos, by change (k' : ℕ) < (i : ℕ) at hklt; omega⟩,
        by change (i : ℕ) ≤ ((a : ℕ) + 1) * (k' : ℕ) - jacoInDegAux a k' at hkle; omega⟩
  rw [hfin, Finset.card_map, ← Set.ncard_coe_finset, hfin_set.coe_toFinset]

/-- Characterization of edges in `J_∞(a)` matching Definition 1.1 (`main.tex:55-57`):
`(v_i, v_j) ∈ E(J_∞(a))` iff `i < j` and `(a + 1) * i - d^-(v_i) ≥ j`. -/
theorem infiniteJacoGraph_adj_iff (a i j : ℕ+) :
    (infiniteJacoGraph a).Adj i j ↔
      i < j ∧ (j : ℕ) ≤ ((a : ℕ) + 1) * (i : ℕ) - infInDegree a i := by
  rw [infiniteJacoGraph_adj_aux_iff, infInDegree_eq_jacoInDegAux]
  rfl

/-- The in-degree of `v_1` in `J_∞(a)` is `0`. -/
@[simp]
theorem infInDegree_one (a : ℕ+) : infInDegree a 1 = 0 := by
  rw [infInDegree_eq_jacoInDegAux]
  exact jacoInDegAux_one a

/-- Minimum index `k < n` satisfying a bounded Boolean predicate `p`, or `dflt` if none exists. -/
def jacoMinSat (n : ℕ) (p : ∀ k < n, Bool) (dflt : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).filter fun k ↦ p k.1 k.isLt).image Fin.val).min.getD dflt

/-- The sequence `(c_{a, n})_{n ∈ ℕ}` from Definition 1.2 (`main.tex:58-62`):
`c_{a, 0} = 0`, `c_{a, 1} = 1`, and for `n ≥ 2`, `c_{a, n} = min {k < n | a * k + c_{a, k} ≥ n}`. -/
def jacoSeq (a : ℕ+) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    jacoMinSat (n + 2) (fun k _hk ↦ decide (n + 2 ≤ (a : ℕ) * k + jacoSeq a k)) (n + 1)
termination_by n => n
decreasing_by
  exact ‹k < n + 2›

/-- Base value `c_{a, 0} = 0`. -/
@[simp, grind =]
theorem jacoSeq_zero (a : ℕ+) : jacoSeq a 0 = 0 := by
  rw [jacoSeq]

/-- Base value `c_{a, 1} = 1`. -/
@[simp, grind =]
theorem jacoSeq_one (a : ℕ+) : jacoSeq a 1 = 1 := by
  rw [jacoSeq]

/-- Definitional unfolding of `jacoSeq a (n + 2)`. -/
lemma jacoSeq_add_two_def (a : ℕ+) (n : ℕ) :
    jacoSeq a (n + 2) =
      ((Finset.range (n + 2)).filter fun k ↦
        n + 2 ≤ (a : ℕ) * k + jacoSeq a k).min.getD (n + 1) := by
  rw [jacoSeq, jacoMinSat]
  congr 2
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and,
    Finset.mem_range]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ ⟨j.isLt, hj⟩, fun ⟨hk, hle⟩ ↦ ⟨⟨k, hk⟩, hle, rfl⟩⟩

/-! ### Generalized Lucas Sequence `U_n(a, -1)` and Liz Sequence `B_n` -/

/-- The generalized Lucas sequence `U_n(a, -1)` (`main.tex:88-90`), given by
`U_0 = 0`, `U_1 = 1`, `U_{n + 1} = a * U_n + U_{n - 1}`. -/
def genLucas (a : ℕ+) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (a : ℕ) * genLucas a (n + 1) + genLucas a n

/-- Base value `U_0(a, -1) = 0`. -/
@[simp, grind =]
theorem genLucas_zero (a : ℕ+) : genLucas a 0 = 0 := by
  rfl

/-- Base value `U_1(a, -1) = 1`. -/
@[simp, grind =]
theorem genLucas_one (a : ℕ+) : genLucas a 1 = 1 := by
  rfl

/-- Recurrence relation `U_{n + 2}(a, -1) = a * U_{n + 1}(a, -1) + U_n(a, -1)`. -/
@[simp, grind =]
theorem genLucas_add_two (a : ℕ+) (n : ℕ) :
    genLucas a (n + 2) = (a : ℕ) * genLucas a (n + 1) + genLucas a n := by
  rfl

/-- Integer cast bridge to `LinearRecurrence.lucasU (a : ℤ) (-1) n`. -/
theorem genLucas_intCast (a : ℕ+) (n : ℕ) :
    (genLucas a n : ℤ) = LinearRecurrence.lucasU (a : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genLucas_add_two, LinearRecurrence.lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- The Liz sequence `(B_i)_{i ≥ 0}` of order `a` (`main.tex:248-250`):
`B_0 = 0`, `B_1 = 1`, `B_2 = 1`, `B_i = a * B_{i - 1} + B_{i - 2}` (`i ≥ 3`). -/
def lizSeq (a : ℕ+) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => (a : ℕ) * lizSeq a (n + 2) + lizSeq a (n + 1)

/-- `lizSeq a 0 = 0`. -/
@[simp, grind =]
theorem lizSeq_zero (a : ℕ+) : lizSeq a 0 = 0 := by
  rfl

/-- `lizSeq a 1 = 1`. -/
@[simp, grind =]
theorem lizSeq_one (a : ℕ+) : lizSeq a 1 = 1 := by
  rfl

/-- `lizSeq a 2 = 1`. -/
@[simp, grind =]
theorem lizSeq_two (a : ℕ+) : lizSeq a 2 = 1 := by
  rfl

/-- Recurrence `lizSeq a (n + 3) = a * lizSeq a (n + 2) + lizSeq a (n + 1)`. -/
@[simp, grind =]
theorem lizSeq_add_three (a : ℕ+) (n : ℕ) :
    lizSeq a (n + 3) = (a : ℕ) * lizSeq a (n + 2) + lizSeq a (n + 1) := by
  rfl

/-! ### Finite Jaco Graphs `J_n(a)`, Jaconian Vertices, Hope Subgraph, and Shortest Paths -/

/-- The finite Jaco digraph `J_n(a)` (`a, n : ℕ+`) induced by `J_∞(a)` on `{v_i | 1 ≤ i ≤ n}`
(`main.tex:131-133`). -/
def finiteJacoGraph (a n : ℕ+) : Digraph (Set.Icc (1 : ℕ+) n) :=
  (infiniteJacoGraph a).induce (Set.Icc (1 : ℕ+) n)

/-- Definitional unfolding of `finiteJacoGraph`. -/
lemma finiteJacoGraph_def (a n : ℕ+) :
    finiteJacoGraph a n = (infiniteJacoGraph a).induce (Set.Icc (1 : ℕ+) n) := by
  rfl

/-- Adjacency in `finiteJacoGraph a n` coincides with adjacency of the underlying indices in
`infiniteJacoGraph a`. -/
@[simp, grind =]
theorem finiteJacoGraph_adj_iff (a n : ℕ+) (u v : Set.Icc (1 : ℕ+) n) :
    (finiteJacoGraph a n).Adj u v ↔ (infiniteJacoGraph a).Adj u.1 v.1 := by
  rw [finiteJacoGraph_def]
  exact Digraph.induce_adj

/-- Decidable adjacency on `finiteJacoGraph a n`. -/
noncomputable instance instDecidableRelFiniteJacoGraph (a n : ℕ+) :
    DecidableRel (finiteJacoGraph a n).Adj := fun u v ↦
  decidable_of_iff ((infiniteJacoGraph a).Adj u.1 v.1) (finiteJacoGraph_adj_iff a n u v).symm

/-- Nonemptiness of the vertex type `Set.Icc (1 : ℕ+) n` (scoped to `Papers.arxiv_1404_1714`). -/
scoped instance instNonemptyIccOnePNat (n : ℕ+) : Nonempty (Set.Icc (1 : ℕ+) n) :=
  ⟨⟨1, le_rfl, one_le⟩⟩

/-- The underlying simple graph of `J_n(a)`, obtained by forgetting arc directions. -/
def underlyingJacoGraph (a n : ℕ+) : SimpleGraph (Set.Icc (1 : ℕ+) n) :=
  (finiteJacoGraph a n).toSimpleGraphInclusive

/-- Definitional unfolding of `underlyingJacoGraph`. -/
lemma underlyingJacoGraph_def (a n : ℕ+) :
    underlyingJacoGraph a n = (finiteJacoGraph a n).toSimpleGraphInclusive := by
  rfl

/-- Adjacency characterization in the underlying simple graph of `J_n(a)`. -/
@[simp, grind =]
theorem underlyingJacoGraph_adj_iff (a n : ℕ+) (u v : Set.Icc (1 : ℕ+) n) :
    (underlyingJacoGraph a n).Adj u v ↔
      u ≠ v ∧ ((finiteJacoGraph a n).Adj u v ∨ (finiteJacoGraph a n).Adj v u) := by
  rw [underlyingJacoGraph_def]
  rfl

/-- Decidable adjacency on `underlyingJacoGraph a n`. -/
noncomputable instance instDecidableRelUnderlyingJacoGraph (a n : ℕ+) :
    DecidableRel (underlyingJacoGraph a n).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ((finiteJacoGraph a n).Adj u v ∨ (finiteJacoGraph a n).Adj v u))
    (underlyingJacoGraph_adj_iff a n u v).symm

/-- The finite set of Jaconian vertices `𝕁(J_n(a))` attaining maximum degree `Δ(J_n(a))`
(`main.tex:134-136`). -/
noncomputable def jaconianVertices (a n : ℕ+) : Finset (Set.Icc (1 : ℕ+) n) :=
  Finset.univ.filter fun v ↦
    (underlyingJacoGraph a n).degree v = (underlyingJacoGraph a n).maxDegree

/-- Definitional unfolding of `jaconianVertices`. -/
lemma jaconianVertices_def (a n : ℕ+) :
    jaconianVertices a n =
      Finset.univ.filter fun v ↦
        (underlyingJacoGraph a n).degree v = (underlyingJacoGraph a n).maxDegree := by
  rfl

/-- Membership characterization for `jaconianVertices`. -/
@[simp, grind =]
theorem mem_jaconianVertices_iff (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    v ∈ jaconianVertices a n ↔
      (underlyingJacoGraph a n).degree v = (underlyingJacoGraph a n).maxDegree := by
  simp [jaconianVertices_def]

/-- Every finite Jaco graph has at least one Jaconian vertex. -/
theorem jaconianVertices_nonempty (a n : ℕ+) : (jaconianVertices a n).Nonempty := by
  obtain ⟨v, hv⟩ := (underlyingJacoGraph a n).exists_maximal_degree_vertex
  exact ⟨v, (mem_jaconianVertices_iff a n v).mpr hv.symm⟩

/-- The prime Jaconian vertex of `J_n(a)`: the lowest-numbered Jaconian vertex
(`main.tex:137-139`). -/
noncomputable def primeJaconianVertex (a n : ℕ+) : Set.Icc (1 : ℕ+) n :=
  (jaconianVertices a n).min' (jaconianVertices_nonempty a n)

/-- Definitional unfolding of `primeJaconianVertex`. -/
lemma primeJaconianVertex_def (a n : ℕ+) :
    primeJaconianVertex a n = (jaconianVertices a n).min' (jaconianVertices_nonempty a n) := by
  rfl

/-- The prime Jaconian vertex belongs to `jaconianVertices a n`. -/
theorem primeJaconianVertex_mem (a n : ℕ+) :
    primeJaconianVertex a n ∈ jaconianVertices a n :=
  Finset.min'_mem _ _

/-- The prime Jaconian vertex achieves maximum degree `Δ(J_n(a))`. -/
theorem degree_primeJaconianVertex (a n : ℕ+) :
    (underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
      (underlyingJacoGraph a n).maxDegree :=
  (mem_jaconianVertices_iff a n _).mp (primeJaconianVertex_mem a n)

/-- The prime Jaconian vertex has index at most any other Jaconian vertex. -/
theorem primeJaconianVertex_le {a n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (hv : v ∈ jaconianVertices a n) : primeJaconianVertex a n ≤ v :=
  Finset.min'_le _ v hv

/-- The Hope subgraph `ℍ(J_n(a))` (`main.tex:140-143`): the subgraph induced on the vertices
strictly succeeding the prime Jaconian vertex. -/
def hopeSubgraph (a n : ℕ+) :
    SimpleGraph {v : Set.Icc (1 : ℕ+) n // primeJaconianVertex a n < v} :=
  (underlyingJacoGraph a n).induce {v | primeJaconianVertex a n < v}

/-- Definitional unfolding of `hopeSubgraph`. -/
lemma hopeSubgraph_def (a n : ℕ+) :
    hopeSubgraph a n = (underlyingJacoGraph a n).induce {v | primeJaconianVertex a n < v} := by
  rfl

/-- Adjacency characterization for `hopeSubgraph a n`. -/
@[simp, grind =]
theorem hopeSubgraph_adj_iff (a n : ℕ+)
    (u v : {v : Set.Icc (1 : ℕ+) n // primeJaconianVertex a n < v}) :
    (hopeSubgraph a n).Adj u v ↔ (underlyingJacoGraph a n).Adj u.1 v.1 := by
  rw [hopeSubgraph_def]
  rfl

/-- Decidable adjacency on `hopeSubgraph a n`. -/
noncomputable instance instDecidableRelHopeSubgraph (a n : ℕ+) :
    DecidableRel (hopeSubgraph a n).Adj := fun u v ↦
  decidable_of_iff ((underlyingJacoGraph a n).Adj u.1 v.1) (hopeSubgraph_adj_iff a n u v).symm

/-- The set of distance-root vertices `𝔻(J_n(a))` (`main.tex:251-254`), consisting of all
vertices indexed by Liz numbers `B_i` (`i ≥ 2`) in `{1, …, n}` together with `v_n`. -/
noncomputable def distanceRootVertices (a n : ℕ+) : Finset (Set.Icc (1 : ℕ+) n) := by
  classical
  exact Finset.univ.filter fun v ↦ (∃ i, 2 ≤ i ∧ (v.1 : ℕ) = lizSeq a i) ∨ v.1 = n

/-- Membership characterization for `distanceRootVertices`. -/
@[simp]
theorem mem_distanceRootVertices_iff (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    v ∈ distanceRootVertices a n ↔ (∃ i, 2 ≤ i ∧ (v.1 : ℕ) = lizSeq a i) ∨ v.1 = n := by
  classical
  simp [distanceRootVertices]

/-- The number of distinct shortest paths between `v_1` and `v` in the underlying simple graph
of `J_n(1)`. -/
noncomputable def numShortestPaths (n : ℕ+) (v : Set.Icc (1 : ℕ+) n) : ℕ :=
  let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
  Set.ncard {p : (underlyingJacoGraph 1 n).Walk v1 v |
    p.length = (underlyingJacoGraph 1 n).dist v1 v}

/-- Definitional unfolding of `numShortestPaths`. -/
lemma numShortestPaths_def (n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    numShortestPaths n v =
      let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
      Set.ncard {p : (underlyingJacoGraph 1 n).Walk v1 v |
        p.length = (underlyingJacoGraph 1 n).dist v1 v} := by
  rfl

/-- The function `ψ(v_n)` (`main.tex:264-266`), giving the number of distinct shortest paths
between `v_1` and `v_n` in `J_n(1)`. -/
noncomputable def psi (n : ℕ+) : ℕ :=
  numShortestPaths n ⟨n, one_le, le_rfl⟩

/-- Definitional unfolding of `psi`. -/
lemma psi_def (n : ℕ+) : psi n = numShortestPaths n ⟨n, one_le, le_rfl⟩ := by
  rfl

end Papers.arxiv_1404_1714
