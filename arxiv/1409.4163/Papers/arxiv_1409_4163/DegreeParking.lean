module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Kok, "The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
Functions", arXiv:1409.4163 (v1), https://arxiv.org/abs/1409.4163. Original paper copyright (c)
2014 Johan Kok, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_1409_4163.ParkingSeq
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Degree Sequences of Finite Graphs as Zero-Allowed Parking Functions

This module formalizes the degree-sequence parking results from Section 2 (up to Definition 2.1)
of Johan Kok's preprint *The Derivative Degree Sequences of Finite Simple Connected Graphs are
Parking Functions* (`arXiv:1409.4163v1`, `main.tex`). It establishes
spanning-subgraph monotonicity, isolated-vertex extension, counterexamples and sharp repairs for the
maximum-degree bound, pendant-vertex existence, finite Jaco graphs `J_n(1)` (including the `n = 8`
counterexample to the stated maximum-degree bound and an unconditional parking-function proof),
trees, unicyclic graphs (with the `C_3` counterexample and pendant-guarded theorem), and disjoint
unions.

## Main declarations

* `SimpleGraph.isZeroParkingFunction_degree_of_le`, `SimpleGraph.isZeroParkingFunction_sum_bot`:
  spanning-subgraph monotonicity and preservation under disjoint union with isolated vertices.
* `SimpleGraph.cycleGraph_not_isZeroParkingFunction`, `SimpleGraph.proposition_2_2_counterexample`,
  `SimpleGraph.prop22Counterexample7`, `SimpleGraph.prop22Counterexample7_def`,
  `SimpleGraph.instDecidableRelProp22Counterexample7Adj`, `SimpleGraph.prop22Counterexample7_adj`,
  `SimpleGraph.connected_prop22Counterexample7`,
  `SimpleGraph.proposition_2_2_pendant_counterexample`:
  cycle and 7-vertex pendant counterexamples refuting the stated `Δ(G) ≤ ⌈n / 2⌉` criterion.
* `SimpleGraph.isZeroParkingFunction_degree_of_le_one`,
  `SimpleGraph.isZeroParkingFunction_degree_of_le_two_of_exists_le_one`:
  sharp repaired maximum-degree criteria.
* `SimpleGraph.exists_degree_le_one_of_isZeroParkingFunction`,
  `SimpleGraph.exists_isPendant_of_isZeroParkingFunction`:
  existence of low-degree and pendant vertices from parking degree sequences.
* `SimpleGraph.jacoInDeg`, `SimpleGraph.jacoInDeg_eq`, `SimpleGraph.jacoInDeg_le`,
  `SimpleGraph.jacoInDeg_zero`, `SimpleGraph.jacoLimit`, `SimpleGraph.jacoLimit_def`,
  `SimpleGraph.succ_le_jacoLimit`, `SimpleGraph.jacoInDeg_eq_card_filter_jacoLimit`,
  `SimpleGraph.jacoGraph`, `SimpleGraph.jacoGraph_def`,
  `SimpleGraph.instDecidableRelJacoGraphAdj`, `SimpleGraph.jacoGraph_adj`,
  `SimpleGraph.connected_jacoGraph`, `SimpleGraph.jacoGraph_degree_eq`,
  `SimpleGraph.jacoGraph_degree_le_succ`, `SimpleGraph.jacoGraph_isZeroParkingFunction`,
  `SimpleGraph.jacoGraph_maxDegree_le_of_le_seven`, `SimpleGraph.jacoGraph_maxDegree_le_nine`,
  `SimpleGraph.jacoGraph_eight_counterexample`:
  finite Jaco graphs `J_n(1)`, exact degree formula, unconditional parking-function theorem,
  valid `⌈n / 2⌉` bounds for `n ≤ 7` and `n = 9`, and the `n = 8` counterexample.
* `SimpleGraph.IsTree.isZeroParkingFunction_degree`:
  degree sequences of finite trees are zero-allowed parking functions.
* `SimpleGraph.isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant`,
  `SimpleGraph.isZeroParkingFunction_tree_sup_edge`,
  `SimpleGraph.corollary_2_8_counterexample`:
  pendant-guarded unicyclic theorem, tree-plus-chord corollary, and `C_3` counterexample.
* `SimpleGraph.disjointUnionNeighborSetEquiv`, `SimpleGraph.instFintypeDisjointUnionNeighborSet`,
  `SimpleGraph.degree_disjointUnion`, `SimpleGraph.isZeroParkingFunction_disjointUnion_degree`:
  neighbor finiteness, degree preservation, and parking-function closure for indexed disjoint
  unions.

## Source correspondence

* `main.tex` (`arXiv:1409.4163v1`), Section 2:
  * Theorem 2.1 (spanning subgraphs): `SimpleGraph.isZeroParkingFunction_degree_of_le`.
  * Isolated-vertex remark (`G ∪ mK_1`): `SimpleGraph.isZeroParkingFunction_sum_bot`.
  * Proposition 2.2 (counterexamples and sharp repaired bounds):
    `SimpleGraph.cycleGraph_not_isZeroParkingFunction`,
    `SimpleGraph.proposition_2_2_counterexample`,
    `SimpleGraph.proposition_2_2_pendant_counterexample`,
    `SimpleGraph.isZeroParkingFunction_degree_of_le_one`,
    `SimpleGraph.isZeroParkingFunction_degree_of_le_two_of_exists_le_one`.
  * Corollary 2.3 (pendant existence):
    `SimpleGraph.exists_degree_le_one_of_isZeroParkingFunction`,
    `SimpleGraph.exists_isPendant_of_isZeroParkingFunction`.
  * Lemma 2.4 & Corollary 2.5 (finite Jaco graphs `J_n(1)`):
    `SimpleGraph.jacoInDeg`, `SimpleGraph.jacoLimit`, `SimpleGraph.jacoGraph`,
    `SimpleGraph.jacoGraph_isZeroParkingFunction`, `SimpleGraph.jacoGraph_maxDegree_le_of_le_seven`,
    `SimpleGraph.jacoGraph_maxDegree_le_nine`, `SimpleGraph.jacoGraph_eight_counterexample`.
  * Theorem 2.6 (trees): `SimpleGraph.IsTree.isZeroParkingFunction_degree`.
  * Proposition 2.7 & Corollary 2.8 (unicyclic graphs):
    `SimpleGraph.isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant`,
    `SimpleGraph.isZeroParkingFunction_tree_sup_edge`,
    `SimpleGraph.corollary_2_8_counterexample`.
  * Lemma 2.9 (disjoint union): `SimpleGraph.isZeroParkingFunction_disjointUnion_degree`.

## Formalization notes

* **Proposition 2.2** (`main.tex`, `arXiv:1409.4163v1`): claims that
  for every simple connected graph `G` on `n` vertices, `Δ(G) ≤ ⌈n / 2⌉` implies `d(G)` is a
  parking function. This fails for all cycle graphs `C_n` with `n ≥ 3`
  (`SimpleGraph.cycleGraph_not_isZeroParkingFunction`, `SimpleGraph.proposition_2_2_counterexample`)
  and even for connected graphs possessing a pendant vertex
  (`SimpleGraph.proposition_2_2_pendant_counterexample` on `Fin 7`). Sharp repaired conditions are
  `Δ(G) ≤ 1` (`SimpleGraph.isZeroParkingFunction_degree_of_le_one`) and `Δ(G) ≤ 2` together with a
  vertex of degree `≤ 1` (`SimpleGraph.isZeroParkingFunction_degree_of_le_two_of_exists_le_one`).
* **Lemma 2.4** (`main.tex`, `arXiv:1409.4163v1`): claims
  `Δ(J_n(1)) ≤ ⌈n / 2⌉` for all finite Jaco graphs `J_n(1)`. While true for `n ≤ 7`
  (`SimpleGraph.jacoGraph_maxDegree_le_of_le_seven`) and `n = 9`
  (`SimpleGraph.jacoGraph_maxDegree_le_nine`), it fails at `n = 8`, where vertex `4` (1-indexed
  `v_5`) has degree `5 > ⌈8 / 2⌉ = 4` (`SimpleGraph.jacoGraph_eight_counterexample`). Corollary 2.5
  (`SimpleGraph.jacoGraph_isZeroParkingFunction`) still holds unconditionally for all `n` via
  `(jacoGraph n).degree i ≤ i.1 + 1` (`SimpleGraph.jacoGraph_degree_le_succ`).
* **Corollary 2.8** (`main.tex`, `arXiv:1409.4163v1`): claims the
  degree sequence of any unicyclic graph is a parking function, omitting the pendant-vertex
  hypothesis of Proposition 2.7. This fails for `C_3` (`SimpleGraph.corollary_2_8_counterexample`),
  and holds when at least one pendant vertex is assumed
  (`SimpleGraph.isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant`).
-/

@[expose] public section

namespace Papers.arxiv_1409_4163

open _root_.SimpleGraph

namespace SimpleGraph

open _root_.Papers.arxiv_1409_4163.Combinatorics

/-! ### Spanning Subgraphs, Isolated Vertices, and Maximum-Degree Bounds -/

section SubgraphAndMaxDegree

/-- If the degree sequence of `G` is a zero-allowed parking function, then so is the degree
sequence of any spanning subgraph `H ≤ G`. -/
theorem isZeroParkingFunction_degree_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hG : IsZeroParkingFunction (fun v ↦ G.degree v)) :
    IsZeroParkingFunction (fun v ↦ H.degree v) :=
  isZeroParkingFunction_of_le hG fun _ ↦ degree_le_of_le hHG

/-- Appending isolated vertices (`⊥ : SimpleGraph W`) preserves the zero-allowed parking function
property of a graph's degree sequence. -/
theorem isZeroParkingFunction_sum_bot {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsZeroParkingFunction (fun v ↦ G.degree v)) :
    IsZeroParkingFunction (fun x ↦ (G ⊕g (⊥ : SimpleGraph W)).degree x) := by
  have hbot : IsZeroParkingFunction (fun _ : W ↦ (0 : ℕ)) :=
    isZeroParkingFunction_of_le isZeroParkingFunction_const_one fun _ ↦ Nat.zero_le 1
  refine isZeroParkingFunction_of_le (isZeroParkingFunction_sum hG hbot) fun x ↦ ?_
  cases x with
  | inl v =>
    dsimp only [Sum.elim_inl]
    rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_sum_inl,
      Set.ncard_image_of_injective _ Sum.inl_injective]
  | inr w =>
    dsimp only [Sum.elim_inr]
    rw [← ncard_neighborSet, neighborSet_sum_inr, neighborSet_bot, Set.image_empty,
      Set.ncard_empty]

/-- For every `n ≥ 3`, the degree sequence of `cycleGraph n` is not a zero-allowed parking
function. -/
theorem cycleGraph_not_isZeroParkingFunction {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph n).degree v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro hpf
  have h0 := (isZeroParkingFunction_iff.mp hpf) ⟨0, by simp⟩
  have he : (Finset.univ.filter fun v : Fin (m + 3) ↦
      (cycleGraph (m + 3)).degree v ≤ 0 + 1) = ∅ := by
    ext v
    simp [cycleGraph_degree_three_le]
  rw [he, Finset.card_empty] at h0
  omega

/-- Concrete counterexample on `Fin 3` showing that connectedness and `∀ v, degree v ≤ (n + 1) / 2`
do not imply that the degree sequence is a zero-allowed parking function. -/
theorem proposition_2_2_counterexample :
    (cycleGraph 3).Connected ∧
      (∀ v : Fin 3, (cycleGraph 3).degree v ≤ (3 + 1) / 2) ∧
      ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph 3).degree v) :=
  ⟨cycleGraph_three_isUnicyclic.1,
    fun v ↦ by rw [cycleGraph_degree_three_le],
    cycleGraph_not_isZeroParkingFunction (le_refl 3)⟩

/-- Explicit 7-vertex connected graph (`K_{3,3}` on `{0..5}` plus vertex `6` adjacent only to `0`)
with degree sequence `(4, 3, 3, 3, 3, 3, 1)`. -/
def prop22Counterexample7 : SimpleGraph (Fin 7) where
  Adj i j :=
    (i.1 < 3 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∨ (j.1 < 3 ∧ 3 ≤ i.1 ∧ i.1 < 6) ∨
      (i.1 = 0 ∧ j.1 = 6) ∨ (j.1 = 0 ∧ i.1 = 6)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `SimpleGraph.prop22Counterexample7`. -/
theorem prop22Counterexample7_def :
    prop22Counterexample7.Adj = fun i j : Fin 7 ↦
      (i.1 < 3 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∨ (j.1 < 3 ∧ 3 ≤ i.1 ∧ i.1 < 6) ∨
        (i.1 = 0 ∧ j.1 = 6) ∨ (j.1 = 0 ∧ i.1 = 6) :=
  rfl

/-- Decidable adjacency for `SimpleGraph.prop22Counterexample7`. -/
scoped instance instDecidableRelProp22Counterexample7Adj :
    DecidableRel prop22Counterexample7.Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable
        ((i.1 < 3 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∨ (j.1 < 3 ∧ 3 ≤ i.1 ∧ i.1 < 6) ∨
          (i.1 = 0 ∧ j.1 = 6) ∨ (j.1 = 0 ∧ i.1 = 6)))

@[simp, grind =]
theorem prop22Counterexample7_adj (i j : Fin 7) :
    prop22Counterexample7.Adj i j ↔
      (i.1 < 3 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∨ (j.1 < 3 ∧ 3 ≤ i.1 ∧ i.1 < 6) ∨
        (i.1 = 0 ∧ j.1 = 6) ∨ (j.1 = 0 ∧ i.1 = 6) :=
  Iff.rfl

/-- `SimpleGraph.prop22Counterexample7` is connected. -/
theorem connected_prop22Counterexample7 : prop22Counterexample7.Connected := by
  have h0 : ∀ v : Fin 7, prop22Counterexample7.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact (Adj.reachable (by decide : prop22Counterexample7.Adj 0 3)).trans
        (Adj.reachable (by decide : prop22Counterexample7.Adj 3 1))
    · exact (Adj.reachable (by decide : prop22Counterexample7.Adj 0 3)).trans
        (Adj.reachable (by decide : prop22Counterexample7.Adj 3 2))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Even with connectedness and a pendant vertex, `∀ v, degree v ≤ (n + 1) / 2` does not imply
that the degree sequence is a zero-allowed parking function. -/
theorem proposition_2_2_pendant_counterexample :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∃ v, G.IsPendant v) ∧ (∀ v, G.degree v ≤ (7 + 1) / 2) ∧
        ¬ IsZeroParkingFunction (fun v ↦ G.degree v) :=
  ⟨prop22Counterexample7, instDecidableRelProp22Counterexample7Adj,
    connected_prop22Counterexample7, ⟨6, by decide⟩, by decide, by decide⟩

/-- Every finite graph with all vertex degrees at most `1` has a zero-allowed parking function
degree sequence. -/
theorem isZeroParkingFunction_degree_of_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 1) :
    IsZeroParkingFunction (fun v ↦ G.degree v) :=
  isZeroParkingFunction_of_le isZeroParkingFunction_const_one hdeg

/-- Every finite graph with all vertex degrees at most `2` and at least one vertex of degree at
most `1` has a zero-allowed parking function degree sequence. -/
theorem isZeroParkingFunction_degree_of_le_two_of_exists_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    (hle : ∃ v, G.degree v ≤ 1) :
    IsZeroParkingFunction (fun v ↦ G.degree v) := by
  rw [isZeroParkingFunction_iff]
  intro j
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · obtain ⟨v, hv⟩ := hle
    rw [hj0]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  · have heq : (Finset.univ.filter fun v : V ↦ G.degree v ≤ j.1 + 1) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hdeg v).trans (by omega)
    rw [heq, Finset.card_univ]
    exact j.isLt

end SubgraphAndMaxDegree

/-! ### Pendant Existence from Parking Degree Sequences -/

section PendantExistence

/-- Any nonempty finite graph whose degree sequence is a zero-allowed parking function has a
vertex of degree at most `1`. -/
theorem exists_degree_le_one_of_isZeroParkingFunction {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsZeroParkingFunction (fun v ↦ G.degree v)) : ∃ v, G.degree v ≤ 1 := by
  have h0 := (isZeroParkingFunction_iff.mp hG) ⟨0, Fintype.card_pos⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by simpa using h0)
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Any connected finite graph on at least two vertices whose degree sequence is a zero-allowed
parking function has a pendant vertex. -/
theorem exists_isPendant_of_isZeroParkingFunction {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hG : IsZeroParkingFunction (fun v ↦ G.degree v)) : ∃ v, G.IsPendant v := by
  obtain ⟨v, hv⟩ := exists_degree_le_one_of_isZeroParkingFunction hG
  have hpos : 0 < G.degree v := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hConn v w).degree_pos_left hw.symm
  exact ⟨v, (isPendant_iff).mpr (by omega)⟩

end PendantExistence

/-! ### Finite Jaco Graphs `J_n(1)` -/

section JacoGraphs

/-- Recursive in-degree sequence `d^-(v_{n+1})` for the infinite Jaco graph `J_∞(1)` (0-indexed):
the number of predecessors `k < n` satisfying `n ≤ 2 * k + 1 - jacoInDeg k`. -/
def jacoInDeg (n : ℕ) : ℕ :=
  ∑ k : Fin n, if n ≤ 2 * k.1 + 1 - jacoInDeg k.1 then 1 else 0
termination_by n

/-- Filter-cardinality characterization of `SimpleGraph.jacoInDeg`. -/
theorem jacoInDeg_eq (n : ℕ) :
    jacoInDeg n = ((Finset.range n).filter fun k ↦ n ≤ 2 * k + 1 - jacoInDeg k).card := by
  conv_lhs => rw [jacoInDeg]
  rw [Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ if n ≤ 2 * k + 1 - jacoInDeg k then 1 else 0)]

/-- The in-degree `jacoInDeg n` never exceeds `n`. -/
theorem jacoInDeg_le (n : ℕ) : jacoInDeg n ≤ n := by
  rw [jacoInDeg_eq]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Base value `jacoInDeg 0 = 0`. -/
@[simp]
theorem jacoInDeg_zero : jacoInDeg 0 = 0 := by
  rw [jacoInDeg_eq]
  simp

/-- Maximum neighbor index `2 * n + 1 - jacoInDeg n` of vertex `n` (0-indexed) in `J_∞(1)`. -/
def jacoLimit (n : ℕ) : ℕ := 2 * n + 1 - jacoInDeg n

/-- Definitional unfolding of `SimpleGraph.jacoLimit`. -/
theorem jacoLimit_def (n : ℕ) : jacoLimit n = 2 * n + 1 - jacoInDeg n := rfl

/-- Every vertex `n` reaches at least `n + 1` in `J_∞(1)`. -/
theorem succ_le_jacoLimit (n : ℕ) : n + 1 ≤ jacoLimit n := by
  rw [jacoLimit_def]
  have := jacoInDeg_le n
  omega

/-- Rewrites `jacoInDeg n` as the number of predecessors `k < n` with `n ≤ jacoLimit k`. -/
theorem jacoInDeg_eq_card_filter_jacoLimit (n : ℕ) :
    jacoInDeg n = ((Finset.range n).filter fun k ↦ n ≤ jacoLimit k).card := by
  simp only [jacoLimit_def]
  exact jacoInDeg_eq n

/-- The finite Jaco graph `J_n(1)` on `Fin n` (0-indexed vertices `0, ..., n - 1` corresponding
to `v_1, ..., v_n`). -/
def jacoGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 < j.1 ∧ j.1 ≤ jacoLimit i.1) ∨ (j.1 < i.1 ∧ i.1 ≤ jacoLimit j.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- Definitional unfolding of `SimpleGraph.jacoGraph`. -/
theorem jacoGraph_def (n : ℕ) :
    (jacoGraph n).Adj = fun i j ↦
      (i.1 < j.1 ∧ j.1 ≤ jacoLimit i.1) ∨ (j.1 < i.1 ∧ i.1 ≤ jacoLimit j.1) :=
  rfl

/-- Decidable adjacency for `SimpleGraph.jacoGraph`. -/
scoped instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable ((i.1 < j.1 ∧ j.1 ≤ jacoLimit i.1) ∨ (j.1 < i.1 ∧ i.1 ≤ jacoLimit j.1)))

@[simp, grind =]
theorem jacoGraph_adj {n : ℕ} (i j : Fin n) :
    (jacoGraph n).Adj i j ↔
      (i.1 < j.1 ∧ j.1 ≤ jacoLimit i.1) ∨ (j.1 < i.1 ∧ i.1 ≤ jacoLimit j.1) :=
  Iff.rfl

/-- For `1 ≤ n`, the finite Jaco graph `jacoGraph n` is connected. -/
theorem connected_jacoGraph {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreach : ∀ k (hk : k < n), (jacoGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih =>
      intro hk
      refine (ih (Nat.lt_of_succ_lt hk)).trans (Adj.reachable ?_)
      rw [jacoGraph_adj]
      exact Or.inl ⟨Nat.lt_succ_self k, succ_le_jacoLimit k⟩
  exact ⟨fun u v ↦ (hreach u.1 u.isLt).symm.trans (hreach v.1 v.isLt)⟩

/-- Exact degree formula for vertex `i : Fin n` in `jacoGraph n`. -/
theorem jacoGraph_degree_eq {n : ℕ} (i : Fin n) :
    (jacoGraph n).degree i = jacoInDeg i.1 + (min (n - 1) (jacoLimit i.1) - i.1) := by
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (s := (jacoGraph n).neighborFinset i)
      (p := fun j : Fin n ↦ j.1 < i.1)]
  congr 1
  · rw [jacoInDeg_eq_card_filter_jacoLimit]
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, mem_neighborFinset, jacoGraph_adj] at hj ⊢
      rcases hj with ⟨h1 | h1, hlt⟩
      · omega
      · exact ⟨Finset.mem_range.mpr hlt, h1.2⟩
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k, hk.1.trans i.isLt⟩, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ((jacoGraph_adj _ _).mpr (Or.inr ⟨hk.1, hk.2⟩)),
          hk.1⟩, rfl⟩
  · rw [← Nat.card_Ioc i.1 (min (n - 1) (jacoLimit i.1))]
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, mem_neighborFinset, jacoGraph_adj, not_lt, Finset.mem_Ioc]
        at hj ⊢
      rcases hj with ⟨h1 | h1, hge⟩
      · exact ⟨h1.1, le_min (Nat.le_pred_of_lt j.isLt) h1.2⟩
      · omega
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hkn : k < n := by
        have h1 : k ≤ n - 1 := hk.2.trans (min_le_left _ _)
        have hpos : 0 < n := i.pos
        omega
      refine ⟨⟨k, hkn⟩, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ((jacoGraph_adj _ _).mpr
          (Or.inl ⟨hk.1, hk.2.trans (min_le_right _ _)⟩)), not_lt.mpr hk.1.le⟩, rfl⟩

/-- Every vertex `i : Fin n` in `jacoGraph n` has degree at most `i.1 + 1`. -/
theorem jacoGraph_degree_le_succ {n : ℕ} (i : Fin n) :
    (jacoGraph n).degree i ≤ i.1 + 1 := by
  rw [jacoGraph_degree_eq, jacoLimit_def]
  have hle := jacoInDeg_le i.1
  omega

/-- The degree sequence of `jacoGraph n` is unconditionally a zero-allowed parking function for
every `n : ℕ`. -/
theorem jacoGraph_isZeroParkingFunction (n : ℕ) :
    IsZeroParkingFunction (fun v ↦ (jacoGraph n).degree v) := by
  rw [isZeroParkingFunction_iff_exists_perm_le]
  refine ⟨finCongr (Fintype.card_fin n), fun i ↦ ?_⟩
  exact (jacoGraph_degree_le_succ _).trans (by simp)

private def jacoSmall (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ 3 then 1 else if n ≤ 5 then 2 else 3

private lemma jacoInDeg_eval_step (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k < n, jacoInDeg k = f k) :
    jacoInDeg n = ((Finset.range n).filter fun k ↦ n ≤ 2 * k + 1 - f k).card := by
  rw [jacoInDeg_eq]
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  rw [hf k (Finset.mem_range.mp hk)]

private lemma jacoInDeg_eq_jacoSmall (n : ℕ) (hn : n ≤ 8) : jacoInDeg n = jacoSmall n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [jacoInDeg_eval_step n jacoSmall (fun k hk ↦ ih k hk (by omega))]
    interval_cases n <;> decide

/-- For `n ≤ 7`, every vertex of `jacoGraph n` has degree at most `(n + 1) / 2`. -/
theorem jacoGraph_maxDegree_le_of_le_seven {n : ℕ} (hn : n ≤ 7) (v : Fin n) :
    (jacoGraph n).degree v ≤ (n + 1) / 2 := by
  rw [jacoGraph_degree_eq, jacoLimit_def, jacoInDeg_eq_jacoSmall v.1 (by have := v.isLt; omega)]
  have hvlt : v.1 < 7 := lt_of_lt_of_le v.isLt hn
  have hvn : v.1 < n := v.isLt
  interval_cases hv : v.1 <;> norm_num [jacoSmall] <;> omega

/-- For `n = 9`, every vertex of `jacoGraph 9` has degree at most `(9 + 1) / 2 = 5`. -/
theorem jacoGraph_maxDegree_le_nine (v : Fin 9) :
    (jacoGraph 9).degree v ≤ (9 + 1) / 2 := by
  rw [jacoGraph_degree_eq, jacoLimit_def, jacoInDeg_eq_jacoSmall v.1 (by have := v.isLt; omega)]
  fin_cases v <;> norm_num [jacoSmall]

/-- Counterexample at `n = 8`: vertex `4` (1-indexed `v_5`) in `jacoGraph 8` has degree `5`,
exceeding `(8 + 1) / 2 = 4`. -/
theorem jacoGraph_eight_counterexample :
    (jacoGraph 8).degree ⟨4, by omega⟩ = 5 ∧
      (8 + 1) / 2 < (jacoGraph 8).degree ⟨4, by omega⟩ := by
  rw [jacoGraph_degree_eq, jacoLimit_def, jacoInDeg_eq_jacoSmall 4 (by omega)]
  norm_num [jacoSmall]

end JacoGraphs

/-! ### Trees and Unicyclic Graphs -/

section TreesAndUnicyclic

private lemma induce_compl_singleton_neighborFinset_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (w : ({v}ᶜ : Set V)) :
    ((G.induce ({v}ᶜ : Set V)).neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (G.neighborFinset w.1).erase v := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset, induce_adj,
    Finset.mem_erase, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hwa, rfl⟩
    exact ⟨ha, hwa⟩
  · rintro ⟨hxv, hwx⟩
    exact ⟨x, hxv, hwx, rfl⟩

private lemma degree_le_induce_compl_singleton_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (w : ({v}ᶜ : Set V)) :
    G.degree w.1 ≤ (G.induce ({v}ᶜ : Set V)).degree w + 1 := by
  have hcard := congrArg Finset.card (induce_compl_singleton_neighborFinset_map G v w)
  rw [Finset.card_map, card_neighborFinset_eq_degree] at hcard
  have herase := Finset.pred_card_le_card_erase (s := G.neighborFinset w.1) (a := v)
  rw [card_neighborFinset_eq_degree] at herase
  omega

private lemma card_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
    Finset.card_singleton]

private lemma isTree_isZeroParkingFunction_aux :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTree → IsZeroParkingFunction (fun v ↦ G.degree v) := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ hcard hT
    have := hT.connected.nonempty
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ G _ hcard hT
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact isZeroParkingFunction_degree_of_le_one fun v ↦ by
        rw [degree_eq_zero_of_subsingleton]
        exact zero_le_one
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      let V' := ({v}ᶜ : Set V)
      let G' : SimpleGraph V' := G.induce V'
      have hT' : G'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce V'⟩
      have hcard' : Fintype.card V' = n := by
        rw [card_compl_singleton_eq v, hcard, Nat.add_sub_cancel]
      have hpf' := ih V' G' hcard' hT'
      let e : V' ≃ {w : V // w ≠ v} :=
        { toFun := fun w ↦ ⟨w.1, w.2⟩
          invFun := fun w ↦ ⟨w.1, w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine isZeroParkingFunction_insert_leaf e hpf' (by omega) fun w ↦ ?_
      exact degree_le_induce_compl_singleton_add_one G v w

/-- The degree sequence of any finite tree is a zero-allowed parking function. -/
theorem IsTree.isZeroParkingFunction_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) :
    IsZeroParkingFunction (fun v ↦ G.degree v) :=
  isTree_isZeroParkingFunction_aux (Fintype.card V) V G rfl hT

private lemma induce_compl_singleton_isUnicyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic) {v : V} (hv : G.IsPendant v) :
    (G.induce ({v}ᶜ : Set V)).IsUnicyclic ∧
      ∀ w : ({v}ᶜ : Set V), G.degree w.1 =
        (G.induce ({v}ᶜ : Set V)).degree w + if G.Adj w.1 v then 1 else 0 := by
  let V' := ({v}ᶜ : Set V)
  let G' : SimpleGraph V' := G.induce V'
  have hv_deg : G.degree v = 1 := (isPendant_iff).mp hv
  obtain ⟨u₀, hvu₀, huniq⟩ := hv.existsUnique_adj
  have hu₀_ne : u₀ ∈ V' := hvu₀.ne.symm
  have hdeg_split : ∀ w : V',
      G.degree w.1 = G'.degree w + if G.Adj w.1 v then 1 else 0 := by
    intro w
    have hcard := congrArg Finset.card (induce_compl_singleton_neighborFinset_map G v w)
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hcard
    by_cases hadj : G.Adj w.1 v
    · have hvmem : v ∈ G.neighborFinset w.1 := (mem_neighborFinset _ _ _).mpr hadj
      simp only [hadj, ↓reduceIte]
      rw [hcard, Finset.card_erase_add_one hvmem, card_neighborFinset_eq_degree]
    · have hvnot : v ∉ G.neighborFinset w.1 := by
        simpa [mem_neighborFinset] using hadj
      simp only [hadj, ↓reduceIte, add_zero]
      rw [hcard, Finset.erase_eq_of_notMem hvnot, card_neighborFinset_eq_degree]
  have hsum_compl :
      ∑ w : V', G.degree w.1 = (∑ w : V', G'.degree w) + 1 := by
    rw [Finset.sum_congr rfl fun w _ ↦ hdeg_split w, Finset.sum_add_distrib]
    have hsum_ite : ∑ w : V', (if G.Adj w.1 v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨u₀, hu₀_ne⟩]
      · simp [hvu₀.symm]
      · intro w _ hwu
        have hna : ¬ G.Adj w.1 v := fun hadj ↦ hwu (Subtype.ext (huniq w.1 hadj.symm))
        simp [hna]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum_ite]
  have hsum_all : ∑ x : V, G.degree x = G.degree v + ∑ w : V', G.degree w.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ G.degree x) (Finset.mem_univ v)]
    congr 1
    symm
    refine Finset.sum_bij (fun (w : V') _ ↦ w.1)
      (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hhandG' := G'.sum_degrees_eq_twice_card_edges
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton_eq v
  have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hE' : G'.edgeFinset.card = Fintype.card V' := by
    have hE := hU.2
    omega
  exact ⟨(isUnicyclic_iff).mpr ⟨hU.1.induce_compl_singleton_of_degree_eq_one hv_deg, hE'⟩,
    hdeg_split⟩

private lemma isZeroParkingFunction_degree_of_isUnicyclic_of_pendant_free_induce {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hU : G.IsUnicyclic)
    {v : V} (hv : G.IsPendant v)
    (hno : ∀ w : ({v}ᶜ : Set V), ¬ (G.induce ({v}ᶜ : Set V)).IsPendant w) :
    IsZeroParkingFunction (fun x ↦ G.degree x) := by
  let V' := ({v}ᶜ : Set V)
  let G' : SimpleGraph V' := G.induce V'
  have hstep := induce_compl_singleton_isUnicyclic hU hv
  have hU' : G'.IsUnicyclic := hstep.1
  have hdeg_split := hstep.2
  have hCyc' := hU'.not_isAcyclic
  have hcard3 : 3 ≤ Fintype.card V' := three_le_card_of_not_isAcyclic hCyc'
  have hcard4 : 4 ≤ Fintype.card V := by
    have hcardV' : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton_eq v
    omega
  have hge2 : ∀ w : V', 2 ≤ G'.degree w := fun w ↦
    two_le_degree_of_mem_nonPendantSet hU'.1 hCyc' ((mem_nonPendantSet_iff).mpr (hno w))
  have hsum2 : ∑ w : V', G'.degree w = ∑ _w : V', 2 := by
    rw [G'.sum_degrees_eq_twice_card_edges, hU'.2, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have heq2 : ∀ w : V', G'.degree w = 2 := by
    intro w
    by_contra hne
    have hlt : 2 < G'.degree w := lt_of_le_of_ne (hge2 w) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum (fun x _ ↦ hge2 x) ⟨w, Finset.mem_univ w, hlt⟩
    omega
  obtain ⟨u₀, hvu₀, huniq⟩ := hv.existsUnique_adj
  have hle2_ne : ∀ x : V, x ≠ u₀ → G.degree x ≤ 2 := by
    intro x hxu
    by_cases hxv : x = v
    · rw [hxv, (isPendant_iff).mp hv]
      omega
    · have hna : ¬ G.Adj x v := fun hadj ↦ hxu (huniq x hadj.symm)
      have hx_split := hdeg_split ⟨x, hxv⟩
      dsimp only at hx_split
      simp only [hna, ↓reduceIte, add_zero] at hx_split
      rw [heq2 ⟨x, hxv⟩] at hx_split
      omega
  have hle3 : ∀ x : V, G.degree x ≤ 3 := by
    intro x
    by_cases hxv : x = v
    · rw [hxv, (isPendant_iff).mp hv]
      omega
    · have hx_split := hdeg_split ⟨x, hxv⟩
      dsimp only at hx_split
      rw [heq2 ⟨x, hxv⟩] at hx_split
      split_ifs at hx_split <;> omega
  rw [isZeroParkingFunction_iff]
  intro j
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · rw [hj0]
    exact Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [(isPendant_iff).mp hv]⟩⟩
  · by_cases hlast : j.1 + 1 = Fintype.card V
    · have heq : (Finset.univ.filter fun x : V ↦ G.degree x ≤ j.1 + 1) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hle3 x).trans (by omega)
      rw [heq, Finset.card_univ]
      exact j.isLt
    · have hsub : Finset.univ.erase u₀ ⊆ Finset.univ.filter fun x : V ↦ G.degree x ≤ j.1 + 1 := by
        intro x hx
        rw [Finset.mem_erase] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hle2_ne x hx.1).trans (by omega)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ] at hcard
      have := j.isLt
      omega

private lemma isUnicyclic_isZeroParkingFunction_aux :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsUnicyclic → (∃ v, G.IsPendant v) →
        IsZeroParkingFunction (fun v ↦ G.degree v) := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ hcard _ ⟨v, _⟩
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ n ih =>
    intro V _ G _ hcard hU ⟨v, hv⟩
    classical
    let V' := ({v}ᶜ : Set V)
    let G' : SimpleGraph V' := G.induce V'
    by_cases hp' : ∃ w : V', G'.IsPendant w
    · have hstep := induce_compl_singleton_isUnicyclic hU hv
      have hcard' : Fintype.card V' = n := by
        rw [card_compl_singleton_eq v, hcard, Nat.add_sub_cancel]
      have hpf' := ih V' G' hcard' hstep.1 hp'
      let e : V' ≃ {w : V // w ≠ v} :=
        { toFun := fun w ↦ ⟨w.1, w.2⟩
          invFun := fun w ↦ ⟨w.1, w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine isZeroParkingFunction_insert_leaf e hpf' (by rw [(isPendant_iff).mp hv]) fun w ↦ ?_
      exact degree_le_induce_compl_singleton_add_one G v w
    · push Not at hp'
      exact isZeroParkingFunction_degree_of_isUnicyclic_of_pendant_free_induce hU hv hp'

/-- Every finite unicyclic graph possessing at least one pendant vertex has a zero-allowed parking
function degree sequence. -/
theorem isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hp : ∃ v, G.IsPendant v) :
    IsZeroParkingFunction (fun v ↦ G.degree v) :=
  isUnicyclic_isZeroParkingFunction_aux (Fintype.card V) V G rfl hU hp

/-- Adding a non-edge `{u, v}` to a finite tree `T` on at least `4` vertices yields a zero-allowed
parking function degree sequence whenever at least one pendant vertex remains. -/
theorem isZeroParkingFunction_tree_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 4 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hadj : ¬ T.Adj u v)
    (hp : ∃ w, (T ⊔ edge u v).IsPendant w) :
    IsZeroParkingFunction (fun w ↦ (T ⊔ edge u v).degree w) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hConn : (T ⊔ edge u v).Connected :=
    @Connected.mk V (T ⊔ edge u v) (hT.connected.preconnected.mono le_sup_left) hne
  refine isZeroParkingFunction_degree_of_isUnicyclic_of_exists_isPendant
    ((isUnicyclic_iff).mpr ⟨hConn, ?_⟩) hp
  have hsup := T.card_edgeFinset_sup_edge hadj huv
  rw [@edgeFinset_card V (T ⊔ edge u v) (T ⊔ edge u v).fintypeEdgeSet]
  rw [@edgeFinset_card V (T ⊔ edge u v) (T.fintypeEdgeSetSup (edge u v))] at hsup
  convert hsup.trans hT.card_edgeFinset

/-- Counterexample showing that a unicyclic graph need not have a zero-allowed parking function
degree sequence when no pendant vertex exists: `cycleGraph 3` is unicyclic, yet its degree sequence
`(2, 2, 2)` is not a zero-allowed parking function. -/
theorem corollary_2_8_counterexample :
    (cycleGraph 3).IsUnicyclic ∧ ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph 3).degree v) :=
  ⟨cycleGraph_three_isUnicyclic, cycleGraph_not_isZeroParkingFunction (le_refl 3)⟩

end TreesAndUnicyclic

/-! ### Disjoint Unions -/

section DisjointUnions

/-- Equivalence between the neighbor set of `x` in `disjointUnion G` and the corresponding
component neighbor set `(G x.1).neighborSet x.2`. -/
def disjointUnionNeighborSetEquiv {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (x : Σ i, W i) :
    ((G x.1).neighborSet x.2) ≃ ((disjointUnion G).neighborSet x) where
  toFun v := ⟨⟨x.1, v.1⟩, (disjointUnion_adj_mk_mk G x.1 x.2 v.1).mpr v.2⟩
  invFun y := by
    have hy := (disjointUnion_adj G x y.1).mp y.2
    exact ⟨hy.1 ▸ y.1.2, by
      rcases x with ⟨i, u⟩
      rcases y with ⟨⟨j, v⟩, _⟩
      obtain ⟨h1, h2⟩ := hy
      dsimp only at h1 h2
      subst h1
      exact h2⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    rfl
  right_inv y := by
    rcases x with ⟨i, u⟩
    rcases y with ⟨⟨j, v⟩, hy⟩
    obtain ⟨h1, h2⟩ := (disjointUnion_adj G ⟨i, u⟩ ⟨j, v⟩).mp hy
    dsimp only at h1 h2
    subst h1
    rfl

/-- Finiteness of neighbor sets in an indexed disjoint union `disjointUnion G` inherited from the
component graphs, without requiring `[DecidableEq ι]`. -/
scoped instance instFintypeDisjointUnionNeighborSet {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (x : Σ i, W i) [Fintype ((G x.1).neighborSet x.2)] :
    Fintype ((disjointUnion G).neighborSet x) :=
  Fintype.ofEquiv ((G x.1).neighborSet x.2) (disjointUnionNeighborSetEquiv G x)

/-- Vertex degrees in `disjointUnion G` agree with vertex degrees in the corresponding summand. -/
theorem degree_disjointUnion {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (x : Σ i, W i) [Fintype ((G x.1).neighborSet x.2)]
    [Fintype ((disjointUnion G).neighborSet x)] :
    (disjointUnion G).degree x = (G x.1).degree x.2 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (disjointUnionNeighborSetEquiv G x).symm

/-- The degree sequence of an indexed disjoint union `disjointUnion G` is a zero-allowed parking
function whenever each component graph `G i` has a zero-allowed parking function degree sequence. -/
theorem isZeroParkingFunction_disjointUnion_degree {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj]
    (hG : ∀ i, IsZeroParkingFunction (fun v ↦ (G i).degree v)) :
    IsZeroParkingFunction (fun x ↦ (disjointUnion G).degree x) := by
  have hsig := isZeroParkingFunction_sigma hG
  exact isZeroParkingFunction_of_le hsig fun x ↦ (degree_disjointUnion G x).le

end DisjointUnions

end SimpleGraph

end Papers.arxiv_1409_4163
