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

public import Papers.arxiv_1404_1714.FiniteGraph
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Edge Counts, Recursive Formula, and Bettina's Theorem for Jaco Graphs

This module formalizes Section 3 (`main.tex:181-245`) of the paper on edge counts of finite
Jaco graphs `J_n(a)` and the Zeckendorf characterization of outdegrees in `J_∞(1)`.

## Main declarations

* `Papers.arxiv_1404_1714.proposition_3_1_edgeFinset_card`: Proposition 3.1, giving the edge
  count `m * (m - 1) / 2` for `m ≤ a + 1`.
* `Papers.arxiv_1404_1714.hopeSubgraph_card_edgeFinset`, `theorem_3_2_repaired`,
  `theorem_3_2_closed_finite_outDegree`, `maxDegree_one_eq_primeJaconianVertex`,
  `theorem_3_2_of_one`, `theorem_3_2_of_one_eq`: Hope-subgraph edge formula, repaired Theorem 3.2
  using the prime Jaconian vertex and finite outdegrees, the general closed-form finite-outdegree
  formula from `main.tex:198`, and the exact `a = 1` specialization matching the literal statement.
* `Papers.arxiv_1404_1714.corollary_3_3_edgeFinset_succ`,
  `corollary_3_3_edgeFinset_succ_int`: Corollary 3.3, recursive step from `#edgeFinset(n)` to
  `#edgeFinset(n + 1)` in non-truncating `ℕ` and `ℤ` forms.
* `Papers.arxiv_1404_1714.infOutDegree_one_add_infInDegree`, `infOutDegree_one_eq_jacoSeq`,
  `lemma_3_4`, `infOutDegree_one_succ_eq_sub`, `corollary_3_5`, `corollary_3_5_jacoSeq`:
  Lemma 3.4 and Corollary 3.5 for `a = 1`.
* `Papers.arxiv_1404_1714.lemma_3_6_repaired_jacoSeq`, `lemma_3_6_repaired`: repaired Lemma 3.6
  for `jacoSeq 1` and `infOutDegree 1`.
* `Papers.arxiv_1404_1714.bettina_theorem_jacoSeq`, `bettina_theorem`, `jacoSeq_one_fib`:
  Theorem 3.7 (Bettina's Theorem) via Zeckendorf representations and Fibonacci evaluation.

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Section 3, Proposition 3.1 (`main.tex:184-186`): `proposition_3_1_edgeFinset_card`.
  * Section 3, Theorem 3.2 (`main.tex:190-199`): `hopeSubgraph_card_edgeFinset`,
    `theorem_3_2_repaired`, `theorem_3_2_closed_finite_outDegree`,
    `maxDegree_one_eq_primeJaconianVertex`, `theorem_3_2_of_one`, `theorem_3_2_of_one_eq`.
  * Section 3, Corollary 3.3 (`main.tex:200-216`): `corollary_3_3_edgeFinset_succ`,
    `corollary_3_3_edgeFinset_succ_int`.
  * Section 3, Lemma 3.4 and Corollary 3.5 (`main.tex:217-229`):
    `infOutDegree_one_add_infInDegree`, `infOutDegree_one_eq_jacoSeq`, `lemma_3_4`,
    `infOutDegree_one_succ_eq_sub`, `corollary_3_5`, `corollary_3_5_jacoSeq`.
  * Section 3, Lemma 3.6 (`main.tex:230-235`): `lemma_3_6_repaired_jacoSeq`, `lemma_3_6_repaired`.
  * Section 3, Theorem 3.7 (`main.tex:236-245`): `bettina_theorem_jacoSeq`, `bettina_theorem`,
    `jacoSeq_one_fib`.

## Implementation notes

* Theorem 3.2 (`main.tex:190-192`) writes `ε(J_n(a)) = ε(ℍ(J_n(a))) + ∑_{i=1}^k d^+(v_i)` with
  `k = Δ(J_n(a))`. For `a ≥ 2` (e.g. `a = 2, n = 3`, where `Δ = 2`, prime Jaconian vertex `v_1`,
  `ε(J_3(2)) = 3`, and `ε(ℍ(J_3(2))) = 1`), this displayed identity fails under both finite and
  infinite outdegrees because `ℍ(J_n(a))` starts after `primeJaconianVertex a n` rather than `v_k`.
  `theorem_3_2_repaired` uses `primeJaconianVertex a n` and finite outdegrees, while
  `theorem_3_2_closed_finite_outDegree` shows that the closed-form rewrite in `main.tex:198`
  (`(n - k) * (n - k - 1) / 2 + ∑_{i=1}^k d^+_{J_n(a)}(v_i)`) holds for all `a, n` under finite
  outdegrees (and `theorem_3_2_of_one` proves the literal formula at `a = 1`).
* Lemma 3.6 (`main.tex:231`) writes `d^+(v_{i + d^+(v_{i + d^+(v_{i-1})})})` on the right-hand
  side (falsified at `i = 2`), whereas the proof (`main.tex:234`) establishes
  `d^+(v_{i + d^+(v_{i-1})}) = i`; `lemma_3_6_repaired` and `lemma_3_6_repaired_jacoSeq` prove
  the intended identity.
* See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`) for full context.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

/-! ### Proposition 3.1 and Theorem 3.2 (Edge Counts and Hope Subgraph) -/

/-- **Proposition 3.1** (`main.tex:184-186`): when `m ≤ a + 1`, the underlying simple graph of
`J_m(a)` is complete and has `m * (m - 1) / 2` edges. -/
theorem proposition_3_1_edgeFinset_card {a m : ℕ+} (hm : (m : ℕ) ≤ (a : ℕ) + 1) :
    #(underlyingJacoGraph a m).edgeFinset = (m : ℕ) * ((m : ℕ) - 1) / 2 := by
  obtain ⟨hmax, hjac⟩ := lemma_2_1_complete hm
  have hdeg : ∀ v : Set.Icc (1 : ℕ+) m, (underlyingJacoGraph a m).degree v = (m : ℕ) - 1 := by
    intro v
    have hv : v ∈ jaconianVertices a m := hjac ▸ Finset.mem_univ v
    exact ((mem_jaconianVertices_iff a m v).mp hv).trans hmax
  have hhs := (underlyingJacoGraph a m).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Set.Icc (1 : ℕ+) m, (underlyingJacoGraph a m).degree v =
      (m : ℕ) * ((m : ℕ) - 1) := by
    simp [hdeg]
  rw [hsum] at hhs
  have hdiv : #(underlyingJacoGraph a m).edgeFinset =
      2 * #(underlyingJacoGraph a m).edgeFinset / 2 := by
    omega
  rw [hdiv, ← hhs]

/-- The Hope subgraph `ℍ(J_n(a))` has `(n - p) * (n - p - 1) / 2` edges, where `p` is the index
of the prime Jaconian vertex `primeJaconianVertex a n`. -/
theorem hopeSubgraph_card_edgeFinset (a n : ℕ+) :
    #(hopeSubgraph a n).edgeFinset =
      ((n : ℕ) - ((primeJaconianVertex a n).1 : ℕ)) *
        (((n : ℕ) - ((primeJaconianVertex a n).1 : ℕ)) - 1) / 2 := by
  let p := primeJaconianVertex a n
  have hcard : Fintype.card {v : Set.Icc (1 : ℕ+) n // p < v} = (n : ℕ) - (p.1 : ℕ) := by
    have heqv : {v : Set.Icc (1 : ℕ+) n // p < v} ≃ Finset.Ioc (p.1 : ℕ) (n : ℕ) :=
      { toFun := fun v ↦ ⟨(v.1.1 : ℕ), Finset.mem_Ioc.mpr ⟨v.2, v.1.2.2⟩⟩
        invFun := fun k ↦
          ⟨⟨⟨k.1, lt_trans p.1.pos (Finset.mem_Ioc.mp k.2).1⟩, one_le,
            (Finset.mem_Ioc.mp k.2).2⟩, (Finset.mem_Ioc.mp k.2).1⟩
        left_inv := fun v ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun k ↦ Subtype.ext rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Nat.card_Ioc]
  have htop := hopeSubgraph_eq_top a n
  have hdeg : ∀ v : {v : Set.Icc (1 : ℕ+) n // p < v},
      (hopeSubgraph a n).degree v = (n : ℕ) - (p.1 : ℕ) - 1 := by
    intro v
    rw [← SimpleGraph.ncard_neighborSet, htop, SimpleGraph.ncard_neighborSet,
      SimpleGraph.complete_graph_degree, hcard]
  have hhs := (hopeSubgraph a n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : {v : Set.Icc (1 : ℕ+) n // p < v}, (hopeSubgraph a n).degree v =
      ((n : ℕ) - (p.1 : ℕ)) * ((n : ℕ) - (p.1 : ℕ) - 1) := by
    simp [hdeg, hcard]
  rw [hsum] at hhs
  have hdiv : #(hopeSubgraph a n).edgeFinset = 2 * #(hopeSubgraph a n).edgeFinset / 2 := by
    omega
  rw [hdiv, ← hhs]

/-- **Theorem 3.2 (repaired)** (`main.tex:190-199`): for all `a, n : ℕ+`, the edge count of
`J_n(a)` equals the edge count of the Hope subgraph plus the sum of finite outdegrees in `J_n(a)`
over all vertices up to and including `primeJaconianVertex a n`. -/
theorem theorem_3_2_repaired (a n : ℕ+) :
    #(underlyingJacoGraph a n).edgeFinset =
      #(hopeSubgraph a n).edgeFinset +
        ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) n ↦ v ≤ primeJaconianVertex a n),
          (finiteJacoGraph a n).outDegree v := by
  let p := primeJaconianVertex a n
  let S : Set (Set.Icc (1 : ℕ+) n) := {v | p < v}
  let D_hope : Digraph S := (finiteJacoGraph a n).induce S
  have h_orient : D_hope.IsOrientationOf (hopeSubgraph a n) := by
    rw [hopeSubgraph_def]
    exact (finiteJacoGraph_isOrientationOf a n).induce S
  have h_out : ∀ v : S, D_hope.outDegree v = (finiteJacoGraph a n).outDegree v.1 := by
    intro v
    rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
      ← Set.ncard_image_of_injective (D_hope.outNeighborSet v) Subtype.val_injective]
    congr 1
    ext w
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, D_hope, Digraph.induce_adj]
    constructor
    · rintro ⟨x, hxv, rfl⟩
      exact hxv
    · intro hvw
      have hlt : (v.1.1 : ℕ) < (w.1 : ℕ) := by
        rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff] at hvw
        exact hvw.1
      have hwS : w ∈ S := lt_trans v.2 hlt
      exact ⟨⟨w, hwS⟩, hvw, rfl⟩
  have h_hope : #(hopeSubgraph a n).edgeFinset =
      ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) n ↦ p < v),
        (finiteJacoGraph a n).outDegree v := by
    rw [← h_orient.arcCount_eq_card_edgeFinset, ← D_hope.sum_outDegree_eq_arcCount]
    simp_rw [h_out]
    refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    intro v hv
    exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
  have h_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Set.Icc (1 : ℕ+) n))
    (fun v ↦ p < v) (fun v ↦ (finiteJacoGraph a n).outDegree v)
  have h_not : (Finset.univ.filter fun v : Set.Icc (1 : ℕ+) n ↦ ¬ p < v) =
      Finset.univ.filter fun v : Set.Icc (1 : ℕ+) n ↦ v ≤ p := by
    ext v
    simp [not_lt]
  rw [h_not] at h_split
  rw [← (finiteJacoGraph_isOrientationOf a n).arcCount_eq_card_edgeFinset,
    ← (finiteJacoGraph a n).sum_outDegree_eq_arcCount, ← h_split, h_hope]

private lemma sum_range_id_eq_div_two : ∀ m : ℕ, ∑ i ∈ Finset.range m, i = m * (m - 1) / 2
  | 0 => rfl
  | m + 1 => by
    have h2 : ∀ r : ℕ, 2 * ∑ i ∈ Finset.range r, i = r * (r - 1) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Finset.sum_range_succ, mul_add]; rcases r with _ | r'
        · simp
        · change 2 * ∑ i ∈ Finset.range (r' + 1), i + 2 * (r' + 1) = (r' + 2) * (r' + 1)
          change 2 * ∑ i ∈ Finset.range (r' + 1), i = (r' + 1) * r' at ih
          nlinarith
    have hm := h2 (m + 1)
    omega

/-- **Theorem 3.2 (closed finite-outdegree form)** (`main.tex:198`): for all `a, n : ℕ+`, with
`k = Δ(J_n(a))`, `ε(J_n(a)) = (n - k) * (n - k - 1) / 2 + ∑_{v ≤ k} d^+_{J_n(a)}(v)`. -/
theorem theorem_3_2_closed_finite_outDegree (a n : ℕ+) :
    let k := (underlyingJacoGraph a n).maxDegree
    #(underlyingJacoGraph a n).edgeFinset =
      ((n : ℕ) - k) * (((n : ℕ) - k) - 1) / 2 +
        ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) n ↦ (v.1 : ℕ) ≤ k),
          (finiteJacoGraph a n).outDegree v := by
  intro k
  have hk_lt_n : k < (n : ℕ) := by
    have hlt := (underlyingJacoGraph a n).maxDegree_lt_card_verts
    have hcard : Fintype.card (Set.Icc (1 : ℕ+) n) = (n : ℕ) := by
      rw [PNat.card_fintype_Icc, PNat.one_coe]; have := n.pos; omega
    dsimp only [k]; omega
  have h_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Set.Icc (1 : ℕ+) n))
    (fun v ↦ k < (v.1 : ℕ)) (fun v ↦ (finiteJacoGraph a n).outDegree v)
  have h_not : (Finset.univ.filter fun v : Set.Icc (1 : ℕ+) n ↦ ¬ k < (v.1 : ℕ)) =
      Finset.univ.filter fun v : Set.Icc (1 : ℕ+) n ↦ (v.1 : ℕ) ≤ k := by
    ext v; simp [not_lt]
  rw [h_not] at h_split
  rw [← (finiteJacoGraph_isOrientationOf a n).arcCount_eq_card_edgeFinset,
    ← (finiteJacoGraph a n).sum_outDegree_eq_arcCount, ← h_split]
  congr 1
  have h_tail : ∀ v : Set.Icc (1 : ℕ+) n, k < (v.1 : ℕ) →
      (finiteJacoGraph a n).outDegree v = (n : ℕ) - (v.1 : ℕ) := by
    intro v hkv
    have hge_c : jacoSeq a n ≤ (v.1 : ℕ) := by
      by_contra hlt_c
      have hdeg := underlyingJacoGraph_degree_lt_jacoSeq (show (v.1 : ℕ) < jacoSeq a n by omega)
      have hle_max : (underlyingJacoGraph a n).degree v ≤ k :=
        (underlyingJacoGraph a n).degree_le_maxDegree v
      have hmul : (v.1 : ℕ) ≤ (a : ℕ) * (v.1 : ℕ) := Nat.le_mul_of_pos_left _ a.pos
      omega
    have hdeg := underlyingJacoGraph_degree_ge_jacoSeq hge_c
    rw [← (finiteJacoGraph_isOrientationOf a n).outDegree_add_inDegree v,
      finiteJacoGraph_inDegree_eq, infInDegree_eq_sub_jacoSeq] at hdeg
    have hc_le : jacoSeq a v.1 ≤ (v.1 : ℕ) := jacoSeq_le_self a v.1
    have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
    omega
  rw [← sum_range_id_eq_div_two ((n : ℕ) - k)]
  refine Finset.sum_bij (fun v _ ↦ (n : ℕ) - (v.1 : ℕ)) ?_ ?_ ?_ ?_
  · intro v hv
    have hkv : k < (v.1 : ℕ) := (Finset.mem_filter.mp hv).2
    have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
    exact Finset.mem_range.mpr (by omega)
  · intro u hu v hv heq
    have hku : k < (u.1 : ℕ) := (Finset.mem_filter.mp hu).2
    have hkv : k < (v.1 : ℕ) := (Finset.mem_filter.mp hv).2
    have hun : (u.1 : ℕ) ≤ (n : ℕ) := u.2.2
    have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
    change (n : ℕ) - (u.1 : ℕ) = (n : ℕ) - (v.1 : ℕ) at heq
    exact Subtype.ext (PNat.coe_injective (by omega))
  · intro j hj
    rw [Finset.mem_range] at hj
    let v : Set.Icc (1 : ℕ+) n :=
      ⟨⟨(n : ℕ) - j, by omega⟩, one_le, Subtype.coe_le_coe.mp (show (n : ℕ) - j ≤ (n : ℕ) by omega)⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change k < (n : ℕ) - j; omega
    · change (n : ℕ) - ((n : ℕ) - j) = j; omega
  · intro v hv
    exact h_tail v (Finset.mem_filter.mp hv).2

/-- For `a = 1` and `2 ≤ n`, the maximum degree `Δ(J_n(1))` equals the index of the prime
Jaconian vertex `primeJaconianVertex 1 n`. -/
theorem maxDegree_one_eq_primeJaconianVertex {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (underlyingJacoGraph 1 n).maxDegree = ((primeJaconianVertex 1 n).1 : ℕ) := by
  rw [← degree_primeJaconianVertex 1 n]
  rcases primeJaconianVertex_eq_jacoSeq_or_pred 1 n with hp | hp
  · have hge : jacoSeq 1 n ≤ ((primeJaconianVertex 1 n).1 : ℕ) := by omega
    rw [underlyingJacoGraph_degree_ge_jacoSeq hge, hp]
    rcases eq_or_lt_of_le (one_le_jacoSeq (a := 1) n.pos) with hc1 | hc2
    · have hsat := le_mul_jacoSeq_add (a := 1) hn
      rw [PNat.one_coe, one_mul] at hsat
      rw [← hc1, jacoSeq_one] at hsat ⊢
      omega
    · have hne := (primeJaconianVertex_eq_pred_iff (a := 1) hn).not.mp (by omega)
      rw [PNat.one_coe, one_mul] at hne
      have hlt_n := jacoSeq_lt_self (a := 1) hn
      have hnot : ¬ (n : ℕ) ≤ ((1 : ℕ+) : ℕ) * (jacoSeq 1 n - 1) +
          jacoSeq 1 (jacoSeq 1 n - 1) := by
        intro hsat
        have hmin := jacoSeq_le_of_le_mul_add (a := 1) hn (by omega) hsat
        omega
      rw [PNat.one_coe, one_mul] at hnot
      have hstep := jacoSeq_succ_eq_or_add_one 1 (jacoSeq 1 n - 1)
      have hsucc : jacoSeq 1 n - 1 + 1 = jacoSeq 1 n := by omega
      rw [hsucc] at hstep
      have hsat := le_mul_jacoSeq_add (a := 1) hn
      rw [PNat.one_coe, one_mul] at hsat
      omega
  · rw [underlyingJacoGraph_degree_lt_jacoSeq (by omega), PNat.one_coe, one_mul]

private lemma finiteJacoGraph_one_outDegree_eq {n : ℕ+} (hn : 2 ≤ (n : ℕ))
    {v : Set.Icc (1 : ℕ+) n} (hv : v ≤ primeJaconianVertex 1 n) :
    (finiteJacoGraph 1 n).outDegree v = infOutDegree 1 v.1 := by
  rw [finiteJacoGraph_outDegree_eq]
  refine min_eq_left ?_
  have hout : infOutDegree 1 v.1 = jacoSeq 1 v.1 := by
    simpa using infOutDegree_eq_pred_mul_add_jacoSeq 1 v.1
  rw [hout]
  have hlt_n := jacoSeq_lt_self (a := 1) hn
  rcases primeJaconianVertex_eq_jacoSeq_or_pred 1 n with hp | hp
  · have hv_le : (v.1 : ℕ) ≤ jacoSeq 1 n := by
      have hvp : (v.1 : ℕ) ≤ ((primeJaconianVertex 1 n).1 : ℕ) := hv
      omega
    rcases eq_or_lt_of_le hv_le with hveq | hvlt
    · have hmax := maxDegree_one_eq_primeJaconianVertex hn
      rw [← degree_primeJaconianVertex 1 n,
        underlyingJacoGraph_degree_ge_jacoSeq (by omega), hp] at hmax
      have hcc := (jacoSeq_le_self 1 (jacoSeq 1 n)).trans (jacoSeq_le_self 1 n)
      rw [hveq]
      omega
    · have hnot : ¬ (n : ℕ) ≤ ((1 : ℕ+) : ℕ) * (v.1 : ℕ) + jacoSeq 1 v.1 := by
        intro hsat
        have hmin := jacoSeq_le_of_le_mul_add (a := 1) hn (lt_of_lt_of_le hvlt hlt_n.le) hsat
        omega
      rw [PNat.one_coe, one_mul] at hnot
      omega
  · have hvlt : (v.1 : ℕ) < jacoSeq 1 n := by
      have hvp : (v.1 : ℕ) ≤ ((primeJaconianVertex 1 n).1 : ℕ) := hv
      omega
    have hnot : ¬ (n : ℕ) ≤ ((1 : ℕ+) : ℕ) * (v.1 : ℕ) + jacoSeq 1 v.1 := by
      intro hsat
      have hmin := jacoSeq_le_of_le_mul_add (a := 1) hn (lt_of_lt_of_le hvlt hlt_n.le) hsat
      omega
    rw [PNat.one_coe, one_mul] at hnot
    omega

/-- **Theorem 3.2 (`a = 1` specialization)** (`main.tex:190-199`): for `a = 1`, the literal
formula with upper limit `Δ(J_n(1))` and infinite outdegrees `d^+(v_i)` holds for all `n : ℕ+`. -/
theorem theorem_3_2_of_one (n : ℕ+) :
    #(underlyingJacoGraph 1 n).edgeFinset =
      #(hopeSubgraph 1 n).edgeFinset +
        ∑ i ∈ Finset.range (underlyingJacoGraph 1 n).maxDegree,
          infOutDegree 1 ⟨i + 1, Nat.succ_pos i⟩ := by
  rcases Nat.lt_or_ge (n : ℕ) 2 with hn1 | hn2
  · have hn_eq : n = 1 := Subtype.ext (by have := n.pos; change (n : ℕ) = 1; omega)
    subst hn_eq
    have h1 := proposition_3_1_edgeFinset_card (a := 1) (m := 1) (by decide)
    have hmax : (underlyingJacoGraph 1 1).maxDegree = 0 := by simp
    have hp1 : ((primeJaconianVertex 1 1).1 : ℕ) = 1 := by
      have hpos := (primeJaconianVertex 1 1).1.pos
      have hle : ((primeJaconianVertex 1 1).1 : ℕ) ≤ 1 := (primeJaconianVertex 1 1).2.2
      omega
    have hhope := hopeSubgraph_card_edgeFinset 1 1
    rw [hp1] at hhope
    simp only [PNat.one_coe, tsub_self, mul_zero, zero_mul, Nat.zero_div] at h1 hhope
    rw [h1, hhope, hmax, Finset.range_zero, Finset.sum_empty]
    rfl
  · rw [theorem_3_2_repaired 1 n, maxDegree_one_eq_primeJaconianVertex hn2]
    congr 1
    refine Finset.sum_bij (fun v _ ↦ (v.1 : ℕ) - 1) ?_ ?_ ?_ ?_
    · intro v hv
      have hvp : (v.1 : ℕ) ≤ ((primeJaconianVertex 1 n).1 : ℕ) := (Finset.mem_filter.mp hv).2
      have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
      exact Finset.mem_range.mpr (by omega)
    · intro u _ v _ huv
      have hsub : (u.1 : ℕ) - 1 = (v.1 : ℕ) - 1 := huv
      have hu1 : 1 ≤ (u.1 : ℕ) := u.1.pos
      have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
      have heq : (u.1 : ℕ) = (v.1 : ℕ) := by omega
      exact Subtype.ext (PNat.coe_injective heq)
    · intro i hi
      rw [Finset.mem_range] at hi
      let v : Set.Icc (1 : ℕ+) n :=
        ⟨⟨i + 1, Nat.succ_pos i⟩, one_le,
          le_trans (Subtype.coe_le_coe.mp (Nat.succ_le_of_lt hi))
            (primeJaconianVertex 1 n).2.2⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change (v.1 : ℕ) ≤ ((primeJaconianVertex 1 n).1 : ℕ)
      exact Nat.succ_le_of_lt hi
    · intro v hv
      have hvp : v ≤ primeJaconianVertex 1 n := (Finset.mem_filter.mp hv).2
      rw [finiteJacoGraph_one_outDegree_eq hn2 hvp]
      congr 1
      apply Subtype.ext
      have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
      change (v.1 : ℕ) = ((v.1 : ℕ) - 1) + 1
      omega

/-- Closed Hope-subgraph form of Theorem 3.2 at `a = 1` (`main.tex:198`):
`ε(J_n(1)) = (n - k) * (n - k - 1) / 2 + ∑ i < k, d^+(v_{i + 1})` where `k = Δ(J_n(1))`. -/
theorem theorem_3_2_of_one_eq (n : ℕ+) :
    let k := (underlyingJacoGraph 1 n).maxDegree
    #(underlyingJacoGraph 1 n).edgeFinset =
      ((n : ℕ) - k) * ((n : ℕ) - k - 1) / 2 +
        ∑ i ∈ Finset.range k, infOutDegree 1 ⟨i + 1, Nat.succ_pos i⟩ := by
  intro k
  rw [theorem_3_2_of_one n]
  congr 1
  rcases Nat.lt_or_ge (n : ℕ) 2 with hn1 | hn2
  · have hn_eq : n = 1 := Subtype.ext (by have := n.pos; change (n : ℕ) = 1; omega)
    subst hn_eq
    have hmax : k = 0 := by simp [k]
    have hp1 : ((primeJaconianVertex 1 1).1 : ℕ) = 1 := by
      have h1 := (primeJaconianVertex 1 1).1.pos
      have h2 : ((primeJaconianVertex 1 1).1 : ℕ) ≤ 1 := (primeJaconianVertex 1 1).2.2
      omega
    rw [hopeSubgraph_card_edgeFinset 1 1, hp1, hmax]
    simp
  · dsimp only [k]
    rw [hopeSubgraph_card_edgeFinset 1 n, maxDegree_one_eq_primeJaconianVertex hn2]

/-! ### Corollary 3.3 (Recursive Edge Formula) -/

private lemma edgeFinset_card_succ (a n : ℕ+) :
    #(underlyingJacoGraph a (n + 1)).edgeFinset =
      #(underlyingJacoGraph a n).edgeFinset + infInDegree a (n + 1) := by
  have hsum : ∀ m : ℕ+, #(underlyingJacoGraph a m).edgeFinset =
      ∑ v : Set.Icc (1 : ℕ+) m, infInDegree a v.1 := by
    intro m
    rw [← (finiteJacoGraph_isOrientationOf a m).arcCount_eq_card_edgeFinset,
      ← (finiteJacoGraph a m).sum_inDegree_eq_arcCount]
    exact Finset.sum_congr rfl fun v _ ↦ finiteJacoGraph_inDegree_eq a m v
  rw [hsum (n + 1), hsum n]
  let v_top : Set.Icc (1 : ℕ+) (n + 1) := ⟨n + 1, one_le, le_rfl⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : Set.Icc (1 : ℕ+) (n + 1) ↦
    infInDegree a v.1) (Finset.mem_univ v_top)
  rw [← hsplit, add_comm]
  congr 1
  refine (Finset.sum_bij (fun (v : Set.Icc (1 : ℕ+) n) _ ↦
      (⟨v.1, v.2.1, le_trans v.2.2 (Subtype.coe_le_coe.mp (Nat.le_succ (n : ℕ)))⟩ :
        Set.Icc (1 : ℕ+) (n + 1)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro v _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval : (v.1 : ℕ) = ((n + 1 : ℕ+) : ℕ) := congrArg (fun z ↦ (z.1 : ℕ)) heq
    have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
    change (v.1 : ℕ) = (n : ℕ) + 1 at hval
    omega
  · intro u _ v _ huv
    exact Subtype.ext (congrArg (fun z : Set.Icc (1 : ℕ+) (n + 1) ↦ z.1) huv)
  · intro w hw
    rw [Finset.mem_erase] at hw
    have hne : (w.1 : ℕ) ≠ (n : ℕ) + 1 := fun h ↦ hw.1 (Subtype.ext (Subtype.ext h))
    have hwn : (w.1 : ℕ) ≤ (n : ℕ) := by
      have hle : (w.1 : ℕ) ≤ (n : ℕ) + 1 := w.2.2
      omega
    exact ⟨⟨w.1, w.2.1, hwn⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private lemma jacoSeq_succ_eq_add_one_iff {a n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    jacoSeq a ((n : ℕ) + 1) = jacoSeq a n + 1 ↔
      (a : ℕ) * jacoSeq a n + jacoSeq a (jacoSeq a n) = (n : ℕ) := by
  have hlt := jacoSeq_lt_self (a := a) hn
  have hsat := le_mul_jacoSeq_add (a := a) hn
  constructor
  · intro hsucc
    by_contra hne
    have hmin := jacoSeq_le_of_le_mul_add (a := a) (n := (n : ℕ) + 1) (k := jacoSeq a n)
      (by omega) (by omega) (by omega)
    omega
  · intro heq
    rcases jacoSeq_succ_eq_or_add_one a n with h | h
    · have hsat1 := le_mul_jacoSeq_add (a := a) (n := (n : ℕ) + 1) (by omega)
      rw [h, heq] at hsat1
      omega
    · exact h

private lemma infInDegree_succ_eq_case (a n : ℕ+) :
    ((underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
        (a : ℕ) * ((primeJaconianVertex a n).1 : ℕ) →
      infInDegree a (n + 1) + ((primeJaconianVertex a n).1 : ℕ) = (n : ℕ)) ∧
    ((underlyingJacoGraph a n).degree (primeJaconianVertex a n) ≠
        (a : ℕ) * ((primeJaconianVertex a n).1 : ℕ) →
      infInDegree a (n + 1) + ((primeJaconianVertex a n).1 : ℕ) = (n : ℕ) + 1) := by
  have hp_le : ((primeJaconianVertex a n).1 : ℕ) ≤ (n : ℕ) := (primeJaconianVertex a n).2.2
  rw [infInDegree_eq_sub_jacoSeq]
  have hn1_coe : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
  rw [hn1_coe]
  have hcn1 := jacoSeq_le_self a ((n : ℕ) + 1)
  rcases Nat.lt_or_ge (n : ℕ) 2 with hn1 | hn2
  · have hn_eq : n = 1 := Subtype.ext (by have := n.pos; change (n : ℕ) = 1; omega)
    subst hn_eq
    have hp1 : ((primeJaconianVertex a 1).1 : ℕ) = 1 := by
      have h1 := (primeJaconianVertex a 1).1.pos
      have h2 : ((primeJaconianVertex a 1).1 : ℕ) ≤ 1 := (primeJaconianVertex a 1).2.2
      omega
    have hdeg0 : (underlyingJacoGraph a 1).degree (primeJaconianVertex a 1) = 0 := by
      rw [degree_primeJaconianVertex, (lemma_2_1_complete (a := a) (i := 1) (by omega)).1]
      rfl
    have ha1 : 1 ≤ (a : ℕ) := a.pos
    have hif_false : (underlyingJacoGraph a 1).degree (primeJaconianVertex a 1) ≠
        (a : ℕ) * ((primeJaconianVertex a 1).1 : ℕ) := by
      rw [hdeg0, hp1, mul_one]
      omega
    have hc2 : jacoSeq a 2 = 1 := by
      have hlt := jacoSeq_lt_self (a := a) (n := 2) (by decide)
      have hpos := one_le_jacoSeq (a := a) (n := 2) (by decide)
      omega
    rw [PNat.one_coe] at hcn1 ⊢
    refine ⟨fun h ↦ (hif_false h).elim, fun _ ↦ ?_⟩
    rw [show (1 + 1 : ℕ) = 2 from rfl, hc2, hp1]
  · have hsucc_or := jacoSeq_succ_eq_or_add_one a n
    have hiff := jacoSeq_succ_eq_add_one_iff (a := a) hn2
    rcases primeJaconianVertex_eq_jacoSeq_or_pred a n with hpeq | hppred
    · have hdeg : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
          (n : ℕ) - jacoSeq a (jacoSeq a n) := by
        rw [underlyingJacoGraph_degree_ge_jacoSeq (by omega), hpeq]
      have hcc := (jacoSeq_le_self a (jacoSeq a n)).trans (jacoSeq_le_self a n)
      have hc_le : jacoSeq a n ≤ (n : ℕ) := jacoSeq_le_self a n
      constructor
      · intro hcond
        rw [hdeg, hpeq] at hcond
        have heq : (a : ℕ) * jacoSeq a n + jacoSeq a (jacoSeq a n) = (n : ℕ) := by omega
        have hsucc := hiff.mpr heq
        omega
      · intro hcond
        rw [hdeg, hpeq] at hcond
        have hne : jacoSeq a ((n : ℕ) + 1) ≠ jacoSeq a n + 1 := fun h ↦ by
          have heq := hiff.mp h
          omega
        have hsucc : jacoSeq a ((n : ℕ) + 1) = jacoSeq a n := by omega
        omega
    · have hdeg : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
          (a : ℕ) * ((primeJaconianVertex a n).1 : ℕ) :=
        underlyingJacoGraph_degree_lt_jacoSeq (by omega)
      refine ⟨fun _ ↦ ?_, fun h ↦ (h hdeg).elim⟩
      have hpred := (primeJaconianVertex_eq_pred_iff hn2).mp hppred
      have hc1 : 1 ≤ jacoSeq a n := one_le_jacoSeq n.pos
      have ha1 : 1 ≤ (a : ℕ) := a.pos
      have hmul : (a : ℕ) * jacoSeq a n = (a : ℕ) * (jacoSeq a n - 1) + (a : ℕ) := by
        zify [ha1, hc1]; ring
      have hne : jacoSeq a ((n : ℕ) + 1) ≠ jacoSeq a n + 1 := fun h ↦ by
        have heq := hiff.mp h
        rw [hmul] at heq
        omega
      have hsucc : jacoSeq a ((n : ℕ) + 1) = jacoSeq a n := by omega
      omega

/-- **Corollary 3.3** (`main.tex:200-216`): recursive edge count from `J_n(a)` to `J_{n + 1}(a)`
in terms of `p = primeJaconianVertex a n`, stated in both non-truncating `ℕ` addition form and
subtraction form (`ℕ` when `d(p) = a * p`, and `ℤ` when `d(p) < a * p`). -/
theorem corollary_3_3_edgeFinset_succ (a n : ℕ+) :
    let p := primeJaconianVertex a n
    if (underlyingJacoGraph a n).degree p = (a : ℕ) * (p.1 : ℕ) then
      #(underlyingJacoGraph a (n + 1)).edgeFinset + (p.1 : ℕ) =
        #(underlyingJacoGraph a n).edgeFinset + (n : ℕ) ∧
      #(underlyingJacoGraph a (n + 1)).edgeFinset =
        #(underlyingJacoGraph a n).edgeFinset - (p.1 : ℕ) + (n : ℕ)
    else
      #(underlyingJacoGraph a (n + 1)).edgeFinset + (p.1 : ℕ) =
        #(underlyingJacoGraph a n).edgeFinset + ((n : ℕ) + 1) ∧
      (#(underlyingJacoGraph a (n + 1)).edgeFinset : ℤ) =
        (#(underlyingJacoGraph a n).edgeFinset : ℤ) - (p.1 : ℕ) + ((n : ℕ) + 1) := by
  intro p
  dsimp only [p]
  have hstep := edgeFinset_card_succ a n
  obtain ⟨hpos, hneg⟩ := infInDegree_succ_eq_case a n
  split_ifs with hcond
  · have hc := hpos hcond
    have hdeg_le : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) ≤
        #(underlyingJacoGraph a n).edgeFinset := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card fun e he ↦
        (underlyingJacoGraph a n).mem_edgeFinset.mpr
          ((underlyingJacoGraph a n).mem_incidenceFinset.mp he).1
    have hp_le_mul : ((primeJaconianVertex a n).1 : ℕ) ≤
        (a : ℕ) * ((primeJaconianVertex a n).1 : ℕ) := Nat.le_mul_of_pos_left _ a.pos
    have hp_le_edge : ((primeJaconianVertex a n).1 : ℕ) ≤
        #(underlyingJacoGraph a n).edgeFinset :=
      hp_le_mul.trans (hcond ▸ hdeg_le)
    omega
  · have hc := hneg hcond
    refine ⟨by omega, ?_⟩
    zify at hstep hc
    omega

/-- Integer-valued form of Corollary 3.3 (`main.tex:200-216`) valid for all `a, n : ℕ+`. -/
theorem corollary_3_3_edgeFinset_succ_int (a n : ℕ+) :
    let p := primeJaconianVertex a n
    (#(underlyingJacoGraph a (n + 1)).edgeFinset : ℤ) =
      if (underlyingJacoGraph a n).degree p = (a : ℕ) * (p.1 : ℕ) then
        (#(underlyingJacoGraph a n).edgeFinset : ℤ) - (p.1 : ℕ) + (n : ℕ)
      else
        (#(underlyingJacoGraph a n).edgeFinset : ℤ) - (p.1 : ℕ) + ((n : ℕ) + 1) := by
  intro p
  dsimp only [p]
  have h := corollary_3_3_edgeFinset_succ a n
  dsimp only at h
  by_cases hcond : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
      (a : ℕ) * ((primeJaconianVertex a n).1 : ℕ)
  · simp only [hcond, ↓reduceIte] at h ⊢
    have h1 := h.1
    zify at h1
    linarith
  · simp only [hcond, ↓reduceIte] at h ⊢
    exact h.2

/-! ### Lemma 3.4, Corollary 3.5, and Lemma 3.6 (`a = 1`) -/

/-- **Lemma 3.4(a)** (`main.tex:222`): in `J_∞(1)`, `d^+(v_n) + d^-(v_n) = n` for all `n : ℕ+`. -/
theorem infOutDegree_one_add_infInDegree (n : ℕ+) :
    infOutDegree 1 n + infInDegree 1 n = (n : ℕ) := by
  simpa using infOutDegree_add_infInDegree 1 n

/-- **Lemma 3.4(d)** (`main.tex:225`): in `J_∞(1)`, `d^+(v_n) = c_{1, n}` for all `n : ℕ+`. -/
theorem infOutDegree_one_eq_jacoSeq (n : ℕ+) :
    infOutDegree 1 n = jacoSeq 1 n := by
  simpa using infOutDegree_eq_pred_mul_add_jacoSeq 1 n

/-- **Lemma 3.4** (`main.tex:217-226`): specialization of Lemma 1.1 to `a = 1`. -/
theorem lemma_3_4 (n : ℕ+) :
    infOutDegree 1 n + infInDegree 1 n = (n : ℕ) ∧
    (infInDegree 1 (n + 1) = infInDegree 1 n ∨
      infInDegree 1 (n + 1) = infInDegree 1 n + 1) ∧
    (∀ i j k : ℕ+, (infiniteJacoGraph 1).Adj i k → i < j → j < k →
      (infiniteJacoGraph 1).Adj j k) ∧
    infOutDegree 1 n = jacoSeq 1 n :=
  ⟨infOutDegree_one_add_infInDegree n, infInDegree_succ_eq_or_add_one 1 n,
    fun _ _ _ hik hij hjk ↦ infiniteJacoGraph_adj_between hik hij hjk,
    infOutDegree_one_eq_jacoSeq n⟩

/-- In `J_∞(1)`, `d^+(v_{n + 1}) = n + 1 - d^-(v_{n + 1})`. -/
theorem infOutDegree_one_succ_eq_sub (n : ℕ+) :
    infOutDegree 1 (n + 1) = (n : ℕ) + 1 - infInDegree 1 (n + 1) := by
  have h := infOutDegree_one_add_infInDegree (n + 1)
  change infOutDegree 1 (n + 1) + infInDegree 1 (n + 1) = (n : ℕ) + 1 at h
  omega

/-- **Corollary 3.5** (`main.tex:227-229`): `d^+(v_{n + 1}) ∈ {n - d^-(v_n), n - d^-(v_n) + 1}`
and `c_{1, n + 1} ∈ {c_{1, n}, c_{1, n} + 1}` for all `n : ℕ+`. -/
theorem corollary_3_5 (n : ℕ+) :
    (infOutDegree 1 (n + 1) = (n : ℕ) - infInDegree 1 n ∨
      infOutDegree 1 (n + 1) = (n : ℕ) - infInDegree 1 n + 1) ∧
    (jacoSeq 1 ((n : ℕ) + 1) = jacoSeq 1 n ∨
      jacoSeq 1 ((n : ℕ) + 1) = jacoSeq 1 n + 1) := by
  have hsub := infOutDegree_one_succ_eq_sub n
  have hstep := infInDegree_succ_eq_or_add_one 1 n
  have hle := infInDegree_le_pred 1 n
  refine ⟨?_, jacoSeq_succ_eq_or_add_one 1 n⟩
  rcases hstep with h | h <;> omega

/-- **Corollary 3.5 (sequence part)** (`main.tex:228-229`):
`c_{1, m + 1} ∈ {c_{1, m}, c_{1, m} + 1}` for all `m : ℕ`. -/
theorem corollary_3_5_jacoSeq (m : ℕ) :
    jacoSeq 1 (m + 1) = jacoSeq 1 m ∨ jacoSeq 1 (m + 1) = jacoSeq 1 m + 1 :=
  jacoSeq_succ_eq_or_add_one 1 m

/-- **Lemma 3.6 (repaired, `jacoSeq` form)** (`main.tex:230-235`): for all `i : ℕ+`,
`c_{1, i + c_{1, i}} = i` and `c_{1, i + c_{1, i - 1}} = i`. -/
theorem lemma_3_6_repaired_jacoSeq (i : ℕ+) :
    jacoSeq 1 ((i : ℕ) + jacoSeq 1 i) = (i : ℕ) ∧
      jacoSeq 1 ((i : ℕ) + jacoSeq 1 ((i : ℕ) - 1)) = (i : ℕ) := by
  have h1 : jacoSeq 1 ((i : ℕ) + jacoSeq 1 i) = (i : ℕ) := by
    simpa using jacoSeq_mul_add_jacoSeq_sub 1 i (b := 0) (by decide)
  refine ⟨h1, ?_⟩
  rcases Nat.lt_or_ge (i : ℕ) 2 with hi1 | hi2
  · have hi_eq : (i : ℕ) = 1 := by have := i.pos; omega
    simp [hi_eq]
  · set ℓ : ℕ := (i : ℕ) + jacoSeq 1 ((i : ℕ) - 1) with hℓ_def
    have hc_pos : 1 ≤ jacoSeq 1 ((i : ℕ) - 1) := one_le_jacoSeq (by omega)
    have hℓ_gt : (i : ℕ) < ℓ := by omega
    have hmono : jacoSeq 1 ((i : ℕ) - 1) ≤ jacoSeq 1 i := jacoSeq_mono 1 (by omega)
    have hle : jacoSeq 1 ℓ ≤ (i : ℕ) := by
      have hℓ_le : ℓ ≤ (i : ℕ) + jacoSeq 1 i := by omega
      exact (jacoSeq_mono 1 hℓ_le).trans_eq h1
    have hge : (i : ℕ) ≤ jacoSeq 1 ℓ := by
      by_contra hlt
      have hpred : jacoSeq 1 ℓ ≤ (i : ℕ) - 1 := by omega
      have hsat := le_mul_jacoSeq_add (a := 1) (n := ℓ) (by omega)
      rw [PNat.one_coe, one_mul] at hsat
      have hmono2 : jacoSeq 1 (jacoSeq 1 ℓ) ≤ jacoSeq 1 ((i : ℕ) - 1) := jacoSeq_mono 1 hpred
      omega
    exact le_antisymm hle hge

/-- **Lemma 3.6 (repaired, `infOutDegree` form)** (`main.tex:230-235`): for `2 ≤ i`,
`d^+(v_{i + d^+(v_i)}) = i` and `d^+(v_{i + d^+(v_{i - 1})}) = i`. -/
theorem lemma_3_6_repaired (i : ℕ+) (hi : 2 ≤ (i : ℕ)) :
    infOutDegree 1 ⟨(i : ℕ) + infOutDegree 1 i, Nat.add_pos_left i.pos _⟩ = (i : ℕ) ∧
      infOutDegree 1
        ⟨(i : ℕ) + infOutDegree 1 ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi⟩,
          Nat.add_pos_left i.pos _⟩ = (i : ℕ) := by
  obtain ⟨h1, h2⟩ := lemma_3_6_repaired_jacoSeq i
  let iPred : ℕ+ := ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi⟩
  have hiPred : infOutDegree 1 iPred = jacoSeq 1 ((i : ℕ) - 1) :=
    infOutDegree_one_eq_jacoSeq iPred
  refine ⟨?_, ?_⟩
  · calc
      infOutDegree 1 ⟨(i : ℕ) + infOutDegree 1 i, Nat.add_pos_left i.pos _⟩
        = infOutDegree 1 ⟨(i : ℕ) + jacoSeq 1 i, Nat.add_pos_left i.pos _⟩ := by
          congr 1
          exact Subtype.ext (congrArg ((i : ℕ) + ·) (infOutDegree_one_eq_jacoSeq i))
      _ = jacoSeq 1 ((i : ℕ) + jacoSeq 1 i) := infOutDegree_one_eq_jacoSeq _
      _ = (i : ℕ) := h1
  · calc
      infOutDegree 1
          ⟨(i : ℕ) + infOutDegree 1 iPred, Nat.add_pos_left i.pos _⟩
        = infOutDegree 1 ⟨(i : ℕ) + jacoSeq 1 ((i : ℕ) - 1), Nat.add_pos_left i.pos _⟩ := by
          congr 1
          exact Subtype.ext (congrArg ((i : ℕ) + ·) hiPred)
      _ = jacoSeq 1 ((i : ℕ) + jacoSeq 1 ((i : ℕ) - 1)) := infOutDegree_one_eq_jacoSeq _
      _ = (i : ℕ) := h2

/-! ### Theorem 3.7 (Bettina's Theorem) -/

private lemma sum_fib_add_sum_fib_pred :
    ∀ {l : List ℕ}, l.IsZeckendorfRep →
      (l.map Nat.fib).sum + (l.map fun i ↦ Nat.fib (i - 1)).sum =
        (l.map fun i ↦ Nat.fib (i + 1)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ha2 : 2 ≤ a := hl.two_le_of_mem List.mem_cons_self
    have hfib : Nat.fib a + Nat.fib (a - 1) = Nat.fib (a + 1) := by
      rw [add_comm, ← Nat.fib_add_one (by omega)]
    have iht := sum_fib_add_sum_fib_pred hl.of_cons
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma add_sum_map_fib_pred_eq_fibSuccShift (k : ℕ) :
    k + (k.zeckendorf.map fun i ↦ Nat.fib (i - 1)).sum = Nat.fibSuccShift k := by
  rw [Nat.fibSuccShift_def]
  conv_lhs => lhs; rw [← Nat.sum_zeckendorf_fib k]
  exact sum_fib_add_sum_fib_pred (Nat.isZeckendorfRep_zeckendorf k)

private lemma isZeckendorfRep_append_two_of_two_mem :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → 2 ∈ l →
      ∃ t : List ℕ, l = t ++ [2] ∧ t.IsZeckendorfRep ∧ 2 ∉ t
  | [], _, h2 => by simp at h2
  | a :: t, hl, h2 => by
    have hcons := List.isZeckendorfRep_cons_iff.mp hl
    cases t with
    | nil =>
      simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨[], rfl, List.IsZeckendorfRep_nil, by simp⟩
    | cons b t' =>
      have hb2 : 2 ≤ b := hcons.2.2.two_le_of_mem List.mem_cons_self
      have hba : b + 2 ≤ a := hcons.2.1 b (by simp)
      have ha4 : 4 ≤ a := by omega
      have h2t : 2 ∈ b :: t' := (List.mem_cons.mp h2).resolve_left (by omega)
      obtain ⟨u, hu_eq, hu_rep, hu_not2⟩ :=
        isZeckendorfRep_append_two_of_two_mem hcons.2.2 h2t
      refine ⟨a :: u, by simp [hu_eq], List.isZeckendorfRep_cons_iff.mpr ⟨by omega, ?_, hu_rep⟩,
        by simp [hu_not2]; omega⟩
      cases u with
      | nil => simp
      | cons c u' =>
        have hbc : b = c := by
          have h := congrArg List.head? hu_eq
          simp only [List.head?_cons, List.head?_append, Option.some_or, Option.some.injEq] at h
          exact h
        simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
        omega

/-- **Theorem 3.7 (Bettina's Theorem, `jacoSeq` form)** (`main.tex:236-245`): for every `n : ℕ`,
`c_{1, n} = ∑_{k ∈ n.zeckendorf} F_{k - 1}`. -/
theorem bettina_theorem_jacoSeq (n : ℕ) :
    jacoSeq 1 n = (n.zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        have hz1 : (1 : ℕ).zeckendorf = [2] := by
          simpa using Nat.zeckendorf_fib (k := 2) (by decide)
        rw [hz1]
        simp
    · by_cases h2 : 2 ∈ n.zeckendorf
      · obtain ⟨t, ht_eq, ht_rep, ht_not2⟩ :=
          isZeckendorfRep_append_two_of_two_mem (Nat.isZeckendorfRep_zeckendorf n) h2
        have hn_sub : n - 1 = (t.map Nat.fib).sum := by
          have hsum := Nat.sum_zeckendorf_fib n
          rw [ht_eq, List.map_append, List.sum_append] at hsum
          simp at hsum
          omega
        have hzn1 : (n - 1).zeckendorf = t := by
          rw [hn_sub, Nat.zeckendorf_sum_fib ht_rep]
        have hnot2_n1 : 2 ∉ (n - 1).zeckendorf := hzn1 ▸ ht_not2
        obtain ⟨k, hk⟩ := Nat.mem_range_fibSuccShift_iff.mpr hnot2_n1
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, Nat.fibSuccShift_zero] at hk
          omega
        have hk_lt : k < n := (Nat.lt_fibSuccShift hk_pos).trans_le (by rw [hk]; omega)
        have ihn1 := ih (n - 1) (by omega)
        have hz_n1 : (n - 1).zeckendorf = k.zeckendorf.map (· + 1) :=
          hk ▸ Nat.zeckendorf_fibSuccShift k
        have hj_n1 : jacoSeq 1 (n - 1) = k := by
          rw [ihn1, hz_n1, List.map_map]
          simp [Function.comp_def]
        have ihk := ih k hk_lt
        have hsum_k : k + jacoSeq 1 k = n - 1 := by
          rw [ihk, add_sum_map_fib_pred_eq_fibSuccShift, hk]
        have hstep := jacoSeq_succ_eq_or_add_one 1 (n - 1)
        rw [Nat.sub_add_cancel (by omega), hj_n1] at hstep
        have hsat := le_mul_jacoSeq_add (a := 1) hn2
        rw [PNat.one_coe, one_mul] at hsat
        have hj_n : jacoSeq 1 n = k + 1 := by
          rcases hstep with h | h
          · rw [h, hsum_k] at hsat
            omega
          · exact h
        rw [hj_n, ht_eq, List.map_append, List.sum_append, ← hzn1, ← ihn1, hj_n1]
        simp
      · obtain ⟨k, hk⟩ := Nat.mem_range_fibSuccShift_iff.mpr h2
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, Nat.fibSuccShift_zero] at hk
          omega
        have hk_lt : k < n := hk ▸ Nat.lt_fibSuccShift hk_pos
        have hzn : n.zeckendorf = k.zeckendorf.map (· + 1) := hk ▸ Nat.zeckendorf_fibSuccShift k
        have hrhs : (n.zeckendorf.map fun j ↦ Nat.fib (j - 1)).sum = k := by
          rw [hzn, List.map_map]
          simp [Function.comp_def]
        have ihk := ih k hk_lt
        have hsum_k : k + jacoSeq 1 k = n := by
          rw [ihk, add_sum_map_fib_pred_eq_fibSuccShift, hk]
        have hlem := (lemma_3_6_repaired_jacoSeq ⟨k, hk_pos⟩).1
        change jacoSeq 1 (k + jacoSeq 1 k) = k at hlem
        rw [hsum_k] at hlem
        exact hlem.trans hrhs.symm

/-- **Theorem 3.7 (Bettina's Theorem)** (`main.tex:236-245`): for every `n : ℕ+`,
`d^+(v_n) = ∑_{k ∈ n.zeckendorf} F_{k - 1}` in `J_∞(1)`. -/
theorem bettina_theorem (n : ℕ+) :
    infOutDegree 1 n = ((n : ℕ).zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum := by
  rw [infOutDegree_one_eq_jacoSeq, bettina_theorem_jacoSeq]

/-- On Fibonacci numbers `F_k` (`2 ≤ k`), Bettina's theorem specializes to
`c_{1, F_k} = F_{k - 1}` (note `F_1 = 1` gives `c_{1, 1} = 1 ≠ F_0 = 0`). -/
theorem jacoSeq_one_fib {k : ℕ} (hk : 2 ≤ k) :
    jacoSeq 1 (Nat.fib k) = Nat.fib (k - 1) := by
  rw [bettina_theorem_jacoSeq, Nat.zeckendorf_fib hk]
  simp

end Papers.arxiv_1404_1714
