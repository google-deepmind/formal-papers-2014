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

public import Papers.arxiv_1404_1714.InfiniteGraph

/-!
# Finite Jaco Graphs `J_n(a)`, Jaconian Vertices, and Hope Subgraphs

This module formalizes Section 2 of the paper on finite Jaco graphs `J_n(a)` (`a, n : ℕ+`),
establishing their orientation structure, vertex degree formulas, monotonicity on either side of
`c_{a, n}`, Properties 1–4, Jaconian vertex characterizations, completeness of the Hope subgraph,
and Lemmas 2.1, 2.2 (repaired), 2.3, and Theorem 2.4.

## Main declarations

* `Papers.arxiv_1404_1714.finiteJacoGraph_isOriented`, `finiteJacoGraph_isOrientationOf`,
  `finiteJacoGraph_inDegree_eq`, `finiteJacoGraph_outDegree_eq`,
  `underlyingJacoGraph_degree_eq`: orientation and finite degree formulas for `J_n(a)`.
* `Papers.arxiv_1404_1714.underlyingJacoGraph_degree_le_mul`,
  `underlyingJacoGraph_degree_lt_jacoSeq`, `underlyingJacoGraph_degree_ge_jacoSeq`,
  `underlyingJacoGraph_degree_strictMono_lt_jacoSeq`,
  `underlyingJacoGraph_degree_antitone_ge_jacoSeq`: piecewise degree formulas and monotonicity.
* `Papers.arxiv_1404_1714.jacoSeqVertex_mem_jaconianVertices`,
  `primeJaconianVertex_eq_jacoSeq_or_pred`, `primeJaconianVertex_eq_pred_iff`,
  `hopeSubgraph_eq_top`: Jaconian vertex characterizations and completeness of `ℍ(J_n(a))`.
* `Papers.arxiv_1404_1714.property_1_degree_mul_prefix`, `property_2_maxDegree_mono`,
  `property_3_minDegree_le`, `property_4_inDegree_eq_degree_sub`: Section 2 Properties 1–4.
* `Papers.arxiv_1404_1714.underlyingJacoGraph_eq_top_of_le_add_one`, `lemma_2_1_complete`,
  `lemma_2_2_repaired`, `lemma_2_3_degree_diff_le`,
  `theorem_2_4_smallest_maxDegree_mul_succ`: Lemmas 2.1–2.3 and Theorem 2.4.

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Section 2, Definitions 2.1–2.4 (`main.tex:130-143`): `finiteJacoGraph_isOrientationOf`,
    `underlyingJacoGraph_degree_eq`, `jacoSeqVertex_mem_jaconianVertices`, `hopeSubgraph_eq_top`.
  * Section 2, Properties 1–4 (`main.tex:145-148`): `property_1_degree_mul_prefix`,
    `property_2_maxDegree_mono`, `property_3_minDegree_le`, `property_4_inDegree_eq_degree_sub`.
  * Section 2, Lemma 2.1 (`main.tex:149-154`): `underlyingJacoGraph_eq_top_of_le_add_one`,
    `lemma_2_1_complete`.
  * Section 2, Lemma 2.2 (`main.tex:155-157`): `lemma_2_2_repaired`.
  * Section 2, Lemma 2.3 (`main.tex:161-163`): `lemma_2_3_degree_diff_le`.
  * Section 2, Theorem 2.4 (`main.tex:169-179`): `theorem_2_4_smallest_maxDegree_mul_succ`.

## Implementation notes

* Lemma 2.2 (`main.tex:155-157`) does not hold literally at `a = 1, n = 4`: `v_3` is the smallest
  vertex with an arc to `v_4`, whereas `jaconianVertices 1 4 = {v_2, v_3}` and the prime Jaconian
  vertex is `v_2`. `lemma_2_2_repaired` establishes `(i.1 : ℕ) = jacoSeq a n`,
  `i ∈ jaconianVertices a n`, and
  `primeJaconianVertex a n = i ∨ (primeJaconianVertex a n).1 + 1 = i.1`.
  See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

private lemma add_infOutDegree_eq_mul_add_jacoSeq (a i : ℕ+) :
    (i : ℕ) + infOutDegree a i = (a : ℕ) * (i : ℕ) + jacoSeq a i := by
  rw [infOutDegree_eq_pred_mul_add_jacoSeq]
  have ha : 1 ≤ (a : ℕ) := a.pos
  zify [ha]
  ring

private lemma jacoSeq_eq_one_of_le_add_one {a : ℕ+} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ (a : ℕ) + 1) : jacoSeq a i = 1 := by
  rcases eq_or_lt_of_le hi1 with rfl | hi_gt
  · exact jacoSeq_one a
  · refine le_antisymm ?_ (one_le_jacoSeq hi1)
    refine jacoSeq_le_of_le_mul_add hi_gt hi_gt ?_
    rw [jacoSeq_one, mul_one]
    exact hi2

private lemma jacoSeq_add_two_eq_two (a : ℕ+) : jacoSeq a ((a : ℕ) + 2) = 2 := by
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hle : jacoSeq a ((a : ℕ) + 2) ≤ 2 := by
    refine jacoSeq_le_of_le_mul_add (by omega) (by omega) ?_
    have hc2 : jacoSeq a 2 = 1 := jacoSeq_eq_one_of_le_add_one (by omega) (by omega)
    rw [hc2]
    omega
  have hge : 2 ≤ jacoSeq a ((a : ℕ) + 2) := by
    by_contra hlt
    have hc1 : jacoSeq a ((a : ℕ) + 2) = 1 := by
      have hpos := one_le_jacoSeq (a := a) (n := (a : ℕ) + 2) (by omega)
      omega
    have hsat := le_mul_jacoSeq_add (a := a) (n := (a : ℕ) + 2) (by omega)
    rw [hc1, jacoSeq_one, mul_one] at hsat
    omega
  exact le_antisymm hle hge

/-! ### Orientation and Finite Degree Formulas for `J_n(a)` -/

/-- The finite Jaco digraph `J_n(a)` is oriented (asymmetric). -/
theorem finiteJacoGraph_isOriented (a n : ℕ+) : (finiteJacoGraph a n).IsOriented := by
  rw [finiteJacoGraph_def]
  exact (infiniteJacoGraph_isOriented a).induce _

/-- `finiteJacoGraph a n` is a digraph orientation of `underlyingJacoGraph a n`. -/
theorem finiteJacoGraph_isOrientationOf (a n : ℕ+) :
    (finiteJacoGraph a n).IsOrientationOf (underlyingJacoGraph a n) := by
  rw [Digraph.isOrientationOf_iff, underlyingJacoGraph_def]
  exact ⟨finiteJacoGraph_isOriented a n, rfl⟩

/-- The in-degree of `v` in `J_n(a)` equals its infinite in-degree `d^-(v)` in `J_∞(a)`. -/
theorem finiteJacoGraph_inDegree_eq (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    (finiteJacoGraph a n).inDegree v = infInDegree a v.1 := by
  rw [Digraph.inDegree_eq_ncard, infInDegree_def,
    ← Set.ncard_image_of_injective ((finiteJacoGraph a n).inNeighborSet v) Subtype.val_injective]
  congr 1
  ext k
  simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff, finiteJacoGraph_adj_iff,
    mem_infInNeighborSet_iff, Subtype.exists]
  constructor
  · rintro ⟨x, _, hxk, rfl⟩
    exact hxk
  · intro hk
    have hlt : k < v.1 := by
      rw [infiniteJacoGraph_adj_iff] at hk
      exact hk.1
    exact ⟨k, ⟨one_le, le_trans (le_of_lt hlt) v.2.2⟩, hk, rfl⟩

/-- The out-degree of `v` in `J_n(a)` is `min (d^+(v)) (n - v)`. -/
theorem finiteJacoGraph_outDegree_eq (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    (finiteJacoGraph a n).outDegree v = min (infOutDegree a v.1) ((n : ℕ) - (v.1 : ℕ)) := by
  let f : Set.Icc (1 : ℕ+) n → ℕ := fun w ↦ (w.1 : ℕ)
  have hf : Function.Injective f := PNat.coe_injective.comp Subtype.val_injective
  rw [Digraph.outDegree_eq_ncard,
    ← Set.ncard_image_of_injective ((finiteJacoGraph a n).outNeighborSet v) hf]
  have himg : f '' ((finiteJacoGraph a n).outNeighborSet v) =
      (Finset.Ioc (v.1 : ℕ) (min ((v.1 : ℕ) + infOutDegree a v.1) (n : ℕ)) : Set ℕ) := by
    ext k
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, finiteJacoGraph_adj_iff,
      infiniteJacoGraph_adj_iff_le_add_infOutDegree, Finset.mem_coe, Finset.mem_Ioc, f]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hwn : (w.1 : ℕ) ≤ (n : ℕ) := w.2.2
      exact ⟨hw1, le_min hw2 hwn⟩
    · rintro ⟨hk1, hk2⟩
      have hk_pos : 0 < k := lt_trans v.1.pos hk1
      have hkn : (⟨k, hk_pos⟩ : ℕ+) ≤ n := Subtype.coe_le_coe.mp (le_trans hk2 (min_le_right _ _))
      refine ⟨⟨⟨k, hk_pos⟩, one_le, hkn⟩, ⟨hk1, ?_⟩, rfl⟩
      exact le_trans hk2 (min_le_left _ _)
  rw [himg, Set.ncard_coe_finset, Nat.card_Ioc]
  have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
  omega

/-- Degree formula in the underlying simple graph of `J_n(a)`:
`d(v) = d^-(v) + min (d^+(v)) (n - v)`. -/
theorem underlyingJacoGraph_degree_eq (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    (underlyingJacoGraph a n).degree v =
      infInDegree a v.1 + min (infOutDegree a v.1) ((n : ℕ) - (v.1 : ℕ)) := by
  rw [← (finiteJacoGraph_isOrientationOf a n).outDegree_add_inDegree v,
    finiteJacoGraph_outDegree_eq, finiteJacoGraph_inDegree_eq, add_comm]

/-- Degree upper bound `d(v) ≤ a * v` in the underlying simple graph of `J_n(a)`. -/
theorem underlyingJacoGraph_degree_le_mul (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    (underlyingJacoGraph a n).degree v ≤ (a : ℕ) * (v.1 : ℕ) := by
  rw [underlyingJacoGraph_degree_eq]
  have hmin : min (infOutDegree a v.1) ((n : ℕ) - (v.1 : ℕ)) ≤ infOutDegree a v.1 :=
    min_le_left _ _
  have hsum := infOutDegree_add_infInDegree a v.1
  omega

/-- For vertices `v` with `v < c_{a, n}`, the degree in `J_n(a)` attains `a * v`. -/
theorem underlyingJacoGraph_degree_lt_jacoSeq {a n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (hv : (v.1 : ℕ) < jacoSeq a n) :
    (underlyingJacoGraph a n).degree v = (a : ℕ) * (v.1 : ℕ) := by
  have hn2 : 2 ≤ (n : ℕ) := by
    have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
    have hcn := jacoSeq_le_self a n
    omega
  have hlt_n : (a : ℕ) * (v.1 : ℕ) + jacoSeq a v.1 < (n : ℕ) := by
    by_contra hle
    have hvn : (v.1 : ℕ) < (n : ℕ) := lt_of_lt_of_le hv (jacoSeq_le_self a n)
    have hcn := jacoSeq_le_of_le_mul_add (a := a) hn2 hvn (by omega)
    omega
  have hout_le : infOutDegree a v.1 ≤ (n : ℕ) - (v.1 : ℕ) := by
    have h := add_infOutDegree_eq_mul_add_jacoSeq a v.1
    omega
  rw [underlyingJacoGraph_degree_eq, min_eq_left hout_le, add_comm, infOutDegree_add_infInDegree]

/-- For vertices `v` with `c_{a, n} ≤ v`, the degree in `J_n(a)` equals `n - c_{a, v}`. -/
theorem underlyingJacoGraph_degree_ge_jacoSeq {a n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (hv : jacoSeq a n ≤ (v.1 : ℕ)) :
    (underlyingJacoGraph a n).degree v = (n : ℕ) - jacoSeq a v.1 := by
  have hle_out : (n : ℕ) - (v.1 : ℕ) ≤ infOutDegree a v.1 := by
    have hn_le : (n : ℕ) ≤ (a : ℕ) * (v.1 : ℕ) + jacoSeq a v.1 := by
      rcases Nat.lt_or_ge (n : ℕ) 2 with hn1 | hn2
      · have hmul : 1 ≤ (a : ℕ) * (v.1 : ℕ) := Nat.mul_pos a.pos v.1.pos
        omega
      · exact (le_mul_jacoSeq_add (a := a) hn2).trans ((mul_add_jacoSeq_strictMono a).monotone hv)
    have h := add_infOutDegree_eq_mul_add_jacoSeq a v.1
    omega
  rw [underlyingJacoGraph_degree_eq, min_eq_right hle_out, infInDegree_eq_sub_jacoSeq]
  have hc : jacoSeq a v.1 ≤ (v.1 : ℕ) := jacoSeq_le_self a v.1
  have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
  omega

/-- Degrees in `J_n(a)` are strictly increasing on vertices strictly preceding `c_{a, n}`. -/
theorem underlyingJacoGraph_degree_strictMono_lt_jacoSeq (a n : ℕ+) :
    StrictMonoOn (fun v ↦ (underlyingJacoGraph a n).degree v)
      {v : Set.Icc (1 : ℕ+) n | (v.1 : ℕ) < jacoSeq a n} := by
  intro u hu v hv huv
  dsimp only
  rw [underlyingJacoGraph_degree_lt_jacoSeq hu, underlyingJacoGraph_degree_lt_jacoSeq hv]
  exact Nat.mul_lt_mul_of_pos_left huv a.pos

/-- Degrees in `J_n(a)` are nonincreasing on vertices at or beyond `c_{a, n}`. -/
theorem underlyingJacoGraph_degree_antitone_ge_jacoSeq (a n : ℕ+) :
    AntitoneOn (fun v ↦ (underlyingJacoGraph a n).degree v)
      {v : Set.Icc (1 : ℕ+) n | jacoSeq a n ≤ (v.1 : ℕ)} := by
  intro u hu v hv huv
  dsimp only
  rw [underlyingJacoGraph_degree_ge_jacoSeq hu, underlyingJacoGraph_degree_ge_jacoSeq hv]
  exact Nat.sub_le_sub_left (jacoSeq_mono a huv) (n : ℕ)

/-! ### Jaconian Vertices and Completeness of the Hope Subgraph -/

private lemma degree_le_degree_jacoSeqVertex (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    (underlyingJacoGraph a n).degree v ≤
      (underlyingJacoGraph a n).degree
        ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le,
          Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩ := by
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le, Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩
  rcases le_or_gt (jacoSeq a n) (v.1 : ℕ) with hv | hv
  · exact underlyingJacoGraph_degree_antitone_ge_jacoSeq a n
      (show jacoSeq a n ≤ (c_vtx.1 : ℕ) from le_rfl) hv hv
  · have hn2 : 2 ≤ (n : ℕ) := by
      have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
      have hcn := jacoSeq_le_self a n
      omega
    have hc_lt := jacoSeq_lt_self (a := a) hn2
    have hnot : ¬ (n : ℕ) ≤ (a : ℕ) * (jacoSeq a n - 1) + jacoSeq a (jacoSeq a n - 1) := by
      intro hsat
      have hmin := jacoSeq_le_of_le_mul_add hn2 (by omega) hsat
      have hv1 : 1 ≤ (v.1 : ℕ) := v.1.pos
      omega
    have hstep := jacoSeq_succ_eq_or_add_one a (jacoSeq a n - 1)
    have hc_pos := one_le_jacoSeq (a := a) n.pos
    have hsucc : jacoSeq a n - 1 + 1 = jacoSeq a n := by omega
    rw [hsucc] at hstep
    rw [underlyingJacoGraph_degree_lt_jacoSeq hv,
      underlyingJacoGraph_degree_ge_jacoSeq (v := c_vtx) (by simp [c_vtx])]
    have hc_c := jacoSeq_le_self a (jacoSeq a n)
    have hmul : (a : ℕ) * (v.1 : ℕ) ≤ (a : ℕ) * (jacoSeq a n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    change (a : ℕ) * (v.1 : ℕ) ≤ (n : ℕ) - jacoSeq a (jacoSeq a n)
    omega

/-- Vertex `v_{c_{a, n}}` always attains the maximum degree `Δ(J_n(a))`, so it lies in
`jaconianVertices a n`. -/
theorem jacoSeqVertex_mem_jaconianVertices (a n : ℕ+) :
    (⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le,
      Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩ : Set.Icc (1 : ℕ+) n) ∈
      jaconianVertices a n := by
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le, Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩
  rw [mem_jaconianVertices_iff]
  exact le_antisymm ((underlyingJacoGraph a n).degree_le_maxDegree c_vtx)
    ((underlyingJacoGraph a n).maxDegree_le_of_forall_degree_le _
      (degree_le_degree_jacoSeqVertex a n))

/-- The prime Jaconian vertex of `J_n(a)` is either `v_{c_{a, n}}` or `v_{c_{a, n} - 1}`. -/
theorem primeJaconianVertex_eq_jacoSeq_or_pred (a n : ℕ+) :
    ((primeJaconianVertex a n).1 : ℕ) = jacoSeq a n ∨
      ((primeJaconianVertex a n).1 : ℕ) + 1 = jacoSeq a n := by
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le, Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩
  have hle : primeJaconianVertex a n ≤ c_vtx :=
    primeJaconianVertex_le (jacoSeqVertex_mem_jaconianVertices a n)
  have hle_nat : ((primeJaconianVertex a n).1 : ℕ) ≤ jacoSeq a n := hle
  rcases eq_or_lt_of_le hle_nat with heq | hlt
  · exact .inl heq
  · right
    by_contra hne
    have hp_succ_lt : ((primeJaconianVertex a n).1 : ℕ) + 1 < jacoSeq a n := by omega
    have hcn := jacoSeq_le_self a n
    let p_succ : Set.Icc (1 : ℕ+) n :=
      ⟨(primeJaconianVertex a n).1 + 1, one_le, Subtype.coe_le_coe.mp (by
        change ((primeJaconianVertex a n).1 : ℕ) + 1 ≤ (n : ℕ); omega)⟩
    have hdeg_lt : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) <
        (underlyingJacoGraph a n).degree p_succ :=
      underlyingJacoGraph_degree_strictMono_lt_jacoSeq a n hlt hp_succ_lt
        (Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mp
          (Nat.lt_succ_self ((primeJaconianVertex a n).1 : ℕ))))
    have hmax := degree_primeJaconianVertex a n
    have hbd := (underlyingJacoGraph a n).degree_le_maxDegree p_succ
    omega

/-- For `2 ≤ n`, the prime Jaconian vertex is `v_{c_{a, n} - 1}` if and only if
`a * (c_{a, n} - 1) + c_{a, c_{a, n}} = n`. -/
theorem primeJaconianVertex_eq_pred_iff {a n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    ((primeJaconianVertex a n).1 : ℕ) + 1 = jacoSeq a n ↔
      (a : ℕ) * (jacoSeq a n - 1) + jacoSeq a (jacoSeq a n) = (n : ℕ) := by
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le, Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩
  have hmax_c : (underlyingJacoGraph a n).maxDegree = (n : ℕ) - jacoSeq a (jacoSeq a n) := by
    rw [← (mem_jaconianVertices_iff a n c_vtx).mp (jacoSeqVertex_mem_jaconianVertices a n),
      underlyingJacoGraph_degree_ge_jacoSeq (v := c_vtx) (by simp [c_vtx])]
    rfl
  have hc_le : jacoSeq a (jacoSeq a n) ≤ (n : ℕ) :=
    (jacoSeq_le_self a (jacoSeq a n)).trans (jacoSeq_le_self a n)
  constructor
  · intro hpred
    have hlt : ((primeJaconianVertex a n).1 : ℕ) < jacoSeq a n := by omega
    have hdeg_p := underlyingJacoGraph_degree_lt_jacoSeq hlt
    rw [degree_primeJaconianVertex, hmax_c] at hdeg_p
    have hp_sub : ((primeJaconianVertex a n).1 : ℕ) = jacoSeq a n - 1 := by omega
    rw [hp_sub] at hdeg_p
    omega
  · intro heq
    have hc2 : 2 ≤ jacoSeq a n := by
      have hc1 := one_le_jacoSeq (a := a) n.pos
      by_contra hlt
      have h1 : jacoSeq a n = 1 := by omega
      rw [h1] at heq
      simp at heq
      omega
    have hcn := jacoSeq_le_self a n
    let v_pred : Set.Icc (1 : ℕ+) n :=
      ⟨⟨jacoSeq a n - 1, by omega⟩, one_le,
        Subtype.coe_le_coe.mp (show jacoSeq a n - 1 ≤ (n : ℕ) by omega)⟩
    have hv_val : (v_pred.1 : ℕ) = jacoSeq a n - 1 := rfl
    have hv_mem : v_pred ∈ jaconianVertices a n := by
      rw [mem_jaconianVertices_iff,
        underlyingJacoGraph_degree_lt_jacoSeq (v := v_pred) (by rw [hv_val]; omega),
        hmax_c, hv_val]
      omega
    have hle : ((primeJaconianVertex a n).1 : ℕ) ≤ jacoSeq a n - 1 :=
      primeJaconianVertex_le hv_mem
    rcases primeJaconianVertex_eq_jacoSeq_or_pred a n with hp | hp
    · omega
    · exact hp

/-- The Hope subgraph `ℍ(J_n(a))` is complete for all `a, n : ℕ+`. -/
theorem hopeSubgraph_eq_top (a n : ℕ+) : hopeSubgraph a n = ⊤ := by
  ext u v
  simp only [hopeSubgraph_adj_iff, SimpleGraph.top_adj, ne_eq]
  refine ⟨fun huv h ↦ huv.ne (congrArg Subtype.val h), fun hne ↦ ?_⟩
  have hne_nat : (u.1.1 : ℕ) ≠ (v.1.1 : ℕ) :=
    fun h ↦ hne (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hadj_lt : ∀ x y : {w : Set.Icc (1 : ℕ+) n // primeJaconianVertex a n < w},
      (x.1.1 : ℕ) < (y.1.1 : ℕ) → (underlyingJacoGraph a n).Adj x.1 y.1 := by
    intro x y hxy
    have hpx : ((primeJaconianVertex a n).1 : ℕ) < (x.1.1 : ℕ) := x.2
    have hcx : jacoSeq a n ≤ (x.1.1 : ℕ) := by
      rcases primeJaconianVertex_eq_jacoSeq_or_pred a n with hp | hp <;> omega
    have hn2 : 2 ≤ (n : ℕ) := by
      have hp1 : 1 ≤ ((primeJaconianVertex a n).1 : ℕ) := (primeJaconianVertex a n).1.pos
      have hxn : (x.1.1 : ℕ) ≤ (n : ℕ) := x.1.2.2
      omega
    have hreach : (n : ℕ) ≤ (x.1.1 : ℕ) + infOutDegree a x.1.1 := by
      rw [add_infOutDegree_eq_mul_add_jacoSeq]
      exact (le_mul_jacoSeq_add hn2).trans ((mul_add_jacoSeq_strictMono a).monotone hcx)
    rw [underlyingJacoGraph_adj_iff]
    refine ⟨fun h ↦ hxy.ne (congrArg (fun z ↦ (z.1 : ℕ)) h), .inl ?_⟩
    rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree]
    exact ⟨hxy, le_trans y.1.2.2 hreach⟩
  rcases lt_or_gt_of_ne hne_nat with hlt | hlt
  · exact hadj_lt u v hlt
  · exact (hadj_lt v u hlt).symm

/-! ### Section 2 Properties 1–4 -/

/-- **Property 1** (`main.tex:145`): if the prime Jaconian vertex `v_i` satisfies `d(v_i) = a * i`,
then `d(v_m) = a * m` for all `m ≤ v_i`. -/
theorem property_1_degree_mul_prefix {a n : ℕ+}
    (h : (underlyingJacoGraph a n).degree (primeJaconianVertex a n) =
      (a : ℕ) * (primeJaconianVertex a n).1)
    {m : Set.Icc (1 : ℕ+) n} (hm : m ≤ primeJaconianVertex a n) :
    (underlyingJacoGraph a n).degree m = (a : ℕ) * (m.1 : ℕ) := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact h
  · have hle : ((primeJaconianVertex a n).1 : ℕ) ≤ jacoSeq a n := by
      rcases primeJaconianVertex_eq_jacoSeq_or_pred a n with hp | hp <;> omega
    have hlt_nat : (m.1 : ℕ) < ((primeJaconianVertex a n).1 : ℕ) := hlt
    exact underlyingJacoGraph_degree_lt_jacoSeq (lt_of_lt_of_le hlt_nat hle)

/-- **Property 2** (`main.tex:146`): maximum degree is monotone in `n`:
`k ≤ n → Δ(J_k(a)) ≤ Δ(J_n(a))`. -/
theorem property_2_maxDegree_mono {a k n : ℕ+} (hk : k ≤ n) :
    (underlyingJacoGraph a k).maxDegree ≤ (underlyingJacoGraph a n).maxDegree := by
  obtain ⟨v, hv⟩ := (underlyingJacoGraph a k).exists_maximal_degree_vertex
  let v' : Set.Icc (1 : ℕ+) n := ⟨v.1, v.2.1, le_trans v.2.2 hk⟩
  have hdeg : (underlyingJacoGraph a k).degree v ≤ (underlyingJacoGraph a n).degree v' := by
    rw [underlyingJacoGraph_degree_eq, underlyingJacoGraph_degree_eq]
    have hkn : (k : ℕ) - (v.1 : ℕ) ≤ (n : ℕ) - (v.1 : ℕ) :=
      Nat.sub_le_sub_right (Subtype.coe_le_coe.mpr hk) _
    exact Nat.add_le_add_left (min_le_min_left _ hkn) _
  rw [hv]
  exact hdeg.trans ((underlyingJacoGraph a n).degree_le_maxDegree v')

/-- **Property 3** (`main.tex:147`): minimum degree satisfies `δ(J_n(a)) ≤ a`. -/
theorem property_3_minDegree_le (a n : ℕ+) :
    (underlyingJacoGraph a n).minDegree ≤ (a : ℕ) := by
  let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
  calc
    (underlyingJacoGraph a n).minDegree ≤ (underlyingJacoGraph a n).degree v1 :=
      (underlyingJacoGraph a n).minDegree_le_degree v1
    _ ≤ (a : ℕ) * (v1.1 : ℕ) := underlyingJacoGraph_degree_le_mul a n v1
    _ = (a : ℕ) := by simp [v1]

/-- **Property 4** (`main.tex:148`): for `k ≤ n`, `d^-(v_k)` in `J_n(a)` equals the degree
`d(v_k)` in the underlying graph of `J_k(a)`. -/
theorem property_4_inDegree_eq_degree_sub (a n k : ℕ+) (hk : k ≤ n) :
    (finiteJacoGraph a n).inDegree ⟨k, one_le, hk⟩ =
      (underlyingJacoGraph a k).degree ⟨k, one_le, le_rfl⟩ := by
  rw [finiteJacoGraph_inDegree_eq, underlyingJacoGraph_degree_eq]
  simp

/-! ### Lemmas 2.1–2.3 and Theorem 2.4 -/

/-- For `n ≤ a + 1`, the underlying simple graph of `J_n(a)` is complete. -/
theorem underlyingJacoGraph_eq_top_of_le_add_one {a n : ℕ+} (hn : (n : ℕ) ≤ (a : ℕ) + 1) :
    underlyingJacoGraph a n = ⊤ := by
  have hadj : ∀ x y : Set.Icc (1 : ℕ+) n,
      (x.1 : ℕ) < (y.1 : ℕ) → (finiteJacoGraph a n).Adj x y := by
    intro x y hxy
    rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff]
    have hbd := mul_add_one_le_sub_infInDegree a x.1
    have hx1 : 1 ≤ (x.1 : ℕ) := x.1.pos
    have hy_le : (y.1 : ℕ) ≤ (n : ℕ) := y.2.2
    have han : (a : ℕ) + 1 ≤ (a : ℕ) * (x.1 : ℕ) + 1 := by nlinarith
    exact ⟨hxy, by omega⟩
  ext u v
  rw [underlyingJacoGraph_adj_iff, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have hne_val : (u.1 : ℕ) ≠ (v.1 : ℕ) := fun h ↦ hne (Subtype.ext (Subtype.ext h))
  rcases lt_or_gt_of_ne hne_val with hlt | hlt
  · exact .inl (hadj u v hlt)
  · exact .inr (hadj v u hlt)

/-- **Lemma 2.1** (`main.tex:149-154`): for `i ≤ a + 1`, `Δ(J_i(a)) = i - 1` and every vertex of
`J_i(a)` is Jaconian. -/
theorem lemma_2_1_complete {a i : ℕ+} (hi : (i : ℕ) ≤ (a : ℕ) + 1) :
    (underlyingJacoGraph a i).maxDegree = (i : ℕ) - 1 ∧
      jaconianVertices a i = Finset.univ := by
  have htop := underlyingJacoGraph_eq_top_of_le_add_one hi
  have hcard : Fintype.card (Set.Icc (1 : ℕ+) i) = (i : ℕ) := by
    rw [PNat.card_fintype_Icc, PNat.one_coe]
    have hi1 : 1 ≤ (i : ℕ) := i.pos
    omega
  have hdeg : ∀ v : Set.Icc (1 : ℕ+) i,
      (underlyingJacoGraph a i).degree v = (i : ℕ) - 1 := by
    intro v
    rw [← SimpleGraph.ncard_neighborSet, htop, SimpleGraph.ncard_neighborSet,
      SimpleGraph.complete_graph_degree, hcard]
  have hmax : (underlyingJacoGraph a i).maxDegree = (i : ℕ) - 1 := by
    obtain ⟨v, hv⟩ := (underlyingJacoGraph a i).exists_maximal_degree_vertex
    rw [hv, hdeg v]
  refine ⟨hmax, ?_⟩
  ext v
  simp [mem_jaconianVertices_iff, hdeg v, hmax]

/-- **Lemma 2.2 (repaired)** (`main.tex:155-157`): if `i` is the smallest vertex with an arc
`(v_i, v_n)` in `J_n(a)`, then `i = c_{a, n}`, `v_i ∈ 𝕁(J_n(a))`, and either `v_i` or `v_{i - 1}`
is the prime Jaconian vertex. -/
theorem lemma_2_2_repaired {a n : ℕ+} {i : Set.Icc (1 : ℕ+) n}
    (hi_adj : (finiteJacoGraph a n).Adj i ⟨n, one_le, le_rfl⟩)
    (hi_min : ∀ j : Set.Icc (1 : ℕ+) n,
      (finiteJacoGraph a n).Adj j ⟨n, one_le, le_rfl⟩ → i ≤ j) :
    (i.1 : ℕ) = jacoSeq a n ∧ i ∈ jaconianVertices a n ∧
      (primeJaconianVertex a n = i ∨ (primeJaconianVertex a n).1 + 1 = i.1) := by
  have hi_inf : (infiniteJacoGraph a).Adj i.1 n := (finiteJacoGraph_adj_iff a n _ _).mp hi_adj
  rw [infiniteJacoGraph_adj_iff_le_add_infOutDegree, add_infOutDegree_eq_mul_add_jacoSeq] at hi_inf
  have hn : 2 ≤ (n : ℕ) := by
    have hi_pos : 1 ≤ (i.1 : ℕ) := i.1.pos
    have hi_lt : (i.1 : ℕ) < (n : ℕ) := hi_inf.1
    omega
  have hc_le_i : jacoSeq a n ≤ (i.1 : ℕ) :=
    jacoSeq_le_of_le_mul_add hn hi_inf.1 hi_inf.2
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a n, one_le_jacoSeq n.pos⟩, one_le, Subtype.coe_le_coe.mp (jacoSeq_le_self a n)⟩
  have hc_adj : (finiteJacoGraph a n).Adj c_vtx ⟨n, one_le, le_rfl⟩ := by
    rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree,
      add_infOutDegree_eq_mul_add_jacoSeq]
    exact ⟨Subtype.coe_lt_coe.mp (jacoSeq_lt_self hn), le_mul_jacoSeq_add hn⟩
  have hi_le_c : (i.1 : ℕ) ≤ jacoSeq a n := hi_min c_vtx hc_adj
  have hi_eq_c : (i.1 : ℕ) = jacoSeq a n := le_antisymm hi_le_c hc_le_i
  have hi_eq_vtx : i = c_vtx := Subtype.ext (Subtype.ext hi_eq_c)
  refine ⟨hi_eq_c, hi_eq_vtx ▸ jacoSeqVertex_mem_jaconianVertices a n, ?_⟩
  rcases primeJaconianVertex_eq_jacoSeq_or_pred a n with hp | hp
  · left
    exact Subtype.ext (Subtype.ext (hp.trans hi_eq_c.symm))
  · right
    exact Subtype.ext (hp.trans hi_eq_c.symm)

/-- **Lemma 2.3** (`main.tex:161-163`): for `2 ≤ n` and consecutive vertices `v_i, v_{i - 1}`
in `J_n(a)`, `|d(v_i) - d(v_{i - 1})| ≤ a`. -/
theorem lemma_2_3_degree_diff_le {a n : ℕ+} (hn : 2 ≤ (n : ℕ)) {u v : Set.Icc (1 : ℕ+) n}
    (huv : (v.1 : ℕ) = (u.1 : ℕ) + 1) :
    |((underlyingJacoGraph a n).degree v : ℤ) -
      ((underlyingJacoGraph a n).degree u : ℤ)| ≤ (a : ℕ) := by
  have hle_cn := jacoSeq_le_self a n
  have hvn : (v.1 : ℕ) ≤ (n : ℕ) := v.2.2
  have ha1 : 1 ≤ (a : ℕ) := a.pos
  rcases lt_trichotomy (v.1 : ℕ) (jacoSeq a n) with hv_lt | hv_eq | hv_gt
  · have hu_lt : (u.1 : ℕ) < jacoSeq a n := by omega
    rw [underlyingJacoGraph_degree_lt_jacoSeq hv_lt,
      underlyingJacoGraph_degree_lt_jacoSeq hu_lt, huv]
    push_cast
    have hdiff : ((a : ℕ) : ℤ) * ((u.1 : ℕ) + 1) - ((a : ℕ) : ℤ) * (u.1 : ℕ) = (a : ℕ) := by
      ring
    rw [hdiff, abs_of_nonneg (Int.natCast_nonneg _)]
  · have hu_lt : (u.1 : ℕ) < jacoSeq a n := by omega
    rw [underlyingJacoGraph_degree_ge_jacoSeq (by omega),
      underlyingJacoGraph_degree_lt_jacoSeq hu_lt]
    have hsat := le_mul_jacoSeq_add hn (a := a)
    have hnot : ¬ (n : ℕ) ≤ (a : ℕ) * (u.1 : ℕ) + jacoSeq a u.1 := by
      intro h
      have hmin := jacoSeq_le_of_le_mul_add hn (by omega) h
      omega
    have hstep := jacoSeq_succ_eq_or_add_one a u.1
    have hc_eq : jacoSeq a (u.1 + 1) = jacoSeq a v.1 := by rw [← huv]
    have hc_le : jacoSeq a v.1 ≤ (v.1 : ℕ) := jacoSeq_le_self a v.1
    have hmul : (a : ℕ) * (v.1 : ℕ) = (a : ℕ) * (u.1 : ℕ) + (a : ℕ) := by rw [huv]; ring
    rw [← hv_eq] at hsat
    rw [Int.ofNat_sub (hc_le.trans hvn), abs_le]
    omega
  · have hu_ge : jacoSeq a n ≤ (u.1 : ℕ) := by omega
    rw [underlyingJacoGraph_degree_ge_jacoSeq (by omega),
      underlyingJacoGraph_degree_ge_jacoSeq hu_ge]
    have hc_u : jacoSeq a u.1 ≤ (n : ℕ) := (jacoSeq_le_self a u.1).trans u.2.2
    have hc_v : jacoSeq a v.1 ≤ (n : ℕ) := (jacoSeq_le_self a v.1).trans v.2.2
    have hstep := jacoSeq_succ_eq_or_add_one a u.1
    rw [← huv] at hstep
    rw [Int.ofNat_sub hc_v, Int.ofNat_sub hc_u, abs_le]
    omega

/-- **Theorem 2.4** (`main.tex:169-171`): `J_k(a)` with `k = a * (a + 1) + 1` is the smallest
finite Jaco graph of order `a` attaining `Δ(J_k(a)) = a * (a + 1)`, and its unique Jaconian
vertex is `v_{a + 1}`. -/
theorem theorem_2_4_smallest_maxDegree_mul_succ (a : ℕ+) :
    let k : ℕ+ := ⟨(a : ℕ) * ((a : ℕ) + 1) + 1, Nat.succ_pos _⟩
    (underlyingJacoGraph a k).maxDegree = (a : ℕ) * ((a : ℕ) + 1) ∧
      jaconianVertices a k =
        {⟨a + 1, one_le, Subtype.coe_le_coe.mp
          (le_trans (Nat.le_mul_of_pos_left ((a : ℕ) + 1) a.pos) (Nat.le_succ _))⟩} ∧
      ∀ m < k, (underlyingJacoGraph a m).maxDegree < (a : ℕ) * ((a : ℕ) + 1) := by
  intro k
  have ha1 : 1 ≤ (a : ℕ) := a.pos
  have hk_val : (k : ℕ) = (a : ℕ) * ((a : ℕ) + 1) + 1 := rfl
  have hap1_val : ((a + 1 : ℕ+) : ℕ) = (a : ℕ) + 1 := rfl
  have hc_ap1 : jacoSeq a ((a : ℕ) + 1) = 1 :=
    jacoSeq_eq_one_of_le_add_one (by omega) (le_rfl)
  have hc_k : jacoSeq a k = (a : ℕ) + 1 := by
    have hlem := jacoSeq_mul_add_jacoSeq_sub a (a + 1) (b := 0) a.pos
    rw [hap1_val, hc_ap1, Nat.sub_zero, ← hk_val] at hlem
    exact hlem
  let v_ap1 : Set.Icc (1 : ℕ+) k :=
    ⟨a + 1, one_le, Subtype.coe_le_coe.mp
      (le_trans (Nat.le_mul_of_pos_left ((a : ℕ) + 1) a.pos) (Nat.le_succ _))⟩
  have hv_val : (v_ap1.1 : ℕ) = (a : ℕ) + 1 := rfl
  have hdeg_ap1 : (underlyingJacoGraph a k).degree v_ap1 = (a : ℕ) * ((a : ℕ) + 1) := by
    rw [underlyingJacoGraph_degree_ge_jacoSeq (by rw [hc_k, hv_val]), hk_val, hv_val, hc_ap1]
    omega
  have hv_mem : v_ap1 ∈ jaconianVertices a k := by
    have hmem := jacoSeqVertex_mem_jaconianVertices a k
    have heq : (⟨⟨jacoSeq a k, one_le_jacoSeq k.pos⟩, one_le,
        Subtype.coe_le_coe.mp (jacoSeq_le_self a k)⟩ : Set.Icc (1 : ℕ+) k) = v_ap1 :=
      Subtype.ext (Subtype.ext hc_k)
    exact heq ▸ hmem
  have hmax : (underlyingJacoGraph a k).maxDegree = (a : ℕ) * ((a : ℕ) + 1) := by
    rw [← (mem_jaconianVertices_iff a k v_ap1).mp hv_mem, hdeg_ap1]
  refine ⟨hmax, ?_, ?_⟩
  · ext u
    rw [mem_jaconianVertices_iff, hmax, Finset.mem_singleton]
    constructor
    · intro hu
      rcases lt_trichotomy (u.1 : ℕ) ((a : ℕ) + 1) with hlt | heq | hgt
      · have hdeg_u := underlyingJacoGraph_degree_lt_jacoSeq (by rw [hc_k]; exact hlt)
        have hmul_lt : (a : ℕ) * (u.1 : ℕ) < (a : ℕ) * ((a : ℕ) + 1) :=
          Nat.mul_lt_mul_of_pos_left hlt a.pos
        omega
      · exact Subtype.ext (Subtype.ext heq)
      · have hdeg_u := underlyingJacoGraph_degree_ge_jacoSeq (v := u) (by rw [hc_k]; omega)
        have hmono : 2 ≤ jacoSeq a u.1 := by
          rw [← jacoSeq_add_two_eq_two a]
          exact jacoSeq_mono a (by omega)
        rw [hk_val] at hdeg_u
        have ha_mul : 2 ≤ (a : ℕ) * ((a : ℕ) + 1) := by nlinarith
        omega
    · rintro rfl
      exact hdeg_ap1
  · intro m hm
    have hlt_card : (underlyingJacoGraph a m).maxDegree <
        Fintype.card (Set.Icc (1 : ℕ+) m) :=
      (underlyingJacoGraph a m).maxDegree_lt_card_verts
    have hcard : Fintype.card (Set.Icc (1 : ℕ+) m) = (m : ℕ) := by
      rw [PNat.card_fintype_Icc, PNat.one_coe]
      have hm1 : 1 ≤ (m : ℕ) := m.pos
      omega
    have hm_lt : (m : ℕ) < (a : ℕ) * ((a : ℕ) + 1) + 1 := hm
    omega

end Papers.arxiv_1404_1714
