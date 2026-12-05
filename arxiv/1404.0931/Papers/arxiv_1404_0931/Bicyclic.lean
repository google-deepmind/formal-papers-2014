module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_0931.BicyclicStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Minimal Total Irregularity of Bicyclic Graphs (`Section 5`, Theorems 12--15)

Formalization of Subsections 5.1--5.4 (lines 575--725) of Yingxue Zhu, Lihua You, and Jieshan Yang,
*The Minimal Total Irregularity of Graphs* (`main.tex`,
`arXiv:1404.0931v1`, dated 2014-04-03):

* **Theorem 12** (`\label{thm12}`, lines 578--633): for $n \ge 6$ and $G \in B_n^+$:
  - `(1)` $2 n - 2 \le \mathrm{irr}_t(G)$, with equality iff
    `degreeSeq G = 4 :: List.replicate (n - 1) 2`;
  - `(2)` if `degreeSeq G ≠ 4 :: List.replicate (n - 1) 2`, then $4 n - 6 \le \mathrm{irr}_t(G)$,
    with equality iff `degreeSeq G = 4 :: 3 :: List.replicate (n - 3) 2 ++ [1]`.
* **Theorem 13** (`\label{thm13}`, lines 640--693): for $n \ge 7$ and $G \in B_n^{++}$:
  - `(1)` $2 n - 4 \le \mathrm{irr}_t(G)$, with equality iff
    `degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2`;
  - `(2)` if `degreeSeq G ≠ 3 :: 3 :: List.replicate (n - 2) 2`, then
    $4 n - 10 \le \mathrm{irr}_t(G)$, with equality iff
    `degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1]`.
* **Theorem 14** (`\label{thm14}`, lines 700--707): for $n \ge 5$ and $G \in \Theta_n$:
  - `(1)` $2 n - 4 \le \mathrm{irr}_t(G)$, with equality iff
    `degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2`;
  - `(2)` if `degreeSeq G ≠ 3 :: 3 :: List.replicate (n - 2) 2`, then
    $4 n - 10 \le \mathrm{irr}_t(G)$, with equality iff
    `degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1]`.
* **Theorem 15** (`\label{thm15}`, lines 715--724): for $n \ge 7$ and $G \in \mathcal{B}_n$:
  - `(1)` $2 n - 4 \le \mathrm{irr}_t(G)$, equality iff
    `degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2`;
  - `(2)` if not `(3, 3, 2, ..., 2)`, $2 n - 2 \le \mathrm{irr}_t(G)$, equality iff
    `degreeSeq G = 4 :: List.replicate (n - 1) 2`;
  - `(3)` if neither `(3, 3, 2, ..., 2)` nor `(4, 2, ..., 2)`, $4 n - 10 \le \mathrm{irr}_t(G)$,
    equality iff `degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1]`.
* Concrete extremal bicyclic graph witnesses in $B_n^+$ ($n \ge 6$), $B_n^{++}$ ($n \ge 7$), and
  $\Theta_n$ ($n \ge 5$) attaining both first and second minimal values in each class, plus the
  combined ranking theorem `bicyclic_three_minimal_values`.

## Main declarations

* `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isInBPlus`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isInBPlus_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_four_mul_sub_six_of_isInBPlus`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_four_mul_sub_six_of_isInBPlus_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isInBPlusPlus`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isInBPlusPlus_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_four_mul_sub_ten_of_isInBPlusPlus_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isInThetaClass`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isInThetaClass_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_four_mul_sub_ten_of_isInThetaClass_iff`
* `Papers.«arxiv-1404.0931».totalIrregularity_ge_of_isBicyclic`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_isBicyclic_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_two_mul_sub_two_of_isBicyclic`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_two_mul_sub_two_of_isBicyclic_iff`,
  `Papers.«arxiv-1404.0931».totalIrregularity_ge_four_mul_sub_ten_of_isBicyclic`,
  `Papers.«arxiv-1404.0931».totalIrregularity_eq_four_mul_sub_ten_of_isBicyclic_iff`
* `Papers.«arxiv-1404.0931».exists_extremal_bPlus`,
  `Papers.«arxiv-1404.0931».exists_extremal_bPlusPlus`,
  `Papers.«arxiv-1404.0931».exists_extremal_theta`,
  `Papers.«arxiv-1404.0931».bicyclic_three_minimal_values`

## Source correspondence

* Section 5.1, Theorem 12 (`\label{thm12}`, lines 578--633):
  `totalIrregularity_ge_of_isInBPlus`, `totalIrregularity_eq_of_isInBPlus_iff`,
  `totalIrregularity_ge_four_mul_sub_six_of_isInBPlus`,
  `totalIrregularity_eq_four_mul_sub_six_of_isInBPlus_iff`.
* Section 5.2, Theorem 13 (`\label{thm13}`, lines 640--693):
  `totalIrregularity_ge_of_isInBPlusPlus`, `totalIrregularity_eq_of_isInBPlusPlus_iff`,
  `totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus`,
  `totalIrregularity_eq_four_mul_sub_ten_of_isInBPlusPlus_iff`.
* Section 5.3, Theorem 14 (`\label{thm14}`, lines 700--707):
  `totalIrregularity_ge_of_isInThetaClass`, `totalIrregularity_eq_of_isInThetaClass_iff`,
  `totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass`,
  `totalIrregularity_eq_four_mul_sub_ten_of_isInThetaClass_iff`.
* Section 5.4, Theorem 15 (`\label{thm15}`, lines 715--724):
  `totalIrregularity_ge_of_isBicyclic`, `totalIrregularity_eq_of_isBicyclic_iff`,
  `totalIrregularity_ge_two_mul_sub_two_of_isBicyclic`,
  `totalIrregularity_eq_two_mul_sub_two_of_isBicyclic_iff`,
  `totalIrregularity_ge_four_mul_sub_ten_of_isBicyclic`,
  `totalIrregularity_eq_four_mul_sub_ten_of_isBicyclic_iff`,
  `bicyclic_three_minimal_values`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Bicyclic Excess, Degree-Sequence Evaluations, and Class Exclusions -/

section BicyclicHelpers

/-- Branch-excess identity for bicyclic graphs:
$\sum_{v : d_G(v) \ge 3} (d_G(v) - 2) = \mathrm{pendantCount}(G) + 2$. -/
private lemma bicyclic_excess_eq_pendantCount_add_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) :
    (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) =
      pendantCount G + 2 := by
  classical
  have hn3 := three_le_card_of_not_isAcyclic hB.not_isAcyclic
  have hpos := one_le_ncard_neighborSet_of_connected hB.1 (by omega)
  have hex := sum_ncard_neighborSet_add_pendantCount G hpos
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp_rw [← G.ncard_neighborSet] at hhand
  have hce := hB.2
  omega

private lemma count_one_degreeSeq_bicyc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeq G).count 1 = pendantCount G := by
  classical
  have h1 : (degreeSeq G).count 1 = Multiset.count 1 (degreeSeq G : Multiset ℕ) :=
    (Multiset.coe_count 1 (degreeSeq G)).symm
  rw [h1, coe_degreeSeq_degree, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    pendantCount_eq_card_filter]
  congr 1; ext v; simp [eq_comm]

private lemma mem_degreeSeq_of_vertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard ∈ degreeSeq G := by
  rw [← Multiset.mem_coe, coe_degreeSeq]
  exact Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩

private lemma count_ge_three_degreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeq G).countP (fun d ↦ decide (3 ≤ d)) = branchCount G := by
  classical
  rw [← Multiset.coe_countP, coe_degreeSeq_degree, Multiset.countP_map, ← Finset.filter_val,
    ← Finset.card_def, branchCount_eq_card_filter]

/-- Evaluation of `listTotalIrregularity` on `(4, 2, ..., 2)` (`1 ≤ n`). -/
private lemma listTotalIrregularity_bicyc_4 {n : ℕ} (hn1 : 1 ≤ n) :
    listTotalIrregularity (4 :: List.replicate (n - 1) 2) = 2 * n - 2 := by
  have h := listTotalIrregularity_append_replicate [4] (n - 1) 0 (by simp)
  have hl0 : listTotalIrregularity [4] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

/-- Evaluation of `listTotalIrregularity` on `(3, 3, 2, ..., 2)` (`2 ≤ n`). -/
private lemma listTotalIrregularity_bicyc_33 {n : ℕ} (hn2 : 2 ≤ n) :
    listTotalIrregularity (3 :: 3 :: List.replicate (n - 2) 2) = 2 * n - 4 := by
  have h := listTotalIrregularity_append_replicate [3, 3] (n - 2) 0 (by simp)
  have hl0 : listTotalIrregularity [3, 3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

/-- Evaluation of `listTotalIrregularity` on `(5, 2, ..., 2, 1)` (`2 ≤ n`). -/
private lemma listTotalIrregularity_bicyc_5_1 {n : ℕ} (hn2 : 2 ≤ n) :
    listTotalIrregularity (5 :: List.replicate (n - 2) 2 ++ [1]) = 4 * n - 4 := by
  have h := listTotalIrregularity_append_replicate [5] (n - 2) 1 (by simp)
  have hl0 : listTotalIrregularity [5] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

/-- Evaluation of `listTotalIrregularity` on `(4, 3, 2, ..., 2, 1)` (`3 ≤ n`). -/
private lemma listTotalIrregularity_bicyc_43_1 {n : ℕ} (hn3 : 3 ≤ n) :
    listTotalIrregularity (4 :: 3 :: List.replicate (n - 3) 2 ++ [1]) = 4 * n - 6 := by
  have h := listTotalIrregularity_append_replicate [4, 3] (n - 3) 1 (by simp)
  have hl0 : listTotalIrregularity [4, 3] = 1 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

/-- Evaluation of `listTotalIrregularity` on `(3, 3, 3, 2, ..., 2, 1)` (`4 ≤ n`). -/
private lemma listTotalIrregularity_bicyc_333_1 {n : ℕ} (hn4 : 4 ≤ n) :
    listTotalIrregularity (3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1]) = 4 * n - 10 := by
  have h := listTotalIrregularity_append_replicate [3, 3, 3] (n - 4) 1 (by simp)
  have hl0 : listTotalIrregularity [3, 3, 3] = 0 := by rw [listTotalIrregularity_def]; decide
  rw [hl0] at h
  simpa using h.trans (by simp; omega)

/-- If `G` has a vertex of degree at least `4`, `degreeSeq G` cannot have all entries `≤ 3`. -/
private lemma degreeSeq_ne_of_exists_four_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h4 : ∃ u : V, 4 ≤ (G.neighborSet u).ncard) {l : List ℕ} (hle3 : ∀ x ∈ l, x ≤ 3) :
    degreeSeq G ≠ l := by
  intro hds
  obtain ⟨u, hu4⟩ := h4
  have hmem : (G.neighborSet u).ncard ∈ l := hds ▸ mem_degreeSeq_of_vertex G u
  have := hle3 _ hmem
  omega

/-- If `2 ≤ branchCount G`, `degreeSeq G` cannot have only `1` entry `≥ 3`. -/
private lemma degreeSeq_ne_of_two_le_branchCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbr2 : 2 ≤ branchCount G) {d : ℕ} {k h : ℕ} (hd3 : 3 ≤ d) :
    degreeSeq G ≠ d :: List.replicate k 2 ++ List.replicate h 1 := by
  intro hds
  have hc := congrArg (List.countP fun x ↦ decide (3 ≤ x)) hds
  rw [count_ge_three_degreeSeq] at hc
  have hrhs : (d :: List.replicate k 2 ++ List.replicate h 1).countP
      (fun x ↦ decide (3 ≤ x)) = 1 := by
    simp [hd3]
  omega

/-- Step-down lemma in $B_n^+$: if `2 ≤ pendantCount G`, branch-transformation produces `G' ∈ B_n^+`
with `pendantCount G' = pendantCount G - 1` and strictly smaller `totalIrregularity`. -/
private lemma bPlus_step_down {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsInBPlus G) (hp2 : 2 ≤ pendantCount G) :
    ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
      IsInBPlus G' ∧ pendantCount G' = pendantCount G - 1 ∧
      totalIrregularity G' < totalIrregularity G := by
  classical
  obtain ⟨u₄, hu₄⟩ := exists_four_le_ncard_neighborSet_of_isInBPlus hG
  obtain ⟨G', u', v', hBT⟩ :=
    exists_isBranchTransformation_of_connected hG.1.1 hp2 ⟨u₄, by omega⟩
  exact ⟨G', inferInstance, (hBT.isInBPlus_iff hG.1).mpr hG, hBT.pendantCount_eq,
    totalIrregularity_lt_of_isBranchTransformation hBT⟩

/-- Step-down lemma for bicyclic graphs with `2 ≤ branchCount G`: if `2 ≤ pendantCount G`,
branch-transformation produces a bicyclic graph `G'` preserving membership in `B_n^{++}` /
`Θ_n` and `2 ≤ branchCount G'`. -/
private lemma bicyc_two_branch_step_down {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) (hbr2 : 2 ≤ branchCount G)
    (hp2 : 2 ≤ pendantCount G) :
    ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
      G'.IsBicyclic ∧
      (IsInBPlusPlus G → IsInBPlusPlus G') ∧
      (IsInThetaClass G → IsInThetaClass G') ∧
      pendantCount G' = pendantCount G - 1 ∧
      totalIrregularity G' < totalIrregularity G := by
  classical
  have hpos_br : 0 < (Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w).card := by
    have := branchCount_eq_card_filter G; omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hpos_br
  have hz3 : 3 ≤ (G.neighborSet z).ncard := by
    rw [G.ncard_neighborSet]; exact (Finset.mem_filter.mp hz_mem).2
  obtain ⟨G', u', v', hBT⟩ := exists_isBranchTransformation_of_connected hB.1 hp2 ⟨z, hz3⟩
  exact ⟨G', inferInstance, hBT.isBicyclic hB,
    (hBT.isInBPlusPlus_iff hB).mpr,
    (hBT.isInThetaClass_iff hB).mpr,
    hBT.pendantCount_eq,
    totalIrregularity_lt_of_isBranchTransformation hBT⟩

end BicyclicHelpers

/-! ### 2. Subsection 5.1: Minimal Total Irregularity in `B_n^+` (`Theorem 12`) -/

section Theorem12

private lemma pendantCount_eq_zero_iff_degreeSeq_bPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlus G) :
    pendantCount G = 0 ↔ degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2 := by
  have hn3 := three_le_card_of_not_isAcyclic hG.1.not_isAcyclic
  constructor
  · intro hp0
    have hex2 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 2 := by
      have := bicyclic_excess_eq_pendantCount_add_two hG.1; omega
    have hpos := one_le_ncard_neighborSet_of_connected hG.1.1 (by omega)
    rcases degreeSeq_of_excess_eq_two G hpos hex2 with hds4 | hds33
    · simpa [hp0] using hds4
    · exfalso
      refine degreeSeq_ne_of_exists_four_le
        (exists_four_le_ncard_neighborSet_of_isInBPlus hG) (fun x hx ↦ ?_) hds33
      simp only [hp0, List.replicate_zero, List.append_nil, List.mem_cons,
        List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
  · intro hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq_bicyc, List.count_cons_of_ne (by decide),
      List.count_replicate, ite_eq_right (by decide)] at hc
    exact hc

/-- For every $n \ge 6$ and $G \in B_n^+$, $2 n - 2 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isInBPlus {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInBPlus G) (hn6 : 6 ≤ Fintype.card V) :
    2 * Fintype.card V - 2 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      IsInBPlus H → pendantCount H = k → 2 * Fintype.card V - 2 ≤ totalIrregularity H from
    this (pendantCount G) hG rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hH hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · have hds := (pendantCount_eq_zero_iff_degreeSeq_bPlus hH).mp hk
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_bicyc_4 (by omega)]
    · have hex3 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hH.1; omega
      have hpos := one_le_ncard_neighborSet_of_connected hH.1.1 (by omega)
      rcases degreeSeq_of_excess_eq_three H hpos hex3 with hds5 | hds43 | hds333
      · rw [hk, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds5
        rw [totalIrregularity_eq_listTotalIrregularity, hds5,
          listTotalIrregularity_bicyc_5_1 (by omega)]; omega
      · rw [hk, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)]; omega
      · exfalso
        refine degreeSeq_ne_of_exists_four_le
          (exists_four_le_ncard_neighborSet_of_isInBPlus hH) (fun x hx ↦ ?_) hds333
        rw [hk, show List.replicate 1 1 = [1] from rfl] at hx
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hx
        rcases hx with (rfl | rfl | rfl | ⟨_, rfl⟩) | rfl <;> omega
    · obtain ⟨H', _, hH', hp', hlt⟩ := bPlus_step_down hH (by omega)
      have hle := ih (k - 1) (by omega) hH' (by rw [hp', hk])
      omega

/-- For every $n \ge 6$ and $G \in B_n^+$, $\mathrm{irr}_t(G) = 2 n - 2$ if and only if
`degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2`. -/
theorem totalIrregularity_eq_of_isInBPlus_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInBPlus G) (hn6 : 6 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 2 ↔
      degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2 := by
  rw [← pendantCount_eq_zero_iff_degreeSeq_bPlus hG]
  constructor
  · intro heq
    rcases (by omega : pendantCount G = 0 ∨ pendantCount G = 1 ∨ 2 ≤ pendantCount G) with
      hp0 | hp1 | hp2
    · exact hp0
    · have hex3 :
          (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then
            (G.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hG.1; omega
      have hpos := one_le_ncard_neighborSet_of_connected hG.1.1 (by omega)
      rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
      · rw [hp1, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds5
        rw [totalIrregularity_eq_listTotalIrregularity, hds5,
          listTotalIrregularity_bicyc_5_1 (by omega)] at heq; omega
      · rw [hp1, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)] at heq; omega
      · exfalso
        refine degreeSeq_ne_of_exists_four_le
          (exists_four_le_ncard_neighborSet_of_isInBPlus hG) (fun x hx ↦ ?_) hds333
        rw [hp1, show List.replicate 1 1 = [1] from rfl] at hx
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hx
        rcases hx with (rfl | rfl | rfl | ⟨_, rfl⟩) | rfl <;> omega
    · obtain ⟨G', _, hG', _, hlt⟩ := bPlus_step_down hG hp2
      have hge := totalIrregularity_ge_of_isInBPlus hG' hn6
      omega
  · intro hp0
    have hds := (pendantCount_eq_zero_iff_degreeSeq_bPlus hG).mp hp0
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_bicyc_4 (by omega)]

/-- For every $n \ge 6$ and $G \in B_n^+$ with
`degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2`, $4 n - 6 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_four_mul_sub_six_of_isInBPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlus G) (hn6 : 6 ≤ Fintype.card V)
    (hnot4 : degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2) :
    4 * Fintype.card V - 6 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      IsInBPlus H → 1 ≤ k → pendantCount H = k →
      4 * Fintype.card V - 6 ≤ totalIrregularity H by
    have hne0 : pendantCount G ≠ 0 :=
      mt (pendantCount_eq_zero_iff_degreeSeq_bPlus hG).mp hnot4
    exact this (pendantCount G) hG (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hH hk1 hk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · have hex3 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hH.1; omega
      have hpos := one_le_ncard_neighborSet_of_connected hH.1.1 (by omega)
      rcases degreeSeq_of_excess_eq_three H hpos hex3 with hds5 | hds43 | hds333
      · rw [hk, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds5
        rw [totalIrregularity_eq_listTotalIrregularity, hds5,
          listTotalIrregularity_bicyc_5_1 (by omega)]; omega
      · rw [hk, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)]
      · exfalso
        refine degreeSeq_ne_of_exists_four_le
          (exists_four_le_ncard_neighborSet_of_isInBPlus hH) (fun x hx ↦ ?_) hds333
        rw [hk, show List.replicate 1 1 = [1] from rfl] at hx
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hx
        rcases hx with (rfl | rfl | rfl | ⟨_, rfl⟩) | rfl <;> omega
    · obtain ⟨H', _, hH', hp', hlt⟩ := bPlus_step_down hH (by omega)
      have hle := ih (k - 1) (by omega) hH' (by omega) (by rw [hp', hk])
      omega

/-- For every $n \ge 6$ and $G \in B_n^+$ with
`degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2`, $\mathrm{irr}_t(G) = 4 n - 6$ if and
only if `degreeSeq G = 4 :: 3 :: List.replicate (Fintype.card V - 3) 2 ++ [1]`. -/
theorem totalIrregularity_eq_four_mul_sub_six_of_isInBPlus_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlus G) (hn6 : 6 ≤ Fintype.card V)
    (hnot4 : degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2) :
    totalIrregularity G = 4 * Fintype.card V - 6 ↔
      degreeSeq G = 4 :: 3 :: List.replicate (Fintype.card V - 3) 2 ++ [1] := by
  constructor
  · intro heq
    have hne0 : pendantCount G ≠ 0 :=
      mt (pendantCount_eq_zero_iff_degreeSeq_bPlus hG).mp hnot4
    have hp1 : pendantCount G = 1 := by
      by_contra hne1
      obtain ⟨G', _, hG', hp', hlt⟩ := bPlus_step_down hG (by omega)
      have hnot4' : degreeSeq G' ≠ 4 :: List.replicate (Fintype.card V - 1) 2 := by
        intro hds'
        have := (pendantCount_eq_zero_iff_degreeSeq_bPlus hG').mpr hds'
        omega
      have hge := totalIrregularity_ge_four_mul_sub_six_of_isInBPlus hG' hn6 hnot4'
      omega
    have hex3 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3 := by
      have := bicyclic_excess_eq_pendantCount_add_two hG.1; omega
    have hpos := one_le_ncard_neighborSet_of_connected hG.1.1 (by omega)
    rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
    · rw [hp1, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega,
        show List.replicate 1 1 = [1] from rfl] at hds5
      rw [totalIrregularity_eq_listTotalIrregularity, hds5,
        listTotalIrregularity_bicyc_5_1 (by omega)] at heq; omega
    · rw [hp1, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
        show List.replicate 1 1 = [1] from rfl] at hds43
      exact hds43
    · exfalso
      refine degreeSeq_ne_of_exists_four_le
        (exists_four_le_ncard_neighborSet_of_isInBPlus hG) (fun x hx ↦ ?_) hds333
      rw [hp1, show List.replicate 1 1 = [1] from rfl] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
        or_false] at hx
      rcases hx with (rfl | rfl | rfl | ⟨_, rfl⟩) | rfl <;> omega
  · intro hds43
    rw [totalIrregularity_eq_listTotalIrregularity, hds43,
      listTotalIrregularity_bicyc_43_1 (by omega)]

end Theorem12

/-! ### 3. Minimal Total Irregularity in `B_n^{++}` and `Θ_n` -/

section Theorems13And14

/-- Shared characterization of `pendantCount G = 0` for any bicyclic graph with `2 ≤ branchCount G`
(covering both $B_n^{++}$ and $\Theta_n$). -/
private lemma pendantCount_eq_zero_iff_degreeSeq_two_branch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBicyclic) (hbr2 : 2 ≤ branchCount G) :
    pendantCount G = 0 ↔ degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 := by
  have hn3 := three_le_card_of_not_isAcyclic hB.not_isAcyclic
  constructor
  · intro hp0
    have hex2 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 2 := by
      have := bicyclic_excess_eq_pendantCount_add_two hB; omega
    have hpos := one_le_ncard_neighborSet_of_connected hB.1 (by omega)
    rcases degreeSeq_of_excess_eq_two G hpos hex2 with hds4 | hds33
    · exfalso
      exact degreeSeq_ne_of_two_le_branchCount hbr2 (by decide) hds4
    · simpa [hp0] using hds33
  · intro hds
    have hc := congrArg (List.count 1) hds
    rw [count_one_degreeSeq_bicyc, List.count_cons_of_ne (by decide),
      List.count_cons_of_ne (by decide), List.count_replicate, ite_eq_right (by decide)] at hc
    exact hc

/-- Lower bound $2 n - 4 \le \mathrm{irr}_t(G)$ for any bicyclic class closed under
branch-transformation whose members all satisfy `2 ≤ branchCount H`. -/
private lemma totalIrregularity_ge_two_mul_sub_four_of_two_branch {V : Type*} [Fintype V]
    (P : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Prop)
    (hB_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → H.IsBicyclic)
    (hbr_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ branchCount H)
    (hstep : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ pendantCount H →
      ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
        P H' ∧ pendantCount H' = pendantCount H - 1 ∧
        totalIrregularity H' < totalIrregularity H)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hPG : P G) (hn5 : 5 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      P H → pendantCount H = k → 2 * Fintype.card V - 4 ≤ totalIrregularity H from
    this (pendantCount G) hPG rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hPH hk
    have hBH := hB_of hPH
    have hbrH := hbr_of hPH
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · have hds := (pendantCount_eq_zero_iff_degreeSeq_two_branch hBH hbrH).mp hk
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_bicyc_33 (by omega)]
    · have hex3 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hBH; omega
      have hpos := one_le_ncard_neighborSet_of_connected hBH.1 (by omega)
      rcases degreeSeq_of_excess_eq_three H hpos hex3 with hds5 | hds43 | hds333
      · exfalso; exact degreeSeq_ne_of_two_le_branchCount hbrH (by decide) hds5
      · rw [hk, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)]; omega
      · rw [hk, show Fintype.card V - 3 - 1 = Fintype.card V - 4 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds333
        rw [totalIrregularity_eq_listTotalIrregularity, hds333,
          listTotalIrregularity_bicyc_333_1 (by omega)]; omega
    · obtain ⟨H', _, hPH', hp', hlt⟩ := hstep hPH (by omega)
      have hle := ih (k - 1) (by omega) hPH' (by rw [hp', hk])
      omega

private lemma totalIrregularity_eq_two_mul_sub_four_of_two_branch_iff {V : Type*} [Fintype V]
    (P : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Prop)
    (hB_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → H.IsBicyclic)
    (hbr_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ branchCount H)
    (hstep : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ pendantCount H →
      ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
        P H' ∧ pendantCount H' = pendantCount H - 1 ∧
        totalIrregularity H' < totalIrregularity H)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hPG : P G) (hn5 : 5 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 4 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 := by
  have hBG := hB_of hPG
  have hbrG := hbr_of hPG
  rw [← pendantCount_eq_zero_iff_degreeSeq_two_branch hBG hbrG]
  constructor
  · intro heq
    rcases (by omega : pendantCount G = 0 ∨ pendantCount G = 1 ∨ 2 ≤ pendantCount G) with
      hp0 | hp1 | hp2
    · exact hp0
    · have hex3 :
          (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then
            (G.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hBG; omega
      have hpos := one_le_ncard_neighborSet_of_connected hBG.1 (by omega)
      rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
      · exfalso; exact degreeSeq_ne_of_two_le_branchCount hbrG (by decide) hds5
      · rw [hp1, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)] at heq; omega
      · rw [hp1, show Fintype.card V - 3 - 1 = Fintype.card V - 4 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds333
        rw [totalIrregularity_eq_listTotalIrregularity, hds333,
          listTotalIrregularity_bicyc_333_1 (by omega)] at heq; omega
    · obtain ⟨G', _, hPG', _, hlt⟩ := hstep hPG hp2
      have hge :=
        totalIrregularity_ge_two_mul_sub_four_of_two_branch P hB_of hbr_of hstep hPG' hn5
      omega
  · intro hp0
    have hds := (pendantCount_eq_zero_iff_degreeSeq_two_branch hBG hbrG).mp hp0
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_bicyc_33 (by omega)]

private lemma totalIrregularity_ge_four_mul_sub_ten_of_two_branch {V : Type*} [Fintype V]
    (P : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Prop)
    (hB_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → H.IsBicyclic)
    (hbr_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ branchCount H)
    (hstep : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ pendantCount H →
      ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
        P H' ∧ pendantCount H' = pendantCount H - 1 ∧
        totalIrregularity H' < totalIrregularity H)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hPG : P G) (hn5 : 5 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    4 * Fintype.card V - 10 ≤ totalIrregularity G := by
  suffices ∀ (k : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj],
      P H → 1 ≤ k → pendantCount H = k → 4 * Fintype.card V - 10 ≤ totalIrregularity H by
    have hne0 : pendantCount G ≠ 0 :=
      mt (pendantCount_eq_zero_iff_degreeSeq_two_branch (hB_of hPG) (hbr_of hPG)).mp hnot33
    exact this (pendantCount G) hPG (by omega) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hPH hk1 hk
    have hBH := hB_of hPH
    have hbrH := hbr_of hPH
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · have hex3 :
          (∑ v : V, if 3 ≤ (H.neighborSet v).ncard then
            (H.neighborSet v).ncard - 2 else 0) = 3 := by
        have := bicyclic_excess_eq_pendantCount_add_two hBH; omega
      have hpos := one_le_ncard_neighborSet_of_connected hBH.1 (by omega)
      rcases degreeSeq_of_excess_eq_three H hpos hex3 with hds5 | hds43 | hds333
      · exfalso; exact degreeSeq_ne_of_two_le_branchCount hbrH (by decide) hds5
      · rw [hk, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        rw [totalIrregularity_eq_listTotalIrregularity, hds43,
          listTotalIrregularity_bicyc_43_1 (by omega)]; omega
      · rw [hk, show Fintype.card V - 3 - 1 = Fintype.card V - 4 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds333
        rw [totalIrregularity_eq_listTotalIrregularity, hds333,
          listTotalIrregularity_bicyc_333_1 (by omega)]
    · obtain ⟨H', _, hPH', hp', hlt⟩ := hstep hPH (by omega)
      have hle := ih (k - 1) (by omega) hPH' (by omega) (by rw [hp', hk])
      omega

private lemma totalIrregularity_eq_four_mul_sub_ten_of_two_branch_iff {V : Type*} [Fintype V]
    (P : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Prop)
    (hB_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → H.IsBicyclic)
    (hbr_of : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ branchCount H)
    (hstep : ∀ {H : SimpleGraph V} [DecidableRel H.Adj], P H → 2 ≤ pendantCount H →
      ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
        P H' ∧ pendantCount H' = pendantCount H - 1 ∧
        totalIrregularity H' < totalIrregularity H)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hPG : P G) (hn5 : 5 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    totalIrregularity G = 4 * Fintype.card V - 10 ↔
      degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1] := by
  have hBG := hB_of hPG
  have hbrG := hbr_of hPG
  constructor
  · intro heq
    have hne0 : pendantCount G ≠ 0 :=
      mt (pendantCount_eq_zero_iff_degreeSeq_two_branch hBG hbrG).mp hnot33
    have hp1 : pendantCount G = 1 := by
      by_contra hne1
      obtain ⟨G', _, hPG', hp', hlt⟩ := hstep hPG (by omega)
      have hnot33' : degreeSeq G' ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 := by
        intro hds'
        have := (pendantCount_eq_zero_iff_degreeSeq_two_branch
          (hB_of hPG') (hbr_of hPG')).mpr hds'
        omega
      have hge :=
        totalIrregularity_ge_four_mul_sub_ten_of_two_branch P hB_of hbr_of hstep hPG' hn5 hnot33'
      omega
    have hex3 :
        (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3 := by
      have := bicyclic_excess_eq_pendantCount_add_two hBG; omega
    have hpos := one_le_ncard_neighborSet_of_connected hBG.1 (by omega)
    rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
    · exfalso; exact degreeSeq_ne_of_two_le_branchCount hbrG (by decide) hds5
    · rw [hp1, show Fintype.card V - 2 - 1 = Fintype.card V - 3 by omega,
        show List.replicate 1 1 = [1] from rfl] at hds43
      rw [totalIrregularity_eq_listTotalIrregularity, hds43,
        listTotalIrregularity_bicyc_43_1 (by omega)] at heq; omega
    · rw [hp1, show Fintype.card V - 3 - 1 = Fintype.card V - 4 by omega,
        show List.replicate 1 1 = [1] from rfl] at hds333
      exact hds333
  · intro hds333
    rw [totalIrregularity_eq_listTotalIrregularity, hds333,
      listTotalIrregularity_bicyc_333_1 (by omega)]

private lemma bPlusPlus_step {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : IsInBPlusPlus H) (hp2 : 2 ≤ pendantCount H) :
    ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
      IsInBPlusPlus H' ∧ pendantCount H' = pendantCount H - 1 ∧
      totalIrregularity H' < totalIrregularity H := by
  obtain ⟨H', inst, _, hPP, _, hp', hlt⟩ :=
    bicyc_two_branch_step_down hH.1 (two_le_branchCount_of_isInBPlusPlus hH) hp2
  exact ⟨H', inst, hPP hH, hp', hlt⟩

private lemma thetaClass_step {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : IsInThetaClass H) (hp2 : 2 ≤ pendantCount H) :
    ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
      IsInThetaClass H' ∧ pendantCount H' = pendantCount H - 1 ∧
      totalIrregularity H' < totalIrregularity H := by
  obtain ⟨H', inst, _, _, hTh, hp', hlt⟩ :=
    bicyc_two_branch_step_down hH.1 (two_le_branchCount_of_isInThetaClass hH) hp2
  exact ⟨H', inst, hTh hH, hp', hlt⟩

/-- For every $n \ge 7$ and $G \in B_n^{++}$, $2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isInBPlusPlus {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInBPlusPlus G) (hn7 : 7 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G :=
  totalIrregularity_ge_two_mul_sub_four_of_two_branch
    (fun H _ ↦ IsInBPlusPlus H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInBPlusPlus h)
    (fun h hp2 ↦ bPlusPlus_step h hp2) hG (by omega)

/-- For every $n \ge 7$ and $G \in B_n^{++}$, $\mathrm{irr}_t(G) = 2 n - 4$ if and only if
`degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`. -/
theorem totalIrregularity_eq_of_isInBPlusPlus_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInBPlusPlus G) (hn7 : 7 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 4 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 :=
  totalIrregularity_eq_two_mul_sub_four_of_two_branch_iff
    (fun H _ ↦ IsInBPlusPlus H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInBPlusPlus h)
    (fun h hp2 ↦ bPlusPlus_step h hp2) hG (by omega)

/-- For every $n \ge 7$ and $G \in B_n^{++}$ with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`, $4 n - 10 \le \mathrm{irr}_t(G)$.
-/
theorem totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlusPlus G) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    4 * Fintype.card V - 10 ≤ totalIrregularity G :=
  totalIrregularity_ge_four_mul_sub_ten_of_two_branch
    (fun H _ ↦ IsInBPlusPlus H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInBPlusPlus h)
    (fun h hp2 ↦ bPlusPlus_step h hp2) hG (by omega) hnot33

/-- For every $n \ge 7$ and $G \in B_n^{++}$ with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`, $\mathrm{irr}_t(G) = 4 n - 10$ if
and only if `degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1]`. -/
theorem totalIrregularity_eq_four_mul_sub_ten_of_isInBPlusPlus_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlusPlus G) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    totalIrregularity G = 4 * Fintype.card V - 10 ↔
      degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1] :=
  totalIrregularity_eq_four_mul_sub_ten_of_two_branch_iff
    (fun H _ ↦ IsInBPlusPlus H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInBPlusPlus h)
    (fun h hp2 ↦ bPlusPlus_step h hp2) hG (by omega) hnot33

/-- For every $n \ge 5$ and $G \in \Theta_n$, $2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isInThetaClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInThetaClass G) (hn5 : 5 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G :=
  totalIrregularity_ge_two_mul_sub_four_of_two_branch
    (fun H _ ↦ IsInThetaClass H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInThetaClass h)
    (fun h hp2 ↦ thetaClass_step h hp2) hG hn5

/-- For every $n \ge 5$ and $G \in \Theta_n$, $\mathrm{irr}_t(G) = 2 n - 4$ if and only if
`degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`. -/
theorem totalIrregularity_eq_of_isInThetaClass_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsInThetaClass G) (hn5 : 5 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 4 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 :=
  totalIrregularity_eq_two_mul_sub_four_of_two_branch_iff
    (fun H _ ↦ IsInThetaClass H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInThetaClass h)
    (fun h hp2 ↦ thetaClass_step h hp2) hG hn5

/-- For every $n \ge 5$ and $G \in \Theta_n$ with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`, $4 n - 10 \le \mathrm{irr}_t(G)$.
-/
theorem totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInThetaClass G) (hn5 : 5 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    4 * Fintype.card V - 10 ≤ totalIrregularity G :=
  totalIrregularity_ge_four_mul_sub_ten_of_two_branch
    (fun H _ ↦ IsInThetaClass H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInThetaClass h)
    (fun h hp2 ↦ thetaClass_step h hp2) hG hn5 hnot33

/-- For every $n \ge 5$ and $G \in \Theta_n$ with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`, $\mathrm{irr}_t(G) = 4 n - 10$ if
and only if `degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1]`. -/
theorem totalIrregularity_eq_four_mul_sub_ten_of_isInThetaClass_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInThetaClass G) (hn5 : 5 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    totalIrregularity G = 4 * Fintype.card V - 10 ↔
      degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1] :=
  totalIrregularity_eq_four_mul_sub_ten_of_two_branch_iff
    (fun H _ ↦ IsInThetaClass H) (fun h ↦ h.1)
    (fun h ↦ two_le_branchCount_of_isInThetaClass h)
    (fun h hp2 ↦ thetaClass_step h hp2) hG hn5 hnot33

end Theorems13And14

/-! ### 4. Minimal Total Irregularity of Bicyclic Graphs -/

section Theorem15

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices, $2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_of_isBicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G := by
  rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
  · have := totalIrregularity_ge_of_isInBPlus h1 (by omega); omega
  · exact totalIrregularity_ge_of_isInBPlusPlus h2 hn7
  · exact totalIrregularity_ge_of_isInThetaClass h3 (by omega)

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices, $\mathrm{irr}_t(G) = 2 n - 4$ if
and only if `degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`. -/
theorem totalIrregularity_eq_of_isBicyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V) :
    totalIrregularity G = 2 * Fintype.card V - 4 ↔
      degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2 := by
  constructor
  · intro heq
    rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
    · have := totalIrregularity_ge_of_isInBPlus h1 (by omega); omega
    · exact (totalIrregularity_eq_of_isInBPlusPlus_iff h2 hn7).mp heq
    · exact (totalIrregularity_eq_of_isInThetaClass_iff h3 (by omega)).mp heq
  · intro hds
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_bicyc_33 (by omega)]

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`,
$2 n - 2 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_two_mul_sub_two_of_isBicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    2 * Fintype.card V - 2 ≤ totalIrregularity G := by
  rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
  · exact totalIrregularity_ge_of_isInBPlus h1 (by omega)
  · have := totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus h2 hn7 hnot33; omega
  · have := totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass h3 (by omega) hnot33; omega

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices with
`degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2`, $\mathrm{irr}_t(G) = 2 n - 2$ if
and only if `degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2`. -/
theorem totalIrregularity_eq_two_mul_sub_two_of_isBicyclic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2) :
    totalIrregularity G = 2 * Fintype.card V - 2 ↔
      degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2 := by
  constructor
  · intro heq
    rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
    · exact (totalIrregularity_eq_of_isInBPlus_iff h1 (by omega)).mp heq
    · have := totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus h2 hn7 hnot33; omega
    · have := totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass h3 (by omega) hnot33; omega
  · intro hds
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_bicyc_4 (by omega)]

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices whose degree sequence is neither
`3 :: 3 :: List.replicate (Fintype.card V - 2) 2` nor `4 :: List.replicate (Fintype.card V - 1) 2`,
$4 n - 10 \le \mathrm{irr}_t(G)$. -/
theorem totalIrregularity_ge_four_mul_sub_ten_of_isBicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2)
    (hnot4 : degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2) :
    4 * Fintype.card V - 10 ≤ totalIrregularity G := by
  rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
  · have := totalIrregularity_ge_four_mul_sub_six_of_isInBPlus h1 (by omega) hnot4; omega
  · exact totalIrregularity_ge_four_mul_sub_ten_of_isInBPlusPlus h2 hn7 hnot33
  · exact totalIrregularity_ge_four_mul_sub_ten_of_isInThetaClass h3 (by omega) hnot33

/-- For every $n \ge 7$ and bicyclic graph `G` on $n$ vertices whose degree sequence is neither
`3 :: 3 :: List.replicate (Fintype.card V - 2) 2` nor `4 :: List.replicate (Fintype.card V - 1) 2`,
$\mathrm{irr}_t(G) = 4 n - 10$ if and only if
`degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1]`. -/
theorem totalIrregularity_eq_four_mul_sub_ten_of_isBicyclic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V)
    (hnot33 : degreeSeq G ≠ 3 :: 3 :: List.replicate (Fintype.card V - 2) 2)
    (hnot4 : degreeSeq G ≠ 4 :: List.replicate (Fintype.card V - 1) 2) :
    totalIrregularity G = 4 * Fintype.card V - 10 ↔
      degreeSeq G = 3 :: 3 :: 3 :: List.replicate (Fintype.card V - 4) 2 ++ [1] := by
  constructor
  · intro heq
    rcases isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass.mp hB with h1 | h2 | h3
    · have := totalIrregularity_ge_four_mul_sub_six_of_isInBPlus h1 (by omega) hnot4; omega
    · exact (totalIrregularity_eq_four_mul_sub_ten_of_isInBPlusPlus_iff h2 hn7 hnot33).mp heq
    · exact (totalIrregularity_eq_four_mul_sub_ten_of_isInThetaClass_iff h3 (by omega) hnot33).mp
        heq
  · intro hds
    rw [totalIrregularity_eq_listTotalIrregularity, hds,
      listTotalIrregularity_bicyc_333_1 (by omega)]

end Theorem15

/-! ### 5. Concrete Extremal Witnesses Across `B_n^+`, `B_n^{++}`, and `Θ_n` -/

section ExtremalWitnesses

private lemma twoCoreIso_of_minDegree_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hMin2 : ∀ w : W, 2 ≤ H.degree w) :
    Nonempty (twoCore H ≃g H) := by
  have hAll : twoCoreSet H = Set.univ := Set.eq_univ_of_univ_subset
    (subset_twoCoreSet_of_minDegree_two fun z ↦ by
      rw [(H.induce Set.univ).ncard_neighborSet]
      let isoU : H.induce Set.univ ≃g H :=
        { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }
      rw [← isoU.degree_eq z]; exact hMin2 z.1)
  exact ⟨{ toEquiv := (Set.equivOfEq hAll).trans (Equiv.Set.univ W)
           map_rel_iff' := Iff.rfl }⟩

private lemma pendantCount_eq_zero_of_minDegree_two {W : Type*} [Fintype W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (hMin2 : ∀ w : W, 2 ≤ B.degree w) :
    pendantCount B = 0 := by
  rw [pendantCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have := hMin2 x
  omega

private lemma pendantCount_attachSinglePendant {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hMinB : ∀ w : W, 2 ≤ B.degree w) (w₀ : W) :
    pendantCount (B.attachPendants (fun w ↦ if w = w₀ then 1 else 0)) = 1 := by
  let count : W → ℕ := fun w ↦ if w = w₀ then 1 else 0
  rw [pendantCount_eq_card_filter]
  have hset : (Finset.univ.filter fun x ↦ (B.attachPendants count).degree x = 1) =
      {Sum.inr ⟨w₀, ⟨0, by simp [count]⟩⟩} := by
    ext (w | ⟨w, i⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        reduceCtorEq, iff_false]
      rw [degree_attachPendants_inl]
      have h2 := hMinB w; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        degree_attachPendants_inr B count ⟨w, i⟩, Finset.mem_singleton, Sum.inr.injEq,
        true_iff]
      by_cases hw : w = w₀
      · subst hw
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have hi := i.2
        simp only [count, ↓reduceIte] at hi
        change i.1 = 0
        omega
      · exfalso; have hi := i.2; simp [count, hw] at hi
  rw [hset, Finset.card_singleton]

private lemma twoCoreIso_attachSinglePendant {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hMin2 : ∀ w : W, 2 ≤ B.degree w) (w₀ : W) :
    Nonempty (twoCore (B.attachPendants (fun w ↦ if w = w₀ then 1 else 0)) ≃g B) := by
  classical
  let count : W → ℕ := fun w ↦ if w = w₀ then 1 else 0
  let G := B.attachPendants count
  obtain ⟨isoP⟩ := nonempty_deletePendantsTwoCoreIso G
  obtain ⟨isoB⟩ := twoCoreIso_of_minDegree_two B hMin2
  have hmem : ∀ x : W ⊕ Σ w : W, Fin (count w), x ∈ G.nonPendantSet ↔ ∃ w : W, x = Sum.inl w := by
    rintro (w | p)
    · simp only [Sum.inl.injEq, exists_eq', iff_true]
      intro hp
      have hd := degree_attachPendants_inl B count w
      have h2 := hMin2 w
      change (B.attachPendants count).degree (Sum.inl w) = 1 at hp
      omega
    · simp only [reduceCtorEq, exists_false, iff_false]
      intro hnp
      exact hnp (isPendant_attachPendants_inr B count p)
  let isoDel : G.deletePendants ≃g B :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦
            match x, hx with
            | Sum.inl w, _ => w
            | Sum.inr p, hx => False.elim (by obtain ⟨_, h⟩ := (hmem _).mp hx; cases h)
          invFun := fun w ↦ ⟨Sum.inl w, (hmem _).mpr ⟨w, rfl⟩⟩
          left_inv := by
            rintro ⟨w | p, hx⟩
            · rfl
            · obtain ⟨_, h⟩ := (hmem _).mp hx; cases h
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨w₁ | p₁, hx₁⟩ ⟨w₂ | p₂, hx₂⟩
        · exact Iff.rfl
        · obtain ⟨_, h⟩ := (hmem _).mp hx₂; cases h
        · obtain ⟨_, h⟩ := (hmem _).mp hx₁; cases h
        · obtain ⟨_, h⟩ := (hmem _).mp hx₁; cases h }
  have htwoDel : Nonempty (twoCore G.deletePendants ≃g twoCore B) := by
    have hMinDel : ∀ z : G.nonPendantSet, 2 ≤ G.deletePendants.degree z := fun z ↦ by
      rw [← isoDel.degree_eq z]; exact hMin2 (isoDel z)
    obtain ⟨isoTD⟩ := twoCoreIso_of_minDegree_two G.deletePendants hMinDel
    exact ⟨isoTD.trans (isoDel.trans isoB.symm)⟩
  obtain ⟨isoTD⟩ := htwoDel
  exact ⟨isoP.symm.trans (isoTD.trans isoB)⟩

/-- First and second minimal extremal witnesses in $B_n^+$ (`n ≥ 6`):
- `infinityGraph 3 (n - 2) 1` on `n` vertices belongs to $B_n^+$ with degree sequence
  `(4, 2, ..., 2)` and $\mathrm{irr}_t = 2 n - 2$;
- attaching one pendant at a degree-`2` cycle vertex of `infinityGraph 3 (n - 3) 1` produces a
  graph in $B_n^+$ on `n` vertices with degree sequence `(4, 3, 2, ..., 2, 1)` and
  $\mathrm{irr}_t = 4 n - 6$. -/
theorem exists_extremal_bPlus {n : ℕ} (hn6 : 6 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInBPlus G ∧
        degreeSeq G = 4 :: List.replicate (n - 1) 2 ∧
        totalIrregularity G = 2 * n - 2) ∧
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInBPlus G ∧
        degreeSeq G = 4 :: 3 :: List.replicate (n - 3) 2 ++ [1] ∧
        totalIrregularity G = 4 * n - 6) := by
  constructor
  · let G := infinityGraph 3 (n - 2) 1
    obtain ⟨hB, hMin2, hCard, _⟩ := infinityGraph_props (p := 3) (q := n - 2) (l := 1)
      le_rfl (by omega) le_rfl
    obtain ⟨isoC⟩ := twoCoreIso_of_minDegree_two G hMin2
    have hIn : IsInBPlus G := ⟨hB, 3, n - 2, le_rfl, by omega, ⟨isoC⟩⟩
    have hcard_eq : Fintype.card ((Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((1 - 1) + (n - 2) - 1)) = n :=
      hCard.trans (by omega)
    have hp0 : pendantCount G = 0 := pendantCount_eq_zero_of_minDegree_two G hMin2
    have hds := (pendantCount_eq_zero_iff_degreeSeq_bPlus hIn).mp hp0
    have hirr := (totalIrregularity_eq_of_isInBPlus_iff hIn (by omega)).mpr hds
    rw [hcard_eq] at hds hirr
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩
  · let B := infinityGraph 3 (n - 3) 1
    obtain ⟨hBB, hMinB, hCardB, hDegB⟩ := infinityGraph_props (p := 3) (q := n - 3) (l := 1)
      le_rfl (by omega) le_rfl
    simp only [↓reduceIte] at hDegB
    let w₀ : (Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((1 - 1) + (n - 3) - 1) :=
      Sum.inl (Sum.inr ⟨0, by omega⟩)
    let count := fun w ↦ if w = w₀ then 1 else 0
    let G := B.attachPendants count
    have hBG : G.IsBicyclic := (isBicyclic_attachPendants_iff B count).mpr hBB
    obtain ⟨isoCG⟩ := twoCoreIso_attachSinglePendant B hMinB w₀
    have hIn : IsInBPlus G := ⟨hBG, 3, n - 3, le_rfl, by omega, ⟨isoCG⟩⟩
    have hsum_c : ∑ w, count w = 1 := by simp [count]
    have hcard_eq : Fintype.card
        (((Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((1 - 1) + (n - 3) - 1)) ⊕
          Σ w, Fin (count w)) = n := by
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin, hCardB, hsum_c]
      omega
    have hw₀_ne : w₀ ≠ Sum.inl (Sum.inl ()) := fun h ↦ by simp [w₀] at h
    have hw₀_deg2 : B.degree w₀ = 2 := hDegB.2 w₀ hw₀_ne
    have hdeg_r : G.degree (Sum.inl (Sum.inl (Sum.inl ()))) = 4 := by
      change (B.attachPendants count).degree (Sum.inl (Sum.inl (Sum.inl ()))) = 4
      rw [degree_attachPendants_inl, show B.degree (Sum.inl (Sum.inl ())) = 4 from hDegB.1]
      simp [count, hw₀_ne.symm]
    have hdeg_w0 : G.degree (Sum.inl w₀) = 3 := by
      change (B.attachPendants count).degree (Sum.inl w₀) = 3
      rw [degree_attachPendants_inl]; simp [count, hw₀_deg2]
    have hp1 : pendantCount G = 1 := pendantCount_attachSinglePendant B hMinB w₀
    have hex3 :
        (∑ v, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3 := by
      have := bicyclic_excess_eq_pendantCount_add_two hBG; omega
    have hpos := one_le_ncard_neighborSet_of_connected hBG.1 (by omega)
    have hds : degreeSeq G = 4 :: 3 :: List.replicate (n - 3) 2 ++ [1] := by
      rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
      · exfalso
        have hmem3 : 3 ∈ degreeSeq G := by
          have hm := mem_degreeSeq_of_vertex G (Sum.inl w₀)
          rwa [G.ncard_neighborSet, hdeg_w0] at hm
        rw [hds5, hp1, show List.replicate 1 1 = [1] from rfl] at hmem3
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hmem3
        rcases hmem3 with (h | ⟨_, h⟩) | h <;> omega
      · rw [hp1, hcard_eq, show n - 2 - 1 = n - 3 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds43
        exact hds43
      · exfalso
        have hmem4 : 4 ∈ degreeSeq G := by
          have hm := mem_degreeSeq_of_vertex G (Sum.inl (Sum.inl (Sum.inl ())))
          rwa [G.ncard_neighborSet, hdeg_r] at hm
        rw [hds333, hp1, show List.replicate 1 1 = [1] from rfl] at hmem4
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hmem4
        rcases hmem4 with (h | h | h | ⟨_, h⟩) | h <;> omega
    have hirr : totalIrregularity G = 4 * n - 6 := by
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_bicyc_43_1 (by omega)]
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩

/-- First and second minimal extremal witnesses in $B_n^{++}$ for every `7 ≤ n`. -/
theorem exists_extremal_bPlusPlus {n : ℕ} (hn7 : 7 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInBPlusPlus G ∧
        degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2 ∧
        totalIrregularity G = 2 * n - 4) ∧
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInBPlusPlus G ∧
        degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1] ∧
        totalIrregularity G = 4 * n - 10) := by
  refine ⟨?_, ?_⟩
  · let G := infinityGraph 3 (n - 3) 2
    obtain ⟨hB, hMin2, hCard, _⟩ := infinityGraph_props (p := 3) (q := n - 3) (l := 2)
      le_rfl (by omega) (by omega)
    obtain ⟨isoC⟩ := twoCoreIso_of_minDegree_two G hMin2
    have hIn : IsInBPlusPlus G := ⟨hB, 3, n - 3, 2, le_rfl, by omega, le_rfl, ⟨isoC⟩⟩
    have hcard_eq : Fintype.card ((Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((2 - 1) + (n - 3) - 1)) = n :=
      hCard.trans (by omega)
    have hp0 : pendantCount G = 0 := pendantCount_eq_zero_of_minDegree_two G hMin2
    have hds := (pendantCount_eq_zero_iff_degreeSeq_two_branch hB
      (two_le_branchCount_of_isInBPlusPlus hIn)).mp hp0
    have hirr := (totalIrregularity_eq_of_isInBPlusPlus_iff hIn (by omega)).mpr hds
    rw [hcard_eq] at hds hirr
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩
  · let B := infinityGraph 3 (n - 4) 2
    obtain ⟨hBB, hMinB, hCardB, hDegB⟩ := infinityGraph_props (p := 3) (q := n - 4) (l := 2)
      le_rfl (by omega) (by omega)
    rw [ite_eq_right (by decide)] at hDegB
    let w₀ : (Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((2 - 1) + (n - 4) - 1) :=
      Sum.inl (Sum.inr ⟨0, by omega⟩)
    let count := fun w ↦ if w = w₀ then 1 else 0
    let G := B.attachPendants count
    have hBG : G.IsBicyclic := (isBicyclic_attachPendants_iff B count).mpr hBB
    obtain ⟨isoCG⟩ := twoCoreIso_attachSinglePendant B hMinB w₀
    have hIn : IsInBPlusPlus G := ⟨hBG, 3, n - 4, 2, le_rfl, by omega, le_rfl, ⟨isoCG⟩⟩
    have hsum_c : ∑ w, count w = 1 := by simp [count]
    have hcard_eq : Fintype.card
        (((Unit ⊕ Fin (0 + 3 - 1)) ⊕ Fin ((2 - 1) + (n - 4) - 1)) ⊕
          Σ w, Fin (count w)) = n := by
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin, hCardB, hsum_c]
      omega
    have hp1 : pendantCount G = 1 := pendantCount_attachSinglePendant B hMinB w₀
    have hle3 : ∀ x, (G.neighborSet x).ncard ≤ 3 := by
      rintro (w | p)
      · rw [G.ncard_neighborSet]
        change (B.attachPendants count).degree (Sum.inl w) ≤ 3
        rw [degree_attachPendants_inl]
        by_cases hw : w = w₀
        · subst hw
          have hdeg2 : B.degree w₀ = 2 :=
            hDegB.2.2 w₀ (fun h ↦ by simp [w₀] at h) (fun h ↦ by simp [w₀] at h)
          simp [count, hdeg2]
        · have hleB : B.degree w ≤ 3 := by
            by_cases hx1 : w = Sum.inl (Sum.inl ())
            · rw [hx1, hDegB.1]
            · by_cases hx2 : w = Sum.inr ⟨2 - 2, by omega⟩
              · rw [hx2, hDegB.2.1]
              · rw [hDegB.2.2 w hx1 hx2]; omega
          simpa [count, hw] using hleB
      · rw [G.ncard_neighborSet]
        change (B.attachPendants count).degree (Sum.inr p) ≤ 3
        rw [degree_attachPendants_inr]; omega
    have hex3 :
        (∑ v, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3 := by
      have := bicyclic_excess_eq_pendantCount_add_two hBG; omega
    have hpos := one_le_ncard_neighborSet_of_connected hBG.1 (by omega)
    have hds : degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1] := by
      rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
      · exfalso
        exact degreeSeq_ne_of_two_le_branchCount
          (two_le_branchCount_of_isInBPlusPlus hIn) (by decide) hds5
      · exfalso
        have h4 : 4 ∈ degreeSeq G := by rw [hds43]; simp
        rw [← Multiset.mem_coe, coe_degreeSeq] at h4
        obtain ⟨x, _, hx4⟩ := Multiset.mem_map.mp h4
        have := hle3 x; omega
      · rw [hp1, hcard_eq, show n - 3 - 1 = n - 4 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds333
        exact hds333
    have hirr : totalIrregularity G = 4 * n - 10 := by
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_bicyc_333_1 (by omega)]
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩

/-- First and second minimal extremal witnesses in $\Theta_n$ for every `5 ≤ n`. -/
theorem exists_extremal_theta {n : ℕ} (hn5 : 5 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInThetaClass G ∧
        degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2 ∧
        totalIrregularity G = 2 * n - 4) ∧
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = n ∧ IsInThetaClass G ∧
        degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1] ∧
        totalIrregularity G = 4 * n - 10) := by
  refine ⟨?_, ?_⟩
  · let G := thetaBicyclicGraph 3 (n - 1) 2
    obtain ⟨hB, hMin2, hCard, _, _, _⟩ := thetaBicyclicGraph_props (p := 3) (q := n - 1) (l := 2)
      le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
    obtain ⟨isoC⟩ := twoCoreIso_of_minDegree_two G hMin2
    have hIn : IsInThetaClass G :=
      ⟨hB, 3, n - 1, 2, le_rfl, by omega, le_rfl, by omega, by omega, by omega, ⟨isoC⟩⟩
    have hcard_eq : Fintype.card (Fin 2 ⊕ Σ e : Fin 3,
        Fin ((![2 - 1, 3 - 2 + 1, (n - 1) - 2 + 1] : Fin 3 → ℕ) e - 1)) = n :=
      hCard.trans (by omega)
    have hp0 : pendantCount G = 0 := pendantCount_eq_zero_of_minDegree_two G hMin2
    have hds := (pendantCount_eq_zero_iff_degreeSeq_two_branch hB
      (two_le_branchCount_of_isInThetaClass hIn)).mp hp0
    have hirr := (totalIrregularity_eq_of_isInThetaClass_iff hIn (by omega)).mpr hds
    rw [hcard_eq] at hds hirr
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩
  · let B := thetaBicyclicGraph 3 (n - 2) 2
    obtain ⟨hBB, hMinB, hCardB, hd0, hd1, hdinr⟩ :=
      thetaBicyclicGraph_props (p := 3) (q := n - 2) (l := 2)
        le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
    let w₀ : Fin 2 ⊕ Σ e : Fin 3,
        Fin ((![2 - 1, 3 - 2 + 1, (n - 2) - 2 + 1] : Fin 3 → ℕ) e - 1) :=
      Sum.inr ⟨1, ⟨0, by simp⟩⟩
    let count := fun w ↦ if w = w₀ then 1 else 0
    let G := B.attachPendants count
    have hBG : G.IsBicyclic := (isBicyclic_attachPendants_iff B count).mpr hBB
    obtain ⟨isoCG⟩ := twoCoreIso_attachSinglePendant B hMinB w₀
    have hIn : IsInThetaClass G :=
      ⟨hBG, 3, n - 2, 2, le_rfl, by omega, le_rfl, by omega, by omega, by omega, ⟨isoCG⟩⟩
    have hsum_c : ∑ w, count w = 1 := by simp [count]
    have hcard_eq : Fintype.card
        ((Fin 2 ⊕ Σ e : Fin 3,
          Fin ((![2 - 1, 3 - 2 + 1, (n - 2) - 2 + 1] : Fin 3 → ℕ) e - 1)) ⊕
          Σ w, Fin (count w)) = n := by
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin, hCardB, hsum_c]
      omega
    have hp1 : pendantCount G = 1 := pendantCount_attachSinglePendant B hMinB w₀
    have hle3 : ∀ x, (G.neighborSet x).ncard ≤ 3 := by
      rintro (w | p)
      · rw [G.ncard_neighborSet]
        change (B.attachPendants count).degree (Sum.inl w) ≤ 3
        rw [degree_attachPendants_inl]
        by_cases hw : w = w₀
        · subst hw
          have hdeg2 : B.degree w₀ = 2 := hdinr 1 ⟨0, by simp⟩
          simp [count, hdeg2]
        · have hleB : B.degree w ≤ 3 := by
            rcases w with b | ⟨e, i⟩
            · fin_cases b
              · change B.degree (Sum.inl 0) ≤ 3; rw [hd0]
              · change B.degree (Sum.inl 1) ≤ 3; rw [hd1]
            · rw [hdinr e i]; omega
          simpa [count, hw] using hleB
      · rw [G.ncard_neighborSet]
        change (B.attachPendants count).degree (Sum.inr p) ≤ 3
        rw [degree_attachPendants_inr]; omega
    have hex3 :
        (∑ v, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3 := by
      have := bicyclic_excess_eq_pendantCount_add_two hBG; omega
    have hpos := one_le_ncard_neighborSet_of_connected hBG.1 (by omega)
    have hds : degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1] := by
      rcases degreeSeq_of_excess_eq_three G hpos hex3 with hds5 | hds43 | hds333
      · exfalso
        exact degreeSeq_ne_of_two_le_branchCount
          (two_le_branchCount_of_isInThetaClass hIn) (by decide) hds5
      · exfalso
        have h4 : 4 ∈ degreeSeq G := by rw [hds43]; simp
        rw [← Multiset.mem_coe, coe_degreeSeq] at h4
        obtain ⟨x, _, hx4⟩ := Multiset.mem_map.mp h4
        have := hle3 x; omega
      · rw [hp1, hcard_eq, show n - 3 - 1 = n - 4 by omega,
          show List.replicate 1 1 = [1] from rfl] at hds333
        exact hds333
    have hirr : totalIrregularity G = 4 * n - 10 := by
      rw [totalIrregularity_eq_listTotalIrregularity, hds,
        listTotalIrregularity_bicyc_333_1 (by omega)]
    exact ⟨_, inferInstance, G, inferInstance, hcard_eq, hIn, hds, hirr⟩

/-- First, second, and third minimal total irregularities of bicyclic graphs: for every $n \ge 7$,
the values $2 n - 4 < 2 n - 2 < 4 n - 10$ are strictly ordered, all three are realized on
$n$-vertex bicyclic graphs, and every $n$-vertex bicyclic graph satisfies one of the three
equalities or $\mathrm{irr}_t(G) > 4 n - 10$. -/
theorem bicyclic_three_minimal_values {n : ℕ} (hn7 : 7 ≤ n) :
    (2 * n - 4 < 2 * n - 2 ∧ 2 * n - 2 < 4 * n - 10) ∧
      (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
        Fintype.card W = n ∧ G.IsBicyclic ∧
          degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2 ∧
          totalIrregularity G = 2 * n - 4) ∧
      (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
        Fintype.card W = n ∧ G.IsBicyclic ∧
          degreeSeq G = 4 :: List.replicate (n - 1) 2 ∧
          totalIrregularity G = 2 * n - 2) ∧
      (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
        Fintype.card W = n ∧ G.IsBicyclic ∧
          degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1] ∧
          totalIrregularity G = 4 * n - 10) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.IsBicyclic →
          (totalIrregularity G = 2 * n - 4 ∧
              degreeSeq G = 3 :: 3 :: List.replicate (n - 2) 2) ∨
            (totalIrregularity G = 2 * n - 2 ∧
              degreeSeq G = 4 :: List.replicate (n - 1) 2) ∨
            (totalIrregularity G = 4 * n - 10 ∧
              degreeSeq G = 3 :: 3 :: 3 :: List.replicate (n - 4) 2 ++ [1]) ∨
            4 * n - 10 < totalIrregularity G := by
  obtain ⟨⟨W2, iW2, G2, dG2, hc2, hIn2, hds2, hirr2⟩, _⟩ :=
    exists_extremal_bPlus (by omega : 6 ≤ n)
  obtain ⟨⟨W1, iW1, G1, dG1, hc1, hIn1, hds1, hirr1⟩,
    ⟨W3, iW3, G3, dG3, hc3, hIn3, hds3, hirr3⟩⟩ := exists_extremal_bPlusPlus hn7
  refine ⟨⟨by omega, by omega⟩,
    ⟨W1, iW1, G1, dG1, hc1, hIn1.1, hds1, hirr1⟩,
    ⟨W2, iW2, G2, dG2, hc2, hIn2.1, hds2, hirr2⟩,
    ⟨W3, iW3, G3, dG3, hc3, hIn3.1, hds3, hirr3⟩, ?_⟩
  intro V _ G _ hcard hB
  by_cases h33 : degreeSeq G = 3 :: 3 :: List.replicate (Fintype.card V - 2) 2
  · left
    have hirr := (totalIrregularity_eq_of_isBicyclic_iff hB (by omega)).mpr h33
    rw [hcard] at hirr h33
    exact ⟨hirr, h33⟩
  · by_cases h4 : degreeSeq G = 4 :: List.replicate (Fintype.card V - 1) 2
    · right; left
      have hirr := (totalIrregularity_eq_two_mul_sub_two_of_isBicyclic_iff hB (by omega) h33).mpr h4
      rw [hcard] at hirr h4
      exact ⟨hirr, h4⟩
    · have hge := totalIrregularity_ge_four_mul_sub_ten_of_isBicyclic hB (by omega) h33 h4
      by_cases heq3 : totalIrregularity G = 4 * Fintype.card V - 10
      · right; right; left
        have hds :=
          (totalIrregularity_eq_four_mul_sub_ten_of_isBicyclic_iff hB (by omega) h33 h4).mp heq3
        rw [hcard] at heq3 hds
        exact ⟨heq3, hds⟩
      · right; right; right
        rw [hcard] at hge heq3
        omega

end ExtremalWitnesses

end Papers.arxiv_1404_0931
