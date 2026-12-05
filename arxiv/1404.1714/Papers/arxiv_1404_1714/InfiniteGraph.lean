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

public import Papers.arxiv_1404_1714.Defs

/-!
# Structural Properties of the Infinite Jaco Graph `J_∞(a)` and Sequence `c_{a, n}`

This module establishes the fundamental degree, neighborhood, and monotonicity properties of
`infiniteJacoGraph a` and the companion sequence `jacoSeq a` from Section 1 of the paper.

## Main declarations

* `Papers.arxiv_1404_1714.infiniteJacoGraph_isOriented`,
  `infiniteJacoGraph_isLoopless`: `J_∞(a)` is an oriented (hence loopless) digraph.
* `Papers.arxiv_1404_1714.infOutDegree_add_infInDegree`, `infInDegree_succ_eq_or_add_one`,
  `infiniteJacoGraph_adj_between`, `infOutDegree_eq_pred_mul_add_jacoSeq`: Lemma 1.1(a)–(d).
* `Papers.arxiv_1404_1714.jacoSeq_succ_eq_or_add_one`, `infInDegree_eq_sub_jacoSeq`,
  `jacoSeq_mono`: Corollary 1.2 and monotonicity/bounds for `c_{a, n}`.
* `Papers.arxiv_1404_1714.jacoSeq_mul_add_jacoSeq_sub`: Lemma 1.3
  (`c_{a, a*k + c_{a, k} - b} = k` for `b < a`).

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Section 1, Lemma 1.1 (`main.tex:64-77`): `infOutDegree_add_infInDegree`,
    `infInDegree_succ_eq_or_add_one`, `infiniteJacoGraph_adj_between`,
    `infOutDegree_eq_pred_mul_add_jacoSeq`.
  * Section 1, Corollary 1.2 (`main.tex:78-80`): `infInDegree_eq_sub_jacoSeq`,
    `infInDegree_succ_eq_sub_jacoSeq_or`, `jacoSeq_succ_eq_or_add_one`.
  * Section 1, Lemma 1.3 (`main.tex:81-87`): `jacoSeq_mul_add_jacoSeq_sub`.

## Implementation notes

None in this module.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

private lemma card_toFinset_infInNeighborSet (a n : ℕ+) (h : (infInNeighborSet a n).Finite) :
    h.toFinset.card = infInDegree a n := by
  rw [infInDegree_def, ← Set.ncard_coe_finset h.toFinset, h.coe_toFinset]

/-! ### Orientation, Degree Bounds, and Reachability in `J_∞(a)` -/

/-- `J_∞(a)` is oriented (asymmetric): if `(v_i, v_j)` is an arc, `(v_j, v_i)` is not. -/
theorem infiniteJacoGraph_isOriented (a : ℕ+) : (infiniteJacoGraph a).IsOriented := by
  intro i j hij hji
  rw [infiniteJacoGraph_adj_iff] at hij hji
  exact lt_asymm hij.1 hji.1

/-- `J_∞(a)` is loopless. -/
theorem infiniteJacoGraph_isLoopless (a : ℕ+) : (infiniteJacoGraph a).IsLoopless :=
  (infiniteJacoGraph_isOriented a).isLoopless

/-- Every vertex `v_n` has `d^-(v_n) ≤ n - 1` (in particular `d^-(v_n) < n`). -/
theorem infInDegree_le_pred (a n : ℕ+) : infInDegree a n ≤ (n : ℕ) - 1 := by
  classical
  have hfin := infInNeighborSet_finite a n
  have hsub : hfin.toFinset.map ⟨PNat.val, PNat.coe_injective⟩ ⊆ Finset.Ico 1 (n : ℕ) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk
    have hadj : (infiniteJacoGraph a).Adj x n := by
      rw [← mem_infInNeighborSet_iff]
      exact hfin.mem_toFinset.mp hx
    rw [infiniteJacoGraph_adj_iff] at hadj
    exact Finset.mem_Ico.mpr ⟨x.pos, hadj.1⟩
  have hcard : (hfin.toFinset.map ⟨PNat.val, PNat.coe_injective⟩).card ≤ (n : ℕ) - 1 := by
    simpa [Nat.card_Ico] using Finset.card_le_card hsub
  rw [Finset.card_map, card_toFinset_infInNeighborSet] at hcard
  exact hcard

/-- Lower bound `(a + 1) * n - d^-(v_n) ≥ a * n + 1` in `J_∞(a)`. -/
theorem mul_add_one_le_sub_infInDegree (a n : ℕ+) :
    (a : ℕ) * (n : ℕ) + 1 ≤ ((a : ℕ) + 1) * (n : ℕ) - infInDegree a n := by
  have hle := infInDegree_le_pred a n
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hmul : ((a : ℕ) + 1) * (n : ℕ) = (a : ℕ) * (n : ℕ) + (n : ℕ) := by ring
  omega

/-- Every vertex `v_n` has an arc to `v_{n + 1}` in `J_∞(a)`. -/
theorem infiniteJacoGraph_adj_succ (a n : ℕ+) :
    (infiniteJacoGraph a).Adj n (n + 1) := by
  rw [infiniteJacoGraph_adj_iff]
  have hbd := mul_add_one_le_sub_infInDegree a n
  have han : (n : ℕ) ≤ (a : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_left _ a.pos
  refine ⟨Subtype.coe_lt_coe.mp (lt_add_one (n : ℕ)), ?_⟩
  change (n : ℕ) + 1 ≤ _
  omega

/-- Explicit formula `d^+(v_n) = a * n - d^-(v_n)`. -/
theorem infOutDegree_eq_mul_sub_infInDegree (a n : ℕ+) :
    infOutDegree a n = (a : ℕ) * (n : ℕ) - infInDegree a n := by
  classical
  have hfin := infOutNeighborSet_finite a n
  let M : ℕ := ((a : ℕ) + 1) * (n : ℕ) - infInDegree a n
  have hfin_eq : hfin.toFinset.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Ioc (n : ℕ) M := by
    ext j
    simp only [Finset.mem_map, Set.Finite.mem_toFinset, mem_infOutNeighborSet_iff,
      infiniteJacoGraph_adj_iff, Function.Embedding.coeFn_mk, Finset.mem_Ioc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx1, hx2⟩
    · rintro ⟨hj1, hj2⟩
      have hpos : 0 < j := lt_trans n.pos hj1
      exact ⟨⟨j, hpos⟩, ⟨hj1, hj2⟩, rfl⟩
  have hcard : infOutDegree a n = (Finset.Ioc (n : ℕ) M).card := by
    rw [infOutDegree_def, ← hfin.coe_toFinset, Set.ncard_coe_finset,
      ← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, hfin_eq]
  rw [hcard, Nat.card_Ioc]
  have hle := infInDegree_le_pred a n
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hmul : ((a : ℕ) + 1) * (n : ℕ) = (a : ℕ) * (n : ℕ) + (n : ℕ) := by ring
  dsimp [M]
  omega

/-- **Lemma 1.1(a)** (`main.tex:66`): `d^+(v_n) + d^-(v_n) = a * n` for all `n : ℕ+`. -/
theorem infOutDegree_add_infInDegree (a n : ℕ+) :
    infOutDegree a n + infInDegree a n = (a : ℕ) * (n : ℕ) := by
  rw [infOutDegree_eq_mul_sub_infInDegree]
  have hle := infInDegree_le_pred a n
  have han : (n : ℕ) ≤ (a : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_left _ a.pos
  have hn : 1 ≤ (n : ℕ) := n.pos
  omega

/-- Identity `(n : ℕ) + infOutDegree a n = ((a : ℕ) + 1) * n - infInDegree a n`. -/
theorem add_infOutDegree_eq_sub_infInDegree (a n : ℕ+) :
    (n : ℕ) + infOutDegree a n = ((a : ℕ) + 1) * (n : ℕ) - infInDegree a n := by
  rw [infOutDegree_eq_mul_sub_infInDegree]
  have hle := infInDegree_le_pred a n
  have han : (n : ℕ) ≤ (a : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_left _ a.pos
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hmul : ((a : ℕ) + 1) * (n : ℕ) = (a : ℕ) * (n : ℕ) + (n : ℕ) := by ring
  omega

/-- Adjacency characterization in terms of `infOutDegree`:
`(v_i, v_j) ∈ E(J_∞(a))` iff `i < j` and `j ≤ i + d^+(v_i)`. -/
theorem infiniteJacoGraph_adj_iff_le_add_infOutDegree (a i j : ℕ+) :
    (infiniteJacoGraph a).Adj i j ↔ i < j ∧ (j : ℕ) ≤ (i : ℕ) + infOutDegree a i := by
  rw [infiniteJacoGraph_adj_iff, add_infOutDegree_eq_sub_infInDegree]

/-- In-degree increases by at most `1` at each step: `d^-(v_{n + 1}) ≤ d^-(v_n) + 1`. -/
private lemma infInDegree_succ_le (a n : ℕ+) :
    infInDegree a (n + 1) ≤ infInDegree a n + 1 := by
  classical
  have hfin1 := infInNeighborSet_finite a (n + 1)
  have hfin0 := infInNeighborSet_finite a n
  have hsub : hfin1.toFinset ⊆ insert n hfin0.toFinset := by
    intro k hk
    have hadj : (infiniteJacoGraph a).Adj k (n + 1) := by
      rw [← mem_infInNeighborSet_iff]
      exact hfin1.mem_toFinset.mp hk
    rw [infiniteJacoGraph_adj_iff] at hadj
    have hlt : (k : ℕ) < (n : ℕ) + 1 := hadj.1
    rcases (by omega : (k : ℕ) = n ∨ (k : ℕ) < n) with hkn | hkn
    · have : k = n := Subtype.ext hkn
      subst this
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (hfin0.mem_toFinset.mpr ?_)
      rw [mem_infInNeighborSet_iff, infiniteJacoGraph_adj_iff]
      exact ⟨hkn, le_trans (Nat.le_succ _) hadj.2⟩
  have hcard := Finset.card_le_card hsub
  rw [card_toFinset_infInNeighborSet] at hcard
  exact hcard.trans ((Finset.card_insert_le _ _).trans (by rw [card_toFinset_infInNeighborSet]))

/-- Each step increases `n + d^+(v_n)` by at least `a ≥ 1`. -/
theorem add_infOutDegree_add_le_succ (a n : ℕ+) :
    (n : ℕ) + infOutDegree a n + (a : ℕ) ≤ ((n + 1 : ℕ+) : ℕ) + infOutDegree a (n + 1) := by
  rw [add_infOutDegree_eq_sub_infInDegree, add_infOutDegree_eq_sub_infInDegree]
  have h1 := infInDegree_succ_le a n
  have hle0 := infInDegree_le_pred a n
  have hle1 := infInDegree_le_pred a (n + 1)
  have hn : 1 ≤ (n : ℕ) := n.pos
  have ha : 1 ≤ (a : ℕ) := a.pos
  have han : (n : ℕ) ≤ (a : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_left _ a.pos
  have hmul0 : ((a : ℕ) + 1) * (n : ℕ) = (a : ℕ) * (n : ℕ) + (n : ℕ) := by ring
  have hmul1 : ((a : ℕ) + 1) * ((n + 1 : ℕ+) : ℕ) =
      ((a : ℕ) + 1) * (n : ℕ) + (a : ℕ) + 1 := by
    change ((a : ℕ) + 1) * ((n : ℕ) + 1) = _
    ring
  change _ ≤ ((a : ℕ) + 1) * ((n + 1 : ℕ+) : ℕ) - infInDegree a (n + 1)
  omega

/-- Strict monotonicity of the upper reach `n ↦ n + d^+(v_n) = (a + 1) * n - d^-(v_n)`. -/
theorem add_infOutDegree_strictMono (a : ℕ+) :
    StrictMono fun n : ℕ+ ↦ (n : ℕ) + infOutDegree a n := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show (i : ℕ) < (j : ℕ) from hij)
  have hj_eq : j = i + ⟨k + 1, Nat.succ_pos k⟩ := Subtype.ext hk
  rw [hj_eq]
  clear hij hk hj_eq
  induction k with
  | zero =>
    have hstep := add_infOutDegree_add_le_succ a i
    have ha : 1 ≤ (a : ℕ) := a.pos
    have hi : i + ⟨1, Nat.succ_pos 0⟩ = i + 1 := Subtype.ext rfl
    rw [hi]
    change (i : ℕ) + infOutDegree a i < ((i + 1 : ℕ+) : ℕ) + infOutDegree a (i + 1)
    omega
  | succ k ih =>
    have hsplit : i + ⟨k + 1 + 1, Nat.succ_pos _⟩ = i + ⟨k + 1, Nat.succ_pos _⟩ + 1 := by
      apply Subtype.ext
      change (i : ℕ) + (k + 1 + 1) = (i : ℕ) + (k + 1) + 1
      omega
    rw [hsplit]
    have hstep := add_infOutDegree_add_le_succ a (i + ⟨k + 1, Nat.succ_pos _⟩)
    have ha : 1 ≤ (a : ℕ) := a.pos
    change (i : ℕ) + infOutDegree a i <
      ((i + ⟨k + 1, Nat.succ_pos _⟩ + 1 : ℕ+) : ℕ) +
        infOutDegree a (i + ⟨k + 1, Nat.succ_pos _⟩ + 1)
    change (i : ℕ) + infOutDegree a i <
      ((i + ⟨k + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) +
        infOutDegree a (i + ⟨k + 1, Nat.succ_pos _⟩) at ih
    omega

/-- **Lemma 1.1(c)** (`main.tex:68`): if `(v_i, v_k) ∈ E(J_∞(a))` and `i < j < k`, then
`(v_j, v_k) ∈ E(J_∞(a))`. -/
theorem infiniteJacoGraph_adj_between {a i j k : ℕ+}
    (hik : (infiniteJacoGraph a).Adj i k) (hij : i < j) (hjk : j < k) :
    (infiniteJacoGraph a).Adj j k := by
  rw [infiniteJacoGraph_adj_iff_le_add_infOutDegree] at hik ⊢
  exact ⟨hjk, le_trans hik.2 (le_of_lt (add_infOutDegree_strictMono a hij))⟩

/-- **Lemma 1.1(b)** (`main.tex:67`): `d^-(v_{n + 1}) ∈ {d^-(v_n), d^-(v_n) + 1}` for all
`n : ℕ+`. -/
theorem infInDegree_succ_eq_or_add_one (a n : ℕ+) :
    infInDegree a (n + 1) = infInDegree a n ∨ infInDegree a (n + 1) = infInDegree a n + 1 := by
  classical
  have hle_succ := infInDegree_succ_le a n
  have hfin0 := infInNeighborSet_finite a n
  have hfin1 := infInNeighborSet_finite a (n + 1)
  have hn1 : n ∈ hfin1.toFinset := by
    rw [Set.Finite.mem_toFinset, mem_infInNeighborSet_iff]
    exact infiniteJacoGraph_adj_succ a n
  have hn0 : n ∉ hfin0.toFinset := by
    rw [Set.Finite.mem_toFinset, mem_infInNeighborSet_iff, infiniteJacoGraph_adj_iff]
    exact fun h ↦ lt_irrefl n h.1
  let S_drop : Finset ℕ+ := hfin0.toFinset.filter fun k : ℕ+ ↦ (k : ℕ) + infOutDegree a k = (n : ℕ)
  have hdrop_card : S_drop.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    have hxeq := (Finset.mem_filter.mp hx).2
    have hyeq := (Finset.mem_filter.mp hy).2
    exact (add_infOutDegree_strictMono a).injective (hxeq.trans hyeq.symm)
  have hkeep_sub : hfin0.toFinset \ S_drop ⊆ hfin1.toFinset.erase n := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hk
    have hk0 : k ∈ hfin0.toFinset := hk.1
    have hne : (k : ℕ) + infOutDegree a k ≠ (n : ℕ) := hk.2 hk0
    have hadj : (infiniteJacoGraph a).Adj k n :=
      (mem_infInNeighborSet_iff a n k).mp (hfin0.mem_toFinset.mp hk0)
    rw [infiniteJacoGraph_adj_iff_le_add_infOutDegree] at hadj
    refine Finset.mem_erase.mpr ⟨ne_of_lt hadj.1, hfin1.mem_toFinset.mpr ?_⟩
    rw [mem_infInNeighborSet_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree]
    refine ⟨lt_trans hadj.1 (Subtype.coe_lt_coe.mp (lt_add_one (n : ℕ))), ?_⟩
    change (n : ℕ) + 1 ≤ (k : ℕ) + infOutDegree a k
    omega
  have hcard_le : infInDegree a n ≤ infInDegree a (n + 1) := by
    have h0 := card_toFinset_infInNeighborSet a n hfin0
    have h1 := card_toFinset_infInNeighborSet a (n + 1) hfin1
    have hsdiff := Finset.card_sdiff_add_card_inter hfin0.toFinset S_drop
    have hinter : hfin0.toFinset ∩ S_drop = S_drop :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hsdiff
    have hkeep := Finset.card_le_card hkeep_sub
    rw [Finset.card_erase_of_mem hn1] at hkeep
    have hpos1 : 1 ≤ hfin1.toFinset.card := Finset.card_pos.mpr ⟨n, hn1⟩
    omega
  omega

/-- Out-degree is monotone nondecreasing: `d^+(v_n) ≤ d^+(v_{n + 1})` (`main.tex:78-80`). -/
theorem infOutDegree_succ_ge (a n : ℕ+) : infOutDegree a n ≤ infOutDegree a (n + 1) := by
  have h0 := infOutDegree_add_infInDegree a n
  have h1 := infOutDegree_add_infInDegree a (n + 1)
  have hle := infInDegree_succ_le a n
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hmul : (a : ℕ) * ((n + 1 : ℕ+) : ℕ) = (a : ℕ) * (n : ℕ) + (a : ℕ) := by
    change (a : ℕ) * ((n : ℕ) + 1) = _
    ring
  rw [hmul] at h1
  omega

/-- Out-degree in `J_∞(a)` is monotone: `i ≤ j → d^+(v_i) ≤ d^+(v_j)`. -/
theorem infOutDegree_mono (a : ℕ+) : Monotone (infOutDegree a) := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : i = j := by simpa using hk.symm
    subst this
    rfl
  · have hj_eq : j = i + ⟨k, hkpos⟩ := Subtype.ext hk
    rw [hj_eq]
    clear hij hk hj_eq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    induction m with
    | zero =>
      have hi : i + ⟨1, Nat.succ_pos 0⟩ = i + 1 := Subtype.ext rfl
      rw [hi]
      exact infOutDegree_succ_ge a i
    | succ m ih =>
      have hsplit : i + ⟨m + 1 + 1, Nat.succ_pos _⟩ = i + ⟨m + 1, Nat.succ_pos _⟩ + 1 := by
        apply Subtype.ext
        change (i : ℕ) + (m + 1 + 1) = (i : ℕ) + (m + 1) + 1
        omega
      rw [hsplit]
      exact le_trans (ih (Nat.succ_pos m)) (infOutDegree_succ_ge a _)

/-! ### Well-Definedness and Minimality Properties of `c_{a, n}` (`jacoSeq`) -/

/-- Basic bounds and minimality specification for `jacoSeq a n`:
for `n ≥ 1`, `1 ≤ c_{a, n} ≤ n`; and for `n ≥ 2`, `c_{a, n} < n`,
`a * c_{a, n} + c_{a, c_{a, n}} ≥ n`, and `c_{a, n}` is the smallest index `< n` with this
property. -/
theorem jacoSeq_spec (a : ℕ+) :
    ∀ n : ℕ, (1 ≤ n → 1 ≤ jacoSeq a n ∧ jacoSeq a n ≤ n) ∧
      (2 ≤ n → jacoSeq a n < n ∧
        n ≤ (a : ℕ) * jacoSeq a n + jacoSeq a (jacoSeq a n) ∧
        ∀ k < n, n ≤ (a : ℕ) * k + jacoSeq a k → jacoSeq a n ≤ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ by simp, fun h ↦ by omega⟩
    · have hm1_pos : 1 ≤ m + 1 := Nat.succ_pos m
      have hm1_bd := (ih (m + 1) (by omega)).1 hm1_pos
      have ha : 1 ≤ (a : ℕ) := a.pos
      let S := (Finset.range (m + 2)).filter fun k ↦ m + 2 ≤ (a : ℕ) * k + jacoSeq a k
      have hmem : m + 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hmul : m + 1 ≤ (a : ℕ) * (m + 1) := Nat.le_mul_of_pos_left _ a.pos
        omega
      have hne : S.Nonempty := ⟨m + 1, hmem⟩
      obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image S id hne
      have hmin : S.min = some k₀ := by
        refine le_antisymm (Finset.min_le hk₀_mem) ?_
        exact Finset.le_min fun k hk ↦ WithTop.coe_le_coe.mpr (hk₀_min k hk)
      have hval : jacoSeq a (m + 2) = k₀ := by
        rw [jacoSeq_add_two_def]
        change S.min.getD (m + 1) = k₀
        rw [hmin]
        rfl
      rw [hval]
      obtain ⟨hk₀_lt, hk₀_sat⟩ := Finset.mem_filter.mp hk₀_mem
      rw [Finset.mem_range] at hk₀_lt
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have : k₀ = 0 := by omega
        subst this
        simp at hk₀_sat
      refine ⟨fun _ ↦ ⟨hk₀_pos, le_of_lt hk₀_lt⟩, fun _ ↦ ⟨hk₀_lt, hk₀_sat, fun k hk hsat ↦ ?_⟩⟩
      exact hk₀_min k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hsat⟩)

/-- For `n ≥ 1`, `1 ≤ c_{a, n}`. -/
theorem one_le_jacoSeq {a : ℕ+} {n : ℕ} (hn : 1 ≤ n) : 1 ≤ jacoSeq a n :=
  ((jacoSeq_spec a n).1 hn).1

/-- For `n ≥ 1`, `c_{a, n} ≤ n`. -/
theorem jacoSeq_le_self (a : ℕ+) (n : ℕ) : jacoSeq a n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ((jacoSeq_spec a n).1 hn).2

/-- For `n ≥ 2`, `c_{a, n} < n`. -/
theorem jacoSeq_lt_self {a : ℕ+} {n : ℕ} (hn : 2 ≤ n) : jacoSeq a n < n :=
  ((jacoSeq_spec a n).2 hn).1

/-- For `n ≥ 2`, `n ≤ a * c_{a, n} + c_{a, c_{a, n}}`. -/
theorem le_mul_jacoSeq_add {a : ℕ+} {n : ℕ} (hn : 2 ≤ n) :
    n ≤ (a : ℕ) * jacoSeq a n + jacoSeq a (jacoSeq a n) :=
  ((jacoSeq_spec a n).2 hn).2.1

/-- Minimality property of `c_{a, n}` for `n ≥ 2`: if `k < n` and `n ≤ a * k + c_{a, k}`, then
`c_{a, n} ≤ k`. -/
theorem jacoSeq_le_of_le_mul_add {a : ℕ+} {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hsat : n ≤ (a : ℕ) * k + jacoSeq a k) : jacoSeq a n ≤ k :=
  ((jacoSeq_spec a n).2 hn).2.2 k hk hsat

/-- **Lemma 1.1(d)** (`main.tex:69`): `d^+(v_n) = (a - 1) * n + c_{a, n}` for all `n : ℕ+`. -/
theorem infOutDegree_eq_pred_mul_add_jacoSeq (a : ℕ+) :
    ∀ n : ℕ+, infOutDegree a n = ((a : ℕ) - 1) * (n : ℕ) + jacoSeq a n := by
  intro n
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  revert n
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hm
    rcases m with _ | m'
    · have hn1 : n = 1 := Subtype.ext hm
      subst hn1
      have ha : 1 ≤ (a : ℕ) := a.pos
      simp [infOutDegree_eq_mul_sub_infInDegree]
      omega
    · have hn2 : 2 ≤ (n : ℕ) := by omega
      have hfin := infInNeighborSet_finite a n
      have hne : hfin.toFinset.Nonempty := by
        let n_pred : ℕ+ := ⟨(n : ℕ) - 1, by omega⟩
        have hadj : (infiniteJacoGraph a).Adj n_pred n := by
          have : n = n_pred + 1 := Subtype.ext (by change (n : ℕ) = ((n : ℕ) - 1) + 1; omega)
          rw [this]
          exact infiniteJacoGraph_adj_succ a n_pred
        exact ⟨n_pred, hfin.mem_toFinset.mpr ((mem_infInNeighborSet_iff a n n_pred).mpr hadj)⟩
      let ℓ := hfin.toFinset.min' hne
      have hℓ_mem : (infiniteJacoGraph a).Adj ℓ n := by
        rw [← mem_infInNeighborSet_iff, ← hfin.coe_toFinset]
        exact hfin.toFinset.min'_mem hne
      have hℓ_lt : ℓ < n := by
        rw [infiniteJacoGraph_adj_iff] at hℓ_mem
        exact hℓ_mem.1
      have hℓ_min : ∀ k : ℕ+, (infiniteJacoGraph a).Adj k n → ℓ ≤ k := fun k hk ↦
        hfin.toFinset.min'_le k (hfin.mem_toFinset.mpr ((mem_infInNeighborSet_iff a n k).mpr hk))
      have hset_eq :
          hfin.toFinset.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Ico (ℓ : ℕ) (n : ℕ) := by
        ext k
        simp only [Finset.mem_map, Set.Finite.mem_toFinset, mem_infInNeighborSet_iff,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxl := hℓ_min x hx
          rw [infiniteJacoGraph_adj_iff] at hx
          exact ⟨hxl, hx.1⟩
        · rintro ⟨hk1, hk2⟩
          have hkpos : 0 < k := lt_of_lt_of_le ℓ.pos hk1
          let k' : ℕ+ := ⟨k, hkpos⟩
          refine ⟨k', ?_, rfl⟩
          rcases eq_or_lt_of_le hk1 with hkeq | hklt
          · have : k' = ℓ := Subtype.ext hkeq.symm
            exact this ▸ hℓ_mem
          · exact infiniteJacoGraph_adj_between hℓ_mem hklt hk2
      have hin_eq : infInDegree a n = (n : ℕ) - (ℓ : ℕ) := by
        rw [← card_toFinset_infInNeighborSet a n hfin,
          ← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, hset_eq, Nat.card_Ico]
      have hout_eq : infOutDegree a n = ((a : ℕ) - 1) * (n : ℕ) + (ℓ : ℕ) := by
        have hsum := infOutDegree_add_infInDegree a n
        have ha : 1 ≤ (a : ℕ) := a.pos
        have hℓn : (ℓ : ℕ) ≤ (n : ℕ) := le_of_lt hℓ_lt
        rw [hin_eq] at hsum
        zify [ha, hℓn] at hsum ⊢
        linarith
      have h_equiv : ∀ k : ℕ+, k < n →
          ((infiniteJacoGraph a).Adj k n ↔ (n : ℕ) ≤ (a : ℕ) * (k : ℕ) + jacoSeq a k) := by
        intro k hk
        have hkm : (k : ℕ) - 1 < m' + 1 := by
          have hk' : (k : ℕ) < (n : ℕ) := hk
          omega
        have hk_ih := ih ((k : ℕ) - 1) hkm k (by have := k.pos; omega)
        rw [infiniteJacoGraph_adj_iff_le_add_infOutDegree, hk_ih]
        have ha : 1 ≤ (a : ℕ) := a.pos
        have hmul : (k : ℕ) + ((a : ℕ) - 1) * (k : ℕ) = (a : ℕ) * (k : ℕ) := by
          zify [ha]; ring
        rw [← add_assoc, hmul]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩
      have hℓ_le : (ℓ : ℕ) ≤ jacoSeq a n := by
        have hc_lt := jacoSeq_lt_self hn2 (a := a)
        have hc_pos := one_le_jacoSeq (a := a) (n := n) (by omega)
        let c' : ℕ+ := ⟨jacoSeq a n, hc_pos⟩
        have hc_adj : (infiniteJacoGraph a).Adj c' n :=
          (h_equiv c' hc_lt).mpr (le_mul_jacoSeq_add hn2)
        exact hℓ_min c' hc_adj
      have hc_le : jacoSeq a n ≤ (ℓ : ℕ) := by
        refine jacoSeq_le_of_le_mul_add hn2 hℓ_lt ?_
        exact (h_equiv ℓ hℓ_lt).mp hℓ_mem
      rw [hout_eq, Nat.le_antisymm hc_le hℓ_le]

/-- **Corollary 1.2 (part 1)** (`main.tex:79`): `d^-(v_n) = n - c_{a, n}` for all `n : ℕ+`. -/
theorem infInDegree_eq_sub_jacoSeq (a n : ℕ+) :
    infInDegree a n = (n : ℕ) - jacoSeq a n := by
  have h1 := infOutDegree_add_infInDegree a n
  have h2 := infOutDegree_eq_pred_mul_add_jacoSeq a n
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hc := jacoSeq_le_self a n
  zify [ha, hc] at h1 h2 ⊢
  linarith

/-- **Corollary 1.2 (part 2)** (`main.tex:79`):
`d^-(v_{n + 1}) = (n + 1) - c_{a, n + 1} ∈ {n - c_{a, n}, n - c_{a, n} + 1}`. -/
theorem infInDegree_succ_eq_sub_jacoSeq_or (a n : ℕ+) :
    infInDegree a (n + 1) = (n : ℕ) - jacoSeq a n ∨
      infInDegree a (n + 1) = (n : ℕ) - jacoSeq a n + 1 := by
  rw [← infInDegree_eq_sub_jacoSeq a n]
  exact infInDegree_succ_eq_or_add_one a n

/-- **Corollary 1.2 (part 3)** (`main.tex:80`):
for all `n : ℕ`, `c_{a, n + 1} ∈ {c_{a, n}, c_{a, n} + 1}`. -/
theorem jacoSeq_succ_eq_or_add_one (a : ℕ+) (n : ℕ) :
    jacoSeq a (n + 1) = jacoSeq a n ∨ jacoSeq a (n + 1) = jacoSeq a n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · right; simp
  · let n' : ℕ+ := ⟨n, hn⟩
    have h0 := infInDegree_eq_sub_jacoSeq a n'
    have h1 := infInDegree_eq_sub_jacoSeq a (n' + 1)
    have hstep := infInDegree_succ_eq_or_add_one a n'
    have hc0 := jacoSeq_le_self a n
    have hc1 := jacoSeq_le_self a (n + 1)
    change infInDegree a (n' + 1) = n + 1 - jacoSeq a (n + 1) at h1
    change infInDegree a n' = n - jacoSeq a n at h0
    rcases hstep with h | h <;> omega

/-- `jacoSeq a` is monotone nondecreasing on `ℕ`. -/
theorem jacoSeq_mono (a : ℕ+) : Monotone (jacoSeq a) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases jacoSeq_succ_eq_or_add_one a n with h | h <;> omega

/-- Strict monotonicity of `n ↦ a * n + c_{a, n}` on `ℕ`. -/
theorem mul_add_jacoSeq_strictMono (a : ℕ+) :
    StrictMono fun n : ℕ ↦ (a : ℕ) * n + jacoSeq a n := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hmono := jacoSeq_mono a (Nat.le_succ n)
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hmul : (a : ℕ) * (n + 1) = (a : ℕ) * n + (a : ℕ) := by ring
  rw [Nat.succ_eq_add_one] at hmono
  omega

/-- **Lemma 1.3** (`main.tex:81-87`): for `k : ℕ+` and `0 ≤ b < a`,
`c_{a, a * k + c_{a, k} - b} = k`. -/
theorem jacoSeq_mul_add_jacoSeq_sub (a k : ℕ+) {b : ℕ} (hb : b < a) :
    jacoSeq a ((a : ℕ) * (k : ℕ) + jacoSeq a k - b) = k := by
  let ℓ : ℕ := (a : ℕ) * (k : ℕ) + jacoSeq a k - b
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have ha1 : 1 ≤ (a : ℕ) := a.pos
  have hc1 : 1 ≤ jacoSeq a k := one_le_jacoSeq hk1
  have hba : b + 1 ≤ (a : ℕ) := hb
  have hmul_k : (a : ℕ) * ((k : ℕ) - 1) + (a : ℕ) = (a : ℕ) * (k : ℕ) := by
    zify [ha1, hk1]; ring
  have hk_le_mul : (k : ℕ) - 1 ≤ (a : ℕ) * ((k : ℕ) - 1) := Nat.le_mul_of_pos_left _ a.pos
  have hℓ_gt_k : (k : ℕ) < ℓ := by
    dsimp [ℓ]
    omega
  have hℓ2 : 2 ≤ ℓ := by omega
  have hle_k : jacoSeq a ℓ ≤ k := by
    refine jacoSeq_le_of_le_mul_add hℓ2 hℓ_gt_k ?_
    dsimp [ℓ]
    omega
  have hk_le : (k : ℕ) ≤ jacoSeq a ℓ := by
    by_contra hlt
    have hj_lt : jacoSeq a ℓ < (k : ℕ) := by omega
    have hsat := le_mul_jacoSeq_add hℓ2 (a := a)
    have hj_le_pred : jacoSeq a ℓ ≤ (k : ℕ) - 1 := by omega
    have hmono : jacoSeq a (jacoSeq a ℓ) ≤ jacoSeq a k :=
      jacoSeq_mono a (le_of_lt hj_lt)
    have hmul_le : (a : ℕ) * jacoSeq a ℓ ≤ (a : ℕ) * ((k : ℕ) - 1) :=
      Nat.mul_le_mul_left _ hj_le_pred
    have hcontra : (a : ℕ) * jacoSeq a ℓ + jacoSeq a (jacoSeq a ℓ) < ℓ := by
      dsimp [ℓ]
      omega
    omega
  exact le_antisymm hle_k hk_le

end Papers.arxiv_1404_1714
