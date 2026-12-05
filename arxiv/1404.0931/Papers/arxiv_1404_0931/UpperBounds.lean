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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_1404_0931.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abdo--Dimitrov Upper Bounds on Total Irregularity

Complete proofs under standard Lean axioms of the Abdo--Dimitrov upper bounds cited in Section 1
(lines 138--143) of Yingxue Zhu, Lihua You, and Jieshan Yang, *The Minimal Total Irregularity of
Graphs* (`main.tex`, `arXiv:1404.0931v1`, dated 2014-04-03):

1. For every simple graph `G` on $n$ vertices,
   $\mathrm{irr}_t(G) \le \frac{1}{12}(2 n^3 - 3 n^2 - 2 n + 3)$ (`totalIrregularity_le_cubic`).
2. For every tree `G` on $n$ vertices, $\mathrm{irr}_t(G) \le (n - 1)(n - 2)$
   (`totalIrregularity_le_mul_of_isTree`), with equality if and only if `G` is a star graph
   (`totalIrregularity_eq_mul_iff_of_isTree`).

## Main declarations

* `Papers.«arxiv-1404.0931».totalIrregularity_le_cubic`
* `Papers.«arxiv-1404.0931».totalIrregularity_le_mul_of_isTree`
* `Papers.«arxiv-1404.0931».totalIrregularity_eq_mul_iff_of_isTree`

## Source correspondence

* Section 1, cited Theorem (`\cite{2012a}`, lines 138--143): `totalIrregularity_le_cubic`,
  `totalIrregularity_le_mul_of_isTree`, `totalIrregularity_eq_mul_iff_of_isTree`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

section AbdoDimitrovBounds

private lemma abel_pair_sum (n : ℕ) (D : ℕ → ℤ) (hD0 : D 0 = 0) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, ((n : ℤ) - 1 - 2 * (k : ℤ)) * (D (k + 1) - D k) =
      ((n : ℤ) + 1 - 2 * (m : ℤ)) * D m + 2 * ∑ k ∈ Finset.range m, D k
  | 0 => by simp [hD0]
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, abel_pair_sum n D hD0 m]
    push_cast
    ring

private lemma quad_sum_formula (N : ℤ) :
    ∀ M : ℕ, 6 * ∑ k ∈ Finset.range M, (k : ℤ) * (N - (k : ℤ)) =
      (M : ℤ) * ((M : ℤ) - 1) * (3 * N - 2 * (M : ℤ) + 1)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, quad_sum_formula N M]
    push_cast
    ring

private lemma prefix_suffix_degree_diff_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (t : ℕ) (ht : 2 * t ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < t), (H.degree i : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - t ≤ j.1), (H.degree j : ℤ)) ≤
      (t : ℤ) * ((n : ℤ) - 1 - (t : ℤ)) := by
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < t
  set T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ n - t ≤ j.1
  set U : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ t ≤ w.1 ∧ w.1 < n - t
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  have hSU : Disjoint (S ∪ T) U := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    have h2 := (Finset.mem_filter.mp hi2).2
    rcases Finset.mem_union.mp hi1 with h1 | h1
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have huniv : S ∪ T ∪ U = Finset.univ := by
    ext w
    simp only [S, T, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := w.2
    omega
  have hcardS : S.card = t := by
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    |>.trans (Finset.card_range t)
  have hcardT : T.card = t := by
    refine Finset.card_bij (fun j _ ↦ j.1 - (n - t))
      (fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; have := j.2
        exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega))
      (fun k hk ↦ by
        have := Finset.mem_range.mp hk
        exact ⟨⟨n - t + k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    |>.trans (Finset.card_range t)
  have hcardU : U.card = n - 2 * t := by
    have hc : (S ∪ T ∪ U).card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hSU, Finset.card_union_of_disjoint hST,
      hcardS, hcardT] at hc
    omega
  have hdeg : ∀ u : Fin n, (H.degree u : ℤ) =
      (∑ w ∈ S, if H.Adj u w then (1 : ℤ) else 0) +
        (∑ w ∈ T, if H.Adj u w then (1 : ℤ) else 0) +
        (∑ w ∈ U, if H.Adj u w then (1 : ℤ) else 0) := fun u ↦ by
    rw [← Finset.sum_union hST, ← Finset.sum_union hSU, huniv,
      ← H.card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset u = Finset.univ.filter (H.Adj u) := by
      ext w; simp [mem_neighborFinset]
    rw [hnf, Finset.card_filter]
    push_cast
    rfl
  simp only [hdeg, Finset.sum_add_distrib]
  have hST_cancel :
      (∑ i ∈ S, ∑ w ∈ T, if H.Adj i w then (1 : ℤ) else 0) =
        ∑ j ∈ T, ∑ w ∈ S, if H.Adj j w then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [H.adj_comm]
  have hSS : (∑ i ∈ S, ∑ w ∈ S, if H.Adj i w then (1 : ℤ) else 0) ≤ (t : ℤ) * ((t : ℤ) - 1) := by
    have h1 : (∑ i ∈ S, ∑ w ∈ S, if H.Adj i w then (1 : ℤ) else 0) ≤
        ∑ i ∈ S, ∑ _ ∈ S.erase i, (1 : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : (∑ w ∈ S, if H.Adj i w then (1 : ℤ) else 0) =
          ∑ w ∈ S.erase i, if H.Adj i w then (1 : ℤ) else 0 := by
        by_cases hi : i ∈ S
        · rw [← Finset.sum_erase_add _ _ hi]
          simp
        · rw [Finset.erase_eq_of_notMem hi]
      rw [h0]
      exact Finset.sum_le_sum fun w _ ↦ by split_ifs <;> omega
    refine h1.trans ?_
    have h2 : (∑ i ∈ S, ∑ _ ∈ S.erase i, (1 : ℤ)) = ∑ _ ∈ S, ((t : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hcardS]
      have ht1 : 1 ≤ t := by have := (Finset.mem_filter.mp hi).2; omega
      simp [ht1]
    rw [h2, Finset.sum_const, hcardS]
    simp
  have hSU_le : (∑ i ∈ S, ∑ w ∈ U, if H.Adj i w then (1 : ℤ) else 0) ≤
      (t : ℤ) * ((n : ℤ) - 2 * (t : ℤ)) := by
    have h1 : (∑ i ∈ S, ∑ w ∈ U, if H.Adj i w then (1 : ℤ) else 0) ≤
        ∑ _ ∈ S, ∑ _ ∈ U, (1 : ℤ) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    refine h1.trans ?_
    rw [Finset.sum_const, Finset.sum_const, hcardS, hcardU, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hcast : ((n - 2 * t : ℕ) : ℤ) = (n : ℤ) - 2 * (t : ℤ) := by omega
    rw [hcast]
  have hTT_nonneg : 0 ≤ ∑ j ∈ T, ∑ w ∈ T, if H.Adj j w then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  have hTU_nonneg : 0 ≤ ∑ j ∈ T, ∑ w ∈ U, if H.Adj j w then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  linarith

private lemma antitone_linear_totalIrregularity {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hanti : Antitone fun i : Fin n ↦ H.degree i) :
    (totalIrregularity H : ℤ) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * (H.degree i : ℤ) := by
  have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_totalIrregularity_degree H)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h2
  have hlin : (∑ u : Fin n, ∑ v : Fin n,
        (Int.natAbs ((H.degree u : ℤ) - (H.degree v : ℤ)) : ℤ)) =
      2 * ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * (H.degree i : ℤ) := by
    have hterm : ∀ u v : Fin n,
        (Int.natAbs ((H.degree u : ℤ) - (H.degree v : ℤ)) : ℤ) =
          if u.1 ≤ v.1 then (H.degree u : ℤ) - (H.degree v : ℤ)
          else (H.degree v : ℤ) - (H.degree u : ℤ) := fun u v ↦ by
      split_ifs with huv
      · have hle : H.degree v ≤ H.degree u := hanti huv; omega
      · have hle : H.degree u ≤ H.degree v := hanti (by omega); omega
    simp only [hterm]
    have hsplit : ∀ u : Fin n,
        (∑ v : Fin n, if u.1 ≤ v.1 then (H.degree u : ℤ) - (H.degree v : ℤ)
          else (H.degree v : ℤ) - (H.degree u : ℤ)) =
        (∑ v : Fin n, if u.1 < v.1 then (H.degree u : ℤ) - (H.degree v : ℤ) else 0) +
        (∑ v : Fin n, if v.1 < u.1 then (H.degree v : ℤ) - (H.degree u : ℤ) else 0) := fun u ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : u.1 < v.1
      · have h2' : ¬v.1 < u.1 := by omega
        have h3' : u.1 ≤ v.1 := by omega
        simp [h1, h2', h3']
      · by_cases h2' : v.1 < u.1
        · have h3' : ¬u.1 ≤ v.1 := by omega
          simp [h1, h2', h3']
        · have heq : u = v := Fin.ext (by omega)
          subst heq
          simp
    simp only [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ u : Fin n, ∑ v : Fin n,
          if v.1 < u.1 then (H.degree v : ℤ) - (H.degree u : ℤ) else 0) =
        ∑ v : Fin n, ∑ u : Fin n,
          if v.1 < u.1 then (H.degree v : ℤ) - (H.degree u : ℤ) else 0 := Finset.sum_comm
    rw [hswap, ← two_mul]
    congr 1
    have h1 : (∑ u : Fin n, ∑ v : Fin n,
          if u.1 < v.1 then (H.degree u : ℤ) - (H.degree v : ℤ) else 0) =
        (∑ u : Fin n, ((Finset.univ.filter fun v : Fin n ↦ u.1 < v.1).card : ℤ) *
          (H.degree u : ℤ)) -
        (∑ v : Fin n, ((Finset.univ.filter fun u : Fin n ↦ u.1 < v.1).card : ℤ) *
          (H.degree v : ℤ)) := by
      have hsub : ∀ u : Fin n,
          (∑ v : Fin n, if u.1 < v.1 then (H.degree u : ℤ) - (H.degree v : ℤ) else 0) =
          (∑ v : Fin n, if u.1 < v.1 then (H.degree u : ℤ) else 0) -
            (∑ v : Fin n, if u.1 < v.1 then (H.degree v : ℤ) else 0) := fun u ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      simp only [hsub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc2 : (Finset.univ.filter fun u : Fin n ↦ u.1 < i.1).card = i.1 :=
      (Finset.card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
        (Finset.card_range i.1)
    have hc1 : (Finset.univ.filter fun v : Fin n ↦ i.1 < v.1).card = n - 1 - i.1 := by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.filter fun v : Fin n ↦ v.1 < i.1) ∪
            insert i (Finset.univ.filter fun v : Fin n ↦ i.1 < v.1) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
      have hd1 : Disjoint (Finset.univ.filter fun v : Fin n ↦ v.1 < i.1)
          (insert i (Finset.univ.filter fun v : Fin n ↦ i.1 < v.1)) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff] at hv1 hv2; omega
      have hni : i ∉ Finset.univ.filter (fun v : Fin n ↦ i.1 < v.1) := by simp
      have hcu := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd1,
        Finset.card_insert_of_notMem hni, hc2] at hcu
      omega
    rw [hc1, hc2]
    have hi : i.1 < n := i.2
    rw [show ((n - 1 - i.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) by omega]
    ring
  rw [hlin] at h2
  linarith

private lemma antitone_paired_totalIrregularity {n : ℕ} (hnpos : 0 < n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hanti : Antitone fun i : Fin n ↦ H.degree i) :
    (totalIrregularity H : ℤ) =
      ∑ k ∈ Finset.range (n / 2),
        ((n : ℤ) - 1 - 2 * (k : ℤ)) *
          ((H.degree ⟨k % n, Nat.mod_lt _ hnpos⟩ : ℤ) -
            (H.degree ⟨(n - 1 - k) % n, Nat.mod_lt _ hnpos⟩ : ℤ)) := by
  set m := n / 2
  rw [antitone_linear_totalIrregularity H hanti]
  set A := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  set B := Finset.univ.filter fun i : Fin n ↦ m ≤ i.1 ∧ i.1 < n - m
  set C := Finset.univ.filter fun i : Fin n ↦ n - m ≤ i.1
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> (have := (Finset.mem_filter.mp h1).2; omega)
  have huniv : A ∪ B ∪ C = Finset.univ := by
    ext i
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← huniv, Finset.sum_union hABC, Finset.sum_union hAB]
  have hB0 : ∑ i ∈ B, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * (H.degree i : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hb := (Finset.mem_filter.mp hi).2
    rw [show (n : ℤ) - 1 - 2 * (i.1 : ℤ) = 0 by omega, zero_mul]
  rw [hB0, add_zero]
  have hA : ∑ i ∈ A, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * (H.degree i : ℤ) =
      ∑ k ∈ Finset.range m,
        ((n : ℤ) - 1 - 2 * (k : ℤ)) * (H.degree ⟨k % n, Nat.mod_lt _ hnpos⟩ : ℤ) :=
    Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun i _ ↦ by
        rw [show (⟨i.1 % n, Nat.mod_lt _ hnpos⟩ : Fin n) = i from Fin.ext (Nat.mod_eq_of_lt i.2)])
  have hC : ∑ i ∈ C, ((n : ℤ) - 1 - 2 * (i.1 : ℤ)) * (H.degree i : ℤ) =
      ∑ k ∈ Finset.range m,
        -((n : ℤ) - 1 - 2 * (k : ℤ)) *
          (H.degree ⟨(n - 1 - k) % n, Nat.mod_lt _ hnpos⟩ : ℤ) :=
    Finset.sum_bij (fun i _ ↦ n - 1 - i.1)
      (fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; have := i.2
        exact Finset.mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := (Finset.mem_filter.mp hi₁).2; have := i₁.2
        have := (Finset.mem_filter.mp hi₂).2; have := i₂.2
        exact Fin.ext (by omega))
      (fun k hk ↦ by
        have hkm := Finset.mem_range.mp hk
        exact ⟨⟨n - 1 - k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      (fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; have := i.2
        have hidx : (⟨(n - 1 - (n - 1 - i.1)) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = i :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hidx, show ((n - 1 - i.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) by omega]
        ring)
  rw [hA, hC, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Abdo--Dimitrov cubic upper bound: for every finite simple graph `G` on $n$ vertices,
$\mathrm{irr}_t(G) \le \frac{1}{12}(2 n^3 - 3 n^2 - 2 n + 3)$. -/
theorem totalIrregularity_le_cubic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (totalIrregularity G : ℝ) ≤
      (1 / 12 : ℝ) *
        (2 * (Fintype.card V : ℝ) ^ 3 - 3 * (Fintype.card V : ℝ) ^ 2 -
          2 * (Fintype.card V : ℝ) + 3) := by
  classical
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have h0 : totalIrregularity G = 0 := by simp [totalIrregularity]
    rw [h0, hn0]
    norm_num
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i : Fin n ↦ G.degree (e₀ i))
  have hanti_raw : Antitone ((fun i : Fin n ↦ G.degree (e₀ i)) ∘ σ) :=
    Tuple.antitone_sortDesc _
  let e : Fin n ≃ V := σ.trans e₀
  set H : SimpleGraph (Fin n) := G.comap e
  let iso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have htot : totalIrregularity G = totalIrregularity H := (Iso.totalIrregularity_eq iso).symm
  have hanti : Antitone (fun i : Fin n ↦ H.degree i) := fun i j hij ↦ by
    dsimp
    rw [← iso.degree_eq i, ← iso.degree_eq j]
    exact hanti_raw hij
  suffices hZ : 12 * (totalIrregularity H : ℤ) ≤
      2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 3 by
    rw [htot]
    have hR : (12 * (totalIrregularity H : ℤ) : ℝ) ≤
        (2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 3 : ℤ) := by exact_mod_cast hZ
    push_cast at hR
    linarith
  set m := n / 2
  have hpair := antitone_paired_totalIrregularity hnpos H hanti
  let D : ℕ → ℤ := fun t ↦ ∑ k ∈ Finset.range t,
    ((H.degree ⟨k % n, Nat.mod_lt k hnpos⟩ : ℤ) -
      (H.degree ⟨(n - 1 - k) % n, Nat.mod_lt _ hnpos⟩ : ℤ))
  have hD_diff : ∀ k : ℕ,
      ((H.degree ⟨k % n, Nat.mod_lt _ hnpos⟩ : ℤ) -
        (H.degree ⟨(n - 1 - k) % n, Nat.mod_lt _ hnpos⟩ : ℤ)) =
        D (k + 1) - D k := fun k ↦ by
    simp only [D, Finset.sum_range_succ]
    ring
  have hsum_abel : (totalIrregularity H : ℤ) =
      ((n : ℤ) + 1 - 2 * (m : ℤ)) * D m + 2 * ∑ k ∈ Finset.range m, D k := by
    rw [hpair, Finset.sum_congr rfl fun k _ ↦ by rw [hD_diff k]]
    exact abel_pair_sum n D (by simp [D]) m
  have hD_bound : ∀ t : ℕ, t ≤ m → D t ≤ (t : ℤ) * ((n : ℤ) - 1 - (t : ℤ)) := fun t htm ↦ by
    have ht2 : 2 * t ≤ n := by omega
    have hDt : D t =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < t), (H.degree i : ℤ)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - t ≤ j.1), (H.degree j : ℤ)) := by
      simp only [D, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_bij (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
          (fun _ _ _ _ h ↦ Fin.mk.inj h)
          (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk
            exact congrArg (fun x ↦ (H.degree x : ℤ)) (Fin.ext (Nat.mod_eq_of_lt (by omega))))
      · refine Finset.sum_bij (fun k hk ↦ ⟨n - 1 - k, by have := Finset.mem_range.mp hk; omega⟩)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂
            have := Fin.mk.inj h; omega)
          (fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; have := j.2
            exact ⟨n - 1 - j.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk
            exact congrArg (fun x ↦ (H.degree x : ℤ)) (Fin.ext (Nat.mod_eq_of_lt (by omega))))
    rw [hDt]
    exact prefix_suffix_degree_diff_le H t ht2
  have hle_poly : (totalIrregularity H : ℤ) ≤
      ((n : ℤ) + 1 - 2 * (m : ℤ)) * ((m : ℤ) * ((n : ℤ) - 1 - (m : ℤ))) +
        2 * ∑ k ∈ Finset.range m, (k : ℤ) * ((n : ℤ) - 1 - (k : ℤ)) := by
    rw [hsum_abel]
    have hcoeff : 0 ≤ (n : ℤ) + 1 - 2 * (m : ℤ) := by omega
    have h1 := mul_le_mul_of_nonneg_left (hD_bound m (le_refl m)) hcoeff
    have h2 : ∑ k ∈ Finset.range m, D k ≤
        ∑ k ∈ Finset.range m, (k : ℤ) * ((n : ℤ) - 1 - (k : ℤ)) :=
      Finset.sum_le_sum fun k hk ↦ hD_bound k (by have := Finset.mem_range.mp hk; omega)
    linarith
  have hquad := quad_sum_formula ((n : ℤ) - 1) m
  have h12 : 12 * (totalIrregularity H : ℤ) ≤
      12 * (((n : ℤ) + 1 - 2 * (m : ℤ)) * ((m : ℤ) * ((n : ℤ) - 1 - (m : ℤ)))) +
        4 * ((m : ℤ) * ((m : ℤ) - 1) * (3 * ((n : ℤ) - 1) - 2 * (m : ℤ) + 1)) := by
    linarith
  rcases Nat.even_or_odd' n with ⟨r, hr | hr⟩
  · have hN : (n : ℤ) = 2 * (r : ℤ) := by omega
    have hM : (m : ℤ) = (r : ℤ) := by omega
    have hpoly :
        (2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 3) -
          (12 * (((n : ℤ) + 1 - 2 * (m : ℤ)) * ((m : ℤ) * ((n : ℤ) - 1 - (m : ℤ)))) +
            4 * ((m : ℤ) * ((m : ℤ) - 1) * (3 * ((n : ℤ) - 1) - 2 * (m : ℤ) + 1))) = 3 := by
      rw [hN, hM]; ring
    linarith
  · have hN : (n : ℤ) = 2 * (r : ℤ) + 1 := by omega
    have hM : (m : ℤ) = (r : ℤ) := by omega
    have hpoly :
        12 * (((n : ℤ) + 1 - 2 * (m : ℤ)) * ((m : ℤ) * ((n : ℤ) - 1 - (m : ℤ)))) +
          4 * ((m : ℤ) * ((m : ℤ) - 1) * (3 * ((n : ℤ) - 1) - 2 * (m : ℤ) + 1)) =
        2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 3 := by
      rw [hN, hM]; ring
    linarith

private lemma tree_irregularity_add_min_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    totalIrregularity G +
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, min (G.degree u - 1) (G.degree v - 1) =
      (Fintype.card V - 1) * (Fintype.card V - 2) := by
  let n := Fintype.card V
  have hpos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    rw [← G.ncard_neighborSet]
    exact one_le_ncard_neighborSet_of_connected hT.connected hn2 v
  have hsum_x : ∑ u : V, (G.degree u - 1) = n - 2 := by
    have hadd : ∑ u : V, ((G.degree u - 1) + 1) = ∑ u : V, G.degree u :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hpos u)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      G.sum_degrees_eq_twice_card_edges] at hadd
    have hce := hT.card_edgeFinset
    dsimp [n] at *; omega
  have h2 : ∀ u : V,
      (∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ))) +
        2 * ∑ v ∈ Finset.univ.erase u, min (G.degree u - 1) (G.degree v - 1) +
        2 * (G.degree u - 1) =
      n * (G.degree u - 1) + (n - 2) := fun u ↦ by
    rw [← Finset.sum_erase_add (Finset.univ : Finset V) _ (Finset.mem_univ u),
      sub_self, Int.natAbs_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hp : ∑ v ∈ Finset.univ.erase u,
          (Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) +
            2 * min (G.degree u - 1) (G.degree v - 1)) =
        ∑ v ∈ Finset.univ.erase u, ((G.degree u - 1) + (G.degree v - 1)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hu := hpos u; have hv := hpos v; omega
    rw [hp, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul]
    have her : ∑ v ∈ Finset.univ.erase u, (G.degree v - 1) + (G.degree u - 1) = n - 2 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ u), hsum_x]
    have hd : (n - 1) * (G.degree u - 1) + (G.degree u - 1) = n * (G.degree u - 1) := by
      have h := Nat.add_mul (n - 1) 1 (G.degree u - 1)
      rw [show n - 1 + 1 = n from by dsimp [n]; omega, one_mul] at h
      exact h.symm
    dsimp [n] at *; omega
  have h3 : ∑ u : V, ((∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ))) +
        2 * ∑ v ∈ Finset.univ.erase u, min (G.degree u - 1) (G.degree v - 1) +
        2 * (G.degree u - 1)) =
      ∑ u : V, (n * (G.degree u - 1) + (n - 2)) :=
    Finset.sum_congr rfl fun u _ ↦ h2 u
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← two_mul_totalIrregularity_degree,
    hsum_x, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have hmul : n * (n - 2) = (n - 1) * (n - 2) + (n - 2) := by
    have h := Nat.add_mul (n - 1) 1 (n - 2)
    rw [show n - 1 + 1 = n from by dsimp [n]; omega, one_mul] at h
    exact h
  dsimp [n] at h3 hmul ⊢
  omega

/-- Abdo--Dimitrov tree upper bound: for every finite tree `G` on $n$ vertices,
$\mathrm{irr}_t(G) \le (n - 1)(n - 2)$. -/
theorem totalIrregularity_le_mul_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    totalIrregularity G ≤ (Fintype.card V - 1) * (Fintype.card V - 2) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases (by omega : Fintype.card V = 1 ∨ 2 ≤ Fintype.card V) with hn | hn2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h2 := two_mul_totalIrregularity_degree G
    have hz : (∑ u : V, ∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [Subsingleton.elim u v, sub_self, Int.natAbs_zero]
    omega
  · have hid := tree_irregularity_add_min_sum hT hn2
    omega

/-- Equality in the Abdo--Dimitrov tree upper bound: for every finite tree `G` on $n$ vertices,
$\mathrm{irr}_t(G) = (n - 1)(n - 2)$ holds if and only if `G` is a star graph
(`∃ c : V, G = starGraph c`, equivalently $G \cong S_n$). -/
theorem totalIrregularity_eq_mul_iff_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    totalIrregularity G = (Fintype.card V - 1) * (Fintype.card V - 2) ↔
      ∃ c : V, G = starGraph c := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ 3 ≤ Fintype.card V) with
    hn | hn | hn3
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨c⟩ := ‹Nonempty V›
    have hle := totalIrregularity_le_mul_of_isTree hT
    rw [hn] at hle ⊢
    have hG : G = starGraph c := by
      ext u v
      simp [Subsingleton.elim u c, Subsingleton.elim v c]
    exact ⟨fun _ ↦ ⟨c, hG⟩, fun _ ↦ by omega⟩
  · obtain ⟨c⟩ := ‹Nonempty V›
    have hle := totalIrregularity_le_mul_of_isTree hT
    rw [hn] at hle ⊢
    have hG : G = starGraph c := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have hpair : (Finset.univ : Finset V) = {u, v} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ {u, v})
            (by rw [Finset.card_univ, Finset.card_pair huv]; omega)).symm
        have hc : u = c ∨ v = c := by
          have : c ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ c
          rcases Finset.mem_insert.mp this with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.mp h1).symm
        have hadj : G.Adj u v := by
          obtain ⟨p⟩ := hT.connected u v
          have hp : ¬p.Nil := Walk.not_nil_of_ne huv
          have hmem : p.snd ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ p.snd
          have hsnd := p.adj_snd hp
          rcases Finset.mem_insert.mp hmem with h1 | h1
          · rw [h1] at hsnd; exact absurd hsnd (G.loopless.irrefl u)
          · rw [Finset.mem_singleton.mp h1] at hsnd; exact hsnd
        simp [starGraph_adj, huv, hc, hadj]
    exact ⟨fun _ ↦ ⟨c, hG⟩, fun _ ↦ by omega⟩
  · have hid := tree_irregularity_add_min_sum hT (by omega)
    have hpos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
      rw [← G.ncard_neighborSet]
      exact one_le_ncard_neighborSet_of_connected hT.connected (by omega) v
    have hsum_x : ∑ u : V, (G.degree u - 1) = Fintype.card V - 2 := by
      have hadd : ∑ u : V, ((G.degree u - 1) + 1) = ∑ u : V, G.degree u :=
        Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hpos u)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        G.sum_degrees_eq_twice_card_edges] at hadd
      have hce := hT.card_edgeFinset
      omega
    constructor
    · intro heq
      have hmin0 :
          ∑ u : V, ∑ v ∈ Finset.univ.erase u, min (G.degree u - 1) (G.degree v - 1) = 0 := by
        omega
      rw [Finset.sum_eq_zero_iff] at hmin0
      obtain ⟨c, -, hc_pos⟩ : ∃ c ∈ (Finset.univ : Finset V), 0 < G.degree c - 1 := by
        by_contra! hall
        have hz : ∑ u : V, (G.degree u - 1) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero (hall u hu)
        omega
      have hother : ∀ v : V, v ≠ c → G.degree v - 1 = 0 := fun v hvc ↦ by
        have hc0 := hmin0 c (Finset.mem_univ c)
        rw [Finset.sum_eq_zero_iff] at hc0
        have hv0 := hc0 v (Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩)
        omega
      have hdeg_c : G.degree c = Fintype.card V - 1 := by
        have her : ∑ v ∈ Finset.univ.erase c, (G.degree v - 1) + (G.degree c - 1) =
            Fintype.card V - 2 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ c), hsum_x]
        have hz : ∑ v ∈ Finset.univ.erase c, (G.degree v - 1) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ hother v (Finset.mem_erase.mp hv).1
        omega
      have hneig_c : G.neighborFinset c = Finset.univ.erase c := by
        refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
        · exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G c v).mp hv)).symm,
            Finset.mem_univ v⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
            G.card_neighborFinset_eq_degree, hdeg_c]
      refine ⟨c, ?_⟩
      ext u v
      rw [starGraph_adj]
      constructor
      · intro huv
        refine ⟨huv.ne, ?_⟩
        by_contra! hnc
        have huc : G.Adj c u := (mem_neighborFinset G c u).mp
          (hneig_c ▸ Finset.mem_erase.mpr ⟨hnc.1, Finset.mem_univ u⟩)
        have h2deg : 2 ≤ G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          have hpair : ({c, v} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with hwc | hw
            · rw [hwc]; exact (mem_neighborFinset G u c).mpr huc.symm
            · rw [Finset.mem_singleton.mp hw]; exact (mem_neighborFinset G u v).mpr huv
          exact (Finset.card_pair hnc.2.symm).symm.trans_le (Finset.card_le_card hpair)
        have := hother u hnc.1
        omega
      · rintro ⟨huv, rfl | rfl⟩
        · exact (mem_neighborFinset G u v).mp
            (hneig_c ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
        · exact ((mem_neighborFinset G v u).mp
            (hneig_c ▸ Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)).symm
    · rintro ⟨c, rfl⟩
      have hid2 := tree_irregularity_add_min_sum hT (by omega)
      have hmin0 : ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          min ((starGraph c).degree u - 1) ((starGraph c).degree v - 1) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        by_cases huc : u = c
        · subst huc
          rw [degree_starGraph_of_ne_center hvu]
          simp
        · rw [degree_starGraph_of_ne_center huc]
          simp
      rw [hmin0, add_zero] at hid2
      exact hid2

end AbdoDimitrovBounds

end Papers.arxiv_1404_0931
