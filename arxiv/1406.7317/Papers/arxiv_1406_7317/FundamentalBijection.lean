module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, Jonathan I. Hall, Hung-ping
   Tsao, "Combinatorial Interpretation of General Eulerian Numbers", arXiv:1406.7317 (v1),
   https://arxiv.org/abs/1406.7317v1, DOI: https://doi.org/10.1155/2014/870596. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Papers.arxiv_1406_7317.Basic

import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Standard Cycle Representation and Fundamental Bijection

This module formalizes Stanley's / Foata's fundamental bijection $f : \Omega_n \to \Omega_n$ from
Section 2 of *Combinatorial Interpretation of General Eulerian Numbers* (`arXiv:1406.7317v1`).

Given a permutation $\pi \in \mathfrak{S}_n$, each disjoint cycle is written starting with its
largest element, the cycles are ordered in increasing order of their largest elements, and erasing
the parentheses yields the one-line word of $f(\pi)$. Conversely, $f^{-1}(w)$ splits the one-line
word of $w$ into cycles at its left-to-right maxima (`Equiv.Perm.leftToRightMaxima`).

We prove that $f$ is a bijection (`fundamentalBijection`), that for $n \ge 1$ the inverse map
$f^{-1}$ maps permutations with $k$ ascents bijectively onto `weakExcFinset n (k + 1)`
(`ascentsEquivWeakExc`), and that $Q_n(f^{-1}(w))$ equals the last entry of $w$
(`posOfMax_fundamentalInvFun`).

## Main declarations

* `fundamentalBijection`: the fundamental bijection $f : \mathrm{Perm}(\mathrm{Fin}\ n) \simeq
  \mathrm{Perm}(\mathrm{Fin}\ n)$ obtained by erasing parentheses from the standard cycle
  representation.
* `weakExcedanceCount_fundamentalInvFun`: for `1 ≤ n`,
  `(fundamentalInvFun w).weakExcedanceCount = w.ascentCount + 1`.
* `posOfMax_fundamentalInvFun`: for `1 ≤ n`,
  `posOfMax (fundamentalInvFun w) = (w ⟨n - 1, _⟩).val + 1`.
* `ascentsEquivWeakExc`: explicit bijection between `{w // w.ascentCount = k}` and
  `{π // π ∈ weakExcFinset n (k + 1)}` for `1 ≤ n`.
* `fundamentalBijection_example_fin7`: verification of the paper's `n = 7` example
  ($\pi = 5243716$, $f(\pi) = 2437615$, $f^{-1}(\pi) = 6453271 \in W_{7,4}$).

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Standard cycle representation and $f$ (`main.tex:102`): `fundamentalBijection`.
  - Proposition 2.2 (`main.tex:104-106`): `ascentsEquivWeakExc`.
  - Example 1 (`main.tex:108-110`): `fundamentalBijection_example_fin7`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm
open PaperLib.Equiv.Perm

/-! ### Cycle periods, cycle leaders, and standard cycle words -/

private def cyclePeriodFinset {n : ℕ} (π : Perm (Fin n)) (x : Fin n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun d ↦ (π ^ d) x = x

private lemma cyclePeriodFinset_nonempty {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    (cyclePeriodFinset π x).Nonempty := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ (π ^ k.val) x) hcard
  have hdiff : ∀ {a b : Fin (n + 1)}, a < b → (π ^ a.val) x = (π ^ b.val) x →
      b.val - a.val ∈ cyclePeriodFinset π x := by
    intro a b hab hpow
    rw [cyclePeriodFinset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, (π ^ a.val).injective ?_⟩
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, hpow]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨j.val - i.val, hdiff hlt heq⟩
  · exact ⟨i.val - j.val, hdiff hgt heq.symm⟩

private def cyclePeriod {n : ℕ} (π : Perm (Fin n)) (x : Fin n) : ℕ :=
  (cyclePeriodFinset π x).min' (cyclePeriodFinset_nonempty π x)

private lemma one_le_cyclePeriod {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    1 ≤ cyclePeriod π x := by
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (cyclePeriodFinset_nonempty π x))).1
  exact (Finset.mem_Icc.mp hmem).1

private lemma cyclePeriod_le {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    cyclePeriod π x ≤ n := by
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (cyclePeriodFinset_nonempty π x))).1
  exact (Finset.mem_Icc.mp hmem).2

private lemma pow_cyclePeriod_apply {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    (π ^ cyclePeriod π x) x = x :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (cyclePeriodFinset_nonempty π x))).2

private lemma pow_apply_ne_of_lt_cyclePeriod {n : ℕ} (π : Perm (Fin n)) (x : Fin n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < cyclePeriod π x) : (π ^ k) x ≠ x := by
  intro heq
  have hle : k ≤ n := hkd.le.trans (cyclePeriod_le π x)
  have hmem : k ∈ cyclePeriodFinset π x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hle⟩, heq⟩
  exact absurd (Finset.min'_le _ k hmem) (not_le_of_gt hkd)

private lemma pow_apply_injOn_range {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    Set.InjOn (fun k : ℕ ↦ (π ^ k) x) ↑(Finset.range (cyclePeriod π x)) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    dsimp only at heq
    apply pow_apply_ne_of_lt_cyclePeriod π x (Nat.sub_pos_of_lt hij) (by omega)
    apply (π ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, heq]
  · rfl
  · exfalso
    dsimp only at heq
    apply pow_apply_ne_of_lt_cyclePeriod π x (Nat.sub_pos_of_lt hji) (by omega)
    apply (π ^ j).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hji.le, heq.symm]

private lemma pow_mul_cyclePeriod_apply {n : ℕ} (π : Perm (Fin n)) (x : Fin n) (q : ℕ) :
    (π ^ (cyclePeriod π x * q)) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Perm.mul_apply, pow_cyclePeriod_apply, ih]

private lemma pow_apply_mod_cyclePeriod {n : ℕ} (π : Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (π ^ k) x = (π ^ (k % cyclePeriod π x)) x := by
  have hdiv := Nat.div_add_mod k (cyclePeriod π x)
  conv_lhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, pow_mul_cyclePeriod_apply]

private def cycleFinset {n : ℕ} (π : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range n).image fun k ↦ (π ^ k) x

private lemma mem_cycleFinset_self {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    x ∈ cycleFinset π x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le (by omega) x.isLt), by simp⟩

private lemma mem_cycleFinset_iff {n : ℕ} (π : Perm (Fin n)) (x y : Fin n) :
    y ∈ cycleFinset π x ↔ ∃ k : ℕ, (π ^ k) x = y := by
  constructor
  · intro hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k % cyclePeriod π x, Finset.mem_range.mpr ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.mod_lt k (one_le_cyclePeriod π x)) (cyclePeriod_le π x)
    · exact (pow_apply_mod_cyclePeriod π x k).symm

private lemma cycleFinset_eq_of_mem {n : ℕ} (π : Perm (Fin n)) {x y : Fin n}
    (hy : y ∈ cycleFinset π x) : cycleFinset π y = cycleFinset π x := by
  obtain ⟨k, rfl⟩ := (mem_cycleFinset_iff π x y).mp hy
  ext z
  rw [mem_cycleFinset_iff, mem_cycleFinset_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [pow_add, Perm.mul_apply]⟩
  · rintro ⟨r, rfl⟩
    let d := cyclePeriod π x
    have hd : 0 < d := one_le_cyclePeriod π x
    have hkmod : k % d < d := Nat.mod_lt k hd
    refine ⟨r + (d - k % d), ?_⟩
    have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
    have hsum : r + (d - k % d) + k = r + d * (k / d + 1) := by
      calc r + (d - k % d) + k
          = r + (d - k % d) + (d * (k / d) + k % d) := by congr 1
        _ = r + (d - k % d + k % d) + d * (k / d) := by ring
        _ = r + d + d * (k / d) := by rw [Nat.sub_add_cancel hkmod.le]
        _ = r + d * (k / d + 1) := by ring
    calc (π ^ (r + (d - k % d))) ((π ^ k) x)
        = (π ^ (r + (d - k % d) + k)) x := by rw [← Perm.mul_apply, ← pow_add]
      _ = (π ^ (r + d * (k / d + 1))) x := by rw [hsum]
      _ = (π ^ r) ((π ^ (d * (k / d + 1))) x) := by rw [pow_add, Perm.mul_apply]
      _ = (π ^ r) x := by rw [pow_mul_cyclePeriod_apply]

private def cycleLeader {n : ℕ} (π : Perm (Fin n)) (x : Fin n) : Fin n :=
  (cycleFinset π x).max' ⟨x, mem_cycleFinset_self π x⟩

private lemma le_cycleLeader {n : ℕ} (π : Perm (Fin n)) (x : Fin n) : x ≤ cycleLeader π x :=
  Finset.le_max' _ x (mem_cycleFinset_self π x)

private lemma cycleLeader_mem_cycleFinset {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    cycleLeader π x ∈ cycleFinset π x :=
  Finset.max'_mem _ ⟨x, mem_cycleFinset_self π x⟩

private lemma cycleLeader_eq_of_mem {n : ℕ} (π : Perm (Fin n)) {x y : Fin n}
    (hy : y ∈ cycleFinset π x) : cycleLeader π y = cycleLeader π x := by
  simp only [cycleLeader, cycleFinset_eq_of_mem π hy]

private lemma cycleLeader_apply {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    cycleLeader π (π x) = cycleLeader π x :=
  cycleLeader_eq_of_mem π ((mem_cycleFinset_iff π x (π x)).mpr ⟨1, by simp⟩)

private lemma cycleLeader_pow {n : ℕ} (π : Perm (Fin n)) (x : Fin n) (k : ℕ) :
    cycleLeader π ((π ^ k) x) = cycleLeader π x :=
  cycleLeader_eq_of_mem π ((mem_cycleFinset_iff π x ((π ^ k) x)).mpr ⟨k, rfl⟩)

private lemma cycleLeader_idem {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    cycleLeader π (cycleLeader π x) = cycleLeader π x :=
  cycleLeader_eq_of_mem π (cycleLeader_mem_cycleFinset π x)

private lemma mem_cycleFinset_iff_cycleLeader_eq {n : ℕ} (π : Perm (Fin n)) {m : Fin n}
    (hm : cycleLeader π m = m) (y : Fin n) : y ∈ cycleFinset π m ↔ cycleLeader π y = m := by
  constructor
  · intro hy
    rw [cycleLeader_eq_of_mem π hy, hm]
  · intro hy
    have hm_mem : m ∈ cycleFinset π y := hy ▸ cycleLeader_mem_cycleFinset π y
    rw [cycleFinset_eq_of_mem π hm_mem]
    exact mem_cycleFinset_self π y

private def cycleList {n : ℕ} (π : Perm (Fin n)) (m : Fin n) : List (Fin n) :=
  (List.range (cyclePeriod π m)).map fun k ↦ (π ^ k) m

private lemma length_cycleList {n : ℕ} (π : Perm (Fin n)) (m : Fin n) :
    (cycleList π m).length = cyclePeriod π m := by
  simp [cycleList]

private lemma nodup_cycleList {n : ℕ} (π : Perm (Fin n)) (m : Fin n) :
    (cycleList π m).Nodup := by
  rw [cycleList]
  refine (List.nodup_range).map_on ?_
  intro a ha b hb heq
  exact pow_apply_injOn_range π m (Finset.mem_range.mpr (List.mem_range.mp ha))
    (Finset.mem_range.mpr (List.mem_range.mp hb)) heq

private lemma mem_cycleList_iff {n : ℕ} (π : Perm (Fin n)) {m : Fin n}
    (hm : cycleLeader π m = m) (y : Fin n) : y ∈ cycleList π m ↔ cycleLeader π y = m := by
  rw [cycleList, List.mem_map, ← mem_cycleFinset_iff_cycleLeader_eq π hm y, mem_cycleFinset_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k % cyclePeriod π m, List.mem_range.mpr (Nat.mod_lt k (one_le_cyclePeriod π m)), ?_⟩
    exact (pow_apply_mod_cyclePeriod π m k).symm

private lemma le_of_mem_cycleList {n : ℕ} (π : Perm (Fin n)) {m : Fin n}
    (hm : cycleLeader π m = m) {y : Fin n} (hy : y ∈ cycleList π m) : y ≤ m := by
  have hy' : y ∈ cycleFinset π m :=
    (mem_cycleFinset_iff_cycleLeader_eq π hm y).mpr ((mem_cycleList_iff π hm y).mp hy)
  have hle := Finset.le_max' (cycleFinset π m) y hy'
  exact hm ▸ hle

private lemma getElem_cycleList_zero {n : ℕ} (π : Perm (Fin n)) (m : Fin n)
    (h : 0 < (cycleList π m).length) : (cycleList π m)[0] = m := by
  simp [cycleList]

private lemma getElem_cycleList_succ {n : ℕ} (π : Perm (Fin n)) (m : Fin n)
    {t : ℕ} (ht : t + 1 < (cycleList π m).length) :
    (cycleList π m)[t + 1] = π ((cycleList π m)[t]) := by
  simp only [cycleList, List.getElem_map, List.getElem_range]
  rw [pow_succ', Perm.mul_apply]

private lemma apply_getElem_last_cycleList {n : ℕ} (π : Perm (Fin n)) (m : Fin n)
    {t : ℕ} (ht : t + 1 = (cycleList π m).length) :
    π ((cycleList π m)[t]) = m := by
  have hlen : t + 1 = cyclePeriod π m := ht.trans (length_cycleList π m)
  simp only [cycleList, List.getElem_map, List.getElem_range]
  rw [← Perm.mul_apply, ← pow_succ', hlen, pow_cyclePeriod_apply]

private lemma getElem_cycleList_lt {n : ℕ} (π : Perm (Fin n)) {m : Fin n}
    (hm : cycleLeader π m = m) {t : ℕ} (ht0 : 0 < t) (ht : t < (cycleList π m).length) :
    (cycleList π m)[t] < m := by
  have hmem : (cycleList π m)[t] ∈ cycleList π m := List.getElem_mem ht
  have hle : (cycleList π m)[t] ≤ m := le_of_mem_cycleList π hm hmem
  refine lt_of_le_of_ne hle ?_
  simp only [cycleList, List.getElem_map, List.getElem_range]
  have hltp : t < cyclePeriod π m := (length_cycleList π m) ▸ ht
  exact pow_apply_ne_of_lt_cyclePeriod π m ht0 hltp

private def cycleLeadersList {n : ℕ} (π : Perm (Fin n)) : List (Fin n) :=
  ((Finset.univ : Finset (Fin n)).filter fun m ↦ cycleLeader π m = m).sort (· ≤ ·)

private lemma mem_cycleLeadersList_iff {n : ℕ} (π : Perm (Fin n)) (m : Fin n) :
    m ∈ cycleLeadersList π ↔ cycleLeader π m = m := by
  simp [cycleLeadersList]

private lemma pairwise_lt_cycleLeadersList {n : ℕ} (π : Perm (Fin n)) :
    (cycleLeadersList π).Pairwise (· < ·) := by
  have hnd : (cycleLeadersList π).Pairwise (· ≠ ·) := Finset.sort_nodup _ _
  have hle : (cycleLeadersList π).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rw [List.pairwise_iff_getElem] at hnd hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private def standardCycleWord {n : ℕ} (π : Perm (Fin n)) : List (Fin n) :=
  (cycleLeadersList π).flatMap (cycleList π)

private lemma nodup_standardCycleWord {n : ℕ} (π : Perm (Fin n)) :
    (standardCycleWord π).Nodup := by
  rw [standardCycleWord, List.nodup_flatMap]
  refine ⟨fun m _ ↦ nodup_cycleList π m, ?_⟩
  have hlt := pairwise_lt_cycleLeadersList π
  refine hlt.imp_of_mem ?_
  intro m₁ m₂ hm₁ hm₂ h12 y hy₁ hy₂
  rw [mem_cycleLeadersList_iff] at hm₁ hm₂
  rw [mem_cycleList_iff π hm₁] at hy₁
  rw [mem_cycleList_iff π hm₂] at hy₂
  exact h12.ne (hy₁.symm.trans hy₂)

private lemma mem_standardCycleWord {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    x ∈ standardCycleWord π := by
  rw [standardCycleWord, List.mem_flatMap]
  refine ⟨cycleLeader π x, (mem_cycleLeadersList_iff π _).mpr (cycleLeader_idem π x), ?_⟩
  rw [mem_cycleList_iff π (cycleLeader_idem π x)]

private lemma perm_standardCycleWord {n : ℕ} (π : Perm (Fin n)) :
    (standardCycleWord π).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup (nodup_standardCycleWord π) (List.nodup_finRange n)).mpr
    fun x ↦ by simp [mem_standardCycleWord]

/-- The forward map $f(\pi)$ sending a permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\ n)$ to
the permutation whose one-line word is obtained by erasing parentheses from the standard cycle
representation of $\pi$. -/
def fundamentalBijectionFun {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) :=
  ofWord (standardCycleWord π) (perm_standardCycleWord π)

private lemma toWord_fundamentalBijectionFun {n : ℕ} (π : Perm (Fin n)) :
    (fundamentalBijectionFun π).toWord = standardCycleWord π := by
  rw [fundamentalBijectionFun, toWord_ofWord]

/-! ### Structural properties of `standardCycleWord` -/

private lemma flatMap_cycleList_ltrMax_iff {n : ℕ} (π : Perm (Fin n)) (M : List (Fin n))
    (hM_lt : M.Pairwise (· < ·)) (hM_lead : ∀ m ∈ M, cycleLeader π m = m) :
    ∀ (i : ℕ) (hi : i < (M.flatMap (cycleList π)).length),
      (∀ (j : ℕ) (hj : j < i),
        (M.flatMap (cycleList π))[j]'(lt_trans hj hi) < (M.flatMap (cycleList π))[i]) ↔
        cycleLeader π ((M.flatMap (cycleList π))[i]) = (M.flatMap (cycleList π))[i] := by
  induction M with
  | nil =>
    intro i hi
    simp at hi
  | cons m M' ih =>
    have hM'_lt : M'.Pairwise (· < ·) := (List.pairwise_cons.mp hM_lt).2
    have hm_lt : ∀ m' ∈ M', m < m' := (List.pairwise_cons.mp hM_lt).1
    have hm_lead : cycleLeader π m = m := hM_lead m (List.mem_cons_self)
    have hM'_lead : ∀ m' ∈ M', cycleLeader π m' = m' :=
      fun m' hm' ↦ hM_lead m' (List.mem_cons_of_mem _ hm')
    intro i hi
    let c := cycleList π m
    let L := M'.flatMap (cycleList π)
    have hi_cl : i < (c ++ L).length := by simpa [c, L, List.flatMap_cons] using hi
    have hlen : (c ++ L).length = c.length + L.length := List.length_append
    change (∀ (j : ℕ) (hj : j < i), (c ++ L)[j]'(lt_trans hj hi_cl) < (c ++ L)[i]'hi_cl) ↔
      cycleLeader π ((c ++ L)[i]'hi_cl) = (c ++ L)[i]'hi_cl
    by_cases hic : i < c.length
    · have hi0 : (c ++ L)[i]'hi_cl = c[i] := List.getElem_append_left hic
      rw [hi0]
      rcases i with _ | i'
      · simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_iff]
        rw [getElem_cycleList_zero π m hic, hm_lead]
      · constructor
        · intro hall
          have h0 : 0 < i' + 1 := Nat.succ_pos i'
          have hlt0 := hall 0 h0
          rw [List.getElem_append_left (lt_trans h0 hic),
            getElem_cycleList_zero π m (lt_trans h0 hic)] at hlt0
          exact absurd hlt0 (not_lt_of_gt (getElem_cycleList_lt π hm_lead h0 hic))
        · intro hlead
          have hc_lt := getElem_cycleList_lt π hm_lead (Nat.succ_pos i') hic
          have hmem : c[i' + 1] ∈ cycleList π m := List.getElem_mem hic
          have heq := (mem_cycleList_iff π hm_lead c[i' + 1]).mp hmem
          rw [heq] at hlead
          exact absurd hlead hc_lt.ne'
    · have hge : c.length ≤ i := Nat.le_of_not_lt hic
      have hiL : i - c.length < L.length := by omega
      have hi_eq : (c ++ L)[i]'hi_cl = L[i - c.length] := List.getElem_append_right hge
      rw [hi_eq]
      have hIH := ih hM'_lt hM'_lead (i - c.length) hiL
      constructor
      · intro hall
        refine hIH.mp fun j' hj' ↦ ?_
        have hj_lt : c.length + j' < i := by omega
        have hlt := hall (c.length + j') hj_lt
        have hget : (c ++ L)[c.length + j']'(lt_trans hj_lt hi_cl) =
            L[j']'(lt_trans hj' hiL) := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          congr 1
          exact Nat.add_sub_cancel_left c.length j'
        rwa [hget] at hlt
      · intro hlead j hj
        by_cases hjc : j < c.length
        · rw [List.getElem_append_left hjc]
          have hmem_c : c[j] ∈ cycleList π m := List.getElem_mem hjc
          have hle_m : c[j] ≤ m := le_of_mem_cycleList π hm_lead hmem_c
          have hmem_L : L[i - c.length] ∈ L := List.getElem_mem hiL
          obtain ⟨m', hm'_mem, hm'_cy⟩ := List.mem_flatMap.mp hmem_L
          have hm'_lead : cycleLeader π m' = m' := hM'_lead m' hm'_mem
          have hm'_eq : cycleLeader π L[i - c.length] = m' :=
            (mem_cycleList_iff π hm'_lead _).mp hm'_cy
          rw [hlead] at hm'_eq
          exact lt_of_le_of_lt hle_m (hm'_eq ▸ hm_lt m' hm'_mem)
        · have hjge : c.length ≤ j := Nat.le_of_not_lt hjc
          rw [List.getElem_append_right hjge]
          exact hIH.mpr hlead (j - c.length) (by omega)

private lemma flatMap_cycleList_step {n : ℕ} (π : Perm (Fin n)) (M : List (Fin n))
    (hM_lead : ∀ m ∈ M, cycleLeader π m = m) :
    ∀ (i : ℕ) (hi : i + 1 < (M.flatMap (cycleList π)).length),
      (cycleLeader π ((M.flatMap (cycleList π))[i + 1]) ≠ (M.flatMap (cycleList π))[i + 1] →
        (M.flatMap (cycleList π))[i + 1] = π ((M.flatMap (cycleList π))[i])) ∧
      (cycleLeader π ((M.flatMap (cycleList π))[i + 1]) = (M.flatMap (cycleList π))[i + 1] →
        π ((M.flatMap (cycleList π))[i]) = cycleLeader π ((M.flatMap (cycleList π))[i])) := by
  induction M with
  | nil =>
    intro i hi
    simp at hi
  | cons m M' ih =>
    have hm_lead : cycleLeader π m = m := hM_lead m List.mem_cons_self
    have hM'_lead : ∀ m' ∈ M', cycleLeader π m' = m' :=
      fun m' hm' ↦ hM_lead m' (List.mem_cons_of_mem _ hm')
    intro i hi
    let c := cycleList π m
    let L := M'.flatMap (cycleList π)
    have hi_cl : i + 1 < (c ++ L).length := by simpa [c, L, List.flatMap_cons] using hi
    have hlen : (c ++ L).length = c.length + L.length := List.length_append
    change (cycleLeader π ((c ++ L)[i + 1]'hi_cl) ≠ (c ++ L)[i + 1]'hi_cl →
        (c ++ L)[i + 1]'hi_cl = π ((c ++ L)[i]'(by omega))) ∧
      (cycleLeader π ((c ++ L)[i + 1]'hi_cl) = (c ++ L)[i + 1]'hi_cl →
        π ((c ++ L)[i]'(by omega)) = cycleLeader π ((c ++ L)[i]'(by omega)))
    by_cases hi1c : i + 1 < c.length
    · have hi_c : i < c.length := Nat.lt_of_succ_lt hi1c
      rw [List.getElem_append_left hi1c, List.getElem_append_left hi_c]
      have hmem : c[i + 1] ∈ cycleList π m := List.getElem_mem hi1c
      have hlead_eq : cycleLeader π c[i + 1] = m := (mem_cycleList_iff π hm_lead _).mp hmem
      have hlt : c[i + 1] < m := getElem_cycleList_lt π hm_lead (Nat.succ_pos i) hi1c
      refine ⟨fun _ ↦ getElem_cycleList_succ π m hi1c, fun heq ↦ ?_⟩
      exfalso
      rw [hlead_eq] at heq
      exact hlt.ne heq.symm
    · by_cases hi1eq : i + 1 = c.length
      · have hi_c : i < c.length := by omega
        have hi1_ge : c.length ≤ i + 1 := by omega
        have hL_pos : 0 < L.length := by omega
        have hidx0 : i + 1 - c.length = 0 := by omega
        rw [List.getElem_append_right hi1_ge, List.getElem_append_left hi_c]
        have hL0_lead : cycleLeader π (L[0]'hL_pos) = L[0]'hL_pos := by
          rcases M' with _ | ⟨m', M''⟩
          · simp [L] at hL_pos
          · have hm'_mem : m' ∈ m' :: M'' := List.mem_cons_self
            have hc'_pos : 0 < (cycleList π m').length := by
              rw [length_cycleList]; exact one_le_cyclePeriod π m'
            have hLdef : L = cycleList π m' ++ M''.flatMap (cycleList π) := rfl
            have h0eq : L[0]'hL_pos = (cycleList π m')[0]'hc'_pos := by
              simp only [hLdef]
              exact List.getElem_append_left hc'_pos
            rw [h0eq, getElem_cycleList_zero π m' hc'_pos, hM'_lead m' hm'_mem]
        have h0' : L[i + 1 - c.length]'(by omega) = L[0]'hL_pos := by simp [hidx0]
        rw [h0']
        refine ⟨fun hne ↦ absurd hL0_lead hne, fun _ ↦ ?_⟩
        rw [apply_getElem_last_cycleList π m hi1eq]
        have hmem_c : c[i] ∈ cycleList π m := List.getElem_mem hi_c
        exact ((mem_cycleList_iff π hm_lead _).mp hmem_c).symm
      · have hge : c.length ≤ i := by omega
        have hge1 : c.length ≤ i + 1 := by omega
        have hiL : (i - c.length) + 1 < L.length := by omega
        have hidx : i + 1 - c.length = (i - c.length) + 1 := by omega
        rw [List.getElem_append_right hge1, List.getElem_append_right hge]
        simp only [hidx]
        exact ih hM'_lead (i - c.length) hiL

private lemma flatMap_cycleList_last {n : ℕ} (π : Perm (Fin n)) (M : List (Fin n))
    (hM_lead : ∀ m ∈ M, cycleLeader π m = m) (hM : M ≠ []) :
    ∃ hpos : 0 < (M.flatMap (cycleList π)).length,
      π ((M.flatMap (cycleList π))[(M.flatMap (cycleList π)).length - 1]'(Nat.sub_lt hpos
        Nat.zero_lt_one)) =
        cycleLeader π ((M.flatMap (cycleList π))[(M.flatMap (cycleList π)).length - 1]'(Nat.sub_lt
          hpos Nat.zero_lt_one)) := by
  induction M with
  | nil => exact absurd rfl hM
  | cons m M' ih =>
    have hm_lead : cycleLeader π m = m := hM_lead m List.mem_cons_self
    have hM'_lead : ∀ m' ∈ M', cycleLeader π m' = m' :=
      fun m' hm' ↦ hM_lead m' (List.mem_cons_of_mem _ hm')
    by_cases hM' : M' = []
    · subst hM'
      have hpos : 0 < (cycleList π m).length := by
        rw [length_cycleList]; exact one_le_cyclePeriod π m
      have hlen : ((m :: []).flatMap (cycleList π)).length = (cycleList π m).length := by simp
      refine ⟨hlen ▸ hpos, ?_⟩
      have hlast_eq :
          ((m :: []).flatMap (cycleList π))[((m :: []).flatMap (cycleList π)).length - 1] =
            (cycleList π m)[(cycleList π m).length - 1] := by
        simp [List.flatMap_cons]
      rw [hlast_eq, apply_getElem_last_cycleList π m (Nat.sub_add_cancel hpos)]
      have hmem : (cycleList π m)[(cycleList π m).length - 1] ∈ cycleList π m :=
        List.getElem_mem (Nat.sub_lt hpos Nat.zero_lt_one)
      exact ((mem_cycleList_iff π hm_lead _).mp hmem).symm
    · obtain ⟨hLpos, hLlast⟩ := ih hM'_lead hM'
      let c := cycleList π m
      let L := M'.flatMap (cycleList π)
      have hLpos' : 0 < L.length := hLpos
      have hlen : (c ++ L).length = c.length + L.length := List.length_append
      have hpos : 0 < (c ++ L).length := by omega
      refine ⟨hpos, ?_⟩
      have hge : c.length ≤ (c ++ L).length - 1 := by omega
      have hget : (c ++ L)[(c ++ L).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
          L[L.length - 1]'(Nat.sub_lt hLpos' Nat.zero_lt_one) := by
        rw [List.getElem_append_right hge]
        congr 1
        omega
      change π ((c ++ L)[(c ++ L).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
        cycleLeader π ((c ++ L)[(c ++ L).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))
      rw [hget]
      exact hLlast

private lemma standardCycleWord_ltrMax_iff {n : ℕ} (π : Perm (Fin n)) (i : ℕ)
    (hi : i < (standardCycleWord π).length) :
    (∀ (j : ℕ) (hj : j < i),
      (standardCycleWord π)[j]'(lt_trans hj hi) < (standardCycleWord π)[i]) ↔
      cycleLeader π ((standardCycleWord π)[i]) = (standardCycleWord π)[i] :=
  flatMap_cycleList_ltrMax_iff π (cycleLeadersList π) (pairwise_lt_cycleLeadersList π)
    (fun m hm ↦ (mem_cycleLeadersList_iff π m).mp hm) i hi

private lemma standardCycleWord_step {n : ℕ} (π : Perm (Fin n)) (i : ℕ)
    (hi : i + 1 < (standardCycleWord π).length) :
    (cycleLeader π ((standardCycleWord π)[i + 1]) ≠ (standardCycleWord π)[i + 1] →
      (standardCycleWord π)[i + 1] = π ((standardCycleWord π)[i])) ∧
    (cycleLeader π ((standardCycleWord π)[i + 1]) = (standardCycleWord π)[i + 1] →
      π ((standardCycleWord π)[i]) = cycleLeader π ((standardCycleWord π)[i])) :=
  flatMap_cycleList_step π (cycleLeadersList π)
    (fun m hm ↦ (mem_cycleLeadersList_iff π m).mp hm) i hi

private lemma standardCycleWord_last {n : ℕ} (π : Perm (Fin n)) (hne : cycleLeadersList π ≠ []) :
    ∃ hpos : 0 < (standardCycleWord π).length,
      π ((standardCycleWord π)[(standardCycleWord π).length - 1]'(Nat.sub_lt hpos
        Nat.zero_lt_one)) =
        cycleLeader π ((standardCycleWord π)[(standardCycleWord π).length - 1]'(Nat.sub_lt hpos
          Nat.zero_lt_one)) :=
  flatMap_cycleList_last π (cycleLeadersList π)
    (fun m hm ↦ (mem_cycleLeadersList_iff π m).mp hm) hne

/-! ### Left-to-right maximum blocks and inverse fundamental map -/

private lemma blockStart_nonempty {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun r : Fin n ↦ r ≤ i ∧ r ∈ leftToRightMaxima w).Nonempty := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le i, zero_mem_leftToRightMaxima w⟩⟩

private def blockStart {n : ℕ} (w : Perm (Fin n)) (i : Fin n) : Fin n :=
  (Finset.univ.filter fun r : Fin n ↦ r ≤ i ∧ r ∈ leftToRightMaxima w).max'
    (blockStart_nonempty w i)

private lemma blockStart_le {n : ℕ} (w : Perm (Fin n)) (i : Fin n) : blockStart w i ≤ i :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (blockStart_nonempty w i))).2.1

private lemma blockStart_mem_leftToRightMaxima {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    blockStart w i ∈ leftToRightMaxima w :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (blockStart_nonempty w i))).2.2

private lemma not_mem_leftToRightMaxima_of_blockStart_lt {n : ℕ} (w : Perm (Fin n)) (i u : Fin n)
    (h1 : blockStart w i < u) (h2 : u ≤ i) : u ∉ leftToRightMaxima w := by
  intro hu
  have hmem : u ∈ Finset.univ.filter fun r : Fin n ↦ r ≤ i ∧ r ∈ leftToRightMaxima w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2, hu⟩
  exact absurd (Finset.le_max' _ u hmem) (not_le_of_gt h1)

private lemma le_blockStart_of_mem_leftToRightMaxima {n : ℕ} (w : Perm (Fin n)) {r i : Fin n}
    (hr : r ∈ leftToRightMaxima w) (hri : r ≤ i) : r ≤ blockStart w i :=
  Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hri, hr⟩)

private lemma blockEnd_nonempty {n : ℕ} (w : Perm (Fin n)) (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦
      j ≤ k ∧ ∀ r : Fin n, j < r → r ≤ k → r ∉ leftToRightMaxima w).Nonempty :=
  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl, fun _ h1 h2 ↦
    absurd h1 (not_lt_of_ge h2)⟩⟩

private def blockEnd {n : ℕ} (w : Perm (Fin n)) (j : Fin n) : Fin n :=
  (Finset.univ.filter fun k : Fin n ↦
    j ≤ k ∧ ∀ r : Fin n, j < r → r ≤ k → r ∉ leftToRightMaxima w).max' (blockEnd_nonempty w j)

private lemma le_blockEnd {n : ℕ} (w : Perm (Fin n)) (j : Fin n) : j ≤ blockEnd w j :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (blockEnd_nonempty w j))).2.1

private lemma not_mem_ltrMax_of_lt_le_blockEnd {n : ℕ} (w : Perm (Fin n)) (j r : Fin n)
    (h1 : j < r) (h2 : r ≤ blockEnd w j) : r ∉ leftToRightMaxima w :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (blockEnd_nonempty w j))).2.2 r h1 h2

private lemma blockEnd_eq_of_mem {n : ℕ} (w : Perm (Fin n)) {j i : Fin n}
    (_hj : j ∈ leftToRightMaxima w) (hji : j ≤ i)
    (hnone : ∀ r : Fin n, j < r → r ≤ i → r ∉ leftToRightMaxima w)
    (hnext : ∀ h : i.val + 1 < n, ⟨i.val + 1, h⟩ ∈ leftToRightMaxima w) :
    blockEnd w j = i := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hlt : i < blockEnd w j := lt_of_not_ge hgt
    have hik : i.val < (blockEnd w j).val := Fin.lt_def.mp hlt
    have hi1 : i.val + 1 < n := lt_of_le_of_lt hik (blockEnd w j).isLt
    have hle1 : (⟨i.val + 1, hi1⟩ : Fin n) ≤ blockEnd w j := Fin.le_def.mpr hik
    have hlt1 : j < ⟨i.val + 1, hi1⟩ :=
      Fin.lt_def.mpr (by simp; have hjle := Fin.le_def.mp hji; omega)
    exact not_mem_ltrMax_of_lt_le_blockEnd w j ⟨i.val + 1, hi1⟩ hlt1 hle1 (hnext hi1)
  · exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji, hnone⟩)

private lemma blockStart_blockEnd {n : ℕ} (w : Perm (Fin n)) {j : Fin n}
    (hj : j ∈ leftToRightMaxima w) : blockStart w (blockEnd w j) = j := by
  refine le_antisymm ?_ (le_blockStart_of_mem_leftToRightMaxima w hj (le_blockEnd w j))
  by_contra hgt
  have hlt : j < blockStart w (blockEnd w j) := lt_of_not_ge hgt
  exact not_mem_ltrMax_of_lt_le_blockEnd w j (blockStart w (blockEnd w j)) hlt
    (blockStart_le w (blockEnd w j)) (blockStart_mem_leftToRightMaxima w (blockEnd w j))

private def nextInCycle {n : ℕ} (w : Perm (Fin n)) (i : Fin n) : Fin n :=
  if h : ∃ h1 : i.val + 1 < n, ⟨i.val + 1, h1⟩ ∉ leftToRightMaxima w then
    ⟨i.val + 1, h.1⟩
  else
    blockStart w i

private def prevInCycle {n : ℕ} (w : Perm (Fin n)) (j : Fin n) : Fin n :=
  if j ∈ leftToRightMaxima w then blockEnd w j
  else ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

private lemma prevInCycle_nextInCycle {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    prevInCycle w (nextInCycle w i) = i := by
  rw [nextInCycle]
  split_ifs with h
  · rw [prevInCycle]
    split_ifs with hmem
    · exact absurd hmem h.2
    · exact Fin.ext (by simp)
  · rw [prevInCycle]
    split_ifs with hmem
    · refine blockEnd_eq_of_mem w (blockStart_mem_leftToRightMaxima w i) (blockStart_le w i)
        (fun r hr1 hr2 ↦ not_mem_leftToRightMaxima_of_blockStart_lt w i r hr1 hr2) ?_
      intro h1
      by_contra hnot
      exact h ⟨h1, hnot⟩
    · exact absurd (blockStart_mem_leftToRightMaxima w i) hmem

private lemma nextInCycle_prevInCycle {n : ℕ} (w : Perm (Fin n)) (j : Fin n) :
    nextInCycle w (prevInCycle w j) = j := by
  rw [prevInCycle]
  split_ifs with hj
  · rw [nextInCycle]
    split_ifs with h
    · exfalso
      have hcand : (⟨(blockEnd w j).val + 1, h.1⟩ : Fin n) ∈
          Finset.univ.filter (fun k : Fin n ↦
            j ≤ k ∧ ∀ r : Fin n, j < r → r ≤ k → r ∉ leftToRightMaxima w) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact Fin.le_def.mpr ((Fin.le_def.mp (le_blockEnd w j)).trans (Nat.le_succ _))
        · intro r hr1 hr2
          by_cases hr_le : r ≤ blockEnd w j
          · exact not_mem_ltrMax_of_lt_le_blockEnd w j r hr1 hr_le
          · have hreq : r = ⟨(blockEnd w j).val + 1, h.1⟩ := by
              have hrl : (blockEnd w j).val < r.val := Fin.lt_def.mp (not_le.mp hr_le)
              have hrk : r.val ≤ (blockEnd w j).val + 1 := by simpa using Fin.le_def.mp hr2
              exact Fin.ext (by simp; omega)
            rw [hreq]; exact h.2
      have hle : (⟨(blockEnd w j).val + 1, h.1⟩ : Fin n) ≤ blockEnd w j :=
        Finset.le_max' _ _ hcand
      have hval : (blockEnd w j).val + 1 ≤ (blockEnd w j).val := Fin.le_def.mp hle
      omega
    · exact blockStart_blockEnd w hj
  · have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)⟩
    have hjpos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := by rw [Fin.ext_iff, Fin.val_zero]; omega
      exact hj (hj0 ▸ zero_mem_leftToRightMaxima w)
    rw [nextInCycle]
    split_ifs with h
    · exact Fin.ext (by simp [Nat.sub_add_cancel hjpos])
    · exfalso
      apply h
      refine ⟨by simp; omega, ?_⟩
      have hfin : (⟨(⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n).val + 1,
          by simp; omega⟩ : Fin n) = j := Fin.ext (by simp [Nat.sub_add_cancel hjpos])
      rwa [hfin]

private def nextInCycleEquiv {n : ℕ} (w : Perm (Fin n)) : Perm (Fin n) where
  toFun := nextInCycle w
  invFun := prevInCycle w
  left_inv := prevInCycle_nextInCycle w
  right_inv := nextInCycle_prevInCycle w

/-- The inverse map $f^{-1}(w)$ splitting the one-line word of
$w \in \mathrm{Perm}(\mathrm{Fin}\ n)$ into disjoint cycles at its left-to-right maxima. -/
def fundamentalInvFun {n : ℕ} (w : Perm (Fin n)) : Perm (Fin n) :=
  w * nextInCycleEquiv w * w⁻¹

private lemma fundamentalInvFun_apply {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    fundamentalInvFun w (w i) = w (nextInCycle w i) := by
  simp [fundamentalInvFun, nextInCycleEquiv]

private lemma mem_leftToRightMaxima_fundamentalBijectionFun_iff {n : ℕ} (π : Perm (Fin n))
    (i : Fin n) :
    i ∈ leftToRightMaxima (fundamentalBijectionFun π) ↔
      cycleLeader π (fundamentalBijectionFun π i) = fundamentalBijectionFun π i := by
  let w := fundamentalBijectionFun π
  change i ∈ leftToRightMaxima w ↔ cycleLeader π (w i) = w i
  have hword : w.toWord = standardCycleWord π := toWord_fundamentalBijectionFun π
  have hi_len : i.val < (standardCycleWord π).length := by
    rw [← hword, length_toWord]; exact i.isLt
  have hi_get : w i = (standardCycleWord π)[i.val]'hi_len := by
    have h1 := getElem_toWord w i.val (by rw [length_toWord]; exact i.isLt)
    simp only [Fin.eta] at h1
    rw [← h1]
    simp_rw [hword]
  rw [hi_get, mem_leftToRightMaxima]
  have hiff := standardCycleWord_ltrMax_iff π i.val hi_len
  rw [← hiff]
  constructor
  · intro hall j hj
    have hj_len : j < w.toWord.length := by rw [hword]; exact lt_trans hj hi_len
    have hj_get : w ⟨j, lt_trans hj i.isLt⟩ = (standardCycleWord π)[j]'(lt_trans hj hi_len) := by
      have h1 := getElem_toWord w j hj_len
      simp_rw [hword] at h1
      exact h1.symm
    rw [← hj_get, ← hi_get]
    exact hall ⟨j, lt_trans hj i.isLt⟩ hj
  · intro hall j hj
    have hj_len : j.val < (standardCycleWord π).length := lt_trans hj hi_len
    have hj_get : w j = (standardCycleWord π)[j.val]'hj_len := by
      have h1 := getElem_toWord w j.val (by rw [length_toWord]; exact j.isLt)
      simp only [Fin.eta] at h1
      rw [← h1]
      simp_rw [hword]
    rw [hj_get, hi_get]
    exact hall j.val hj

private lemma fundamentalInvFun_fundamentalBijectionFun {n : ℕ} (π : Perm (Fin n)) :
    fundamentalInvFun (fundamentalBijectionFun π) = π := by
  let w := fundamentalBijectionFun π
  ext x
  let i := w⁻¹ x
  have hwi : w i = x := w.apply_symm_apply x
  rw [← hwi, fundamentalInvFun_apply]
  have hword : w.toWord = standardCycleWord π := toWord_fundamentalBijectionFun π
  have hlen : (standardCycleWord π).length = n := by rw [← hword, length_toWord]
  have hi_len : i.val < (standardCycleWord π).length := by rw [hlen]; exact i.isLt
  have hi_get : w i = (standardCycleWord π)[i.val]'hi_len := by
    have h1 := getElem_toWord w i.val (by rw [length_toWord]; exact i.isLt)
    simp only [Fin.eta] at h1
    rw [← h1]
    simp_rw [hword]
  rw [nextInCycle]
  split_ifs with h
  · have hi1_len : i.val + 1 < (standardCycleWord π).length := by rw [hlen]; exact h.1
    have hi1_get : w ⟨i.val + 1, h.1⟩ = (standardCycleWord π)[i.val + 1]'hi1_len := by
      have h1 := getElem_toWord w (i.val + 1) (by rw [length_toWord]; exact h.1)
      rw [← h1]
      simp_rw [hword]
    have hnot : cycleLeader π ((standardCycleWord π)[i.val + 1]'hi1_len) ≠
        (standardCycleWord π)[i.val + 1]'hi1_len := by
      rw [← hi1_get]
      intro heq
      exact h.2 ((mem_leftToRightMaxima_fundamentalBijectionFun_iff π ⟨i.val + 1, h.1⟩).mpr heq)
    have hstep := (standardCycleWord_step π i.val hi1_len).1 hnot
    rw [hi1_get, hstep, hi_get]
  · have hr_mem := blockStart_mem_leftToRightMaxima w i
    have hr_lead : cycleLeader π (w (blockStart w i)) = w (blockStart w i) :=
      (mem_leftToRightMaxima_fundamentalBijectionFun_iff π (blockStart w i)).mp hr_mem
    have hsame : ∀ k : ℕ, (blockStart w i).val + k ≤ i.val →
        ∀ hk : (blockStart w i).val + k < n,
          cycleLeader π (w ⟨(blockStart w i).val + k, hk⟩) = w (blockStart w i) := by
      intro k
      induction k with
      | zero =>
        intro _ hk
        have heq : (⟨(blockStart w i).val + 0, hk⟩ : Fin n) = blockStart w i := Fin.ext (by simp)
        rw [heq]
        exact hr_lead
      | succ k ih =>
        intro hle hk
        have hlt_prev : (blockStart w i).val + k < n :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_succ k) _) hk
        have hk' : (blockStart w i).val + k + 1 < n := by
          simpa only [Nat.add_assoc] using hk
        have hstep_not : (⟨(blockStart w i).val + k + 1, hk'⟩ : Fin n) ∉ leftToRightMaxima w :=
          not_mem_leftToRightMaxima_of_blockStart_lt w i ⟨(blockStart w i).val + k + 1, hk'⟩
            (Fin.lt_def.mpr (by simp)) (Fin.le_def.mpr hle)
        have hidx1_len : (blockStart w i).val + k + 1 < (standardCycleWord π).length := by
          rw [hlen]; exact hk'
        have hget_prev : w ⟨(blockStart w i).val + k, hlt_prev⟩ =
            (standardCycleWord π)[(blockStart w i).val + k]'(by rw [hlen]; exact hlt_prev) := by
          have h1 := getElem_toWord w _ (by rw [length_toWord]; exact hlt_prev)
          rw [← h1]; simp_rw [hword]
        have hget_next : w ⟨(blockStart w i).val + k + 1, hk'⟩ =
            (standardCycleWord π)[(blockStart w i).val + k + 1]'hidx1_len := by
          have h1 := getElem_toWord w _ (by rw [length_toWord]; exact hk')
          rw [← h1]; simp_rw [hword]
        have hnot_lead :
            cycleLeader π ((standardCycleWord π)[(blockStart w i).val + k + 1]'hidx1_len) ≠
              (standardCycleWord π)[(blockStart w i).val + k + 1]'hidx1_len := by
          rw [← hget_next]
          intro heq
          exact hstep_not ((mem_leftToRightMaxima_fundamentalBijectionFun_iff π _).mpr heq)
        have hstep := (standardCycleWord_step π ((blockStart w i).val + k) hidx1_len).1 hnot_lead
        have hfin : (⟨(blockStart w i).val + (k + 1), hk⟩ : Fin n) =
            ⟨(blockStart w i).val + k + 1, hk'⟩ := Fin.ext (Nat.add_assoc _ _ _).symm
        have hnext_eq : w ⟨(blockStart w i).val + (k + 1), hk⟩ =
            π (w ⟨(blockStart w i).val + k, hlt_prev⟩) := by
          rw [hfin, hget_next, hstep, ← hget_prev]
        rw [hnext_eq, cycleLeader_apply, ih (by omega) hlt_prev]
    have hr_le := blockStart_le w i
    have hdiff : (blockStart w i).val + (i.val - (blockStart w i).val) = i.val := by
      exact Nat.add_sub_cancel' hr_le
    have hi_lead : cycleLeader π (w i) = w (blockStart w i) := by
      have hspec := hsame (i.val - (blockStart w i).val) hdiff.le (by omega)
      have heq_i : (⟨(blockStart w i).val + (i.val - (blockStart w i).val),
          by omega⟩ : Fin n) = i :=
        Fin.ext hdiff
      rwa [heq_i] at hspec
    rw [← hi_lead]
    by_cases hlast : i.val + 1 < n
    · have hi1_ltr : ⟨i.val + 1, hlast⟩ ∈ leftToRightMaxima w := by
        by_contra hnot
        exact h ⟨hlast, hnot⟩
      have hi1_len : i.val + 1 < (standardCycleWord π).length := by rw [hlen]; exact hlast
      have hi1_get : w ⟨i.val + 1, hlast⟩ = (standardCycleWord π)[i.val + 1]'hi1_len := by
        have h1 := getElem_toWord w (i.val + 1) (by rw [length_toWord]; exact hlast)
        rw [← h1]; simp_rw [hword]
      have hi1_lead : cycleLeader π ((standardCycleWord π)[i.val + 1]'hi1_len) =
          (standardCycleWord π)[i.val + 1]'hi1_len := by
        rw [← hi1_get]
        exact (mem_leftToRightMaxima_fundamentalBijectionFun_iff π ⟨i.val + 1, hlast⟩).mp hi1_ltr
      have hstep := (standardCycleWord_step π i.val hi1_len).2 hi1_lead
      rw [hi_get, hstep]
    · have hM_ne : cycleLeadersList π ≠ [] := by
        intro hnil
        have hmem := (mem_cycleLeadersList_iff π (cycleLeader π x)).mpr (cycleLeader_idem π x)
        rw [hnil] at hmem
        simp at hmem
      obtain ⟨hpos, hlast_eq⟩ := standardCycleWord_last π hM_ne
      have hi_eq_last : i.val = (standardCycleWord π).length - 1 := by omega
      have hget_last : (standardCycleWord π)[i.val]'hi_len =
          (standardCycleWord π)[(standardCycleWord π).length - 1]'(Nat.sub_lt hpos
            Nat.zero_lt_one) := by
        congr 1
      rw [hi_get, hget_last, hlast_eq]

private lemma fundamentalBijectionFun_fundamentalInvFun {n : ℕ} (w : Perm (Fin n)) :
    fundamentalBijectionFun (fundamentalInvFun w) = w := by
  have hbij : Function.Bijective (fundamentalBijectionFun (n := n)) :=
    (Finite.injective_iff_bijective).mp (Function.LeftInverse.injective
      fundamentalInvFun_fundamentalBijectionFun)
  obtain ⟨π, rfl⟩ := hbij.2 w
  rw [fundamentalInvFun_fundamentalBijectionFun]

/-- Stanley's / Foata's fundamental bijection $f : \mathrm{Perm}(\mathrm{Fin}\ n) \simeq
\mathrm{Perm}(\mathrm{Fin}\ n)$. -/
def fundamentalBijection (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := fundamentalBijectionFun
  invFun := fundamentalInvFun
  left_inv := fundamentalInvFun_fundamentalBijectionFun
  right_inv := fundamentalBijectionFun_fundamentalInvFun

/-- Forward evaluation of `fundamentalBijection`. -/
@[simp, grind =]
theorem fundamentalBijection_apply (n : ℕ) (π : Perm (Fin n)) :
    fundamentalBijection n π = fundamentalBijectionFun π := by
  rw [fundamentalBijection]
  rfl

/-- Inverse evaluation of `fundamentalBijection`: `(fundamentalBijection n).symm w` equals
`fundamentalInvFun w`. -/
@[simp, grind =]
theorem fundamentalBijection_symm_apply (n : ℕ) (w : Perm (Fin n)) :
    (fundamentalBijection n).symm w = fundamentalInvFun w := by
  rw [fundamentalBijection]
  rfl

/-! ### Weak excedances, ascents, and position of n under `f⁻¹` -/

private lemma w_le_blockStart_of_le {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    w i ≤ w (blockStart w i) := by
  let r := blockStart w i
  by_contra hlt
  have hgt : w r < w i := lt_of_not_ge hlt
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ r < u ∧ u ≤ i ∧ w r < w u
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    lt_of_le_of_ne (blockStart_le w i) (fun heq ↦ hgt.ne (congrArg w heq)), le_rfl, hgt⟩⟩
  let u₀ := S.min' hSne
  have hu₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  have hu₀_ltr : u₀ ∈ leftToRightMaxima w := by
    rw [mem_leftToRightMaxima]
    intro j hj
    by_cases hjr : j ≤ r
    · rcases lt_or_eq_of_le hjr with h1 | rfl
      · exact lt_trans ((mem_leftToRightMaxima.mp (blockStart_mem_leftToRightMaxima w i)) j h1)
          hu₀_mem.2.2.2
      · exact hu₀_mem.2.2.2
    · have hjS : r < j := lt_of_not_ge hjr
      by_contra hge
      have hj_le : w r < w j := lt_of_lt_of_le hu₀_mem.2.2.2 (not_lt.mp hge)
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS,
        le_trans hj.le hu₀_mem.2.2.1, hj_le⟩
      exact absurd (Finset.min'_le S j hj_mem) (not_le_of_gt hj)
  exact not_mem_leftToRightMaxima_of_blockStart_lt w i u₀ hu₀_mem.2.1 hu₀_mem.2.2.1 hu₀_ltr

private lemma w_blockStart_last_eq_last {m : ℕ} (w : Perm (Fin (m + 1))) :
    w (blockStart w (Fin.last m)) = Fin.last m := by
  let rmax := w⁻¹ (Fin.last m)
  have hrmax_ltr : rmax ∈ leftToRightMaxima w := by
    rw [mem_leftToRightMaxima]
    intro j hj
    have hneq : w j ≠ Fin.last m :=
      fun h ↦ hj.ne (w.injective (h.trans (w.apply_symm_apply _).symm))
    have hcancel : w (w⁻¹ (Fin.last m)) = Fin.last m :=
      Equiv.apply_symm_apply w (Fin.last m)
    change w j < w (w⁻¹ (Fin.last m))
    rw [hcancel]
    exact lt_of_le_of_ne (Fin.le_last _) hneq
  have hle : rmax ≤ blockStart w (Fin.last m) :=
    le_blockStart_of_mem_leftToRightMaxima w hrmax_ltr (Fin.le_last _)
  have hmax_le : Fin.last m ≤ w (blockStart w (Fin.last m)) := by
    calc Fin.last m = w rmax := (w.apply_symm_apply _).symm
      _ ≤ w (blockStart w (Fin.last m)) := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact ((mem_leftToRightMaxima.mp (blockStart_mem_leftToRightMaxima w _)) rmax hlt).le
        · rw [heq]
  exact le_antisymm (Fin.le_last _) hmax_le

/-- For `1 ≤ n`, the inverse fundamental bijection `fundamentalInvFun w` has `w.ascentCount + 1`
weak excedances. -/
theorem weakExcedanceCount_fundamentalInvFun {n : ℕ} (hn : 1 ≤ n) (w : Perm (Fin n)) :
    (fundamentalInvFun w).weakExcedanceCount = w.ascentCount + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hset : (fundamentalInvFun w).weakExcedanceSet =
      (insert (Fin.last m) w.ascentSet).image w := by
    ext x
    have hw : ∃ i : Fin (m + 1), w i = x := ⟨w⁻¹ x, w.apply_symm_apply x⟩
    obtain ⟨i, rfl⟩ := hw
    rw [mem_weakExcedanceSet_iff, fundamentalInvFun_apply, Finset.mem_image]
    constructor
    · intro hle
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_insert]
      revert hle
      refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun j hle ↦ Or.inr ?_) i
      rw [castSucc_mem_ascentSet_iff]
      rw [nextInCycle] at hle
      split_ifs at hle with h
      · have heq : (⟨j.castSucc.val + 1, h.1⟩ : Fin (m + 1)) = j.succ :=
          Fin.ext (by simp)
        rw [heq] at hle
        exact lt_of_le_of_ne hle (fun he ↦ Fin.castSucc_lt_succ.ne (w.injective he))
      · have hsucc_ltr : j.succ ∈ leftToRightMaxima w := by
          by_contra hnot
          apply h
          refine ⟨j.succ.isLt, ?_⟩
          have hfin : (⟨j.castSucc.val + 1, j.succ.isLt⟩ : Fin (m + 1)) = j.succ :=
            Fin.ext (by simp)
          rwa [hfin]
        exact (mem_leftToRightMaxima.mp hsucc_ltr) j.castSucc Fin.castSucc_lt_succ
    · rintro ⟨j, hj, hjeq⟩
      have hij : j = i := w.injective hjeq
      subst hij
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hasc
      · have hnext : nextInCycle w (Fin.last m) = blockStart w (Fin.last m) := by
          rw [nextInCycle]
          split_ifs with h
          · simp [Fin.val_last] at h
          · rfl
        rw [hnext, w_blockStart_last_eq_last]
        exact Fin.le_last _
      · rw [nextInCycle]
        split_ifs with h
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := by
            have hj_lt : j.val < m := by
              have := h.1; omega
            exact ⟨⟨j.val, hj_lt⟩, Fin.ext rfl⟩
          rw [castSucc_mem_ascentSet_iff] at hasc
          have heq : (⟨j'.castSucc.val + 1, h.1⟩ : Fin (m + 1)) = j'.succ := Fin.ext (by simp)
          rw [heq]
          exact hasc.le
        · exact w_le_blockStart_of_le w j
  rw [weakExcedanceCount_def, hset, Finset.card_image_of_injective _ w.injective,
    Finset.card_insert_of_notMem (not_mem_ascentSet_last w), ascentCount_def]

/-- For `1 ≤ n`, `π.weakExcedanceCount = (fundamentalBijection n π).ascentCount + 1`. -/
theorem weakExcedanceCount_eq_ascentCount_fundamentalBijection_add_one {n : ℕ} (hn : 1 ≤ n)
    (π : Perm (Fin n)) : π.weakExcedanceCount = (fundamentalBijection n π).ascentCount + 1 := by
  have h := weakExcedanceCount_fundamentalInvFun hn (fundamentalBijection n π)
  rwa [← fundamentalBijection_symm_apply, Equiv.symm_apply_apply] at h

/-- For `1 ≤ n`, $Q_n(f^{-1}(w))$ equals the $1$-indexed final entry of $w$. -/
theorem posOfMax_fundamentalInvFun {n : ℕ} (hn : 1 ≤ n) (w : Perm (Fin n)) :
    posOfMax (fundamentalInvFun w) = (w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [posOfMax_succ]
  have hnext : nextInCycle w (Fin.last m) = blockStart w (Fin.last m) := by
    rw [nextInCycle]
    split_ifs with h
    · simp [Fin.val_last] at h
    · rfl
  have happ : fundamentalInvFun w (w (Fin.last m)) = Fin.last m := by
    rw [fundamentalInvFun_apply, hnext, w_blockStart_last_eq_last]
  have hinv : (fundamentalInvFun w)⁻¹ (Fin.last m) = w (Fin.last m) :=
    (Equiv.symm_apply_eq (fundamentalInvFun w)).mpr happ.symm
  rw [hinv]
  rfl

/-- For `1 ≤ n`, $Q_n(\pi)$ equals the $1$-indexed final entry of $f(\pi)$. -/
theorem posOfMax_eq_fundamentalBijection_last {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    posOfMax π =
      ((fundamentalBijection n π) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val + 1 := by
  have h := posOfMax_fundamentalInvFun hn (fundamentalBijection n π)
  rwa [← fundamentalBijection_symm_apply, Equiv.symm_apply_apply] at h

/-- Proposition 2.2 (`main.tex:104-106`): for `1 ≤ n`, the inverse fundamental bijection `f⁻¹`
gives an equivalence between permutations on `Fin n` with `k` ascents and `weakExcFinset n (k + 1)`.
-/
def ascentsEquivWeakExc {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    {w : Perm (Fin n) // w.ascentCount = k} ≃
      {π : Perm (Fin n) // π ∈ weakExcFinset n (k + 1)} where
  toFun := fun w ↦ ⟨(fundamentalBijection n).symm w.1, by
    rw [mem_weakExcFinset_iff, fundamentalBijection_symm_apply,
      weakExcedanceCount_fundamentalInvFun hn, w.2]⟩
  invFun := fun π ↦ ⟨fundamentalBijection n π.1, by
    have hw := weakExcedanceCount_eq_ascentCount_fundamentalBijection_add_one hn π.1
    have hmem := mem_weakExcFinset_iff.mp π.2
    omega⟩
  left_inv := fun w ↦ Subtype.ext (Equiv.apply_symm_apply (fundamentalBijection n) w.1)
  right_inv := fun π ↦ Subtype.ext (Equiv.symm_apply_apply (fundamentalBijection n) π.1)

@[simp, grind =]
theorem ascentsEquivWeakExc_apply {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (w : {w : Perm (Fin n) // w.ascentCount = k}) :
    (ascentsEquivWeakExc hn k w).1 = (fundamentalBijection n).symm w.1 := by
  rw [ascentsEquivWeakExc]
  rfl

@[simp, grind =]
theorem ascentsEquivWeakExc_symm_apply {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (π : {π : Perm (Fin n) // π ∈ weakExcFinset n (k + 1)}) :
    ((ascentsEquivWeakExc hn k).symm π).1 = fundamentalBijection n π.1 := by
  rw [ascentsEquivWeakExc]
  rfl

/-! ### Paper example (`n = 7`) -/

private lemma fundamentalInvFun_eq_of_values {n : ℕ} (w σ : Perm (Fin n))
    (h : ∀ i : Fin n, w (nextInCycle w i) = σ (w i)) : fundamentalInvFun w = σ := by
  ext x
  obtain ⟨i, rfl⟩ := w.surjective x
  rw [fundamentalInvFun_apply, h i]

private lemma nextInCycle_of_step {n : ℕ} (w : Perm (Fin n)) (i : Fin n)
    (h1 : i.val + 1 < n) (h2 : ⟨i.val + 1, h1⟩ ∉ leftToRightMaxima w) :
    nextInCycle w i = ⟨i.val + 1, h1⟩ := by
  rw [nextInCycle]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2⟩ h

private lemma nextInCycle_of_wrap {n : ℕ} (w : Perm (Fin n)) (i : Fin n)
    (h : ∀ h1 : i.val + 1 < n, ⟨i.val + 1, h1⟩ ∈ leftToRightMaxima w) :
    nextInCycle w i = blockStart w i := by
  rw [nextInCycle]
  split_ifs with h'
  · exact absurd (h h'.1) h'.2
  · rfl

/-- Example 1 (`main.tex:108-110`): verification on the `n = 7` example
$\pi = 5243716 \in \Omega_7$: $f(\pi) = 2437615$, $Q_7(\pi) = 5$, $\pi$ has $3$ ascents, and
$f^{-1}(\pi) = 6453271 \in W_{7,4}$. -/
theorem fundamentalBijection_example_fin7 :
    let π := ofWord ([4, 1, 3, 2, 6, 0, 5] : List (Fin 7)) (by decide)
    let fπ := ofWord ([1, 3, 2, 6, 5, 0, 4] : List (Fin 7)) (by decide)
    let invπ := ofWord ([5, 3, 4, 2, 1, 6, 0] : List (Fin 7)) (by decide)
    fundamentalBijection 7 π = fπ ∧
      posOfMax π = 5 ∧
      π.ascentCount = 3 ∧
      (fundamentalBijection 7).symm π = invπ ∧
      invπ ∈ weakExcFinset 7 4 := by
  intro π fπ invπ
  have hfπ_ltr : leftToRightMaxima fπ = {0, 1, 3} := by
    ext i
    rw [mem_leftToRightMaxima]
    fin_cases i <;>
      simp only [fπ, ofWord_apply, Finset.mem_insert, Finset.mem_singleton] <;> decide
  have hπ_ltr : leftToRightMaxima π = {0, 4} := by
    ext i
    rw [mem_leftToRightMaxima]
    fin_cases i <;>
      simp only [π, ofWord_apply, Finset.mem_insert, Finset.mem_singleton] <;> decide
  have hfπ_bs : ∀ i : Fin 7, blockStart fπ i =
      if i < 1 then 0 else if i < 3 then 1 else 3 := by
    intro i
    fin_cases i <;> dsimp only <;>
      · refine le_antisymm ?_ (le_blockStart_of_mem_leftToRightMaxima fπ
          (by simp [hfπ_ltr]) (by decide))
        exact Finset.max'_le _ _ _ fun r hr ↦ by
          have hr' := (Finset.mem_filter.mp hr).2
          rw [hfπ_ltr] at hr'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr'.2 with rfl | rfl | rfl <;> first | exact absurd hr'.1 (by decide) | decide
  have hπ_bs : ∀ i : Fin 7, blockStart π i = if i < 4 then 0 else 4 := by
    intro i
    fin_cases i <;> dsimp only <;>
      · refine le_antisymm ?_ (le_blockStart_of_mem_leftToRightMaxima π
          (by simp [hπ_ltr]) (by decide))
        exact Finset.max'_le _ _ _ fun r hr ↦ by
          have hr' := (Finset.mem_filter.mp hr).2
          rw [hπ_ltr] at hr'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr'.2 with rfl | rfl <;> first | exact absurd hr'.1 (by decide) | decide
  have hfπ : fundamentalBijection 7 π = fπ := by
    have hinv : (fundamentalBijection 7).symm fπ = π := by
      rw [fundamentalBijection_symm_apply]
      refine fundamentalInvFun_eq_of_values fπ π fun i ↦ ?_
      fin_cases i <;> dsimp only
      · rw [nextInCycle_of_wrap fπ _ (fun _ ↦ by simp [hfπ_ltr]), hfπ_bs]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_step fπ _ (by decide) (by simp [hfπ_ltr])]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_wrap fπ _ (fun _ ↦ by simp [hfπ_ltr]), hfπ_bs]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_step fπ _ (by decide) (by simp [hfπ_ltr])]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_step fπ _ (by decide) (by simp [hfπ_ltr])]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_step fπ _ (by decide) (by simp [hfπ_ltr])]
        simp [fπ, π, ofWord_apply]
      · rw [nextInCycle_of_wrap fπ _ (fun h ↦ by simp at h), hfπ_bs]
        simp [fπ, π, ofWord_apply]
    have heq := congrArg (fundamentalBijection 7) hinv
    rw [Equiv.apply_symm_apply] at heq
    exact heq.symm
  have hpos : posOfMax π = 5 := by
    rw [posOfMax_succ]
    have hinv : π⁻¹ (Fin.last 6) = 4 := (Equiv.symm_apply_eq π).mpr (by simp [π, ofWord_apply])
    change (π⁻¹ (Fin.last 6)).val + 1 = 5
    rw [hinv]
    rfl
  have hasc : π.ascentCount = 3 := by
    rw [ascentCount_succ_eq_card_filter]
    have hset : (Finset.univ.filter fun j : Fin 6 ↦ π j.castSucc < π j.succ) = {1, 3, 5} := by
      ext j
      fin_cases j <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, π, ofWord_apply] <;> decide
    simp [hset]
  have hinvπ : (fundamentalBijection 7).symm π = invπ := by
    rw [fundamentalBijection_symm_apply]
    refine fundamentalInvFun_eq_of_values π invπ fun i ↦ ?_
    fin_cases i <;> dsimp only
    · rw [nextInCycle_of_step π _ (by decide) (by simp [hπ_ltr])]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_step π _ (by decide) (by simp [hπ_ltr])]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_step π _ (by decide) (by simp [hπ_ltr])]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_wrap π _ (fun _ ↦ by simp [hπ_ltr]), hπ_bs]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_step π _ (by decide) (by simp [hπ_ltr])]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_step π _ (by decide) (by simp [hπ_ltr])]
      simp [π, invπ, ofWord_apply]
    · rw [nextInCycle_of_wrap π _ (fun h ↦ by simp at h), hπ_bs]
      simp [π, invπ, ofWord_apply]
  have hweak : invπ ∈ weakExcFinset 7 4 := by
    rw [mem_weakExcFinset_iff, weakExcedanceCount_def]
    have hset : invπ.weakExcedanceSet = {0, 1, 2, 5} := by
      ext i
      fin_cases i <;> simp only [mem_weakExcedanceSet_iff, Finset.mem_insert, Finset.mem_singleton,
        invπ, ofWord_apply] <;> decide
    simp [hset]
  exact ⟨hfπ, hpos, hasc, hinvπ, hweak⟩

end Papers.arxiv_1406_7317
