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

public import Papers.arxiv_1406_7317.MainTheorem
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boundary-Order Subsets $AW_{n,k}$ and $BW_{n,k}$

This module formalizes Section 3 of *Combinatorial Interpretation of General Eulerian Numbers*
(`arXiv:1406.7317v1`), studying the partition of $W_{n,k}$ into `awFinset n k` (no boundary
inversion: $p_1 < p_n$) and `bwFinset n k` (boundary inversion: $p_1 > p_n$ for $n \ge 2$).

## Main declarations

* `awFinset`, `bwFinset`: the finsets $AW_{n,k}$ and $BW_{n,k}$ of permutations in
  `weakExcFinset n k` partitioned by comparing the first and last entries.
* `mem_awFinset_iff_not_mem_inversions`, `mem_bwFinset_iff_mem_inversions`: characterizations
  connecting `awFinset` and `bwFinset` directly to `Finset.inversions` (`Finset.univ.inversions π`)
  at the boundary pair `(0, n - 1)`.
* `eulerianCoeff_one_eq_two_mul_card_awFinset`, `eulerianCoeff_pred_eq_two_mul_card_bwFinset`:
  the identities $c_{n,k}(1) = 2 |AW_{n,k+1}|$ and $c_{n,k}(n-1) = 2 |BW_{n,k}|$ for `2 ≤ n`.
* `card_awFinset_eq_card_bwFinset`: $|AW_{n,k}| = |BW_{n, n+1-k}|$ for `2 ≤ n` and `1 ≤ k ≤ n`.
* `card_awFinset_rec`, `card_bwFinset_rec`: the Eulerian two-term recurrences for
  `awFinset` and `bwFinset` when `3 ≤ n`.
* `cnk_aw_bw_counterexample_n1`, `recursive_aw_bw_counterexample_n2`: concrete boundary
  counterexamples at `n = 1` and `n = 2` showing sharpness of `2 ≤ n` and `3 ≤ n`.
* `example3_fin4`: concrete evaluation of `BW_{3,1}`, `BW_{3,2}`, `BW_{4,2}`, and `AW_{4,3}`.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Definition 3.1 (`main.tex:291-293`): `awFinset`, `bwFinset`,
    `mem_awFinset_iff_not_mem_inversions`, `mem_bwFinset_iff_mem_inversions`.
  - Theorem 3.2 (`main.tex:295-305`): `eulerianCoeff_one_eq_two_mul_card_awFinset`,
    `eulerianCoeff_pred_eq_two_mul_card_bwFinset` (repaired with `2 ≤ n`;
    `cnk_aw_bw_counterexample_n1` disproves the unrestricted `n = 1` case).
  - Theorem 3.3 (`main.tex:308-311`): `card_awFinset_eq_card_bwFinset`.
  - Theorem 3.4 (`main.tex:315-461`): `card_awFinset_rec`, `card_bwFinset_rec` (repaired with
    `3 ≤ n`; `recursive_aw_bw_counterexample_n2` disproves the unrestricted `n = 2` case).
  - Example 3 (`main.tex:464-491`): `example3_fin4`.

## Formalization notes

- Theorem 3.2 (`main.tex:295-301`) omits `n ≥ 2` and fails at `n = 1`
  (`cnk_aw_bw_counterexample_n1`).
- Theorem 3.4 (`main.tex:315-320`) omits `n ≥ 3` and fails at `n = 2, k = 2`
  (`recursive_aw_bw_counterexample_n2`). See `Papers/arxiv_1406_7317/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### Boundary-order subsets `awFinset` and `bwFinset` -/

/-- Definition 3.1 (`main.tex:291-293`): the finset $AW_{n,k}$ of permutations in
`weakExcFinset n k` with `π 0 < π (n - 1)` (empty when `n = 0` or `n = 1`). -/
def awFinset (n k : ℕ) : Finset (Perm (Fin n)) :=
  if h : 0 < n then
    (weakExcFinset n k).filter fun π ↦
      π ⟨0, h⟩ < π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩
  else ∅

/-- Definition 3.1 (`main.tex:291-293`): the finset $BW_{n,k} = W_{n,k} \setminus AW_{n,k}$ of
permutations in `weakExcFinset n k` with `π (n - 1) ≤ π 0` (equivalently `π (n - 1) < π 0` when
`2 ≤ n`; empty when `n = 0`). -/
def bwFinset (n k : ℕ) : Finset (Perm (Fin n)) :=
  if 0 < n then weakExcFinset n k \ awFinset n k else ∅

/-- Definitional expansion of `awFinset`. -/
theorem awFinset_def (n k : ℕ) :
    awFinset n k =
      if h : 0 < n then
        (weakExcFinset n k).filter fun π ↦
          π ⟨0, h⟩ < π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩
      else ∅ := by
  rw [awFinset]

/-- Definitional expansion of `bwFinset`. -/
theorem bwFinset_def (n k : ℕ) :
    bwFinset n k = if 0 < n then weakExcFinset n k \ awFinset n k else ∅ := by
  rw [bwFinset]

/-- At `n = 0`, `awFinset 0 k = ∅`. -/
@[simp, grind =]
theorem awFinset_zero (k : ℕ) : awFinset 0 k = ∅ := by
  rw [awFinset_def]
  simp

/-- At `n = 0`, `bwFinset 0 k = ∅`. -/
@[simp, grind =]
theorem bwFinset_zero (k : ℕ) : bwFinset 0 k = ∅ := by
  rw [bwFinset_def]
  simp

/-- Membership characterization for `awFinset n k` when `1 ≤ n`. -/
theorem mem_awFinset_iff {n k : ℕ} (hn : 1 ≤ n) {π : Perm (Fin n)} :
    π ∈ awFinset n k ↔
      π ∈ weakExcFinset n k ∧ π ⟨0, hn⟩ < π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  rw [awFinset_def]
  simp only [show 0 < n from hn, ↓reduceDIte, Finset.mem_filter]

/-- For `1 ≤ n`, `bwFinset n k = weakExcFinset n k \ awFinset n k`. -/
theorem bwFinset_eq_sdiff {n k : ℕ} (hn : 1 ≤ n) :
    bwFinset n k = weakExcFinset n k \ awFinset n k := by
  rw [bwFinset_def]
  simp only [show 0 < n from hn, ↓reduceIte]

/-- Membership characterization for `bwFinset n k` when `1 ≤ n`. -/
theorem mem_bwFinset_iff {n k : ℕ} (hn : 1 ≤ n) {π : Perm (Fin n)} :
    π ∈ bwFinset n k ↔
      π ∈ weakExcFinset n k ∧ π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ π ⟨0, hn⟩ := by
  rw [bwFinset_eq_sdiff hn, Finset.mem_sdiff, mem_awFinset_iff hn]
  constructor
  · rintro ⟨hπ, hnot⟩
    refine ⟨hπ, not_lt.mp fun hlt ↦ hnot ⟨hπ, hlt⟩⟩
  · rintro ⟨hπ, hle⟩
    exact ⟨hπ, fun ⟨_, hlt⟩ ↦ (not_le_of_gt hlt) hle⟩

/-- For `2 ≤ n`, `π ∈ bwFinset n k` iff `π ∈ weakExcFinset n k` and `(0, n - 1)` is an inversion
of `π` (`π (n - 1) < π 0`). -/
theorem mem_bwFinset_iff_lt {n k : ℕ} (hn : 2 ≤ n) {π : Perm (Fin n)} :
    π ∈ bwFinset n k ↔
      π ∈ weakExcFinset n k ∧
        π ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ < π ⟨0, by omega⟩ := by
  rw [mem_bwFinset_iff (by omega : 1 ≤ n)]
  refine and_congr_right fun _ ↦ ⟨fun hle ↦ ?_, le_of_lt⟩
  have hne : (⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  exact lt_of_le_of_ne hle (fun he ↦ hne (π.injective he))

/-- For `2 ≤ n`, `π ∈ awFinset n k` iff `π ∈ weakExcFinset n k` and `(0, n - 1)` is not an
inversion of `π` in `Finset.univ.inversions π`. -/
theorem mem_awFinset_iff_not_mem_inversions {n k : ℕ} (hn : 2 ≤ n) {π : Perm (Fin n)} :
    π ∈ awFinset n k ↔
      π ∈ weakExcFinset n k ∧
        (⟨0, by omega⟩, ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) ∉
          Finset.univ.inversions π := by
  rw [mem_awFinset_iff (by omega : 1 ≤ n), Finset.inversions_univ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  refine and_congr_right fun _ ↦ ⟨fun h ⟨_, hgt⟩ ↦ not_lt_of_gt h hgt, fun hnot ↦ ?_⟩
  have hle : π ⟨0, by omega⟩ ≤ π ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :=
    not_lt.mp fun hgt ↦ hnot ⟨hlt, hgt⟩
  exact lt_of_le_of_ne hle fun he ↦ hlt.ne (π.injective he)

/-- For `2 ≤ n`, `π ∈ bwFinset n k` iff `π ∈ weakExcFinset n k` and `(0, n - 1)` is an inversion
of `π` in `Finset.univ.inversions π`. -/
theorem mem_bwFinset_iff_mem_inversions {n k : ℕ} (hn : 2 ≤ n) {π : Perm (Fin n)} :
    π ∈ bwFinset n k ↔
      π ∈ weakExcFinset n k ∧
        (⟨0, by omega⟩, ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) ∈
          Finset.univ.inversions π := by
  rw [mem_bwFinset_iff_lt hn, Finset.inversions_univ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  exact and_congr_right fun _ ↦ ⟨fun hgt ↦ ⟨hlt, hgt⟩, fun ⟨_, hgt⟩ ↦ hgt⟩

/-- `awFinset n k` and `bwFinset n k` are disjoint for all `n` and `k`. -/
theorem disjoint_awFinset_bwFinset (n k : ℕ) : Disjoint (awFinset n k) (bwFinset n k) := by
  rw [bwFinset_def]
  split_ifs
  · exact disjoint_sdiff_self_right
  · exact Finset.disjoint_empty_right _

/-- For `1 ≤ n`, `awFinset n k ∪ bwFinset n k = weakExcFinset n k`. -/
theorem awFinset_union_bwFinset {n k : ℕ} (hn : 1 ≤ n) :
    awFinset n k ∪ bwFinset n k = weakExcFinset n k := by
  rw [bwFinset_eq_sdiff hn, Finset.union_sdiff_of_subset]
  intro π hπ
  exact ((mem_awFinset_iff hn).mp hπ).1

/-- For `1 ≤ n`, `(awFinset n k).card + (bwFinset n k).card = (weakExcFinset n k).card`. -/
theorem card_awFinset_add_card_bwFinset {n k : ℕ} (hn : 1 ≤ n) :
    (awFinset n k).card + (bwFinset n k).card = (weakExcFinset n k).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_awFinset_bwFinset n k),
    awFinset_union_bwFinset hn]

/-- For `1 ≤ n`, `(awFinset n 0).card = 0`. -/
@[simp, grind =]
theorem card_awFinset_zero_right {n : ℕ} (hn : 1 ≤ n) : (awFinset n 0).card = 0 := by
  have hle := card_awFinset_add_card_bwFinset (k := 0) hn
  rw [card_weakExcFinset_zero_right hn] at hle
  omega

/-- For `1 ≤ n`, `(bwFinset n 0).card = 0`. -/
@[simp, grind =]
theorem card_bwFinset_zero_right {n : ℕ} (hn : 1 ≤ n) : (bwFinset n 0).card = 0 := by
  have hle := card_awFinset_add_card_bwFinset (k := 0) hn
  rw [card_weakExcFinset_zero_right hn] at hle
  omega

/-- For `1 ≤ n` and `n < k`, `(awFinset n k).card = 0`. -/
theorem card_awFinset_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) : (awFinset n k).card = 0 := by
  have hle := card_awFinset_add_card_bwFinset (k := k) hn
  rw [card_weakExcFinset_of_gt hn hk] at hle
  omega

/-- For `1 ≤ n` and `n < k`, `(bwFinset n k).card = 0`. -/
theorem card_bwFinset_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) : (bwFinset n k).card = 0 := by
  have hle := card_awFinset_add_card_bwFinset (k := k) hn
  rw [card_weakExcFinset_of_gt hn hk] at hle
  omega

/-! ### End-swap involution and boundary interpretations of `eulerianCoeff` -/

private def endSwap (n : ℕ) (hn : 2 ≤ n) : Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩

private lemma endSwap_ne {n : ℕ} (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

private lemma mul_endSwap_apply_zero {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (π * endSwap n hn) ⟨0, by omega⟩ = π ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
  rw [Equiv.Perm.mul_apply, endSwap, Equiv.swap_apply_left]

private lemma mul_endSwap_apply_last {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (π * endSwap n hn) ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = π ⟨0, by omega⟩ := by
  rw [Equiv.Perm.mul_apply, endSwap, Equiv.swap_apply_right]

private lemma mul_endSwap_mul_endSwap {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    π * endSwap n hn * endSwap n hn = π := by
  rw [mul_assoc, endSwap, Equiv.swap_mul_self, mul_one]

private lemma weakExcedanceSet_mul_endSwap_erase {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (π * endSwap n hn).weakExcedanceSet.erase ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ =
      π.weakExcedanceSet.erase ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  ext i
  simp only [Finset.mem_erase, mem_weakExcedanceSet_iff]
  refine and_congr_right fun hi ↦ ?_
  by_cases hi0 : i = p₀
  · subst hi0
    have h0 : p₀ ≤ π p₀ := Nat.zero_le _
    have h0' : p₀ ≤ (π * endSwap n hn) p₀ := Nat.zero_le _
    exact ⟨fun _ ↦ h0, fun _ ↦ h0'⟩
  · have hfix : endSwap n hn i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi
    rw [Equiv.Perm.mul_apply, hfix]

private lemma last_mem_weakExcedanceSet_iff {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∈ π.weakExcedanceSet ↔
      π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  rw [mem_weakExcedanceSet_iff]
  constructor
  · intro hle
    exact Fin.ext (le_antisymm (Nat.le_pred_of_lt (π ⟨n - 1, _⟩).isLt) (Fin.le_def.mp hle))
  · intro heq
    rw [heq]

private lemma weakExcedanceCount_mul_endSwap {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (π * endSwap n hn).weakExcedanceCount +
        (if π ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ =
          ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ then 1 else 0) =
      π.weakExcedanceCount +
        (if π ⟨0, by omega⟩ = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ then 1 else 0) := by
  let p₁ : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hsplit : ∀ σ : Perm (Fin n),
      σ.weakExcedanceCount =
        (σ.weakExcedanceSet.erase p₁).card + (if p₁ ∈ σ.weakExcedanceSet then 1 else 0) := by
    intro σ
    rw [weakExcedanceCount_def]
    by_cases hmem : p₁ ∈ σ.weakExcedanceSet
    · simp only [hmem, ↓reduceIte]
      exact (Finset.card_erase_add_one hmem).symm
    · simp only [hmem, ↓reduceIte, Finset.erase_eq_of_notMem hmem, add_zero]
  have h1 : p₁ ∈ (π * endSwap n hn).weakExcedanceSet ↔
      π ⟨0, by omega⟩ = p₁ := by
    rw [last_mem_weakExcedanceSet_iff (by omega : 1 ≤ n)]
    change (π * endSwap n hn) p₁ = p₁ ↔ _
    rw [mul_endSwap_apply_last hn π]
  have h2 : p₁ ∈ π.weakExcedanceSet ↔ π p₁ = p₁ :=
    last_mem_weakExcedanceSet_iff (by omega : 1 ≤ n) π
  have hs1 := hsplit (π * endSwap n hn)
  have hs2 := hsplit π
  rw [weakExcedanceSet_mul_endSwap_erase hn π] at hs1
  simp only [h1] at hs1
  simp only [h2] at hs2
  dsimp only [p₁] at hs1 hs2
  change _ = π.weakExcedanceCount + (if π ⟨0, by omega⟩ = p₁ then 1 else 0)
  dsimp only [p₁]
  omega

/-- Theorem 3.2 (part (1), `main.tex:295-301`): for `2 ≤ n` and any `k : ℕ`,
`eulerianCoeff n k 1 = 2 * |AW_{n, k+1}|`. -/
theorem eulerianCoeff_one_eq_two_mul_card_awFinset {n k : ℕ} (hn : 2 ≤ n) :
    eulerianCoeff n k 1 = 2 * ((awFinset n (k + 1)).card : ℤ) := by
  have hn1 : 1 ≤ n := by omega
  rw [eulerianCoeff_eq_card_weakExcFinset hn1 hn1]
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩
  let S₁ := (weakExcFinset n (k + 1)).filter fun π ↦ 1 < posOfMax π
  let S₂ := (weakExcFinset n k).filter fun π ↦ posOfMax π ≤ 1
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
    have h1' := mem_weakExcFinset_iff.mp (Finset.mem_filter.mp h1).1
    have h2' := mem_weakExcFinset_iff.mp (Finset.mem_filter.mp h2).1
    omega
  have hsub : awFinset n (k + 1) ⊆ S₁ ∪ S₂ := by
    intro π hπ
    rw [mem_awFinset_iff hn1] at hπ
    refine Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨hπ.1, ?_⟩)
    have h1 : 1 ≤ posOfMax π := one_le_posOfMax hn1 π
    have hne : posOfMax π ≠ 1 := by
      intro heq
      have hmax := (posOfMax_eq_iff hn1 π p₀).mp heq
      have hlt : π p₀ < π p₁ := hπ.2
      rw [hmax] at hlt
      exact (not_lt_of_ge (Nat.le_pred_of_lt (π p₁).isLt)) (Fin.lt_def.mp hlt)
    omega
  have hcard_union : S₁.card + S₂.card =
      (awFinset n (k + 1)).card + ((S₁ ∪ S₂) \ awFinset n (k + 1)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_sdiff_add_card_eq_card hsub]
    exact Nat.add_comm _ _
  have hbij : (awFinset n (k + 1)).card = ((S₁ ∪ S₂) \ awFinset n (k + 1)).card := by
    refine Finset.card_bij (fun π _ ↦ π * endSwap n hn) ?_ ?_ ?_
    · intro π hπ
      rw [mem_awFinset_iff hn1] at hπ
      have hwe_π : π.weakExcedanceCount = k + 1 := mem_weakExcFinset_iff.mp hπ.1
      have hlt_π : π p₀ < π p₁ := hπ.2
      have hp0_ne : π p₀ ≠ p₁ := by
        intro heq
        rw [heq] at hlt_π
        exact (not_lt_of_ge (Nat.le_pred_of_lt (π p₁).isLt)) (Fin.lt_def.mp hlt_π)
      have hcnt := weakExcedanceCount_mul_endSwap hn π
      change (π * endSwap n hn).weakExcedanceCount + (if π p₁ = p₁ then 1 else 0) =
        π.weakExcedanceCount + (if π p₀ = p₁ then 1 else 0) at hcnt
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · by_cases hp1_eq : π p₁ = p₁
        · refine Or.inr (Finset.mem_filter.mpr ⟨mem_weakExcFinset_iff.mpr ?_, ?_⟩)
          · simp only [hp1_eq, hp0_ne, ↓reduceIte] at hcnt
            omega
          · have hmax : (π * endSwap n hn) p₀ = p₁ := by
              rw [mul_endSwap_apply_zero hn π, hp1_eq]
            have hpos1 : posOfMax (π * endSwap n hn) = 1 :=
              (posOfMax_eq_iff hn1 (π * endSwap n hn) p₀).mpr hmax
            omega
        · refine Or.inl (Finset.mem_filter.mpr ⟨mem_weakExcFinset_iff.mpr ?_, ?_⟩)
          · simp only [hp1_eq, hp0_ne, ↓reduceIte] at hcnt
            omega
          · have h1 : 1 ≤ posOfMax (π * endSwap n hn) := one_le_posOfMax hn1 _
            have hne1 : posOfMax (π * endSwap n hn) ≠ 1 := by
              intro heq
              have hmax := (posOfMax_eq_iff hn1 (π * endSwap n hn) p₀).mp heq
              rw [mul_endSwap_apply_zero hn π] at hmax
              exact hp1_eq hmax
            omega
      · intro hmem
        rw [mem_awFinset_iff hn1] at hmem
        have hswap_lt := hmem.2
        change (π * endSwap n hn) p₀ < (π * endSwap n hn) p₁ at hswap_lt
        rw [mul_endSwap_apply_zero hn π, mul_endSwap_apply_last hn π] at hswap_lt
        exact (lt_asymm hlt_π) hswap_lt
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      rw [Finset.mem_sdiff, Finset.mem_union] at hτ
      refine ⟨τ * endSwap n hn, ?_, mul_endSwap_mul_endSwap hn τ⟩
      rw [mem_awFinset_iff hn1]
      change (τ * endSwap n hn) ∈ weakExcFinset n (k + 1) ∧
        (τ * endSwap n hn) p₀ < (τ * endSwap n hn) p₁
      rw [mul_endSwap_apply_zero hn τ, mul_endSwap_apply_last hn τ, mem_weakExcFinset_iff]
      have hcnt := weakExcedanceCount_mul_endSwap hn τ
      change (τ * endSwap n hn).weakExcedanceCount + (if τ p₁ = p₁ then 1 else 0) =
        τ.weakExcedanceCount + (if τ p₀ = p₁ then 1 else 0) at hcnt
      rcases hτ.1 with h1 | h2
      · rw [Finset.mem_filter, mem_weakExcFinset_iff] at h1
        have hnot_aw := hτ.2
        rw [mem_awFinset_iff hn1, mem_weakExcFinset_iff] at hnot_aw
        have hle : τ p₁ ≤ τ p₀ := not_lt.mp fun hlt ↦ hnot_aw ⟨h1.1, hlt⟩
        have hlt : τ p₁ < τ p₀ :=
          lt_of_le_of_ne hle (fun he ↦ (endSwap_ne hn) (τ.injective he.symm))
        have hp1_ne : τ p₁ ≠ p₁ := by
          intro heq
          rw [heq] at hlt
          exact (not_lt_of_ge (Nat.le_pred_of_lt (τ p₀).isLt)) (Fin.lt_def.mp hlt)
        have hp0_ne : τ p₀ ≠ p₁ := by
          intro heq
          have hpos1 : posOfMax τ = 1 := (posOfMax_eq_iff hn1 τ p₀).mpr heq
          omega
        simp only [hp1_ne, hp0_ne, ↓reduceIte] at hcnt
        exact ⟨by omega, hlt⟩
      · rw [Finset.mem_filter, mem_weakExcFinset_iff] at h2
        have hpos1 : posOfMax τ = 1 := le_antisymm h2.2 (one_le_posOfMax hn1 τ)
        have hp0_eq : τ p₀ = p₁ := (posOfMax_eq_iff hn1 τ p₀).mp hpos1
        have hp1_ne : τ p₁ ≠ p₁ := by
          intro heq
          exact (endSwap_ne hn).symm (τ.injective (heq.trans hp0_eq.symm))
        simp only [hp1_ne, hp0_eq, ↓reduceIte] at hcnt
        have hlt : τ p₁ < τ p₀ := by
          rw [hp0_eq]
          exact Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_pred_of_lt (τ p₁).isLt)
            fun hv ↦ hp1_ne (Fin.ext hv))
        exact ⟨by omega, hlt⟩
  change (S₁.card : ℤ) + (S₂.card : ℤ) = 2 * ((awFinset n (k + 1)).card : ℤ)
  omega

/-- Theorem 3.2 (part (2), `main.tex:295-301`): for `2 ≤ n` and any `k : ℕ`,
`eulerianCoeff n k (n - 1) = 2 * |BW_{n, k}|`. -/
theorem eulerianCoeff_pred_eq_two_mul_card_bwFinset {n k : ℕ} (hn : 2 ≤ n) :
    eulerianCoeff n k (n - 1) = 2 * ((bwFinset n k).card : ℤ) := by
  have hn1 : 1 ≤ n := by omega
  rw [eulerianCoeff_eq_card_weakExcFinset hn1 (Nat.sub_le n 1)]
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩
  let T₁ := (weakExcFinset n (k + 1)).filter fun π ↦ n - 1 < posOfMax π
  let T₂ := (weakExcFinset n k).filter fun π ↦ posOfMax π ≤ n - 1
  have hdisj : Disjoint T₁ T₂ := by
    refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
    have h1' := mem_weakExcFinset_iff.mp (Finset.mem_filter.mp h1).1
    have h2' := mem_weakExcFinset_iff.mp (Finset.mem_filter.mp h2).1
    omega
  have hsub : bwFinset n k ⊆ T₁ ∪ T₂ := by
    intro π hπ
    rw [mem_bwFinset_iff_lt hn] at hπ
    refine Finset.mem_union_right T₁ (Finset.mem_filter.mpr ⟨hπ.1, ?_⟩)
    have hle : posOfMax π ≤ n := posOfMax_le hn1 π
    have hne : posOfMax π ≠ n := by
      intro heq
      have hmax := (posOfMax_eq_n_iff hn1 π).mp heq
      have hlt : π p₁ < π p₀ := hπ.2
      rw [hmax] at hlt
      exact (not_lt_of_ge (Nat.le_pred_of_lt (π p₀).isLt)) (Fin.lt_def.mp hlt)
    omega
  have hcard_union : T₁.card + T₂.card =
      (bwFinset n k).card + ((T₁ ∪ T₂) \ bwFinset n k).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_sdiff_add_card_eq_card hsub]
    exact Nat.add_comm _ _
  have hbij : (bwFinset n k).card = ((T₁ ∪ T₂) \ bwFinset n k).card := by
    refine Finset.card_bij (fun π _ ↦ π * endSwap n hn) ?_ ?_ ?_
    · intro π hπ
      rw [mem_bwFinset_iff_lt hn] at hπ
      have hwe_π : π.weakExcedanceCount = k := mem_weakExcFinset_iff.mp hπ.1
      have hlt_π : π p₁ < π p₀ := hπ.2
      have hp1_ne : π p₁ ≠ p₁ := by
        intro heq
        rw [heq] at hlt_π
        exact (not_lt_of_ge (Nat.le_pred_of_lt (π p₀).isLt)) (Fin.lt_def.mp hlt_π)
      have hcnt := weakExcedanceCount_mul_endSwap hn π
      change (π * endSwap n hn).weakExcedanceCount + (if π p₁ = p₁ then 1 else 0) =
        π.weakExcedanceCount + (if π p₀ = p₁ then 1 else 0) at hcnt
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · by_cases hp0_eq : π p₀ = p₁
        · refine Or.inl (Finset.mem_filter.mpr ⟨mem_weakExcFinset_iff.mpr ?_, ?_⟩)
          · simp only [hp1_ne, hp0_eq, ↓reduceIte] at hcnt
            omega
          · have hmax : (π * endSwap n hn) p₁ = p₁ := by
              rw [mul_endSwap_apply_last hn π, hp0_eq]
            have hposn := (posOfMax_eq_n_iff hn1 (π * endSwap n hn)).mpr hmax
            omega
        · refine Or.inr (Finset.mem_filter.mpr ⟨mem_weakExcFinset_iff.mpr ?_, ?_⟩)
          · simp only [hp1_ne, hp0_eq, ↓reduceIte] at hcnt
            omega
          · have hle : posOfMax (π * endSwap n hn) ≤ n := posOfMax_le hn1 _
            have hne : posOfMax (π * endSwap n hn) ≠ n := by
              intro heq
              have hmax := (posOfMax_eq_n_iff hn1 (π * endSwap n hn)).mp heq
              rw [mul_endSwap_apply_last hn π] at hmax
              exact hp0_eq hmax
            omega
      · intro hmem
        rw [mem_bwFinset_iff_lt hn] at hmem
        have hswap_lt := hmem.2
        change (π * endSwap n hn) p₁ < (π * endSwap n hn) p₀ at hswap_lt
        rw [mul_endSwap_apply_zero hn π, mul_endSwap_apply_last hn π] at hswap_lt
        exact (lt_asymm hlt_π) hswap_lt
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      rw [Finset.mem_sdiff, Finset.mem_union] at hτ
      refine ⟨τ * endSwap n hn, ?_, mul_endSwap_mul_endSwap hn τ⟩
      rw [mem_bwFinset_iff_lt hn]
      change (τ * endSwap n hn) ∈ weakExcFinset n k ∧
        (τ * endSwap n hn) p₁ < (τ * endSwap n hn) p₀
      rw [mul_endSwap_apply_zero hn τ, mul_endSwap_apply_last hn τ, mem_weakExcFinset_iff]
      have hcnt := weakExcedanceCount_mul_endSwap hn τ
      change (τ * endSwap n hn).weakExcedanceCount + (if τ p₁ = p₁ then 1 else 0) =
        τ.weakExcedanceCount + (if τ p₀ = p₁ then 1 else 0) at hcnt
      rcases hτ.1 with h1 | h2
      · rw [Finset.mem_filter, mem_weakExcFinset_iff] at h1
        have hle := posOfMax_le hn1 τ
        have hposn : posOfMax τ = n := by omega
        have hp1_eq : τ p₁ = p₁ := (posOfMax_eq_n_iff hn1 τ).mp hposn
        have hp0_ne : τ p₀ ≠ p₁ := by
          intro heq
          exact (endSwap_ne hn) (τ.injective (heq.trans hp1_eq.symm))
        simp only [hp1_eq, hp0_ne, ↓reduceIte] at hcnt
        have hlt : τ p₀ < τ p₁ := by
          rw [hp1_eq]
          exact Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_pred_of_lt (τ p₀).isLt)
            fun hv ↦ hp0_ne (Fin.ext hv))
        exact ⟨by omega, hlt⟩
      · rw [Finset.mem_filter, mem_weakExcFinset_iff] at h2
        have hnot_bw := hτ.2
        rw [mem_bwFinset_iff_lt hn, mem_weakExcFinset_iff] at hnot_bw
        have hle : τ p₀ ≤ τ p₁ := not_lt.mp fun hlt ↦ hnot_bw ⟨h2.1, hlt⟩
        have hlt : τ p₀ < τ p₁ :=
          lt_of_le_of_ne hle (fun he ↦ (endSwap_ne hn) (τ.injective he))
        have hp0_ne : τ p₀ ≠ p₁ := by
          intro heq
          rw [heq] at hlt
          exact (not_lt_of_ge (Nat.le_pred_of_lt (τ p₁).isLt)) (Fin.lt_def.mp hlt)
        have hp1_ne : τ p₁ ≠ p₁ := by
          intro heq
          have hposn := (posOfMax_eq_n_iff hn1 τ).mpr heq
          omega
        simp only [hp1_ne, hp0_ne, ↓reduceIte] at hcnt
        exact ⟨by omega, hlt⟩
  change (T₁.card : ℤ) + (T₂.card : ℤ) = 2 * ((bwFinset n k).card : ℤ)
  omega

/-- For `2 ≤ n`, `(awFinset n 1).card = 0`. -/
@[simp, grind =]
theorem card_awFinset_one {n : ℕ} (hn : 2 ≤ n) : (awFinset n 1).card = 0 := by
  have h0 : eulerianCoeff n 0 1 = 0 := by
    rw [eulerianCoeff_def]
    simp
  have h := eulerianCoeff_one_eq_two_mul_card_awFinset (k := 0) hn
  rw [h0, zero_add] at h
  omega

/-! ### Symmetry between `awFinset` and `bwFinset` -/

/-- Theorem 3.3 (`main.tex:308-310`): for `2 ≤ n` and `1 ≤ k ≤ n`,
`|AW_{n,k}| = |BW_{n, n+1-k}|`. -/
theorem card_awFinset_eq_card_bwFinset {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (awFinset n k).card = (bwFinset n (n + 1 - k)).card := by
  have h1 := eulerianCoeff_one_eq_two_mul_card_awFinset (k := k - 1) hn
  have h2 := eulerianCoeff_symm (by omega : 1 ≤ n) (by omega : k - 1 ≤ n) (by omega : 1 ≤ n)
  have h3 := eulerianCoeff_pred_eq_two_mul_card_bwFinset (k := n - (k - 1)) hn
  have hk_eq : k - 1 + 1 = k := by omega
  have hsub_eq : n - (k - 1) = n + 1 - k := by omega
  rw [hk_eq] at h1
  rw [hsub_eq] at h2 h3
  omega

/-! ### Two-term recurrences for `awFinset` and `bwFinset` -/

private lemma add_one_mul_choose_eq_sub_mul_choose (r i : ℕ) :
    (i + 1) * (r + 1).choose (i + 1) = (r + 1 - i) * (r + 1).choose i := by
  calc (i + 1) * (r + 1).choose (i + 1)
      = (r + 1).choose (i + 1) * (i + 1) := mul_comm _ _
    _ = (r + 1) * r.choose i := (Nat.add_one_mul_choose_eq r i).symm
    _ = r.choose i * (r + 1) := mul_comm _ _
    _ = (r + 1).choose i * (r + 1 - i) := Nat.choose_mul_succ_eq r i
    _ = (r + 1 - i) * (r + 1).choose i := mul_comm _ _

private lemma eulerianCoeff_succ_succ_one {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    eulerianCoeff (r + 1) (s + 1) 1 =
      ((s + 2 : ℕ) : ℤ) * eulerianCoeff r (s + 1) 1 +
        ((r : ℤ) - (s : ℤ)) * eulerianCoeff r s 1 := by
  have hterm : ∀ {n k : ℕ}, 1 ≤ n →
      eulerianCoeff n k 1 =
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - 1) * ((k - i : ℕ) : ℤ) *
            ((n + 1).choose i : ℤ) := by
    intro n k _
    rw [eulerianCoeff_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [pow_one]
  rw [hterm (by omega : 1 ≤ r + 1), hterm hr, hterm hr]
  have hr1 : r + 1 - 1 = r := by omega
  have hr_succ : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hr1]
  let A₁ : ℤ :=
    ∑ i ∈ Finset.range (s + 2),
      (-1 : ℤ) ^ i * ((s + 2 - i : ℕ) : ℤ) ^ r * ((s + 1 - i : ℕ) : ℤ) *
        ((r + 1).choose i : ℤ)
  let A₂ : ℤ :=
    ∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ (i + 1) * ((s + 1 - i : ℕ) : ℤ) ^ r * ((s - i : ℕ) : ℤ) *
        ((r + 1).choose i : ℤ)
  have hpascal :
      (∑ i ∈ Finset.range (s + 2),
          (-1 : ℤ) ^ i * ((s + 1 + 1 - i : ℕ) : ℤ) ^ r * ((s + 1 - i : ℕ) : ℤ) *
            ((r + 2).choose i : ℤ)) = A₁ + A₂ := by
    rw [Finset.sum_range_succ']
    dsimp only [A₁]
    rw [Finset.sum_range_succ' (fun i ↦
      (-1 : ℤ) ^ i * ((s + 2 - i : ℕ) : ℤ) ^ r * ((s + 1 - i : ℕ) : ℤ) *
        ((r + 1).choose i : ℤ))]
    have hsplit_succ :
        (∑ i ∈ Finset.range (s + 1),
            (-1 : ℤ) ^ (i + 1) * ((s + 1 + 1 - (i + 1) : ℕ) : ℤ) ^ r *
              ((s + 1 - (i + 1) : ℕ) : ℤ) * ((r + 2).choose (i + 1) : ℤ)) =
          (∑ i ∈ Finset.range (s + 1),
              (-1 : ℤ) ^ (i + 1) * ((s + 2 - (i + 1) : ℕ) : ℤ) ^ r *
                ((s + 1 - (i + 1) : ℕ) : ℤ) * ((r + 1).choose (i + 1) : ℤ)) + A₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ' (r + 1) i, Nat.cast_add]
      have h1 : s + 1 + 1 - (i + 1) = s + 1 - i := by omega
      have h3 : s + 1 - (i + 1) = s - i := by omega
      rw [h1, h3]
      ring
    rw [hsplit_succ]
    have h0 :
        (-1 : ℤ) ^ 0 * ((s + 1 + 1 - 0 : ℕ) : ℤ) ^ r * ((s + 1 - 0 : ℕ) : ℤ) *
            ((r + 2).choose 0 : ℤ) =
          (-1 : ℤ) ^ 0 * ((s + 2 - 0 : ℕ) : ℤ) ^ r * ((s + 1 - 0 : ℕ) : ℤ) *
            ((r + 1).choose 0 : ℤ) := by
      have hplus1 : s + 1 + 1 = s + 2 := by omega
      rw [hplus1]
      simp
    rw [h0]
    ring
  have hdiff :
      A₁ - ((s + 2 : ℕ) : ℤ) *
          (∑ i ∈ Finset.range (s + 2),
            (-1 : ℤ) ^ i * ((s + 2 - i : ℕ) : ℤ) ^ (r - 1) * ((s + 1 - i : ℕ) : ℤ) *
              ((r + 1).choose i : ℤ)) =
        ∑ i ∈ Finset.range (s + 1),
          (-1 : ℤ) ^ i * ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) *
            ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    have h0 :
        (-1 : ℤ) ^ 0 * ((s + 2 - 0 : ℕ) : ℤ) ^ r * ((s + 1 - 0 : ℕ) : ℤ) *
            ((r + 1).choose 0 : ℤ) -
          ((s + 2 : ℕ) : ℤ) *
            ((-1 : ℤ) ^ 0 * ((s + 2 - 0 : ℕ) : ℤ) ^ (r - 1) * ((s + 1 - 0 : ℕ) : ℤ) *
              ((r + 1).choose 0 : ℤ)) = 0 := by
      have hpow0 : ((s + 2 - 0 : ℕ) : ℤ) ^ r =
          ((s + 2 - 0 : ℕ) : ℤ) ^ (r - 1) * ((s + 2 - 0 : ℕ) : ℤ) := by
        conv_lhs => rw [← hr_succ, pow_succ]
      rw [hpow0, Nat.sub_zero]
      ring
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i + 1 ≤ s + 2 := by
      have := Finset.mem_range.mp hi
      omega
    have hpow : ((s + 2 - (i + 1) : ℕ) : ℤ) ^ r =
        ((s + 2 - (i + 1) : ℕ) : ℤ) ^ (r - 1) * ((s + 2 - (i + 1) : ℕ) : ℤ) := by
      conv_lhs => rw [← hr_succ, pow_succ]
    have hsub1 : ((s + 2 - (i + 1) : ℕ) : ℤ) - ((s + 2 : ℕ) : ℤ) = -((i + 1 : ℕ) : ℤ) := by
      omega
    have h1 : s + 2 - (i + 1) = s + 1 - i := by omega
    have h2 : s + 1 - (i + 1) = s - i := by omega
    calc (-1 : ℤ) ^ (i + 1) * ((s + 2 - (i + 1) : ℕ) : ℤ) ^ r *
            ((s + 1 - (i + 1) : ℕ) : ℤ) * ((r + 1).choose (i + 1) : ℤ) -
          ((s + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (i + 1) * ((s + 2 - (i + 1) : ℕ) : ℤ) ^ (r - 1) *
            ((s + 1 - (i + 1) : ℕ) : ℤ) * ((r + 1).choose (i + 1) : ℤ))
        = (-1 : ℤ) ^ (i + 1) * (((s + 2 - (i + 1) : ℕ) : ℤ) - ((s + 2 : ℕ) : ℤ)) *
            ((s + 2 - (i + 1) : ℕ) : ℤ) ^ (r - 1) * ((s + 1 - (i + 1) : ℕ) : ℤ) *
            ((r + 1).choose (i + 1) : ℤ) := by
          rw [hpow]
          ring
      _ = (-1 : ℤ) ^ i * ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) *
            ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) := by
          rw [hsub1, h1, h2, pow_succ]
          ring
  have hcomb :
      (∑ i ∈ Finset.range (s + 1),
          (-1 : ℤ) ^ i * ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) *
            ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ)) + A₂ =
        ((r : ℤ) - (s : ℤ)) *
          ∑ i ∈ Finset.range (s + 1),
            (-1 : ℤ) ^ i * ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) *
              ((r + 1).choose i : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : ((s + 1 - i : ℕ) : ℤ) ^ r =
        ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s + 1 - i : ℕ) : ℤ) := by
      conv_lhs => rw [← hr_succ, pow_succ]
    have hch : ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) -
        ((s + 1 - i : ℕ) : ℤ) * ((r + 1).choose i : ℤ) =
        ((r : ℤ) - (s : ℤ)) * ((r + 1).choose i : ℤ) := by
      by_cases hir : i ≤ r + 1
      · have hnat := add_one_mul_choose_eq_sub_mul_choose r i
        have hcast' : ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) =
            ((r + 1 - i : ℕ) : ℤ) * ((r + 1).choose i : ℤ) := by
          rw [mul_comm]
          exact_mod_cast hnat
        have h1 : ((r + 1 - i : ℕ) : ℤ) = (r : ℤ) + 1 - (i : ℤ) := by omega
        have h2 : ((s + 1 - i : ℕ) : ℤ) = (s : ℤ) + 1 - (i : ℤ) := by omega
        rw [hcast', h1, h2]
        ring
      · have hlt1 : r + 1 < i := by omega
        have hlt2 : r + 1 < i + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
        simp
    calc (-1 : ℤ) ^ i * ((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) *
            ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) +
          (-1 : ℤ) ^ (i + 1) * ((s + 1 - i : ℕ) : ℤ) ^ r * ((s - i : ℕ) : ℤ) *
            ((r + 1).choose i : ℤ)
        = (-1 : ℤ) ^ i * ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) *
            (((r + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) -
              ((s + 1 - i : ℕ) : ℤ) * ((r + 1).choose i : ℤ)) := by
          rw [hpow, pow_succ]
          ring
      _ = ((r : ℤ) - (s : ℤ)) *
            ((-1 : ℤ) ^ i * ((s + 1 - i : ℕ) : ℤ) ^ (r - 1) * ((s - i : ℕ) : ℤ) *
              ((r + 1).choose i : ℤ)) := by
          rw [hch]
          ring
  have hplus : ∀ i : ℕ, s + 1 + 1 - i = s + 2 - i := fun i ↦ by omega
  simp_rw [hplus] at hpascal ⊢
  linarith

/-- Theorem 3.4 (`main.tex:315-320`, Eq. (11)): for `3 ≤ n` and any `k : ℕ`, `|AW_{n,k}|` satisfies
the traditional Eulerian recurrence
`k * |AW_{n-1, k}| + (n + 1 - k) * |AW_{n-1, k-1}| = |AW_{n, k}|`. -/
theorem card_awFinset_rec {n k : ℕ} (hn : 3 ≤ n) :
    k * (awFinset (n - 1) k).card + (n + 1 - k) * (awFinset (n - 1) (k - 1)).card =
      (awFinset n k).card := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnm2 : 2 ≤ n - 1 := by omega
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    simp [card_awFinset_zero_right hn1, card_awFinset_zero_right hnm1]
  · simp [card_awFinset_one (by omega : 2 ≤ n), card_awFinset_one hnm2,
      card_awFinset_zero_right hnm1]
  · by_cases hkn : k ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
      have hrec := eulerianCoeff_succ_succ_one (by omega : 1 ≤ r) s
      have h1 := eulerianCoeff_one_eq_two_mul_card_awFinset (k := s + 1) (by omega : 2 ≤ r + 1)
      have h2 := eulerianCoeff_one_eq_two_mul_card_awFinset (k := s + 1) (by omega : 2 ≤ r)
      have h3 := eulerianCoeff_one_eq_two_mul_card_awFinset (k := s) (by omega : 2 ≤ r)
      rw [show s + 1 + 1 = s + 2 from rfl] at h1 h2
      have hsub_r : r + 1 - 1 = r := by omega
      have hsub_s : s + 2 - 1 = s + 1 := by omega
      have hsub_rs : r + 1 + 1 - (s + 2) = r - s := by omega
      have hrs_int : (r : ℤ) - (s : ℤ) = ((r - s : ℕ) : ℤ) := by omega
      rw [hsub_r, hsub_s, hsub_rs]
      rw [h1, h2, h3, hrs_int] at hrec
      zify
      push_cast at hrec
      linarith
    · have hgt1 : n < k := by omega
      have hgt2 : n - 1 < k := by omega
      have hgt3 : n - 1 < k - 1 := by omega
      rw [card_awFinset_of_gt hn1 hgt1, card_awFinset_of_gt hnm1 hgt2,
        card_awFinset_of_gt hnm1 hgt3]
      simp

/-- Theorem 3.4 (`main.tex:315-320`, Eq. (12)): for `3 ≤ n` and any `k : ℕ`, `|BW_{n,k}|` satisfies
the traditional Eulerian recurrence
`k * |BW_{n-1, k}| + (n + 1 - k) * |BW_{n-1, k-1}| = |BW_{n, k}|`. -/
theorem card_bwFinset_rec {n k : ℕ} (hn : 3 ≤ n) :
    k * (bwFinset (n - 1) k).card + (n + 1 - k) * (bwFinset (n - 1) (k - 1)).card =
      (bwFinset n k).card := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [card_bwFinset_zero_right hn1, card_bwFinset_zero_right hnm1]
  · by_cases hkn : k ≤ n
    · have hw := card_weakExcFinset_rec hn1 hk1 hkn
      have hsum1 := card_awFinset_add_card_bwFinset (k := k) hn1
      have hsum2 := card_awFinset_add_card_bwFinset (k := k) hnm1
      have hsum3 := card_awFinset_add_card_bwFinset (k := k - 1) hnm1
      have haw := card_awFinset_rec (k := k) hn
      rw [← hsum1, ← hsum2, ← hsum3] at hw
      linarith
    · have hgt1 : n < k := by omega
      have hgt2 : n - 1 < k := by omega
      have hgt3 : n - 1 < k - 1 := by omega
      rw [card_bwFinset_of_gt hn1 hgt1, card_bwFinset_of_gt hnm1 hgt2,
        card_bwFinset_of_gt hnm1 hgt3]
      simp

/-! ### Sharpness counterexamples and paper Example 3 (`n = 4, k = 2`) -/

/-- Counterexamples at `n = 1` showing that both parts of the `c_{n,k}` boundary theorem
fail without `2 ≤ n` (`n = 1, k = 1` for part (1) and `n = 1, k = 0` and `k = 1` for part (2)). -/
theorem cnk_aw_bw_counterexample_n1 :
    eulerianCoeff 1 1 1 ≠ 2 * ((awFinset 1 2).card : ℤ) ∧
      eulerianCoeff 1 0 0 ≠ 2 * ((bwFinset 1 0).card : ℤ) ∧
      eulerianCoeff 1 1 0 ≠ 2 * ((bwFinset 1 1).card : ℤ) := by
  decide

/-- Counterexample at `n = 2, k = 2` showing that both recurrences for `|AW_{n,k}|` and
`|BW_{n,k}|` fail without `3 ≤ n`. -/
theorem recursive_aw_bw_counterexample_n2 :
    2 * (awFinset 1 2).card + (2 + 1 - 2) * (awFinset 1 1).card ≠ (awFinset 2 2).card ∧
      2 * (bwFinset 1 2).card + (2 + 1 - 2) * (bwFinset 1 1).card ≠ (bwFinset 2 2).card := by
  decide

/-- Concrete witness on `Fin 3` (`n = 3, k = 1`) showing `|AW_{n,k}| ≠ |BW_{n,k}|` in general
(`main.tex:307`). -/
theorem card_awFinset_ne_card_bwFinset_fin3 :
    (awFinset 3 1).card ≠ (bwFinset 3 1).card := by
  decide

private lemma bwFinset_fin3_vals :
    (bwFinset 3 2).card = 2 ∧ (bwFinset 3 1).card = 1 ∧
      ofWord ([2, 1, 0] : List (Fin 3)) (by decide) ∈ bwFinset 3 2 ∧
      ofWord ([1, 2, 0] : List (Fin 3)) (by decide) ∈ bwFinset 3 2 ∧
      ofWord ([2, 0, 1] : List (Fin 3)) (by decide) ∈ bwFinset 3 1 := by
  decide

/-- Example 3 (`main.tex:464-491`): concrete evaluation for `n = 4, k = 2`, checking
`|BW_{3,2}| = 2`, `|BW_{3,1}| = 1`, `|BW_{4,2}| = 7`, `|AW_{4,3}| = 7`, and explicit membership of
all seven permutations `{3142, 3412, 3421, 4132, 4213, 4312, 4321}` in `bwFinset 4 2`. -/
theorem example3_fin4 :
    (bwFinset 3 2).card = 2 ∧
      (bwFinset 3 1).card = 1 ∧
      (bwFinset 4 2).card = 7 ∧
      (awFinset 4 3).card = 7 ∧
      ofWord ([2, 0, 3, 1] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([2, 3, 0, 1] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([2, 3, 1, 0] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([3, 0, 2, 1] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([3, 1, 0, 2] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([3, 2, 0, 1] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 ∧
      ofWord ([3, 2, 1, 0] : List (Fin 4)) (by decide) ∈ bwFinset 4 2 := by
  have h3 := bwFinset_fin3_vals
  have hrec4 := card_bwFinset_rec (n := 4) (k := 2) (by omega)
  change 2 * (bwFinset 3 2).card + (4 + 1 - 2) * (bwFinset 3 1).card = (bwFinset 4 2).card at hrec4
  have hbw42 : (bwFinset 4 2).card = 7 := by omega
  have haw43 : (awFinset 4 3).card = 7 := by
    have hsym := card_awFinset_eq_card_bwFinset (n := 4) (k := 3) (by omega) (by omega) (by omega)
    simpa [hbw42] using hsym
  refine ⟨h3.1, h3.2.1, hbw42, haw43, ?_⟩
  decide

end Papers.arxiv_1406_7317
