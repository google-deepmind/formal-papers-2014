module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Perisic, "Range Algebra for Safe
   Array Splits", arXiv:1402.4843, https://arxiv.org/abs/1402.4843. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic
public import Papers.arxiv_1402_4843.ArraySplits

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.IntervalCases

/-!
# Safe Binary Search Variants and Appendix Quicksort

This module formalizes all three binary search implementations from "Example says it all"
(`paper.md` lines 655–738), the chop-sorted array search property from Problem 15 (`paper.md`
line 808), and the positional-to-dimensional Quicksort algorithm from the Appendix (`paper.md`
lines 755–784) of Aleksandar Perisic, *"Range Algebra for Safe Array Splits"* (`arXiv:1402.4843`).

Every array lookup carries a statically verified index bound `< a.size`, proving memory safety
(zero out-of-bounds accesses) in the type of each algorithm.

## Main definitions

- `IsSorted`, `IsInSorted`: globally sorted arrays and in-sorted pivot elements of chop-sorted
  arrays (Problem 15).
- `binarySearchRightPlus`: binary search derived from Right+ division (`paper.md` lines 666–685).
- `binarySearchRightCut`: binary search derived from Right Cut-out division (`paper.md` lines
  692–710).
- `binarySearchRightCutCompact`: squeezed Right Cut-out binary search (`paper.md` lines 716–732).
- `quicks`: in-place partition Quicksort from the Appendix (`paper.md` lines 759–780).

## Main results

- `binarySearchRightPlus_sound`, `binarySearchRightPlus_complete_inSorted`,
  `binarySearchRightPlus_rightmost_of_isSorted`, `binarySearchRightPlus_iff_exists_of_isSorted`.
- `binarySearchRightCut_sound`, `binarySearchRightCut_complete_inSorted`,
  `binarySearchRightCut_iff_exists_of_isSorted`.
- `binarySearchRightCutCompact_eq_binarySearchRightCut`: exact functional equivalence of the
  squeezed Right Cut-out loop with `binarySearchRightCut`.
- `quicks_size`, `quicks_perm`, `quicks_sorted`, `quicks_pairwise`: size preservation,
  permutation invariance, and sortedness of Appendix Quicksort.
- Unconditional non-degenerate witnesses on concrete sorted, chop-sorted, and unsorted arrays
  (including Problem 15's `[1, 4, 3, 6, 13, 11, 15, 18]`).
-/

public section

namespace Papers.arxiv_1402_4843

section Sortedness

/-- An array `a` is sorted if `a[i] ≤ a[j]` whenever `i ≤ j < a.size`. -/
def IsSorted {α : Type*} [LinearOrder α] (a : Array α) : Prop :=
  ∀ (i j : ℕ) (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j]

/-- Index `p` is an *in-sorted* element of a chop-sorted array `a` (Problem 15, `paper.md` line
808) if `p < a.size`, every element to the left of `p` is `≤ a[p]`, and every element to the
right of `p` is `≥ a[p]`. -/
def IsInSorted {α : Type*} [LinearOrder α] (a : Array α) (p : ℕ) : Prop :=
  ∃ hp : p < a.size,
    (∀ (i : ℕ) (hi : i < a.size), i < p → a[i] ≤ a[p]) ∧
    (∀ (j : ℕ) (hj : j < a.size), p < j → a[p] ≤ a[j])

/-- Every valid index of a globally sorted array is in-sorted. -/
theorem isInSorted_of_isSorted {α : Type*} [LinearOrder α] {a : Array α}
    (hs : IsSorted a) {p : ℕ} (hp : p < a.size) : IsInSorted a p :=
  ⟨hp, fun i hi hlt ↦ hs i p hi hp (Nat.le_of_lt hlt),
    fun j hj hlt ↦ hs p j hp hj (Nat.le_of_lt hlt)⟩

/-- Equivalence of `IsSorted a` with `a.toList.Pairwise (· ≤ ·)`. -/
theorem isSorted_iff_toList_pairwise {α : Type*} [LinearOrder α] (a : Array α) :
    IsSorted a ↔ a.toList.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro hs i j hi hj hlt
    exact hs i j hi hj (Nat.le_of_lt hlt)
  · intro hp i j hi hj hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact hp i j hi hj hlt

end Sortedness

section BinarySearchRightPlus

/-- Inner loop of Right+ binary search (`paper.md` lines 670–682) on slice `[b, b + n)` with
`1 ≤ n ≤ fuel` and statically verified bounds `b + n ≤ a.size`. -/
def binarySearchRightPlusLoop {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    (fuel b n : ℕ) → b + n ≤ a.size → 0 < n → n ≤ fuel → Option (Fin a.size)
  | 0, _, _, _, hn, hnf => absurd hn (by omega)
  | fuel + 1, b, n, hbn, hn, hnf =>
    if hgt : 1 < n then
      if t < a[b + n / 2]'(by omega) then
        binarySearchRightPlusLoop a t fuel b (n / 2) (by omega) (by omega) (by omega)
      else
        binarySearchRightPlusLoop a t fuel (b + n / 2) (n - n / 2) (by omega) (by omega) (by omega)
    else
      if a[b]'(by omega) = t then some ⟨b, by omega⟩ else none

/-- Binary search derived from Right+ division (`paper.md` lines 666–685). -/
def binarySearchRightPlus {α : Type*} [LinearOrder α] (a : Array α) (t : α) :
    Option (Fin a.size) :=
  if h : 0 < a.size then
    binarySearchRightPlusLoop a t a.size 0 a.size (by omega) h le_rfl
  else
    none

private theorem binarySearchRightPlusLoop_sound {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hn : 0 < n) (hnf : n ≤ fuel) {idx : Fin a.size},
      binarySearchRightPlusLoop a t fuel b n hbn hn hnf = some idx → a[idx.val] = t
  | 0, _, _, _, hn, hnf, _, _ => absurd hn (by omega)
  | fuel + 1, b, n, hbn, hn, hnf, idx, hres => by
    unfold binarySearchRightPlusLoop at hres
    by_cases hgt : 1 < n
    · simp only [hgt, ↓reduceDIte] at hres
      by_cases hcmp : t < a[b + n / 2]'(by omega)
      · simp only [hcmp, ↓reduceIte] at hres
        exact binarySearchRightPlusLoop_sound a t fuel b (n / 2)
          (by omega) (by omega) (by omega) hres
      · simp only [hcmp, ↓reduceIte] at hres
        exact binarySearchRightPlusLoop_sound a t fuel (b + n / 2) (n - n / 2)
          (by omega) (by omega) (by omega) hres
    · simp only [hgt, ↓reduceDIte] at hres
      by_cases heq : a[b]'(by omega) = t
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
        rw [← hres]
        exact heq
      · simp only [heq, ↓reduceIte, reduceCtorEq] at hres

/-- Unconditional soundness of Right+ binary search: whenever it returns `some idx`,
`a[idx] = t`. -/
theorem binarySearchRightPlus_sound {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) {idx : Fin a.size}
    (hres : binarySearchRightPlus a t = some idx) : a[idx.val] = t := by
  unfold binarySearchRightPlus at hres
  split_ifs at hres with h
  exact binarySearchRightPlusLoop_sound a t a.size 0 a.size (by omega) h le_rfl hres

/-- Empty-array guard: Right+ binary search returns `none` when `a.size = 0`. -/
theorem binarySearchRightPlus_empty {α : Type*} [LinearOrder α]
    {a : Array α} (ha : a.size = 0) (t : α) :
    binarySearchRightPlus a t = none := by
  unfold binarySearchRightPlus
  split_ifs with h
  · omega
  · rfl

private theorem binarySearchRightPlusLoop_complete_local {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hn : 0 < n) (hnf : n ≤ fuel),
      (∃ p : ℕ, b ≤ p ∧ p < b + n ∧
        (∀ (hpa : p < a.size), a[p]'hpa = t) ∧
        (∀ (i : ℕ) (hi : i < a.size), b ≤ i → i < p → a[i] ≤ t) ∧
        (∀ (j : ℕ) (hj : j < a.size), p < j → j < b + n → t ≤ a[j])) →
      ∃ idx : Fin a.size,
        binarySearchRightPlusLoop a t fuel b n hbn hn hnf = some idx ∧ a[idx.val] = t
  | 0, _, _, _, hn, hnf, _ => absurd hn (by omega)
  | fuel + 1, b, n, hbn, hn, hnf, hp => by
    rcases hp with ⟨p, hbp, hpbn, hval, hleft, hright⟩
    unfold binarySearchRightPlusLoop
    by_cases hgt : 1 < n
    · simp only [hgt, ↓reduceDIte]
      by_cases hcmp : t < a[b + n / 2]'(by omega)
      · simp only [hcmp, ↓reduceIte]
        refine binarySearchRightPlusLoop_complete_local a t fuel b (n / 2)
          (by omega) (by omega) (by omega) ?_
        have hpm : p < b + n / 2 := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl t (hval (by omega) ▸ hcmp)
          · exact not_le_of_gt hcmp (hleft (b + n / 2) (by omega) (by omega) hlt)
        exact ⟨p, hbp, hpm, hval, hleft, fun j hj hpj hjm ↦ hright j hj hpj (by omega)⟩
      · simp only [hcmp, ↓reduceIte]
        refine binarySearchRightPlusLoop_complete_local a t fuel (b + n / 2) (n - n / 2)
          (by omega) (by omega) (by omega) ?_
        have hle : a[b + n / 2]'(by omega) ≤ t := le_of_not_gt hcmp
        rcases lt_or_ge p (b + n / 2) with hpm | hmp
        · have hge : t ≤ a[b + n / 2]'(by omega) := hright (b + n / 2) (by omega) hpm (by omega)
          have heq : a[b + n / 2]'(by omega) = t := le_antisymm hle hge
          refine ⟨b + n / 2, le_rfl, by omega, fun _ ↦ heq, fun i _ hi1 hi2 ↦ by omega,
            fun j hj hmj hjbn ↦ hright j hj (lt_trans hpm hmj) (by omega)⟩
        · exact ⟨p, hmp, by omega, hval, fun i hi hmi hip ↦ hleft i hi (by omega) hip,
            fun j hj hpj hjbn ↦ hright j hj hpj (by omega)⟩
    · simp only [hgt, ↓reduceDIte]
      have hpb : p = b := by omega
      have hEq : a[b]'(by omega) = t := by
        subst hpb
        exact hval (by omega)
      simp only [hEq, ↓reduceIte]
      exact ⟨⟨b, by omega⟩, rfl, hEq⟩

/-- Chop-sorted completeness (Problem 15): Right+ binary search finds any in-sorted element `p`
of a chop-sorted array `a` (even when `a` is not globally sorted). -/
theorem binarySearchRightPlus_complete_inSorted {α : Type*} [LinearOrder α]
    {a : Array α} {p : ℕ} (hin : IsInSorted a p) {t : α} (ht : ∀ hp : p < a.size, a[p]'hp = t) :
    ∃ idx : Fin a.size, binarySearchRightPlus a t = some idx ∧ a[idx.val] = t := by
  rcases hin with ⟨hp, hleft, hright⟩
  have hpos : 0 < a.size := by omega
  unfold binarySearchRightPlus
  simp only [hpos, ↓reduceDIte]
  have hpt : a[p]'hp = t := ht hp
  exact binarySearchRightPlusLoop_complete_local a t a.size 0 a.size (by omega) hpos le_rfl
    ⟨p, Nat.zero_le p, by omega, ht,
      fun i hi _ hip ↦ hpt ▸ hleft i hi hip,
      fun j hj hpj _ ↦ hpt ▸ hright j hj hpj⟩

private theorem binarySearchRightPlusLoop_rightmost {α : Type*} [LinearOrder α]
    {a : Array α} (hs : IsSorted a) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hn : 0 < n) (hnf : n ≤ fuel),
      (∀ (j : ℕ) (hj : j < a.size), a[j] = t → j < b + n) →
      ∀ {idx : Fin a.size},
        binarySearchRightPlusLoop a t fuel b n hbn hn hnf = some idx →
        ∀ (j : ℕ) (hj : j < a.size), a[j] = t → j ≤ idx.val
  | 0, _, _, _, hn, hnf, _, _, _ => absurd hn (by omega)
  | fuel + 1, b, n, hbn, hn, hnf, hupper, idx, hres => by
    unfold binarySearchRightPlusLoop at hres
    by_cases hgt : 1 < n
    · simp only [hgt, ↓reduceDIte] at hres
      by_cases hcmp : t < a[b + n / 2]'(by omega)
      · simp only [hcmp, ↓reduceIte] at hres
        refine binarySearchRightPlusLoop_rightmost hs t fuel b (n / 2)
          (by omega) (by omega) (by omega) ?_ hres
        intro j hj hjt
        by_contra hge
        push Not at hge
        have hle := hs (b + n / 2) j (by omega) hj hge
        rw [hjt] at hle
        exact not_le_of_gt hcmp hle
      · simp only [hcmp, ↓reduceIte] at hres
        refine binarySearchRightPlusLoop_rightmost hs t fuel (b + n / 2) (n - n / 2)
          (by omega) (by omega) (by omega) ?_ hres
        intro j hj hjt
        have hlt := hupper j hj hjt
        omega
    · simp only [hgt, ↓reduceDIte] at hres
      by_cases heq : a[b]'(by omega) = t
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
        intro j hj hjt
        have hlt := hupper j hj hjt
        rw [← hres]
        dsimp only
        omega
      · simp only [heq, ↓reduceIte, reduceCtorEq] at hres

/-- On a sorted array, Right+ binary search returns the **rightmost** occurrence of `t`. -/
theorem binarySearchRightPlus_rightmost_of_isSorted {α : Type*} [LinearOrder α]
    {a : Array α} (hs : IsSorted a) (t : α) {idx : Fin a.size}
    (hres : binarySearchRightPlus a t = some idx) :
    ∀ (j : ℕ) (hj : j < a.size), a[j] = t → j ≤ idx.val := by
  unfold binarySearchRightPlus at hres
  split_ifs at hres with h
  exact binarySearchRightPlusLoop_rightmost hs t a.size 0 a.size (by omega) h le_rfl
    (fun j hj _ ↦ by omega) hres

/-- Exact specification of Right+ binary search on a sorted array. -/
theorem binarySearchRightPlus_iff_exists_of_isSorted {α : Type*} [LinearOrder α]
    {a : Array α} (hs : IsSorted a) (t : α) :
    (binarySearchRightPlus a t).isSome ↔ ∃ i : Fin a.size, a[i.val] = t := by
  constructor
  · intro hsome
    rcases Option.isSome_iff_exists.mp hsome with ⟨idx, hidx⟩
    exact ⟨idx, binarySearchRightPlus_sound a t hidx⟩
  · rintro ⟨i, hi⟩
    have hin := isInSorted_of_isSorted hs i.isLt
    rcases binarySearchRightPlus_complete_inSorted hin (fun _ ↦ hi) with ⟨idx, hidx, _⟩
    simp only [hidx, Option.isSome_some]

end BinarySearchRightPlus

section BinarySearchRightCut

/-- Inner loop of Right Cut-out binary search (`paper.md` lines 696–708) on slice `[b, b + n)`
with `n ≤ fuel` and statically verified bounds `b + n ≤ a.size`. -/
def binarySearchRightCutLoop {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    (fuel b n : ℕ) → b + n ≤ a.size → n ≤ fuel → Option (Fin a.size)
  | 0, _, _, _, _ => none
  | fuel + 1, b, n, hbn, hnf =>
    if hn : 0 < n then
      let r := b + n / 2
      if a[r]'(by omega) = t then
        some ⟨r, by omega⟩
      else if a[r]'(by omega) < t then
        binarySearchRightCutLoop a t fuel (r + 1) ((n - 1) / 2) (by omega) (by omega)
      else
        binarySearchRightCutLoop a t fuel b (n / 2) (by omega) (by omega)
    else
      none

/-- Binary search derived from Right Cut-out center division (`paper.md` lines 692–710). -/
def binarySearchRightCut {α : Type*} [LinearOrder α] (a : Array α) (t : α) :
    Option (Fin a.size) :=
  binarySearchRightCutLoop a t a.size 0 a.size (by omega) le_rfl

private theorem binarySearchRightCutLoop_sound {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hnf : n ≤ fuel) {idx : Fin a.size},
      binarySearchRightCutLoop a t fuel b n hbn hnf = some idx → a[idx.val] = t
  | 0, _, _, _, _, _, hres => by simp only [binarySearchRightCutLoop, reduceCtorEq] at hres
  | fuel + 1, b, n, hbn, hnf, idx, hres => by
    unfold binarySearchRightCutLoop at hres
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte] at hres
      by_cases heq : a[b + n / 2]'(by omega) = t
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
        rw [← hres]
        exact heq
      · simp only [heq, ↓reduceIte] at hres
        by_cases hlt : a[b + n / 2]'(by omega) < t
        · simp only [hlt, ↓reduceIte] at hres
          exact binarySearchRightCutLoop_sound a t fuel (b + n / 2 + 1) ((n - 1) / 2)
            (by omega) (by omega) hres
        · simp only [hlt, ↓reduceIte] at hres
          exact binarySearchRightCutLoop_sound a t fuel b (n / 2) (by omega) (by omega) hres
    · simp only [hn, ↓reduceDIte, reduceCtorEq] at hres

/-- Unconditional soundness of Right Cut-out binary search. -/
theorem binarySearchRightCut_sound {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) {idx : Fin a.size}
    (hres : binarySearchRightCut a t = some idx) : a[idx.val] = t :=
  binarySearchRightCutLoop_sound a t a.size 0 a.size (by omega) le_rfl hres

private theorem binarySearchRightCutLoop_complete_local {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hnf : n ≤ fuel),
      (∃ p : ℕ, b ≤ p ∧ p < b + n ∧
        (∀ (hpa : p < a.size), a[p]'hpa = t) ∧
        (∀ (i : ℕ) (hi : i < a.size), b ≤ i → i < p → a[i] ≤ t) ∧
        (∀ (j : ℕ) (hj : j < a.size), p < j → j < b + n → t ≤ a[j])) →
      ∃ idx : Fin a.size,
        binarySearchRightCutLoop a t fuel b n hbn hnf = some idx ∧ a[idx.val] = t
  | 0, b, n, _, hnf, hp => by
    rcases hp with ⟨p, hbp, hpbn, _⟩
    omega
  | fuel + 1, b, n, hbn, hnf, hp => by
    rcases hp with ⟨p, hbp, hpbn, hval, hleft, hright⟩
    have hn : 0 < n := by omega
    unfold binarySearchRightCutLoop
    simp only [hn, ↓reduceDIte]
    by_cases heq : a[b + n / 2]'(by omega) = t
    · simp only [heq, ↓reduceIte]
      exact ⟨⟨b + n / 2, by omega⟩, rfl, heq⟩
    · simp only [heq, ↓reduceIte]
      by_cases hlt : a[b + n / 2]'(by omega) < t
      · simp only [hlt, ↓reduceIte]
        refine binarySearchRightCutLoop_complete_local a t fuel (b + n / 2 + 1) ((n - 1) / 2)
          (by omega) (by omega) ?_
        have hmp : b + n / 2 < p := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hltp
          · exact heq (hval (by omega))
          · exact not_le_of_gt hlt (hright (b + n / 2) (by omega) hltp (by omega))
        exact ⟨p, by omega, by omega, hval, fun i hi hi1 hi2 ↦ hleft i hi (by omega) hi2,
          fun j hj hpj hjbn ↦ hright j hj hpj (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        refine binarySearchRightCutLoop_complete_local a t fuel b (n / 2)
          (by omega) (by omega) ?_
        have hgt : t < a[b + n / 2]'(by omega) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hpm : p < b + n / 2 := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hltp
          · exact heq (hval (by omega))
          · exact not_le_of_gt hgt (hleft (b + n / 2) (by omega) (by omega) hltp)
        exact ⟨p, hbp, hpm, hval, hleft, fun j hj hpj hjm ↦ hright j hj hpj (by omega)⟩

/-- Chop-sorted completeness (Problem 15): Right Cut-out binary search finds any in-sorted element
`p` of a chop-sorted array `a`. -/
theorem binarySearchRightCut_complete_inSorted {α : Type*} [LinearOrder α]
    {a : Array α} {p : ℕ} (hin : IsInSorted a p) {t : α} (ht : ∀ hp : p < a.size, a[p]'hp = t) :
    ∃ idx : Fin a.size, binarySearchRightCut a t = some idx ∧ a[idx.val] = t := by
  rcases hin with ⟨hp, hleft, hright⟩
  have hpt : a[p]'hp = t := ht hp
  exact binarySearchRightCutLoop_complete_local a t a.size 0 a.size (by omega) le_rfl
    ⟨p, Nat.zero_le p, by omega, ht,
      fun i hi _ hip ↦ hpt ▸ hleft i hi hip,
      fun j hj hpj _ ↦ hpt ▸ hright j hj hpj⟩

/-- Exact specification of Right Cut-out binary search on a sorted array. -/
theorem binarySearchRightCut_iff_exists_of_isSorted {α : Type*} [LinearOrder α]
    {a : Array α} (hs : IsSorted a) (t : α) :
    (binarySearchRightCut a t).isSome ↔ ∃ i : Fin a.size, a[i.val] = t := by
  constructor
  · intro hsome
    rcases Option.isSome_iff_exists.mp hsome with ⟨idx, hidx⟩
    exact ⟨idx, binarySearchRightCut_sound a t hidx⟩
  · rintro ⟨i, hi⟩
    have hin := isInSorted_of_isSorted hs i.isLt
    rcases binarySearchRightCut_complete_inSorted hin (fun _ ↦ hi) with ⟨idx, hidx, _⟩
    simp only [hidx, Option.isSome_some]

/-- Squeezed Right Cut-out binary search loop (`paper.md` lines 716–732). -/
def binarySearchRightCutCompactLoop {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    (fuel b n : ℕ) → b + n ≤ a.size → n ≤ fuel → Option (Fin a.size)
  | 0, _, _, _, _ => none
  | fuel + 1, b, n, hbn, hnf =>
    if hn : 0 < n then
      let r := b + n / 2
      if a[r]'(by omega) = t then
        some ⟨r, by omega⟩
      else
        let b' := if a[r]'(by omega) < t then r + 1 else b
        let n' := (if a[r]'(by omega) < t then n - 1 else n) / 2
        binarySearchRightCutCompactLoop a t fuel b' n'
          (by dsimp only [b', n', r]; split_ifs <;> omega)
          (by dsimp only [n']; split_ifs <;> omega)
    else
      none

/-- Squeezed Right Cut-out binary search (`paper.md` lines 716–732). -/
def binarySearchRightCutCompact {α : Type*} [LinearOrder α] (a : Array α) (t : α) :
    Option (Fin a.size) :=
  binarySearchRightCutCompactLoop a t a.size 0 a.size (by omega) le_rfl

private theorem binarySearchRightCutCompactLoop_eq {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    ∀ (fuel b n : ℕ) (hbn : b + n ≤ a.size) (hnf : n ≤ fuel),
      binarySearchRightCutCompactLoop a t fuel b n hbn hnf =
        binarySearchRightCutLoop a t fuel b n hbn hnf
  | 0, _, _, _, _ => rfl
  | fuel + 1, b, n, hbn, hnf => by
    unfold binarySearchRightCutCompactLoop binarySearchRightCutLoop
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      by_cases heq : a[b + n / 2]'(by omega) = t
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        by_cases hlt : a[b + n / 2]'(by omega) < t
        · simp only [hlt, ↓reduceIte]
          exact binarySearchRightCutCompactLoop_eq a t fuel (b + n / 2 + 1) ((n - 1) / 2)
            (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]
          exact binarySearchRightCutCompactLoop_eq a t fuel b (n / 2) (by omega) (by omega)
    · simp only [hn, ↓reduceDIte]

/-- Exact functional equivalence between the squeezed Right Cut-out binary search (`paper.md`
lines 716–732) and `binarySearchRightCut` (`paper.md` lines 692–710). -/
theorem binarySearchRightCutCompact_eq_binarySearchRightCut {α : Type*} [LinearOrder α]
    (a : Array α) (t : α) :
    binarySearchRightCutCompact a t = binarySearchRightCut a t :=
  binarySearchRightCutCompactLoop_eq a t a.size 0 a.size (by omega) le_rfl

end BinarySearchRightCut

section AppendixQuicksort

/-! ### Appendix Quicksort (`paper.md` lines 759–780)

Faithful formalization of the paper's `quicks(a, n)` partition-and-recurse algorithm on `Array α`
with explicit `(b, n)` slice tracking and machine-checked memory safety, permutation invariance,
and sortedness. -/

/-- Partition loop over the remaining `rem = n - i` elements (`paper.md` lines 767–776) on slice
`[b, b + n)` with pivot `t = a[b + k]` and invariant `k < i` and `i + rem = n`. -/
def quicksPartitionLoop {α : Type*} [LinearOrder α]
    (b n : ℕ) (t : α) :
    (rem : ℕ) → (a : Array α) → (k i : ℕ) →
    b + n ≤ a.size → k < i → i + rem = n →
    { p : Array α × ℕ // p.1.size = a.size ∧ p.2 < n }
  | 0, a, k, i, _, hki, hirem => ⟨(a, k), rfl, by omega⟩
  | rem + 1, a, k, i, hbn, hki, hirem =>
    if a[b + i]'(by omega) < t then
      let a₁ := a.swap (b + k) (b + i) (by omega) (by omega)
      let k' := k + 1
      let a₂ := a₁.swap (b + k') (b + i) (by simp only [a₁, Array.size_swap]; omega)
        (by simp only [a₁, Array.size_swap]; omega)
      let a₃ := a₂.set (b + k') t (by simp only [a₂, a₁, Array.size_swap]; omega)
      let res := quicksPartitionLoop b n t rem a₃ k' (i + 1)
        (by simp only [a₃, a₂, a₁, Array.size_set, Array.size_swap]; omega)
        (by omega) (by omega)
      ⟨res.1, by simp only [res.2.1, a₃, a₂, a₁, Array.size_set, Array.size_swap], res.2.2⟩
    else
      let a₃ := a.set (b + k) t (by omega)
      let res := quicksPartitionLoop b n t rem a₃ k (i + 1)
        (by simp only [a₃, Array.size_set]; omega)
        (by omega) (by omega)
      ⟨res.1, by simp only [res.2.1, a₃, Array.size_set], res.2.2⟩

private theorem array_set_self_eq {α : Type*} (a : Array α) (idx : ℕ) (h : idx < a.size)
    (v : α) (hv : a[idx]'h = v) : a.set idx v h = a := by
  apply Array.ext
  · simp only [Array.size_set]
  · intro j hj1 hj2
    by_cases hje : idx = j
    · subst hje
      simp only [Array.getElem_set_self, hv]
    · simp only [Array.getElem_set, hje, ↓reduceIte]

private theorem array_toList_swap_perm {α : Type*} (a : Array α) (i j : ℕ)
    (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj).toList.Perm a.toList := by
  classical
  rw [List.perm_iff_count]
  intro x
  simp only [Array.toList_swap]
  have hi' : i < a.toList.length := by simpa only [Array.length_toList] using hi
  have hj' : j < a.toList.length := by simpa only [Array.length_toList] using hj
  by_cases hij : i = j
  · subst hij
    have hset : a.toList.set i a[i] = a.toList := List.set_getElem_self hi'
    simp only [hset]
  · have hlen1 : (a.toList.set i a[j]).length = a.toList.length := List.length_set
    have hj1 : j < (a.toList.set i a[j]).length := hlen1.symm ▸ hj'
    rw [List.count_set hj1, List.count_set hi']
    have hget : (a.toList.set i a[j])[j]'hj1 = a[j] := by
      simp only [List.getElem_set, hij, ↓reduceIte, Array.getElem_toList]
    simp only [hget, Array.getElem_toList, beq_iff_eq]
    have hmem_i : a[i] ∈ a.toList := List.getElem_mem hi'
    have hmem_j : a[j] ∈ a.toList := List.getElem_mem hj'
    have hci : 0 < a.toList.count a[i] := List.count_pos_iff.mpr hmem_i
    have hcj : 0 < a.toList.count a[j] := List.count_pos_iff.mpr hmem_j
    by_cases hxi : a[i] = x <;> by_cases hxj : a[j] = x
    · simp only [hxi, hxj, ↓reduceIte]
      rw [← hxi]
      omega
    · simp only [hxi, hxj, ↓reduceIte]
      rw [← hxi]
      omega
    · simp only [hxi, hxj, ↓reduceIte]
      rw [← hxj]
      omega
    · simp only [hxi, hxj, ↓reduceIte]
      omega

private theorem quicksPartitionLoop_spec {α : Type*} [LinearOrder α]
    (b n : ℕ) (t : α) :
    ∀ (rem : ℕ) (a : Array α) (k i : ℕ)
      (hbn : b + n ≤ a.size) (hki : k < i) (hirem : i + rem = n),
      a[b + k]'(by omega) = t →
      (∀ (j : ℕ) (hj : j < a.size), b ≤ j → j < b + k → a[j] < t) →
      (∀ (j : ℕ) (hj : j < a.size), b + k < j → j < b + i → t ≤ a[j]) →
      let res := quicksPartitionLoop b n t rem a k i hbn hki hirem
      res.1.1.toList.Perm a.toList ∧
      (∀ (j : ℕ) (hj : j < a.size), (j < b ∨ b + n ≤ j) →
        res.1.1[j]'(by have := res.2.1; omega) = a[j]'hj) ∧
      res.1.1[b + res.1.2]'(by have := res.2.1; have := res.2.2; omega) = t ∧
      (∀ (j : ℕ) (hj : j < res.1.1.size), b ≤ j → j < b + res.1.2 → res.1.1[j] < t) ∧
      (∀ (j : ℕ) (hj : j < res.1.1.size), b + res.1.2 < j → j < b + n → t ≤ res.1.1[j])
  | 0, a, k, i, hbn, hki, hirem, hpiv, hleft, hmid => by
    have hin : i = n := by omega
    subst hin
    exact ⟨List.Perm.refl _, fun j hj _ ↦ rfl, hpiv, hleft, hmid⟩
  | rem + 1, a, k, i, hbn, hki, hirem, hpiv, hleft, hmid => by
    dsimp only
    unfold quicksPartitionLoop
    by_cases hcmp : a[b + i]'(by omega) < t
    · simp only [hcmp, ↓reduceIte]
      set a₁ := a.swap (b + k) (b + i) (by omega) (by omega)
      set k' := k + 1
      set a₂ := a₁.swap (b + k') (b + i) (by simp only [a₁, Array.size_swap]; omega)
        (by simp only [a₁, Array.size_swap]; omega)
      have ha₁_size : a₁.size = a.size := Array.size_swap
      have ha₂_size : a₂.size = a.size := by simp only [a₂, Array.size_swap, ha₁_size]
      have ha₁_i : a₁[b + i]'(by omega) = t := by
        simp only [a₁, Array.getElem_swap_right, hpiv]
      have ha₂_k' : a₂[b + k']'(by omega) = t := by
        simp only [a₂, Array.getElem_swap_left, ha₁_i]
      have ha₃_eq : a₂.set (b + k') t (by omega) = a₂ :=
        array_set_self_eq a₂ (b + k') (by omega) t ha₂_k'
      have hperm₁ : a₁.toList.Perm a.toList :=
        array_toList_swap_perm a (b + k) (b + i) (by omega) (by omega)
      have hperm₂ : a₂.toList.Perm a₁.toList :=
        array_toList_swap_perm a₁ (b + k') (b + i) (by omega) (by omega)
      have hperm₃ : (a₂.set (b + k') t (by omega)).toList.Perm a.toList := by
        rw [ha₃_eq]
        exact hperm₂.trans hperm₁
      have hout : ∀ (j : ℕ) (hj : j < a.size), (j < b ∨ b + n ≤ j) →
          (a₂.set (b + k') t (by omega))[j]'(by rw [Array.size_set, ha₂_size]; exact hj) =
            a[j]'hj := by
        intro j hj hjo
        simp only [ha₃_eq]
        simp only [a₂, a₁, Array.getElem_swap]
        split_ifs <;> first | rfl | omega
      have hleft' : ∀ (j : ℕ) (hj : j < (a₂.set (b + k') t (by omega)).size),
          b ≤ j → j < b + k' → (a₂.set (b + k') t (by omega))[j] < t := by
        intro j hj hbj hjk'
        simp only [ha₃_eq] at hj ⊢
        have hne_i : j ≠ b + i := by omega
        have hne_k' : j ≠ b + k' := by omega
        simp only [a₂, Array.getElem_swap, hne_k', hne_i, ↓reduceIte]
        by_cases hjk : j = b + k
        · subst hjk
          simp only [a₁, Array.getElem_swap_left]
          exact hcmp
        · simp only [a₁, Array.getElem_swap, hjk, hne_i, ↓reduceIte]
          exact hleft j (by omega) hbj (by omega)
      have hmid' : ∀ (j : ℕ) (hj : j < (a₂.set (b + k') t (by omega)).size),
          b + k' < j → j < b + (i + 1) → t ≤ (a₂.set (b + k') t (by omega))[j] := by
        intro j hj hk'j hji
        simp only [ha₃_eq] at hj ⊢
        by_cases hji_eq : j = b + i
        · subst hji_eq
          simp only [a₂, Array.getElem_swap_right]
          by_cases hk'i : b + k' = b + i
          · simp only [hk'i, a₁, Array.getElem_swap_right, hpiv, le_rfl]
          · have hne_k : b + k' ≠ b + k := by omega
            simp only [a₁, Array.getElem_swap, hne_k, hk'i, ↓reduceIte]
            exact hmid (b + k') (by omega) (by omega) (by omega)
        · have hne_k' : j ≠ b + k' := by omega
          have hne_k : j ≠ b + k := by omega
          simp only [a₂, a₁, Array.getElem_swap, hne_k', hji_eq, hne_k, ↓reduceIte]
          exact hmid j (by omega) (by omega) (by omega)
      have hpiv' :
          (a₂.set (b + k') t (by omega))[b + k']'(by rw [Array.size_set, ha₂_size]; omega) = t := by
        simp only [Array.getElem_set_self]
      have ih := quicksPartitionLoop_spec b n t rem (a₂.set (b + k') t (by omega)) k' (i + 1)
        (by rw [Array.size_set, ha₂_size]; omega) (by omega) (by omega) hpiv' hleft' hmid'
      refine ⟨ih.1.trans hperm₃, ?_, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
      intro j hj hjo
      have hstep := ih.2.1 j (by rw [Array.size_set, ha₂_size]; exact hj) hjo
      rw [hout j hj hjo] at hstep
      exact hstep
    · simp only [hcmp, ↓reduceIte]
      have ha₃_eq : a.set (b + k) t (by omega) = a :=
        array_set_self_eq a (b + k) (by omega) t hpiv
      have hmid' : ∀ (j : ℕ) (hj : j < (a.set (b + k) t (by omega)).size),
          b + k < j → j < b + (i + 1) → t ≤ (a.set (b + k) t (by omega))[j] := by
        intro j hj hkj hji
        simp only [ha₃_eq] at hj ⊢
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : j < b + i + 1)) with rfl | hjlt
        · exact le_of_not_gt hcmp
        · exact hmid j hj hkj hjlt
      have hleft' : ∀ (j : ℕ) (hj : j < (a.set (b + k) t (by omega)).size),
          b ≤ j → j < b + k → (a.set (b + k) t (by omega))[j] < t := by
        intro j hj hbj hjk
        simp only [ha₃_eq] at hj ⊢
        exact hleft j hj hbj hjk
      have hpiv' : (a.set (b + k) t (by omega))[b + k]'(by rw [Array.size_set]; omega) = t := by
        simp only [Array.getElem_set_self]
      have ih := quicksPartitionLoop_spec b n t rem (a.set (b + k) t (by omega)) k (i + 1)
        (by rw [Array.size_set]; omega) (by omega) (by omega) hpiv' hleft' hmid'
      refine ⟨?_, ?_, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
      · simpa only [ha₃_eq] using ih.1
      · intro j hj hjo
        have hstep := ih.2.1 j (by rw [Array.size_set]; exact hj) hjo
        simpa only [ha₃_eq] using hstep

/-- Recursive Appendix Quicksort on slice `[b, b + n)` (`paper.md` lines 763–780) with structural
recursion bound `n ≤ fuel`, explicitly preserving `a.size` and separating positional pivot
offset `k` from recursive slice lengths `k` and `n - (k + 1)`. -/
def quicksRange {α : Type*} [LinearOrder α] :
    (fuel : ℕ) → (a : Array α) → (b n : ℕ) →
    b + n ≤ a.size → n ≤ fuel → { a' : Array α // a'.size = a.size }
  | 0, a, _, _, _, _ => ⟨a, rfl⟩
  | fuel + 1, a, b, n, hbn, hnf =>
    if hn : 0 < n then
      match quicksPartitionLoop b n (a[b]'(by omega)) (n - 1) a 0 1 hbn (by omega) (by omega) with
      | ⟨(a₁, k), ha₁, hk⟩ =>
        have ha₁' : a₁.size = a.size := ha₁
        have hk' : k < n := hk
        match quicksRange fuel a₁ b k (by omega) (by omega) with
        | ⟨a₂, ha₂⟩ =>
          match quicksRange fuel a₂ (b + (k + 1)) (n - (k + 1)) (by omega) (by omega) with
          | ⟨a₃, ha₃⟩ => ⟨a₃, ha₃.trans (ha₂.trans ha₁')⟩
    else
      ⟨a, rfl⟩

/-- Appendix Quicksort (`paper.md` lines 763–780) on a full array `a`. -/
def quicks {α : Type*} [LinearOrder α] (a : Array α) : Array α :=
  (quicksRange a.size a 0 a.size (by omega) le_rfl).1

/-- Appendix Quicksort preserves array size. -/
theorem quicks_size {α : Type*} [LinearOrder α] (a : Array α) :
    (quicks a).size = a.size :=
  (quicksRange a.size a 0 a.size (by omega) le_rfl).2

private theorem slice_mem_of_perm_outside {α : Type*}
    {a b_arr : Array α} (hsize : b_arr.size = a.size)
    (hperm : b_arr.toList.Perm a.toList) {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi ≤ a.size)
    (hout : ∀ (j : ℕ) (hj : j < a.size), (j < lo ∨ hi ≤ j) →
      b_arr[j]'(by omega) = a[j]'hj)
    {P : α → Prop}
    (hP : ∀ (j : ℕ) (hj : j < a.size), lo ≤ j → j < hi → P (a[j]'hj)) :
    ∀ (j : ℕ) (hj : j < b_arr.size), lo ≤ j → j < hi → P (b_arr[j]'hj) := by
  have hsplit : ∀ (arr : Array α),
      arr.toList = (arr.toList.take lo) ++
        (((arr.toList.drop lo).take (hi - lo)) ++ (arr.toList.drop hi)) := by
    intro arr
    have h1 := List.take_append_drop lo arr.toList
    have h2 := List.take_append_drop (hi - lo) (arr.toList.drop lo)
    rw [List.drop_drop] at h2
    have hadd : lo + (hi - lo) = hi := by omega
    rw [hadd] at h2
    rw [h2, h1]
  have htake : b_arr.toList.take lo = a.toList.take lo := by
    apply List.ext_getElem
    · simp only [List.length_take, Array.length_toList, hsize]
    · intro j hj1 hj2
      simp only [List.getElem_take, Array.getElem_toList]
      simp only [List.length_take, Array.length_toList] at hj1 hj2
      exact hout j (by omega) (Or.inl (by omega))
  have hdrop : b_arr.toList.drop hi = a.toList.drop hi := by
    apply List.ext_getElem
    · simp only [List.length_drop, Array.length_toList, hsize]
    · intro j hj1 hj2
      simp only [List.getElem_drop, Array.getElem_toList]
      simp only [List.length_drop, Array.length_toList] at hj2
      exact hout (hi + j) (by omega) (Or.inr (by omega))
  have hmid_perm : ((b_arr.toList.drop lo).take (hi - lo)).Perm
      ((a.toList.drop lo).take (hi - lo)) := by
    rw [hsplit b_arr, hsplit a, htake, hdrop] at hperm
    exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hperm)
  intro j hj hloj hjhi
  have hmem : b_arr[j]'hj ∈ (b_arr.toList.drop lo).take (hi - lo) := by
    have hidx : j - lo < ((b_arr.toList.drop lo).take (hi - lo)).length := by
      simp only [List.length_take, List.length_drop, Array.length_toList]
      omega
    have hget : ((b_arr.toList.drop lo).take (hi - lo))[j - lo]'hidx = b_arr[j]'hj := by
      simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      congr 1
      omega
    rw [← hget]
    exact List.getElem_mem hidx
  have hmem_a : b_arr[j]'hj ∈ (a.toList.drop lo).take (hi - lo) := hmid_perm.subset hmem
  rcases List.mem_iff_getElem.mp hmem_a with ⟨m, hm, hgetm⟩
  simp only [List.length_take, List.length_drop, Array.length_toList] at hm
  simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList] at hgetm
  rw [← hgetm]
  exact hP (lo + m) (by omega) (by omega) (by omega)

private theorem quicksRange_spec {α : Type*} [LinearOrder α] :
    ∀ (fuel : ℕ) (a : Array α) (b n : ℕ) (hbn : b + n ≤ a.size) (hnf : n ≤ fuel),
      let res := quicksRange fuel a b n hbn hnf
      res.1.toList.Perm a.toList ∧
      (∀ (j : ℕ) (hj : j < a.size), (j < b ∨ b + n ≤ j) →
        res.1[j]'(by have := res.2; omega) = a[j]'hj) ∧
      (∀ (i j : ℕ) (hi : i < res.1.size) (hj : j < res.1.size),
        b ≤ i → i ≤ j → j < b + n → res.1[i] ≤ res.1[j])
  | 0, a, b, n, _, hnf =>
    ⟨List.Perm.refl _, fun j hj _ ↦ rfl, fun i j _ _ h1 h2 h3 ↦ by omega⟩
  | fuel + 1, a, b, n, hbn, hnf => by
    dsimp only
    unfold quicksRange
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      set t := a[b]'(by omega)
      set part := quicksPartitionLoop b n t (n - 1) a 0 1 hbn (by omega) (by omega)
      set a₁ := part.1.1
      set k := part.1.2
      have hk : k < n := part.2.2
      have ha₁_size : a₁.size = a.size := part.2.1
      have hpart := quicksPartitionLoop_spec b n t (n - 1) a 0 1 hbn (by omega) (by omega)
        (by simp only [t, add_zero])
        (fun j _ hbj hjk ↦ by omega)
        (fun j _ hbj hji ↦ by omega)
      set leftRes := quicksRange fuel a₁ b k (by omega) (by omega)
      set a₂ := leftRes.1
      have ha₂_size : a₂.size = a₁.size := leftRes.2
      have hleft := quicksRange_spec fuel a₁ b k (by omega) (by omega)
      set rightRes := quicksRange fuel a₂ (b + (k + 1)) (n - (k + 1)) (by omega) (by omega)
      set a₃ := rightRes.1
      have ha₃_size : a₃.size = a₂.size := rightRes.2
      have hright := quicksRange_spec fuel a₂ (b + (k + 1)) (n - (k + 1)) (by omega) (by omega)
      have hperm : a₃.toList.Perm a.toList :=
        hright.1.trans (hleft.1.trans hpart.1)
      have hout : ∀ (j : ℕ) (hj : j < a.size), (j < b ∨ b + n ≤ j) →
          a₃[j]'(by omega) = a[j]'hj := by
        intro j hj hjo
        have h3 := hright.2.1 j (by omega) (by omega)
        have h2 := hleft.2.1 j (by omega) (by omega)
        have h1 := hpart.2.1 j hj hjo
        rw [h3, h2, h1]
      have ha₂_piv : a₂[b + k]'(by omega) = t := by
        rw [hleft.2.1 (b + k) (by omega) (Or.inr (by omega))]
        exact hpart.2.2.1
      have ha₃_piv : a₃[b + k]'(by omega) = t := by
        rw [hright.2.1 (b + k) (by omega) (Or.inl (by omega))]
        exact ha₂_piv
      have ha₂_left_lt : ∀ (j : ℕ) (hj : j < a₂.size), b ≤ j → j < b + k → a₂[j] < t :=
        slice_mem_of_perm_outside (P := (· < t)) ha₂_size hleft.1 (lo := b) (hi := b + k)
          (by omega) (by omega) hleft.2.1 hpart.2.2.2.1
      have ha₂_right_ge :
          ∀ (j : ℕ) (hj : j < a₂.size), b + (k + 1) ≤ j → j < b + n → t ≤ a₂[j] := by
        intro j hj h1 h2
        rw [hleft.2.1 j (by omega) (Or.inr (by omega))]
        exact hpart.2.2.2.2 j (by change j < a₁.size; omega) (by change b + k < j; omega) h2
      have ha₃_right_ge :
          ∀ (j : ℕ) (hj : j < a₃.size), b + (k + 1) ≤ j → j < b + n → t ≤ a₃[j] :=
        slice_mem_of_perm_outside (P := (t ≤ ·)) ha₃_size hright.1 (lo := b + (k + 1))
          (hi := b + n) (by omega) (by omega) (fun j hj hjo ↦ hright.2.1 j hj (by omega))
          ha₂_right_ge
      have ha₃_left_lt : ∀ (j : ℕ) (hj : j < a₃.size), b ≤ j → j < b + k → a₃[j] < t := by
        intro j hj h1 h2
        rw [hright.2.1 j (by omega) (Or.inl (by omega))]
        exact ha₂_left_lt j (by omega) h1 h2
      refine ⟨hperm, hout, ?_⟩
      intro i j hi hj hbi hij hjbn
      rcases lt_trichotomy i (b + k) with hil | rfl | hig
      · rcases lt_trichotomy j (b + k) with hjl | rfl | hjg
        · rw [hright.2.1 i (by omega) (Or.inl (by omega)),
            hright.2.1 j (by omega) (Or.inl (by omega))]
          exact hleft.2.2 i j (by change i < a₂.size; omega) (by change j < a₂.size; omega)
            hbi hij hjl
        · rw [ha₃_piv]
          exact le_of_lt (ha₃_left_lt i hi hbi hil)
        · exact le_trans (le_of_lt (ha₃_left_lt i hi hbi hil))
            (ha₃_right_ge j hj (by omega) hjbn)
      · rcases eq_or_lt_of_le hij with rfl | hjg
        · exact le_rfl
        · rw [ha₃_piv]
          exact ha₃_right_ge j hj (by omega) hjbn
      · exact hright.2.2 i j hi hj (by omega) hij (by omega)
    · simp only [hn, ↓reduceDIte]
      exact ⟨List.Perm.refl _, fun _ _ _ ↦ trivial, fun i j _ _ h1 h2 h3 ↦ by omega⟩

/-- Appendix Quicksort produces a permutation of the input array. -/
theorem quicks_perm {α : Type*} [LinearOrder α] (a : Array α) :
    (quicks a).toList.Perm a.toList :=
  (quicksRange_spec a.size a 0 a.size (by omega) le_rfl).1

/-- Appendix Quicksort produces a sorted array. -/
theorem quicks_sorted {α : Type*} [LinearOrder α] (a : Array α) :
    IsSorted (quicks a) := by
  intro i j hi hj hij
  have hsize := quicks_size a
  exact (quicksRange_spec a.size a 0 a.size (by omega) le_rfl).2.2
    i j hi hj (Nat.zero_le i) hij (by omega)

/-- Pairwise sortedness of `(quicks a).toList`. -/
theorem quicks_pairwise {α : Type*} [LinearOrder α] (a : Array α) :
    (quicks a).toList.Pairwise (· ≤ ·) :=
  (isSorted_iff_toList_pairwise (quicks a)).mp (quicks_sorted a)

end AppendixQuicksort

section NonVacuityWitnesses

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Verifies non-vacuity of `IsInSorted`, `IsSorted`, all three binary search variants, and `quicks`
on concrete non-trivial arrays from the paper (including Problem 15's chop-sorted example
`[1, 4, 3, 6, 13, 11, 15, 18]` and sorted/unsorted benchmark arrays). -/

/-- Non-degenerate chop-sorted witness from Problem 15 (`paper.md` line 808):
`#[1, 4, 3, 6, 13, 11, 15, 18]` is *not* globally sorted, yet index `3` (value `6`) and index `6`
(value `15`) satisfy `IsInSorted`, and all three binary search algorithms locate `6` and `15`. -/
theorem chopSorted_problem15_witness :
    let a : Array ℤ := #[1, 4, 3, 6, 13, 11, 15, 18]
    ¬ IsSorted a ∧
    IsInSorted a 3 ∧
    IsInSorted a 6 ∧
    binarySearchRightPlus a 6 = some ⟨3, by decide⟩ ∧
    binarySearchRightCut a 6 = some ⟨3, by decide⟩ ∧
    binarySearchRightCutCompact a 6 = some ⟨3, by decide⟩ ∧
    binarySearchRightPlus a 15 = some ⟨6, by decide⟩ ∧
    binarySearchRightCut a 15 = some ⟨6, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    have h := hs 1 2 (by decide) (by decide) (by decide)
    exact absurd h (by decide)
  · refine ⟨by decide, fun i hi hlt ↦ ?_, fun j hj hgt ↦ ?_⟩
    · interval_cases i <;> simp
    · change j < 8 at hj
      interval_cases j <;> simp
  · refine ⟨by decide, fun i hi hlt ↦ ?_, fun j hj hgt ↦ ?_⟩
    · interval_cases i <;> simp
    · change j < 8 at hj
      interval_cases j
      simp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Concrete sorted-array and Quicksort witnesses on non-trivial arrays (including duplicate
elements demonstrating rightmost selection of `binarySearchRightPlus`). -/
theorem sorted_and_quicks_witness :
    let s : Array ℤ := #[1, 3, 3, 3, 5, 7]
    let u : Array ℤ := #[3, 4, 1, 5, 2]
    IsSorted s ∧
    binarySearchRightPlus s 3 = some ⟨3, by decide⟩ ∧
    binarySearchRightPlus s 4 = none ∧
    binarySearchRightCut s 5 = some ⟨4, by decide⟩ ∧
    quicks u = #[1, 2, 3, 4, 5] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro i j hi hj hij
  change i < 6 at hi
  change j < 6 at hj
  interval_cases i <;> interval_cases j <;> simp at hij ⊢

end NonVacuityWitnesses

end Papers.arxiv_1402_4843
