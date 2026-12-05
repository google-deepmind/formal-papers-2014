module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Perisic, "Range Algebra for Safe
   Array Splits", arXiv:1402.4843, https://arxiv.org/abs/1402.4843. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_1402_4843.ArraySplits

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Tactic.Ring

/-!
# Algebraic Identities, Equivalent Split Formulations, Symmetry, and `k`-Way Splits

This module formalizes the floor-division identities, equivalent expressions across `(b, n)`,
`(b, e)`, and `(b, e + 1)` representations, index-reversal symmetry, reaching the center,
symmetric central subarrays, and the generalized `k`-way split identity from Aleksandar Perisic,
*"Range Algebra for Safe Array Splits"* (`arXiv:1402.4843`, staged `paper.md` lines 450–654 and
Problems 1, 8, 12, 13, 14).

## Main definitions

- `symmMap`: reflection involution `i ↦ 2 * b + n - 1 - i` on `[b, b + n)`.
- `beSplit`: the `(b, e)` split table using `m = b + e` (`paper.md` lines 603–610).
- `kWayOffset` and `kWayPart`: balanced `k`-way array partition induced by
  `∑ r < k, ⌊(n + r) / k⌋ = n`.

## Main results

- `floor_div_two_add_succ`, `sub_succ_div_two_eq` (Corollary), `succ_div_two_sub_pred_div_two`,
  `add_succ_floor_identity`, `midpoint_add_eq`, `equivalent_exprs_floor`: core integer division
  identities.
- `sum_floor_div_eq` (via Mathlib's `Int.sum_range_add_ediv`) and `kWayPart_biUnion`,
  `kWayPart_pairwiseDisjoint`, `kWayPart_card_diff_le_one`: generalized `k`-way balanced splits.
- `symmMap_image_natural`, `symmMap_image_leftPlus_rightPlus`, `symmMap_image_leftCut_rightCut`,
  and equivalence of all symmetrical expression tables.
- `beSplit_eq_canonicalSplit`, `beSplit_empty_of_le_pred`, `bex_table_eq_canonicalSplit`, and
  `bex_overflow_safe_rightCut`.
- `center_optimal_both_modes`, `center_options_trunc_bugs`, and `center_subarray_spec`.
-/

public section

namespace Papers.arxiv_1402_4843

section FloorIdentities

/-- Core floor-division identity (`paper.md` lines 52, 584): `⌊n / 2⌋ + ⌊(n + 1) / 2⌋ = n`. -/
theorem floor_div_two_add_succ (n : ℤ) : n / 2 + (n + 1) / 2 = n := by
  omega

/-- **Corollary** (`paper.md` lines 586–589): `n - ⌊(n + 1) / 2⌋ = ⌊n / 2⌋`, giving the length
of the right half `(n + 1) / 2 ≤ i < n` of Natural division. -/
theorem sub_succ_div_two_eq (n : ℤ) : n - (n + 1) / 2 = n / 2 := by
  omega

/-- Connecting floor identity (`paper.md` line 617): `⌊(n + 1) / 2⌋ - ⌊(n - 1) / 2⌋ = 1` for all
integers `n` under floor division. -/
theorem succ_div_two_sub_pred_div_two (n : ℤ) : (n + 1) / 2 - (n - 1) / 2 = 1 := by
  omega

/-- Under truncated division, `(n + 1) / 2 - (n - 1) / 2 = 1` requires `n > 0` (`paper.md` line
617) and fails at `n = 0`. -/
theorem succ_div_two_sub_pred_div_two_trunc {n : ℤ} (hn : 1 ≤ n) :
    div2 .trunc (n + 1) - div2 .trunc (n - 1) = 1 := by
  rw [← div2_floor_eq_div2_trunc_of_nonneg (by omega),
    ← div2_floor_eq_div2_trunc_of_nonneg (by omega)]
  simp only [div2_floor]
  omega

/-- Failure of `(n + 1) / 2 - (n - 1) / 2 = 1` at `n = 0` under truncated division. -/
theorem succ_div_two_sub_pred_div_two_trunc_zero :
    div2 .trunc (0 + 1) - div2 .trunc (0 - 1) = 0 := by
  decide

/-- Endpoint-sum identity (`paper.md` line 597):
`b + e + 1 = ⌊(b + e + 1) / 2⌋ + ⌊(b + e + 2) / 2⌋ = ⌊(b + e + 1) / 2⌋ + (⌊(b + e) / 2⌋ + 1)`. -/
theorem add_succ_floor_identity (b e : ℤ) :
    b + e + 1 = (b + e + 1) / 2 + (b + e + 2) / 2 ∧
    (b + e + 2) / 2 = (b + e) / 2 + 1 := by
  omega

/-- Midpoint identity (`paper.md` line 494): `(b + e) / 2 = b + (e - b) / 2` for all `b, e : ℤ`
under floor division. -/
theorem midpoint_add_eq (b e : ℤ) : (b + e) / 2 = b + (e - b) / 2 := by
  omega

/-- Under truncated division, `(b + e) / 2 = b + (e - b) / 2` holds when `0 ≤ b ≤ e`. -/
theorem midpoint_add_eq_trunc {b e : ℤ} (hb : 0 ≤ b) (hbe : b ≤ e) :
    div2 .trunc (b + e) = b + div2 .trunc (e - b) := by
  rw [← div2_floor_eq_div2_trunc_of_nonneg (by omega),
    ← div2_floor_eq_div2_trunc_of_nonneg (by omega)]
  simp only [div2_floor]
  omega

/-- Counterexample showing `(b + e) / 2 = b + (e - b) / 2` fails under truncated division for
negative starting indices (`b = -2, e = 1`). -/
theorem midpoint_add_trunc_neg_counterexample :
    div2 .trunc ((-2) + 1) ≠ (-2) + div2 .trunc (1 - (-2)) := by
  decide

/-- Equivalent expressions table (`paper.md` lines 454–459): under floor division both identities
hold for all `n : ℤ`. -/
theorem equivalent_exprs_floor (n : ℤ) :
    n / 2 - 1 = (n - 2) / 2 ∧ (n - 1) / 2 + 1 = (n + 1) / 2 := by
  omega

/-- Under truncated division, both identities in `paper.md` lines 454–459 hold for `n ≥ 2`
(while the first fails at `n = 1` and the second fails at `n = 0`). -/
theorem equivalent_exprs_trunc {n : ℤ} (hn : 2 ≤ n) :
    div2 .trunc n - 1 = div2 .trunc (n - 2) ∧
    div2 .trunc (n - 1) + 1 = div2 .trunc (n + 1) := by
  rw [← div2_floor_eq_div2_trunc_of_nonneg (by omega),
    ← div2_floor_eq_div2_trunc_of_nonneg (by omega),
    ← div2_floor_eq_div2_trunc_of_nonneg (by omega),
    ← div2_floor_eq_div2_trunc_of_nonneg (by omega)]
  simp only [div2_floor]
  omega

/-- Boundary exceptions for the equivalent-expressions table under truncated division at `n = 1`
and `n = 0`. -/
theorem equivalent_exprs_trunc_exceptions :
    div2 .trunc 1 - 1 ≠ div2 .trunc (1 - 2) ∧
    div2 .trunc (0 - 1) + 1 ≠ div2 .trunc (0 + 1) := by
  decide

end FloorIdentities

section KWaySplits

/-- Generalized `k`-way floor-sum identity (`paper.md` line 593 and Problem 14, line 805):
`∑ r ∈ Finset.range k, ⌊(n + r) / k⌋ = n` for every `n : ℤ` and `k > 0`.
Directly recalls Mathlib's `Int.sum_range_add_ediv`. -/
theorem sum_floor_div_eq (n : ℤ) {k : ℕ} (hk : 0 < k) :
    ∑ r ∈ Finset.range k, (n + (r : ℤ)) / (k : ℤ) = n :=
  Int.sum_range_add_ediv n hk

/-- Cumulative offset `∑_{r=0}^{j-1} ⌊(n + r) / k⌋` for a balanced `k`-way split of length `n`. -/
def kWayOffset (n : ℤ) (k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range j, (n + (r : ℤ)) / (k : ℤ)

/-- The `j`-th half-open block `[b + p_j, b + p_{j+1})` of the balanced `k`-way partition of
`[b, b + n)`. -/
def kWayPart (b n : ℤ) (k j : ℕ) : Finset ℤ :=
  Finset.Ico (b + kWayOffset n k j) (b + kWayOffset n k (j + 1))

/-- Initial offset is `0`. -/
@[simp] theorem kWayOffset_zero (n : ℤ) (k : ℕ) : kWayOffset n k 0 = 0 := by
  simp only [kWayOffset, Finset.range_zero, Finset.sum_empty]

/-- Step recurrence for `kWayOffset`. -/
theorem kWayOffset_succ (n : ℤ) (k j : ℕ) :
    kWayOffset n k (j + 1) = kWayOffset n k j + (n + (j : ℤ)) / (k : ℤ) := by
  simp only [kWayOffset, Finset.sum_range_succ]

/-- Terminal offset at `j = k` equals `n` (by `sum_floor_div_eq`). -/
theorem kWayOffset_self (n : ℤ) {k : ℕ} (hk : 0 < k) : kWayOffset n k k = n :=
  sum_floor_div_eq n hk

/-- For `n ≥ 0` and `k > 0`, `kWayOffset n k` is monotone in `j`. -/
theorem kWayOffset_mono {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : 0 < k) :
    Monotone (kWayOffset n k) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [kWayOffset_succ]
  have hnonneg : 0 ≤ (n + (j : ℤ)) / (k : ℤ) :=
    Int.ediv_nonneg (by omega) (by omega)
  omega

/-- Exact cardinality of the `j`-th part of the `k`-way split: `⌊(n + j) / k⌋`. -/
theorem card_kWayPart (b : ℤ) {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ((kWayPart b n k j).card : ℤ) = (n + (j : ℤ)) / (k : ℤ) := by
  simp only [kWayPart, kWayOffset_succ]
  have hnonneg : 0 ≤ (n + (j : ℤ)) / (k : ℤ) :=
    Int.ediv_nonneg (by omega) (by omega)
  rw [Int.card_Ico_of_le (b + kWayOffset n k j)
    (b + (kWayOffset n k j + (n + (j : ℤ)) / (k : ℤ))) (by omega)]
  ring

/-- Balance property of the `k`-way split (Problem 14, valid even when `k > n`): any two parts
`j₁, j₂ < k` differ in length by at most `1`. -/
theorem kWayPart_card_diff_le_one (b : ℤ) {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : 0 < k)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k) :
    |((kWayPart b n k j₁).card : ℤ) - ((kWayPart b n k j₂).card : ℤ)| ≤ 1 := by
  rw [card_kWayPart b hn hk j₁, card_kWayPart b hn hk j₂]
  have hkpos : (0 : ℤ) < k := by omega
  have hadd : (n + (k : ℤ)) / (k : ℤ) = n / (k : ℤ) + 1 := by
    have hmul := Int.add_mul_ediv_right n 1 (c := (k : ℤ)) (by omega)
    simpa only [one_mul] using hmul
  have h1 : n / (k : ℤ) ≤ (n + (j₁ : ℤ)) / (k : ℤ) :=
    Int.ediv_le_ediv hkpos (by omega)
  have h2 : (n + (j₁ : ℤ)) / (k : ℤ) ≤ n / (k : ℤ) + 1 :=
    (Int.ediv_le_ediv hkpos (by omega)).trans_eq hadd
  have h3 : n / (k : ℤ) ≤ (n + (j₂ : ℤ)) / (k : ℤ) :=
    Int.ediv_le_ediv hkpos (by omega)
  have h4 : (n + (j₂ : ℤ)) / (k : ℤ) ≤ n / (k : ℤ) + 1 :=
    (Int.ediv_le_ediv hkpos (by omega)).trans_eq hadd
  rw [abs_le]
  omega

/-- The `k` parts of the balanced `k`-way split are pairwise disjoint. -/
theorem kWayPart_pairwiseDisjoint (b : ℤ) {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : 0 < k) :
    Set.PairwiseDisjoint (Finset.range k : Set ℕ) (kWayPart b n k) := by
  intro j₁ _ j₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [kWayPart, Finset.mem_Ico] at hi₁ hi₂
  have hmono := kWayOffset_mono hn hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : kWayOffset n k (j₁ + 1) ≤ kWayOffset n k j₂ := hmono hlt
    omega
  · have hle : kWayOffset n k (j₂ + 1) ≤ kWayOffset n k j₁ := hmono hgt
    omega

/-- The union of the `k` consecutive parts equals `arrayFinset b n` (including when `k > n`). -/
theorem kWayPart_biUnion (b : ℤ) {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : 0 < k) :
    (Finset.range k).biUnion (kWayPart b n k) = arrayFinset b n := by
  have haux : ∀ m : ℕ,
      (Finset.range m).biUnion (kWayPart b n k) = Finset.Ico b (b + kWayOffset n k m) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, kWayOffset_zero, add_zero,
        Finset.Ico_self]
    | succ m ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ih]
      ext i
      simp only [kWayPart, Finset.mem_union, Finset.mem_Ico]
      have h0 : 0 ≤ kWayOffset n k m := by
        simpa only [kWayOffset_zero] using kWayOffset_mono hn hk (Nat.zero_le m)
      have h1 : kWayOffset n k m ≤ kWayOffset n k (m + 1) :=
        kWayOffset_mono hn hk (Nat.le_succ m)
      omega
  rw [haux k, kWayOffset_self n hk]
  rfl

end KWaySplits

section SymmetryAndTables

/-- Reflection involution `i ↦ 2 * b + n - 1 - i` on `[b, b + n)` (`i ↦ n - 1 - i` for `b = 0`,
`paper.md` line 484). -/
@[expose] def symmMap (b n i : ℤ) : ℤ := 2 * b + n - 1 - i

/-- `symmMap b n` is an involution on `ℤ`. -/
theorem symmMap_involutive (b n i : ℤ) : symmMap b n (symmMap b n i) = i := by
  simp only [symmMap]
  ring

/-- `symmMap b n` maps `arrayFinset b n` onto itself. -/
theorem symmMap_image_arrayFinset (b n : ℤ) :
    (arrayFinset b n).image (symmMap b n) = arrayFinset b n := by
  ext i
  simp only [Finset.mem_image, mem_arrayFinset_iff, symmMap]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hi
    exact ⟨2 * b + n - 1 - i, by omega, by ring⟩

/-- `symmMap b n` swaps the left and right halves of Natural division and fixes `centerFinset`. -/
theorem symmMap_image_natural (b n : ℤ) :
    (leftHalf b n).image (symmMap b n) = rightHalf b n ∧
    (rightHalf b n).image (symmMap b n) = leftHalf b n ∧
    (centerFinset b n).image (symmMap b n) = centerFinset b n := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; simp only [Finset.mem_image, mem_leftHalf_iff, mem_rightHalf_iff, mem_centerFinset_iff,
      symmMap]; constructor)
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩

/-- `symmMap b n` swaps Left+ and Right+ divisions. -/
theorem symmMap_image_leftPlus_rightPlus (b n : ℤ) :
    (canonicalSplit .leftPlus b n).left.image (symmMap b n) =
      (canonicalSplit .rightPlus b n).right ∧
    (canonicalSplit .leftPlus b n).right.image (symmMap b n) =
      (canonicalSplit .rightPlus b n).left := by
  refine ⟨?_, ?_⟩ <;>
    (ext i; simp only [Finset.mem_image, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
      symmMap, Finset.mem_Ico]; constructor)
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩

/-- `symmMap b n` swaps Left Cut-out and Right Cut-out divisions (Problem 12). -/
theorem symmMap_image_leftCut_rightCut (b n : ℤ) :
    (canonicalSplit .leftCut b n).left.image (symmMap b n) =
      (canonicalSplit .rightCut b n).right ∧
    (canonicalSplit .leftCut b n).right.image (symmMap b n) =
      (canonicalSplit .rightCut b n).left := by
  refine ⟨?_, ?_⟩ <;>
    (ext i; simp only [Finset.mem_image, canonicalSplit_leftCut, canonicalSplit_rightCut,
      symmMap, Finset.mem_Ico]; constructor)
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩
  · rintro ⟨j, hj, rfl⟩; omega
  · intro hi; exact ⟨2 * b + n - 1 - i, by omega, by ring⟩

/-- Equivalence of the symmetrical expressions table (`paper.md` lines 487–493) with
`canonicalSplit` for all `b, n : ℤ`. -/
theorem symm_table_closed_equiv (b n : ℤ) :
    ArraySplit.mk (Finset.Icc b (b + n - 1 - (n + 1) / 2))
        (Finset.Ico (b + n - n / 2) (b + n)) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b (b + n - n / 2))
        (Finset.Ico (b + n - n / 2) (b + n)) =
      canonicalSplit .leftPlus b n ∧
    ArraySplit.mk (Finset.Icc b (b + n - 1 - (n + 1) / 2))
        (Finset.Ioo (b + n - 1 - (n + 1) / 2) (b + n)) =
      canonicalSplit .rightPlus b n := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
        Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioo] <;> omega)

/-- Equivalence of the half-open symmetrical expressions table (`paper.md` lines 575–580) plus
the missing symmetrical cut-out expressions (Problem 12) with `canonicalSplit` for all
`b, n : ℤ`. -/
theorem symm_table_halfOpen_equiv (b n : ℤ) :
    ArraySplit.mk (Finset.Ico b (b + n - (n + 1) / 2))
        (Finset.Ico (b + n - n / 2) (b + n)) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b (b + n - n / 2))
        (Finset.Ico (b + n - n / 2) (b + n)) =
      canonicalSplit .leftPlus b n ∧
    ArraySplit.mk (Finset.Ico b (b + n - (n + 1) / 2))
        (Finset.Ico (b + n - (n + 1) / 2) (b + n)) =
      canonicalSplit .rightPlus b n ∧
    ArraySplit.mk (Finset.Ico b (b + n - n / 2 - 1))
        (Finset.Ico (b + n - n / 2) (b + n)) =
      canonicalSplit .leftCut b n ∧
    ArraySplit.mk (Finset.Ico b (b + n - (n + 1) / 2))
        (Finset.Ico (b + n - (n + 1) / 2 + 1) (b + n)) =
      canonicalSplit .rightCut b n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
        canonicalSplit_leftCut, canonicalSplit_rightCut, Finset.mem_Ico] <;> omega)

/-- Split expressions parameterized solely by closed endpoints `(b, e)` via `m = b + e`
(`paper.md` lines 603–610), using floor division. -/
def beSplit (mode : SplitMode) (b e : ℤ) : ArraySplit :=
  let m := b + e
  match mode with
  | .natural => ⟨Finset.Ico b ((m + 1) / 2), Finset.Icc (m / 2 + 1) e⟩
  | .leftPlus => ⟨Finset.Ico b (m / 2 + 1), Finset.Icc (m / 2 + 1) e⟩
  | .rightPlus => ⟨Finset.Ico b ((m + 1) / 2), Finset.Icc ((m + 1) / 2) e⟩
  | .leftCut => ⟨Finset.Ico b (m / 2), Finset.Icc (m / 2 + 1) e⟩
  | .rightCut => ⟨Finset.Ico b ((m + 1) / 2), Finset.Icc ((m + 1) / 2 + 1) e⟩

/-- Every entry of the `(b, e)` table (`m = b + e`, `paper.md` lines 603–610) equals
`canonicalSplit mode b n` for `e = b + n - 1` (for all `b, n : ℤ`, including `n = 0` and
negative `b`). -/
theorem beSplit_eq_canonicalSplit (mode : SplitMode) (b n : ℤ) :
    beSplit mode b (b + n - 1) = canonicalSplit mode b n := by
  cases mode <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [beSplit, canonicalSplit_natural, canonicalSplit_leftPlus,
        canonicalSplit_rightPlus, canonicalSplit_leftCut, canonicalSplit_rightCut,
        Finset.mem_Ico, Finset.mem_Icc] <;> omega)

/-- Verification of `paper.md` line 600: under floor division, all ten half-ranges of the
`(b, e)` table are empty whenever `e ≤ b - 1` (i.e. `m ≤ 2 * b - 1`). -/
theorem beSplit_empty_of_le_pred (mode : SplitMode) {b e : ℤ} (h : e ≤ b - 1) :
    (beSplit mode b e).left = ∅ ∧ (beSplit mode b e).right = ∅ := by
  cases mode <;> constructor <;>
    (ext i; simp only [beSplit, Finset.mem_Ico, Finset.mem_Icc, Finset.notMem_empty, iff_false];
     omega)

/-- Empty-array pitfall of the `(b, e)` Left+ formula under truncated division at `b = 0, e = -1`:
`m = -1` gives `div2 .trunc (-1) + 1 = 1`, yielding `{0}` instead of `∅`. -/
theorem beSplit_leftPlus_trunc_empty_bug :
    Finset.Ico 0 (div2 .trunc (0 + (-1)) + 1) = {0} := by
  decide

/-- Comparison of `(b, e)` left cut vs. `(b, n)` right cut (`paper.md` lines 612–613):
`b ≤ i < m / 2, m / 2 < i ≤ e` cuts out `b + (n - 1) / 2` (left cut), whereas
`b ≤ i < b + n / 2, b + n / 2 < i ≤ e` cuts out `b + n / 2` (right cut). -/
theorem be_leftCut_vs_bn_rightCut (b n : ℤ) :
    let e := b + n - 1
    let m := b + e
    ArraySplit.mk (Finset.Ico b (m / 2)) (Finset.Ioc (m / 2) e) =
      canonicalSplit .leftCut b n ∧
    ArraySplit.mk (Finset.Ico b (b + n / 2)) (Finset.Ioc (b + n / 2) e) =
      canonicalSplit .rightCut b n := by
  refine ⟨?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_leftCut, canonicalSplit_rightCut,
        Finset.mem_Ico, Finset.mem_Ioc] <;> omega)

/-- Equivalence of the `(b, e + 1)` table (`paper.md` lines 621–628, with `ex = e + 1 = b + n`)
with `canonicalSplit` for Natural, Right+, and Right Cut-out divisions under floor division. -/
theorem bex_table_eq_canonicalSplit (b n : ℤ) :
    let ex := b + n
    ArraySplit.mk (Finset.Ico b ((b + ex) / 2))
        (Finset.Ico ((b + ex - 1) / 2 + 1) ex) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b ((b + ex) / 2))
        (Finset.Ico ((b + ex) / 2) ex) =
      canonicalSplit .rightPlus b n ∧
    ArraySplit.mk (Finset.Ico b ((b + ex) / 2))
        (Finset.Ico ((b + ex) / 2 + 1) ex) =
      canonicalSplit .rightCut b n := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_rightPlus, canonicalSplit_rightCut,
        Finset.mem_Ico] <;> omega)

/-- Overflow-safe derived `(b, ex)` Right Cut-out formulation (`paper.md` lines 632–637):
`b ≤ i < b + (ex - b) / 2` and `b + (ex - b) / 2 + 1 ≤ i < ex` agrees with
`canonicalSplit .rightCut b n` under **both** floor and truncated division for all `b : ℤ`,
`n ≥ 0`. -/
theorem bex_overflow_safe_rightCut (div : DivMode) (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    let ex := b + n
    ArraySplit.mk (Finset.Ico b (b + div2 div (ex - b)))
        (Finset.Ico (b + div2 div (ex - b) + 1) ex) =
      canonicalSplit .rightCut b n := by
  have hsub : b + n - b = n := by ring
  have hdiv : div2 div (b + n - b) = n / 2 := by
    rw [hsub]
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg hn).symm
  apply ArraySplit.ext <;> ext i <;>
    simp only [hdiv, canonicalSplit_rightCut, Finset.mem_Ico]

end SymmetryAndTables

section ReachingTheCenter

/-- Under floor division, all four center expressions in "Reaching the center" (`paper.md` lines
643–652) equal `centerFinset b n` for all `b, n : ℤ`. -/
theorem center_options_floor (b n : ℤ) :
    Finset.Ioo (b + (n - 2) / 2) (b + (n + 1) / 2) = centerFinset b n ∧
    Finset.Ioo (b + n / 2 - 1) (b + (n - 1) / 2 + 1) = centerFinset b n ∧
    Finset.Icc (b + n / 2) (b + (n - 1) / 2) = centerFinset b n ∧
    Finset.Ico (b + n / 2) (b + (n + 1) / 2) = centerFinset b n := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
    (ext i; simp only [mem_centerFinset_iff, Finset.mem_Ioo, Finset.mem_Icc]; omega)

/-- Under truncated division, Options 1, 2, and 3 from `paper.md` lines 644–646 fail at `n = 1`
or `n = 0`. -/
theorem center_options_trunc_bugs :
    Finset.Ioo (div2 .trunc (1 - 2)) (div2 .trunc (1 + 1)) = ∅ ∧
    Finset.Ioo (div2 .trunc 0 - 1) (div2 .trunc (0 - 1) + 1) = {0} ∧
    Finset.Icc (div2 .trunc 0) (div2 .trunc (0 - 1)) = {0} := by
  decide

/-- The optimal center expression `b + n / 2 ≤ i < b + (n + 1) / 2` (`paper.md` line 651) equals
`centerFinset b n` for all `b : ℤ` and `n ≥ 0` under **both** floor and truncated division. -/
theorem center_optimal_both_modes (div : DivMode) (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    Finset.Ico (b + div2 div n) (b + div2 div (n + 1)) = centerFinset b n := by
  have h1 : div2 div n = n / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg hn).symm
  have h2 : div2 div (n + 1) = (n + 1) / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  rw [h1, h2]
  rfl

/-- Symmetric central subarray (`paper.md` line 653 and Problem 13):
`b + n / 2 - k ≤ i < b + (n + 1) / 2 + k` equals `b + n / 2 - k ≤ i < b + n - n / 2 + k`, stays
inside `arrayFinset b n`, has cardinality `2 * k + n % 2` (`2 * k + 1` for odd `n`, `2 * k` for
even `n`), and is invariant under `symmMap b n`. -/
theorem center_subarray_spec (b : ℤ) {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n / 2) :
    let sub := Finset.Ico (b + n / 2 - k) (b + (n + 1) / 2 + k)
    sub = Finset.Ico (b + n / 2 - k) (b + n - n / 2 + k) ∧
    sub ⊆ arrayFinset b n ∧
    (sub.card : ℤ) = 2 * k + n % 2 ∧
    sub.image (symmMap b n) = sub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [Finset.mem_Ico]
    omega
  · intro i hi
    simp only [mem_arrayFinset_iff, Finset.mem_Ico] at hi ⊢
    omega
  · rw [Int.card_Ico_of_le (b + n / 2 - k) (b + (n + 1) / 2 + k) (by omega)]
    omega
  · ext i
    simp only [Finset.mem_image, symmMap, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hi
      exact ⟨2 * b + n - 1 - i, by omega, by ring⟩

end ReachingTheCenter

end Papers.arxiv_1402_4843
