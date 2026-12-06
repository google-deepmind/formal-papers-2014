module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Perisic, "Range Algebra for Safe
   Array Splits", arXiv:1402.4843, https://arxiv.org/abs/1402.4843. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1402_4843.RangeAlgebra

import Mathlib.Tactic.Ring

/-!
# Three-Part Array Decomposition, Five Split Modes, and Core Propositions

This module formalizes the three-part array view (`left`, `center`, `right`), the five canonical
array division modes (`Natural`, `Left+`, `Right+`, `Left Cut-out`, `Right Cut-out`), and all four
named propositions from Aleksandar Perisic, *"Range Algebra for Safe Array Splits"*
(`arXiv:1402.4843`, staged `paper.md` lines 139–571).

## Main definitions

- `arrayFinset`, `leftHalf`, `centerFinset`, `rightHalf`: the canonical three-part partition of
  the integer index interval `[b, b + n)`.
- `endLeft`, `centerIdx`, `startRight`: the landmark positions `el`, `c`, and `rs`.
- `SplitMode`, `ArraySplit`, `canonicalSplit`, `canonicalSplitWithMode`: the five safe division
  modes from the paper's Final Solution Table.

## Main results

- `three_part_disjoint`, `three_part_union`, `card_leftHalf_and_rightHalf`: pairwise
  disjointness, union, and cardinality laws of the three-part decomposition.
- `canonicalSplit_disjoint`, `canonicalSplit_subset`, `canonicalSplit_natural_spec`,
  `canonicalSplit_leftPlus_spec`, `canonicalSplit_rightPlus_spec`, `canonicalSplit_leftCut_spec`,
  `canonicalSplit_rightCut_spec`: exact semantic specifications for all five modes, valid for all
  `b : ℤ` and `n ≥ 0` and invariant across floor and truncated division
  (`canonicalSplitWithMode_eq`), plus emptiness for all `n ≤ 0` (`canonicalSplit_nonpos`).
- `prop_n_pm_one_div_two_gt_one` (`tables_01234_and_012345_pm1`) and
  `prop_n_div_two_pm_one_gt_one` (`tables_div2_pm1`): the paper's `(n ± 1) / 2` and `n / 2 ± 1`
  propositions, together with concrete `n = 0` / `n = 1` formalization-note witnesses
  distinguishing floor and truncated division.
- `leftPlus_erase_first_eq_rightPlus` and `rightPlus_erase_last_eq_leftPlus`: Left+/Right+
  endpoint-removal duality.
- `prop_all_correct_divisions` and `prop_cutout_from_plus`: the Selected Expressions propositions.
-/

public section

namespace Papers.arxiv_1402_4843

/-- The canonical half-open index set `[b, b + n)` of an array starting at `b` with length `n`. -/
@[expose] def arrayFinset (b n : ℤ) : Finset ℤ := Finset.Ico b (b + n)

/-- Left half `[b, b + n / 2)` of the three-part decomposition of `[b, b + n)`. -/
@[expose] def leftHalf (b n : ℤ) : Finset ℤ := Finset.Ico b (b + n / 2)

/-- Center region `[b + n / 2, b + (n + 1) / 2)` of `[b, b + n)`: singleton `{b + n / 2}` when
`n` is odd and empty when `n` is even. -/
@[expose] def centerFinset (b n : ℤ) : Finset ℤ := Finset.Ico (b + n / 2) (b + (n + 1) / 2)

/-- Right half `[b + (n + 1) / 2, b + n)` of the three-part decomposition of `[b, b + n)`. -/
@[expose] def rightHalf (b n : ℤ) : Finset ℤ := Finset.Ico (b + (n + 1) / 2) (b + n)

/-- Membership characterization for `arrayFinset b n`. -/
theorem mem_arrayFinset_iff {b n i : ℤ} : i ∈ arrayFinset b n ↔ b ≤ i ∧ i < b + n :=
  Finset.mem_Ico

/-- Membership characterization for `leftHalf b n`. -/
theorem mem_leftHalf_iff {b n i : ℤ} : i ∈ leftHalf b n ↔ b ≤ i ∧ i < b + n / 2 :=
  Finset.mem_Ico

/-- Membership characterization for `centerFinset b n`. -/
theorem mem_centerFinset_iff {b n i : ℤ} :
    i ∈ centerFinset b n ↔ b + n / 2 ≤ i ∧ i < b + (n + 1) / 2 :=
  Finset.mem_Ico

/-- Membership characterization for `rightHalf b n`. -/
theorem mem_rightHalf_iff {b n i : ℤ} :
    i ∈ rightHalf b n ↔ b + (n + 1) / 2 ≤ i ∧ i < b + n :=
  Finset.mem_Ico

/-- Last position `el = b + n / 2 - 1` of the left half (well-defined in `[b, b + n)` for
`n ≥ 2`). -/
@[expose] def endLeft (b n : ℤ) : ℤ := b + n / 2 - 1

/-- Central position `c = b + n / 2` of an odd-length array `[b, b + n)`. -/
@[expose] def centerIdx (b n : ℤ) : ℤ := b + n / 2

/-- First position `rs = b + (n + 1) / 2` of the right half (well-defined in `[b, b + n)` for
`n ≥ 2`). -/
@[expose] def startRight (b n : ℤ) : ℤ := b + (n + 1) / 2

section ThreePartDecomposition

/-- The three regions `leftHalf`, `centerFinset`, and `rightHalf` are pairwise disjoint. -/
theorem three_part_disjoint (b n : ℤ) :
    Disjoint (leftHalf b n) (centerFinset b n) ∧
    Disjoint (centerFinset b n) (rightHalf b n) ∧
    Disjoint (leftHalf b n) (rightHalf b n) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro i hi hj <;>
    simp only [leftHalf, centerFinset, rightHalf, Finset.mem_Ico] at hi hj <;> omega

/-- The union of `leftHalf`, `centerFinset`, and `rightHalf` is the full array `arrayFinset b n`
for every `b : ℤ` and `n ≥ 0`. -/
theorem three_part_union (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    leftHalf b n ∪ centerFinset b n ∪ rightHalf b n = arrayFinset b n := by
  ext i
  simp only [leftHalf, centerFinset, rightHalf, arrayFinset, Finset.mem_union, Finset.mem_Ico]
  omega

/-- Both `leftHalf b n` and `rightHalf b n` have cardinality `n / 2` for `n ≥ 0`. -/
theorem card_leftHalf_and_rightHalf (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    ((leftHalf b n).card : ℤ) = n / 2 ∧ ((rightHalf b n).card : ℤ) = n / 2 := by
  constructor
  · simp only [leftHalf]
    rw [Int.card_Ico_of_le b (b + n / 2) (by omega)]
    ring
  · simp only [rightHalf]
    rw [Int.card_Ico_of_le (b + (n + 1) / 2) (b + n) (by omega)]
    omega

/-- For even `n`, the center region `centerFinset b n` is empty. -/
theorem centerFinset_of_even (b : ℤ) {n : ℤ} (heven : n % 2 = 0) :
    centerFinset b n = ∅ := by
  ext i
  simp only [centerFinset, Finset.mem_Ico, Finset.notMem_empty, iff_false]
  omega

/-- For odd `n`, the center region `centerFinset b n` is the singleton `{centerIdx b n}`. -/
theorem centerFinset_of_odd (b : ℤ) {n : ℤ} (hodd : n % 2 = 1) :
    centerFinset b n = {centerIdx b n} := by
  ext i
  simp only [centerFinset, centerIdx, Finset.mem_Ico, Finset.mem_singleton]
  omega

/-- For `n ≥ 2`, `endLeft b n` is the maximum element of `leftHalf b n`. -/
theorem endLeft_isMax_leftHalf (b : ℤ) {n : ℤ} (hn : 2 ≤ n) :
    endLeft b n ∈ leftHalf b n ∧ ∀ i ∈ leftHalf b n, i ≤ endLeft b n := by
  simp only [endLeft, leftHalf, Finset.mem_Ico]
  exact ⟨by omega, fun i hi ↦ by omega⟩

/-- For `n ≥ 2`, `startRight b n` is the minimum element of `rightHalf b n`. -/
theorem startRight_isMin_rightHalf (b : ℤ) {n : ℤ} (hn : 2 ≤ n) :
    startRight b n ∈ rightHalf b n ∧ ∀ i ∈ rightHalf b n, startRight b n ≤ i := by
  simp only [startRight, rightHalf, Finset.mem_Ico]
  exact ⟨by omega, fun i hi ↦ by omega⟩

end ThreePartDecomposition

/-- The five array division modes analyzed in the paper. -/
inductive SplitMode where
  /-- Natural division: two equal halves, excluding center when `n` is odd. -/
  | natural
  /-- Left+ division: center (if `n` is odd) belongs to the left half. -/
  | leftPlus
  /-- Right+ division: center (if `n` is odd) belongs to the right half. -/
  | rightPlus
  /-- Left cut-out center division: excludes center when `n` is odd, or `el` when `n` is even. -/
  | leftCut
  /-- Right cut-out center division: excludes center when `n` is odd, or `rs` when `n` is even. -/
  | rightCut
  deriving DecidableEq, Repr

/-- A split of an integer array index range into a left and a right `Finset ℤ`. -/
@[ext] structure ArraySplit where
  /-- Left part of the split. -/
  left : Finset ℤ
  /-- Right part of the split. -/
  right : Finset ℤ
  deriving DecidableEq

/-- Canonical safe half-open split ranges from the Final Solution Table (`paper.md` lines 40–49
and 551–571), parameterized by the rounding mode `div : DivMode`. -/
def canonicalSplitWithMode (div : DivMode) (mode : SplitMode) (b n : ℤ) : ArraySplit :=
  match mode with
  | .natural =>
    ⟨Finset.Ico b (b + div2 div n), Finset.Ico (b + div2 div (n + 1)) (b + n)⟩
  | .leftPlus =>
    ⟨Finset.Ico b (b + div2 div (n + 1)), Finset.Ico (b + div2 div (n + 1)) (b + n)⟩
  | .rightPlus =>
    ⟨Finset.Ico b (b + div2 div n), Finset.Ico (b + div2 div n) (b + n)⟩
  | .leftCut =>
    ⟨Finset.Ico b (b + div2 div (n + 1) - 1), Finset.Ico (b + div2 div (n + 1)) (b + n)⟩
  | .rightCut =>
    ⟨Finset.Ico b (b + div2 div n), Finset.Ico (b + div2 div n + 1) (b + n)⟩

/-- The canonical safe split ranges using floor division (`DivMode.floor`). -/
@[expose] def canonicalSplit (mode : SplitMode) (b n : ℤ) : ArraySplit :=
  canonicalSplitWithMode .floor mode b n

/-- Explicit endpoints of `canonicalSplit .natural`. -/
@[simp] theorem canonicalSplit_natural (b n : ℤ) :
    canonicalSplit .natural b n =
      ⟨Finset.Ico b (b + n / 2), Finset.Ico (b + (n + 1) / 2) (b + n)⟩ := by
  rfl

/-- Explicit endpoints of `canonicalSplit .leftPlus`. -/
@[simp] theorem canonicalSplit_leftPlus (b n : ℤ) :
    canonicalSplit .leftPlus b n =
      ⟨Finset.Ico b (b + (n + 1) / 2), Finset.Ico (b + (n + 1) / 2) (b + n)⟩ := by
  rfl

/-- Explicit endpoints of `canonicalSplit .rightPlus`. -/
@[simp] theorem canonicalSplit_rightPlus (b n : ℤ) :
    canonicalSplit .rightPlus b n =
      ⟨Finset.Ico b (b + n / 2), Finset.Ico (b + n / 2) (b + n)⟩ := by
  rfl

/-- Explicit endpoints of `canonicalSplit .leftCut`. -/
@[simp] theorem canonicalSplit_leftCut (b n : ℤ) :
    canonicalSplit .leftCut b n =
      ⟨Finset.Ico b (b + (n + 1) / 2 - 1), Finset.Ico (b + (n + 1) / 2) (b + n)⟩ := by
  rfl

/-- Explicit endpoints of `canonicalSplit .rightCut`. -/
@[simp] theorem canonicalSplit_rightCut (b n : ℤ) :
    canonicalSplit .rightCut b n =
      ⟨Finset.Ico b (b + n / 2), Finset.Ico (b + n / 2 + 1) (b + n)⟩ := by
  rfl

/-- For every `n ≥ 0`, all five canonical split formulas produce identical index sets under
floor division and truncated division. -/
theorem canonicalSplitWithMode_eq (div : DivMode) (mode : SplitMode) (b : ℤ) {n : ℤ}
    (hn : 0 ≤ n) :
    canonicalSplitWithMode div mode b n = canonicalSplit mode b n := by
  have h1 : div2 div n = div2 .floor n := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg hn).symm
  have h2 : div2 div (n + 1) = div2 .floor (n + 1) := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  cases mode <;> simp only [canonicalSplit, canonicalSplitWithMode, h1, h2]

/-- In every split mode and for all `b, n : ℤ`, the left and right halves are disjoint. -/
theorem canonicalSplit_disjoint (mode : SplitMode) (b n : ℤ) :
    Disjoint (canonicalSplit mode b n).left (canonicalSplit mode b n).right := by
  rw [Finset.disjoint_left]
  intro i hi hj
  cases mode <;>
    simp only [canonicalSplit, canonicalSplitWithMode, div2_floor, Finset.mem_Ico] at hi hj <;>
    omega

/-- Bounds safety: for all `b, n : ℤ` (including negative starting indices and nonpositive
lengths), both halves of every canonical split stay within `arrayFinset b n`. -/
theorem canonicalSplit_subset (mode : SplitMode) (b n : ℤ) :
    (canonicalSplit mode b n).left ⊆ arrayFinset b n ∧
      (canonicalSplit mode b n).right ⊆ arrayFinset b n := by
  cases mode <;> constructor <;> intro i hi <;>
    simp only [canonicalSplit, canonicalSplitWithMode, div2_floor, arrayFinset,
      Finset.mem_Ico] at hi ⊢ <;>
    omega

private theorem tdiv_two_bounds_of_nonpos {x : ℤ} (hx : x ≤ 0) :
    x ≤ x.tdiv 2 ∧ x.tdiv 2 ≤ 0 := by
  have habs : x.tdiv 2 = -((-x).tdiv 2) := by
    rw [Int.neg_tdiv]
    ring
  have hpos : 0 ≤ -x := by omega
  have heq : (-x).tdiv 2 = (-x) / 2 := Int.tdiv_eq_ediv_of_nonneg hpos
  omega

/-- Emptiness for all nonpositive lengths `n ≤ 0` (covering both `n = 0` and Problem 8's `n < 0`)
under **both** floor and truncated division. -/
theorem canonicalSplit_nonpos (div : DivMode) (mode : SplitMode) (b : ℤ)
    {n : ℤ} (hn : n ≤ 0) :
    (canonicalSplitWithMode div mode b n).left = ∅ ∧
      (canonicalSplitWithMode div mode b n).right = ∅ := by
  have h_bounds : n ≤ div2 div n ∧ div2 div n ≤ 0 := by
    cases div
    · simp only [div2_floor]; omega
    · simp only [div2_trunc]; exact tdiv_two_bounds_of_nonpos hn
  have h_succ_bounds : n ≤ div2 div (n + 1) ∧ div2 div (n + 1) ≤ 0 := by
    cases div
    · simp only [div2_floor]; omega
    · simp only [div2_trunc]
      rcases eq_or_lt_of_le hn with rfl | hlt
      · decide
      · have hb := tdiv_two_bounds_of_nonpos (x := n + 1) (by omega)
        omega
  cases mode <;> constructor <;>
    (ext i; simp only [canonicalSplitWithMode, Finset.mem_Ico, Finset.notMem_empty, iff_false];
     omega)

/-- Specification of Natural division: union is `arrayFinset b n \ centerFinset b n`, and both
halves have cardinality `n / 2`. -/
theorem canonicalSplit_natural_spec (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    (canonicalSplit .natural b n).left ∪ (canonicalSplit .natural b n).right =
      arrayFinset b n \ centerFinset b n ∧
    (((canonicalSplit .natural b n).left).card : ℤ) = n / 2 ∧
    (((canonicalSplit .natural b n).right).card : ℤ) = n / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [canonicalSplit_natural, arrayFinset, centerFinset,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ico]
    omega
  · simp only [canonicalSplit_natural]
    rw [Int.card_Ico_of_le b (b + n / 2) (by omega)]
    ring
  · simp only [canonicalSplit_natural]
    rw [Int.card_Ico_of_le (b + (n + 1) / 2) (b + n) (by omega)]
    omega

/-- Specification of Left+ division: partitions `arrayFinset b n`, includes `centerFinset b n`
in the left half, with sizes `(n + 1) / 2` and `n / 2`. -/
theorem canonicalSplit_leftPlus_spec (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    (canonicalSplit .leftPlus b n).left ∪ (canonicalSplit .leftPlus b n).right =
      arrayFinset b n ∧
    centerFinset b n ⊆ (canonicalSplit .leftPlus b n).left ∧
    (((canonicalSplit .leftPlus b n).left).card : ℤ) = (n + 1) / 2 ∧
    (((canonicalSplit .leftPlus b n).right).card : ℤ) = n / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [canonicalSplit_leftPlus, arrayFinset, Finset.mem_union, Finset.mem_Ico]
    omega
  · intro i hi
    simp only [canonicalSplit_leftPlus, centerFinset, Finset.mem_Ico] at hi ⊢
    omega
  · simp only [canonicalSplit_leftPlus]
    rw [Int.card_Ico_of_le b (b + (n + 1) / 2) (by omega)]
    ring
  · simp only [canonicalSplit_leftPlus]
    rw [Int.card_Ico_of_le (b + (n + 1) / 2) (b + n) (by omega)]
    omega

/-- Specification of Right+ division: partitions `arrayFinset b n`, includes `centerFinset b n`
in the right half, with sizes `n / 2` and `(n + 1) / 2`. -/
theorem canonicalSplit_rightPlus_spec (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    (canonicalSplit .rightPlus b n).left ∪ (canonicalSplit .rightPlus b n).right =
      arrayFinset b n ∧
    centerFinset b n ⊆ (canonicalSplit .rightPlus b n).right ∧
    (((canonicalSplit .rightPlus b n).left).card : ℤ) = n / 2 ∧
    (((canonicalSplit .rightPlus b n).right).card : ℤ) = (n + 1) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [canonicalSplit_rightPlus, arrayFinset, Finset.mem_union, Finset.mem_Ico]
    omega
  · intro i hi
    simp only [canonicalSplit_rightPlus, centerFinset, Finset.mem_Ico] at hi ⊢
    omega
  · simp only [canonicalSplit_rightPlus]
    rw [Int.card_Ico_of_le b (b + n / 2) (by omega)]
    ring
  · simp only [canonicalSplit_rightPlus]
    rw [Int.card_Ico_of_le (b + n / 2) (b + n) (by omega)]
    omega

/-- Specification of Left Cut-out division for `n ≥ 1`: excludes the single index
`b + (n - 1) / 2`, which equals `centerIdx b n` when `n` is odd and `endLeft b n` when `n` is
even. -/
theorem canonicalSplit_leftCut_spec (b : ℤ) {n : ℤ} (hn : 1 ≤ n) :
    (canonicalSplit .leftCut b n).left ∪ (canonicalSplit .leftCut b n).right =
      (arrayFinset b n).erase (b + (n - 1) / 2) ∧
    b + (n - 1) / 2 ∈ arrayFinset b n ∧
    b + (n - 1) / 2 = (if n % 2 = 1 then centerIdx b n else endLeft b n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [canonicalSplit_leftCut, arrayFinset,
      Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]
    omega
  · simp only [arrayFinset, Finset.mem_Ico]
    omega
  · split_ifs <;> simp only [centerIdx, endLeft] <;> omega

/-- Specification of Right Cut-out division for `n ≥ 1`: excludes the single index
`b + n / 2`, which equals `centerIdx b n` when `n` is odd and `startRight b n` when `n` is
even. -/
theorem canonicalSplit_rightCut_spec (b : ℤ) {n : ℤ} (hn : 1 ≤ n) :
    (canonicalSplit .rightCut b n).left ∪ (canonicalSplit .rightCut b n).right =
      (arrayFinset b n).erase (b + n / 2) ∧
    b + n / 2 ∈ arrayFinset b n ∧
    b + n / 2 = (if n % 2 = 1 then centerIdx b n else startRight b n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [canonicalSplit_rightCut, arrayFinset,
      Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]
    omega
  · simp only [arrayFinset, Finset.mem_Ico]
    omega
  · split_ifs
    · rfl
    · simp only [startRight]; omega

/-- Exact singleton-array (`n = 1`) behavior of all five canonical divisions. -/
theorem canonicalSplit_one (b : ℤ) :
    canonicalSplit .natural b 1 = ⟨∅, ∅⟩ ∧
    canonicalSplit .leftPlus b 1 = ⟨{b}, ∅⟩ ∧
    canonicalSplit .rightPlus b 1 = ⟨∅, {b}⟩ ∧
    canonicalSplit .leftCut b 1 = ⟨∅, ∅⟩ ∧
    canonicalSplit .rightCut b 1 = ⟨∅, ∅⟩ := by
  simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
    canonicalSplit_leftCut, canonicalSplit_rightCut]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [Finset.mem_Ico, Finset.notMem_empty, Finset.mem_singleton, iff_false] <;> omega)

section PaperPropositions

/-! ### Formalization of the Four Named Propositions and Edge-Case Analysis -/

/-- Tables 1 and 2 (`paper.md` lines 143–215): exact values for the benchmark arrays `01234`
(`n = 5, s = 4`) and `012345` (`n = 6, s = 5`). -/
theorem tables_01234_and_012345_pm1 :
    ((5 - 1 : ℤ) / 2, (5 : ℤ) / 2, (5 + 1 : ℤ) / 2) = (2, 2, 3) ∧
    ((4 - 1 : ℤ) / 2, (4 : ℤ) / 2, (4 + 1 : ℤ) / 2) = (1, 2, 2) ∧
    ((6 - 1 : ℤ) / 2, (6 : ℤ) / 2, (6 + 1 : ℤ) / 2) = (2, 3, 3) ∧
    ((5 - 1 : ℤ) / 2, (5 : ℤ) / 2, (5 + 1 : ℤ) / 2) = (2, 2, 3) := by
  decide

/-- **Proposition (`(n ± 1) / 2` case), `n > 1`** (`paper.md` line 221): for every `n > 1` with
`s = n - 1`, under both floor and truncated division, `(n + 1) / 2` points to `startRight 0 n`
and `(s - 1) / 2` points to `endLeft 0 n`. -/
theorem prop_n_pm_one_div_two_gt_one (div : DivMode) {n : ℤ} (hn : 2 ≤ n) :
    div2 div (n + 1) = startRight 0 n ∧ div2 div ((n - 1) - 1) = endLeft 0 n := by
  have h1 : div2 div (n + 1) = (n + 1) / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  have h2 : div2 div ((n - 1) - 1) = ((n - 1) - 1) / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  rw [h1, h2]
  simp only [startRight, endLeft]
  omega

/-- **Proposition (`(n ± 1) / 2` case), `n = 1` under truncated division** (`paper.md` line 221):
under C/C++ truncated division (`DivMode.trunc`), for `n = 1` (`s = 0`), `(s - 1) / 2 = 0` points
to the sole element `0` of `[0, 1)`, while `(n + 1) / 2 = 1` lies outside `[0, 1)`. -/
theorem prop_n_pm_one_div_two_one_trunc :
    div2 .trunc ((1 - 1) - 1) = 0 ∧
    div2 .trunc ((1 - 1) - 1) ∈ arrayFinset 0 1 ∧
    div2 .trunc (1 + 1) = 1 ∧
    div2 .trunc (1 + 1) ∉ arrayFinset 0 1 := by
  decide

/-- **Formalization Note 1 (counterexample to the `n = 1` clause of Proposition `(n ± 1) / 2`
under floor division)**: under floor division (`DivMode.floor`, rounding down to the nearest
integer as introduced on `paper.md` line 35), for `n = 1` (`s = 0`), `(s - 1) / 2 = (-1) / 2 = -1`
lies *outside* the array `[0, 1)` rather than pointing to the sole element `0`. -/
theorem prop_n_pm_one_div_two_one_floor_counterexample :
    div2 .floor ((1 - 1) - 1) = -1 ∧
    div2 .floor ((1 - 1) - 1) ∉ arrayFinset 0 1 := by
  decide

/-- **Proposition (`(n ± 1) / 2` case), `n = 0`** (`paper.md` line 221): for `n = 0` (with
indirect `s = n - 1 = -1`), both `(n + 1) / 2` and `(s - 1) / 2` lie outside `arrayFinset 0 0`
under both division modes. -/
theorem prop_n_pm_one_div_two_zero (div : DivMode) :
    div2 div (0 + 1) ∉ arrayFinset 0 0 ∧ div2 div ((0 - 1) - 1) ∉ arrayFinset 0 0 := by
  cases div <;> decide

/-- Tables 3, 4, and the `n = 2` special-case table (`paper.md` lines 331–414) for `n / 2 ± 1`. -/
theorem tables_div2_pm1 :
    ((5 : ℤ) / 2 - 1, (5 : ℤ) / 2, (5 : ℤ) / 2 + 1) = (1, 2, 3) ∧
    ((4 : ℤ) / 2 - 1, (4 : ℤ) / 2, (4 : ℤ) / 2 + 1) = (1, 2, 3) ∧
    ((6 : ℤ) / 2 - 1, (6 : ℤ) / 2, (6 : ℤ) / 2 + 1) = (2, 3, 4) ∧
    ((5 : ℤ) / 2 - 1, (5 : ℤ) / 2, (5 : ℤ) / 2 + 1) = (1, 2, 3) ∧
    ((2 : ℤ) / 2 - 1, (2 : ℤ) / 2, (2 : ℤ) / 2 + 1) = (0, 1, 2) ∧
    ((1 : ℤ) / 2 - 1, (1 : ℤ) / 2, (1 : ℤ) / 2 + 1) = (-1, 0, 1) := by
  decide

/-- **Proposition (`n / 2 ± 1` case), `n > 1`** (`paper.md` line 388): for every `n > 1` with
`s = n - 1`, under both floor and truncated division, `s / 2 + 1` points to `startRight 0 n` and
`n / 2 - 1` points to `endLeft 0 n`. -/
theorem prop_n_div_two_pm_one_gt_one (div : DivMode) {n : ℤ} (hn : 2 ≤ n) :
    div2 div (n - 1) + 1 = startRight 0 n ∧ div2 div n - 1 = endLeft 0 n := by
  have h1 : div2 div (n - 1) = (n - 1) / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  have h2 : div2 div n = n / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  rw [h1, h2]
  simp only [startRight, endLeft]
  omega

/-- **Formalization Note 2 (counterexample to the `n = 1` clause of Proposition `n / 2 ± 1`)**:
for `n = 1` (`s = 0`), under *both* floor and truncated division, `s / 2 + 1 = 0 / 2 + 1 = 1`
lies *outside* `arrayFinset 0 1 = {0}` (contrary to the prose statement at `paper.md` line 388
claiming `s / 2 + 1` points to the only element of the array). Both `s / 2 + 1 = 1` and
`n / 2 - 1 = -1` point outside `[0, 1)`. -/
theorem prop_n_div_two_pm_one_one_counterexample (div : DivMode) :
    div2 div (1 - 1) + 1 = 1 ∧
    div2 div (1 - 1) + 1 ∉ arrayFinset 0 1 ∧
    div2 div 1 - 1 = -1 ∧
    div2 div 1 - 1 ∉ arrayFinset 0 1 := by
  cases div <;> decide

/-- **Proposition (`n / 2 ± 1` case), `n = 0`** (`paper.md` line 388): for `n = 0` (with
indirect `s = -1`), `n / 2 - 1`, `n / 2 + 1`, and `s / 2 + 1` all lie outside the empty array
`arrayFinset 0 0` under both division modes. -/
theorem prop_n_div_two_pm_one_zero (div : DivMode) :
    div2 div 0 - 1 ∉ arrayFinset 0 0 ∧
    div2 div 0 + 1 ∉ arrayFinset 0 0 ∧
    div2 div (0 - 1) + 1 ∉ arrayFinset 0 0 := by
  cases div <;> decide

/-- The `(n - 2) / 2` table (`paper.md` lines 280–286) agrees with `canonicalSplit` for all
`b, n : ℤ` under floor division. -/
theorem split_sub_two_table_floor (b n : ℤ) :
    ArraySplit.mk (Finset.Icc b (b + (n - 2) / 2)) (Finset.Ico (b + (n + 1) / 2) (b + n)) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b (b + (n + 1) / 2)) (Finset.Ico (b + (n + 1) / 2) (b + n)) =
      canonicalSplit .leftPlus b n ∧
    ArraySplit.mk (Finset.Icc b (b + (n - 2) / 2)) (Finset.Ioo (b + (n - 2) / 2) (b + n)) =
      canonicalSplit .rightPlus b n := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
        Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioo] <;> omega)

/-- Subtle `n = 1` bug of the `(n - 2) / 2` table under truncated division (`paper.md` lines
307–325): for `n = 1`, `div2 .trunc (-1) = 0` places `0` into the left half of both Natural and
Right+ division, contradicting their canonical definitions. -/
theorem split_sub_two_one_trunc_bug :
    Finset.Icc 0 (div2 .trunc (1 - 2)) = {0} ∧
    Finset.Ioo (div2 .trunc (1 - 2)) 1 = ∅ ∧
    Finset.Icc 0 (div2 .trunc (1 - 2)) ≠ (canonicalSplit .natural 0 1).left ∧
    Finset.Icc 0 (div2 .trunc (1 - 2)) ≠ (canonicalSplit .rightPlus 0 1).left := by
  decide

/-- The `n / 2 - 1` and `(n - 1) / 2 + 1` table (`paper.md` lines 428–434) agrees with
`canonicalSplit` for all `b, n : ℤ` under floor division. -/
theorem split_div2_pm1_table_floor (b n : ℤ) :
    ArraySplit.mk (Finset.Icc b (b + n / 2 - 1)) (Finset.Ico (b + (n - 1) / 2 + 1) (b + n)) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b (b + (n - 1) / 2 + 1))
        (Finset.Ico (b + (n - 1) / 2 + 1) (b + n)) =
      canonicalSplit .leftPlus b n ∧
    ArraySplit.mk (Finset.Icc b (b + n / 2 - 1)) (Finset.Ioo (b + n / 2 - 1) (b + n)) =
      canonicalSplit .rightPlus b n := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
        Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioo] <;> omega)

/-- **Formalization Note 3 (counterexample to `paper.md` lines 435 & 442 under truncated
division)**: for `n = 0` under C/C++ truncated division (`DivMode.trunc`), the Left+ left-half
formula `0 ≤ i < (n - 1) / 2 + 1` from the `n / 2 ± 1` table (`paper.md` line 431) evaluates to
`0 ≤ i < 1 = {0}`, accessing index `0` out of bounds on the empty array (even though the right
half `(-1)/2 + 1 ≤ i < 0` is empty). Under floor division (`DivMode.floor`), it is empty. -/
theorem split_div2_pm1_leftPlus_zero_trunc_counterexample :
    Finset.Ico 0 (div2 .trunc (0 - 1) + 1) = {0} ∧
    Finset.Ico 0 (div2 .trunc (0 - 1) + 1) ≠ (canonicalSplit .leftPlus 0 0).left ∧
    Finset.Ico 0 (div2 .floor (0 - 1) + 1) = ∅ := by
  decide

/-- Left+/Right+ duality (`paper.md` line 445): removing the first element `b` from the Left+
division of `[b, b + n)` yields the Right+ division of `[b + 1, b + n)` (for all `b, n : ℤ`). -/
theorem leftPlus_erase_first_eq_rightPlus (b n : ℤ) :
    ArraySplit.mk ((canonicalSplit .leftPlus b n).left.erase b)
      (canonicalSplit .leftPlus b n).right = canonicalSplit .rightPlus (b + 1) (n - 1) := by
  apply ArraySplit.ext <;> ext i <;>
    simp only [canonicalSplit_leftPlus, canonicalSplit_rightPlus,
      Finset.mem_erase, Finset.mem_Ico] <;> omega

/-- Right+/Left+ duality (`paper.md` line 446): removing the last element `b + n - 1` from the
Right+ division of `[b, b + n)` yields the Left+ division of `[b, b + n - 1)` (for all
`b, n : ℤ`). -/
theorem rightPlus_erase_last_eq_leftPlus (b n : ℤ) :
    ArraySplit.mk (canonicalSplit .rightPlus b n).left
      ((canonicalSplit .rightPlus b n).right.erase (b + n - 1)) =
      canonicalSplit .leftPlus b (n - 1) := by
  apply ArraySplit.ext <;> ext i <;>
    simp only [canonicalSplit_rightPlus, canonicalSplit_leftPlus,
      Finset.mem_erase, Finset.mem_Ico] <;> omega

/-- **Proposition (All correct divisions)** (`paper.md` lines 500–532): the selected hybrid
boundaries using only `n / 2 - 1` and `(n + 1) / 2` agree with `canonicalSplit` for Natural,
Left+, and Right+ divisions for all `b : ℤ` and all `n ≥ 0` (including `n = 0` and `n = 1`),
under both floor and truncated division. -/
theorem prop_all_correct_divisions (div : DivMode) (b : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    ArraySplit.mk (Finset.Icc b (b + div2 div n - 1))
        (Finset.Ico (b + div2 div (n + 1)) (b + n)) =
      canonicalSplit .natural b n ∧
    ArraySplit.mk (Finset.Ico b (b + div2 div (n + 1)))
        (Finset.Ico (b + div2 div (n + 1)) (b + n)) =
      canonicalSplit .leftPlus b n ∧
    ArraySplit.mk (Finset.Icc b (b + div2 div n - 1))
        (Finset.Ioo (b + div2 div n - 1) (b + n)) =
      canonicalSplit .rightPlus b n := by
  have h1 : div2 div n = n / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg hn).symm
  have h2 : div2 div (n + 1) = (n + 1) / 2 := by
    cases div
    · rfl
    · exact (div2_floor_eq_div2_trunc_of_nonneg (by omega)).symm
  rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [canonicalSplit_natural, canonicalSplit_leftPlus, canonicalSplit_rightPlus,
        Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioo] <;> omega)

/-- **Proposition (Cut-out center division)** (`paper.md` lines 534–536): right cut-out center
division equals Right+ division with the first element (`b + n / 2`) removed from the right side,
and left cut-out center division equals Left+ division with the last element
(`b + (n + 1) / 2 - 1`) removed from the left side (for all `b, n : ℤ`). -/
theorem prop_cutout_from_plus (b n : ℤ) :
    canonicalSplit .rightCut b n =
      ArraySplit.mk (canonicalSplit .rightPlus b n).left
        ((canonicalSplit .rightPlus b n).right.erase (b + n / 2)) ∧
    canonicalSplit .leftCut b n =
      ArraySplit.mk ((canonicalSplit .leftPlus b n).left.erase (b + (n + 1) / 2 - 1))
        (canonicalSplit .leftPlus b n).right := by
  simp only [canonicalSplit_rightCut, canonicalSplit_rightPlus,
    canonicalSplit_leftCut, canonicalSplit_leftPlus]
  refine ⟨ArraySplit.ext rfl ?_, ArraySplit.ext ?_ rfl⟩ <;>
    (ext i; simp only [Finset.mem_Ico, Finset.mem_erase]; omega)

/-- Equivalence of the initial strict-inequality cut-out expressions (`paper.md` lines 260–264:
`0 ≤ i < s / 2`, `s / 2 < i < n` for left cut and `0 ≤ i < n / 2`, `n / 2 < i < n` for right cut)
with `canonicalSplit .leftCut` and `canonicalSplit .rightCut` for all `b, n : ℤ`. -/
theorem cutout_strict_ineq_equiv (b n : ℤ) :
    ArraySplit.mk (Finset.Ico b (b + (n - 1) / 2)) (Finset.Ioo (b + (n - 1) / 2) (b + n)) =
      canonicalSplit .leftCut b n ∧
    ArraySplit.mk (Finset.Ico b (b + n / 2)) (Finset.Ioo (b + n / 2) (b + n)) =
      canonicalSplit .rightCut b n := by
  simp only [canonicalSplit_leftCut, canonicalSplit_rightCut]
  refine ⟨?_, ?_⟩ <;>
    (apply ArraySplit.ext <;> ext i <;>
      simp only [Finset.mem_Ico, Finset.mem_Ioo] <;> omega)

end PaperPropositions

end Papers.arxiv_1402_4843
