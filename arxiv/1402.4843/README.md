# Range Algebra for Safe Array Splits (`arXiv:1402.4843`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Aleksandar Perisic, *"Range Algebra for Safe Array Splits"*
(`arXiv:1402.4843`), completely proved with zero `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Range Algebra for Safe Array Splits*
- **Author(s)**: Aleksandar Perisic
- **Copyright**: Copyright © 2014 Aleksandar Perisic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1402.4843 (`arXiv:1402.4843`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization models integer index ranges on Mathlib's canonical `Finset ℤ` intervals
(`Finset.Icc`, `Finset.Ico`, `Finset.Ioc`, `Finset.Ioo`), distinguishes floor division toward
`−∞` (`Int.ediv` / `Int.fdiv`) from truncated division toward `0` (`Int.tdiv`), and verifies the
paper's range calculus, three-part array decomposition (`left`, `center`, `right`), five canonical
split modes (`Natural`, `Left+`, `Right+`, `Left Cut-out`, `Right Cut-out`), equivalent
`(b, n)` / `(b, e)` / `(b, e + 1)` / symmetric formulations, generalized `k`-way balanced
partitions (via Mathlib's `Int.sum_range_add_ediv`), memory-safe binary search algorithms on
sorted and chop-sorted arrays, and the Appendix Quicksort algorithm.

## Modules

- [`Papers/arxiv_1402_4843/RangeAlgebra.lean`](Papers/arxiv_1402_4843/RangeAlgebra.lean): `BoundKind`, `DivMode`,
  `div2`, `IntRange`, comparator half-weights (`+1/2`/`−1/2`), promotion/reduction rules, all ten
  common array-length rules, neighborhood rules, and naive `n / 2` pitfall analysis.
- [`Papers/arxiv_1402_4843/ArraySplits.lean`](Papers/arxiv_1402_4843/ArraySplits.lean): three-part decomposition,
  `SplitMode`, `ArraySplit`, `canonicalSplit`, all four named propositions, Left+/Right+ duality,
  `n ≤ 0` emptiness under both rounding modes, and edge-case discrepancy witnesses.
- [`Papers/arxiv_1402_4843/EquivalencesAndIdentities.lean`](Papers/arxiv_1402_4843/EquivalencesAndIdentities.lean):
  core floor identities, `k`-way balanced splits, reflection symmetry `symmMap`, `(b, e)` and
  `(b, e + 1)` tables, reaching the center, and symmetric central subarrays.
- [`Papers/arxiv_1402_4843/Algorithms.lean`](Papers/arxiv_1402_4843/Algorithms.lean): `IsSorted`, `IsInSorted`,
  verified memory-safe `binarySearchRightPlus`, `binarySearchRightCut`,
  `binarySearchRightCutCompact`, Appendix `quicks`, and concrete non-degenerate witnesses.

## Statement Correspondence

| Source item (`paper.md`) | Lean declaration(s) in `Papers.arxiv_1402_4843` |
| :--- | :--- |
| Final Solution Table (lines 40–53, 551–571) | `canonicalSplit`, `canonicalSplitWithMode_eq`, `canonicalSplit_disjoint`, `canonicalSplit_subset`, `canonicalSplit_natural_spec`, `canonicalSplit_leftPlus_spec`, `canonicalSplit_rightPlus_spec`, `canonicalSplit_leftCut_spec`, `canonicalSplit_rightCut_spec` |
| Common range-length, exclusion, neighborhood & comparator-weight rules (lines 57–107) | `IntRange`, `IntRange.adjustment_eq_half_sum`, `IntRange.toFinset_toCanonical`, `IntRange.card_toFinset_of_nonneg`, `IntRange.reduce_left_co`, `IntRange.promote_right_co`, `card_closed_array` .. `Ico_conversions` |
| Naive `n / 2` pitfall tables (lines 108–135) | `naive_closed_half_neg_one`, `naive_closed_half_zero`, `naive_strict_pair_omits_midpoint`, `naive_table_counts` |
| Three-part array decomposition (`el`, `c`, `rs`, lines 173–187) | `arrayFinset`, `leftHalf`, `centerFinset`, `rightHalf`, `three_part_disjoint`, `three_part_union`, `card_leftHalf_and_rightHalf`, `centerFinset_of_even`, `centerFinset_of_odd`, `endLeft_isMax_leftHalf`, `startRight_isMin_rightHalf` |
| Proposition (`(n ± 1) / 2` case, lines 219–224) & Tables 1–2 | `tables_01234_and_012345_pm1`, `prop_n_pm_one_div_two_gt_one`, `prop_n_pm_one_div_two_one_trunc`, `prop_n_pm_one_div_two_one_floor_counterexample`, `prop_n_pm_one_div_two_zero` |
| `(n - 2) / 2` table & `n = 0, 1` analysis (lines 270–325) | `split_sub_two_table_floor`, `split_sub_two_one_trunc_bug` |
| Proposition (`n / 2 ± 1` case, lines 386–415) & Tables 3–4 | `tables_div2_pm1`, `prop_n_div_two_pm_one_gt_one`, `prop_n_div_two_pm_one_one_counterexample`, `prop_n_div_two_pm_one_zero` |
| `n / 2 ± 1` table & `n = 0, 1` analysis (lines 418–442) | `split_div2_pm1_table_floor`, `split_div2_pm1_leftPlus_zero_trunc_counterexample` |
| Left+/Right+ endpoint-removal duality (lines 443–448) | `leftPlus_erase_first_eq_rightPlus`, `rightPlus_erase_last_eq_leftPlus` |
| Equivalent expressions & symmetry tables (lines 450–495, 574–581, Problem 12) | `equivalent_exprs_floor`, `equivalent_exprs_trunc`, `equivalent_exprs_trunc_exceptions`, `midpoint_add_eq`, `midpoint_add_eq_trunc`, `midpoint_add_trunc_neg_counterexample`, `symmMap_involutive`, `symmMap_image_natural`, `symmMap_image_leftPlus_rightPlus`, `symmMap_image_leftCut_rightCut`, `symm_table_closed_equiv`, `symm_table_halfOpen_equiv` |
| Proposition (All correct divisions, lines 500–532) | `prop_all_correct_divisions`, `canonicalSplit_one`, `canonicalSplit_nonpos` |
| Proposition (Cut-out center division, lines 534–536, 260–264) | `prop_cutout_from_plus`, `cutout_strict_ineq_equiv` |
| Core floor identity, Corollary & `k`-way sum identity (lines 582–594, Problem 14) | `floor_div_two_add_succ`, `sub_succ_div_two_eq`, `sum_floor_div_eq`, `card_kWayPart`, `kWayPart_card_diff_le_one`, `kWayPart_pairwiseDisjoint`, `kWayPart_biUnion` |
| `(b, e)` and `(b, e + 1)` tables & connecting identity (lines 595–638) | `add_succ_floor_identity`, `succ_div_two_sub_pred_div_two`, `succ_div_two_sub_pred_div_two_trunc`, `beSplit_eq_canonicalSplit`, `beSplit_empty_of_le_pred`, `beSplit_leftPlus_trunc_empty_bug`, `be_leftCut_vs_bn_rightCut`, `bex_table_eq_canonicalSplit`, `bex_overflow_safe_rightCut` |
| Reaching the center & central subarrays (lines 640–654, Problem 13) | `center_options_floor`, `center_options_trunc_bugs`, `center_optimal_both_modes`, `center_subarray_spec` |
| Binary search (Right+, Right Cut-out, Squeezed Right Cut-out, lines 655–738) & chop-sorted arrays (Problem 15) | `IsSorted`, `IsInSorted`, `binarySearchRightPlus`, `binarySearchRightPlus_sound`, `binarySearchRightPlus_complete_inSorted`, `binarySearchRightPlus_rightmost_of_isSorted`, `binarySearchRightPlus_iff_exists_of_isSorted`, `binarySearchRightCut`, `binarySearchRightCut_sound`, `binarySearchRightCut_complete_inSorted`, `binarySearchRightCut_iff_exists_of_isSorted`, `binarySearchRightCutCompact`, `binarySearchRightCutCompact_eq_binarySearchRightCut`, `chopSorted_problem15_witness` |
| Appendix Quicksort (lines 755–784) | `quicks`, `quicks_size`, `quicks_perm`, `quicks_sorted`, `quicks_pairwise`, `sorted_and_quicks_witness` |

## Formalization Notes

1. **Staged source title (`arXiv:1402.4843`)**: The staged source file
   `paper.md` carries the title *"Exercise: ±1 bug and center of an
   array problem"*, corresponding to the arXiv entry `arXiv:1402.4843` cataloged as *"Range
   Algebra for Safe Array Splits"*. Open-ended programming/discussion prompts in the Problems
   section (Problems 2–7, 9–11) are informal exercises rather than mathematical theorems; the
   mathematical problems (Problems 1, 8, 12, 13, 14, 15) are formalized directly alongside the
   main text.
2. **Proposition (`(n ± 1) / 2` case) at `n = 1` (`paper.md` lines 219–223, `arXiv:1402.4843`)**:
   For `n = 1` (`s = 0`), the text states that `(s - 1) / 2` points to the sole element `0` of the
   array `[0, 1)`. This holds under truncated-toward-zero integer division (`DivMode.trunc`,
   `prop_n_pm_one_div_two_one_trunc`), where `Int.tdiv (-1) 2 = 0`, but does not hold under floor
   division toward `−∞` (`DivMode.floor`, introduced on line 35), where `(-1) / 2 = -1 ∉ [0, 1)`
   (`prop_n_pm_one_div_two_one_floor_counterexample`). The author later notes this `(-1) / 2`
   rounding split explicitly on lines 307 and 323–325.
3. **Proposition (`n / 2 ± 1` case) at `n = 1` (`paper.md` line 388, `arXiv:1402.4843`)**:
   For `n = 1` (`s = 0`), the text states that `s / 2 + 1` points to the only element of the array
   `[0, 1)`. In fact, under both floor and truncated division, `s / 2 + 1 = 0 / 2 + 1 = 1 ∉ [0, 1)`
   while `n / 2 - 1 = -1 ∉ [0, 1)` (`prop_n_div_two_pm_one_one_counterexample`). All downstream
   half-open ranges (`0 ≤ i < s / 2 + 1`, `s / 2 + 1 ≤ i < n`) remain unaffected at `n = 1`
   because `1` serves as the exclusive upper bound of `[0, 1)`.
4. **`n / 2 ± 1` Left+ division at `n = 0` under truncated division (`paper.md` lines 431, 435, 442,
   `arXiv:1402.4843`)**: The text observes that for `n = 0`, the right-half expression
   `(n - 1) / 2 + 1 ≤ i < 0` has no solution even when `(-1) / 2 = -1`, and concludes that the
   `n / 2 ± 1` table works for all divisions at `n = 0` and `n = 1`. While this holds under floor
   division (`split_div2_pm1_table_floor`), under truncated-toward-zero division (`DivMode.trunc`)
   the Left+ left-half range `0 ≤ i < (0 - 1) / 2 + 1` evaluates to `0 ≤ i < 1 = {0}`
   (`split_div2_pm1_leftPlus_zero_trunc_counterexample`), which is nonempty on an empty array. The
   final canonical split table (`canonicalSplitWithMode_eq`, `canonicalSplit_nonpos`) avoids
   negative numerators altogether and is valid for all `n : ℤ` under both division modes.
