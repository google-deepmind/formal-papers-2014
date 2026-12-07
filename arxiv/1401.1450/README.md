# Formalization of `arXiv:1401.1450`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Diego Fernando C. Carrión L.'s preprint *"A Recursive Algorithmic Approach to the Finding of Permutations for the Combination of Any Two Sets"* (`arXiv:1401.1450`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *A Recursive Algorithmic Approach to the Finding of Permutations for the Combination of Any Two Sets*
- **Author(s)**: Diego Fernando C. Carrión L
- **Copyright**: Copyright © 2014 Diego Fernando C. Carrión L (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.1450 (`arXiv:1401.1450v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

The paper formulates a mutually recursive shift-and-subtract algorithm generating all `(a + b)`-bit integer masks with `a` zeros and `b` ones (representing shuffles/interleavings of two homogeneous sets of sizes `a` and `b`) and leaves a rigorous proof as a conjecture and future work item (`main.tex:25, 296, 307`). This formalization proves the conjectured correctness properties in full for the prose-faithful specification (`v ← v <<< 1` in `subtract`), bridges the output to canonical bitstring, shuffle-mask, and interleaving carriers, verifies all worked examples and tables in the preprint, and documents two small source discrepancies below.

### Module Structure

- [Papers/arxiv_1401_1450.lean](Papers/arxiv_1401_1450/): thin public re-export umbrella for `Papers.arxiv_1401_1450`.
- [Defs.lean](Papers/arxiv_1401_1450/Defs.lean):
  - `shuffleCount` (`(x + y)! / (x! * y!)`) and binomial identities (`shuffleCount_eq_choose`, `shuffleCount_eq_choose_right`, `shuffleCount_comm`).
  - `ValidCode a b n` (`n < 2 ^ (a + b) ∧ n.bitIndices.length = b`), bridged via explicit equivalences `validCodeEquivWeightLayer`, `weightLayerEquivShuffleMask`, `validCodeEquivShuffleMask`, and `interleavingEquivWeightLayer` to `Cslib.BitString.weightLayer (a + b) b`, `TauCeti.TypeAHeckeAlgebra.ShuffleMask b a`, and list interleavings `IsInterleaving u v` (`card_interleaving_eq_shuffleCount`).
  - `shiftTrace`, `subtractTrace`, `shuffleCodes` (prose-faithful `v ← v <<< 1` in `subtract`), bounded-loop `ForAll` versions `shiftFor` / `subtractFor` (`shiftFor_eq_shiftTrace`, `subtractFor_eq_subtractTrace`), kernel-reducible fuel evaluator `shiftSubtractRun` (`shuffleCodes_eq_run`), literal `Algorithm 1` (`literalShiftTrace`, `literalSubtractTrace`, `literalShuffleCodes`), depth-annotated trace `shuffleDepthTrace` (`map_code_shuffleDepthTrace`), and storage formulas `wordBytes`, `storageBytes`, `storageBits`.
- [Correctness.lean](Papers/arxiv_1401_1450/Correctness.lean):
  - `validCode_of_mem_shuffleCodes`: every generated code satisfies `ValidCode a b`.
  - `nodup_shuffleCodes`: duplicate-freeness for all `0 < b`.
  - `mem_shuffleCodes_iff`: exact completeness (`x ∈ shuffleCodes a b ↔ ValidCode a b x`) for all `0 < b`.
  - `length_shuffleCodes`: exact output count `(shuffleCodes a b).length = shuffleCount a b`.
  - `mem_shuffleBitStrings_iff`, `nodup_shuffleBitStrings`, `length_shuffleBitStrings`: exact enumeration of `Cslib.BitString.weightLayer (a + b) b`.
  - `mem_shuffleMasks`, `nodup_shuffleMasks`, `length_shuffleMasks`: exact enumeration of `TauCeti.TypeAHeckeAlgebra.ShuffleMask b a`.
  - `mem_shuffleInterleavings_iff`, `nodup_shuffleInterleavings`, `length_shuffleInterleavings`: exact enumeration of all two-list interleavings `IsInterleaving u v`.
  - `depth_le_of_mem_shuffleDepthTrace` & `exists_edgeDepth_eq_of_mem_shuffleDepthTrace`: exact `a + b - 1` tree-edge and recursion-stack depth bound (`main.tex:253`).
  - `shuffleCodes_xor_perm` & `shuffleCodes_xor_mergeSort_eq`: XOR complement swap symmetry between `shuffleCodes a b` and `shuffleCodes b a` (`fig:isomorphic`, `main.tex:206-221`).
  - `nonvacuity_ticTacToe_parameters` & `nonvacuity_interleaving`: non-degenerate joint-hypothesis witnesses.
- [ExamplesAndNotes.lean](Papers/arxiv_1401_1450/ExamplesAndNotes.lean):
  - `validCode_range_bounds` & `ticTacToe_summary`: Tic-Tac-Toe bounds `31 ≤ x ≤ 496` and cardinality `126` (`main.tex:73-91`).
  - `worked_ticTacToe_branches`, `fig_isomorphic_example`, `fig_result_sets_table`: verification of Figures 4–10 (`main.tex:104-249`).
  - `literalShuffleCodes_eq_of_le_two`, `literalShuffleCodes_counterexample_1_3`, `literalShuffleCodes_counterexample_2_3`, `literalShuffleCodes_counterexample_4_5`, `storageBytes_10_10_note`, `storageBytes_32_32_note`: formalization-note counterexamples and reconciliations.

## Formalization Notes

1. **Subtraction-step mask update in `Algorithm 1` (`main.tex:193`):**
   In Section 2.2 (`main.tex:111, 136`) and in all worked examples (`fig:subtractions_one` at `main.tex:115`, `fig:subtractions_two` at `main.tex:122`, `fig:subtractions_three` at `main.tex:140`, and `fig:isomorphic` at `main.tex:213`), the subtraction amount doubles (`v ← v <<< 1`) on each subtraction step and before descending into `shift`. In the pseudocode listing (`Algorithm 1`, `main.tex:193`), line 193 instead reads `$v \gets (v \ll 1) + 1$`.
   - `Papers.arxiv_1401_1450.literalShuffleCodes_eq_of_le_two` proves that for `b ≤ 2`, the updated `v` after subtraction is never read, so both versions agree (explaining why the `(3, 2)` verification in `fig:isomorphic` does not trigger the discrepancy).
   - For `b ≥ 3`, `Papers.arxiv_1401_1450.literalShuffleCodes_counterexample_1_3` proves that `literalShuffleCodes 1 3 = [7, 14, 13, 10]`, emitting weight-2 code `10` (`¬ ValidCode 1 3 10`) and omitting `11`; `literalShuffleCodes_counterexample_2_3` proves that `literalShuffleCodes 2 3 = [7, 14, 13, 26, 19, 10, 20, 28, 25, 18]`, differing from the paper's `D = [7, 14, 13, 26, 21, 11, 22, 28, 25, 19]` (`main.tex:213`); and `literalShuffleCodes_counterexample_4_5` proves that `literalShuffleCodes 4 5` contains duplicates and invalid bit counts on Tic-Tac-Toe (`(4, 5)`).
   - Replacing `v ← (v <<< 1) + 1` at `main.tex:193` with the prose-faithful update `v ← v <<< 1` (`shuffleCodes`) repairs the algorithm across all `0 < a` and `0 < b`.

2. **Storage magnitude estimates in Section 2.3 (`main.tex:255–256`):**
   The closed-form formula `f(x, y)` (`storageBytes`, `main.tex:256`) divides the word bit-width `2 ^ ⌈log₂(x + y)⌉` by `8` to measure bytes (`wordBytes`). Evaluating `storageBytes` yields `storageBytes 10 10 = 739,024` bytes (`< 5 MB`) and `storageBytes 32 32 = 14,660,993,127,540,724,272` bytes (`< 15 EB`), whereas the prose remarks `"just over 5 Megabytes"` and `"over 100 Exabytes"` (`main.tex:255`) reflect the un-divided bit counts `storageBits 10 10 = 5,912,192` bits and `storageBits 32 32 = 117,287,945,020,325,794,176` bits (`storageBytes_10_10_note`, `storageBytes_32_32_note`).
