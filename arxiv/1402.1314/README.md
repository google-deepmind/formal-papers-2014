# Study the Function of Building Blocks in SHA Family (`arXiv:1402.1314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of A. Arul Lawernce Selvakumar and R. S. Ratastogi, *"Study the function of
building blocks in SHA Family"* (`arXiv:1402.1314`), verified completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Study the function of building blocks in SHA Family*
- **Author(s)**: A. Arul Lawernce Selvakumar, R. S. Ratastogi
- **Copyright**: Copyright © 2014 A. Arul Lawernce Selvakumar, R. S. Ratastogi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.1314 (`arXiv:1402.1314v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_1402_1314` and build on canonical upstream types
from `Mathlib`, `TauCeti` (`TauCeti.LinearCode`, `TauCeti.LinearCode.IsGeneratorMatrix`,
`Set.hammingMinDist`), and `CslibFrontier` (`Cslib.Crypto.SHA2.Word32`,
`Cslib.Crypto.SHA2.SHA256State`, `Cslib.Crypto.SHA2.sha256Constants`, `Cslib.BitString.weight`,
`Cslib.BitString.equivBitVec`).

| Module | Scope (`paper.md`) | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section II: SHA-256 round functions, S-boxes, message expansions, delays, Hamming weight | `ChainingVars`, `maj`, `ch`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`, `expandWords`, `delay`, `delayTrunc`, `addLinearCompress`, `noSboxCompress`, `wordWeight`, `wordsToBits` |
| `AddLinear.lean` | Section III (theory): Table 1 / Eq. (4), Lemma III.A (Lemma 3.1), matrices `A, A⁻¹, E`, Theorem III.B | `table1_step`, `table1_cancels`, `lemma_iii_a`, `blockMatrix_mul_inv`, `blockMatrix_bijective`, `expansionMatrix_mulVec`, `delay8_isAddLinearExpanded_iff`, `theorem_iii_b`, `addLinearCharacteristic_head_eq_zero_iff` |
| `AddLinearKernel.lean` | Section III (`Word32` kernel): exact solution sets of `(6) ∧ (7)` vs. Eq. (9), concrete ADD-linear collisions | `true_kernel_iff`, `true_kernel_card`, `addLinear_collision_exists`, `mismatched_kernel_iff`, `mismatched_kernel_card`, `paper_eq9_fails_eq7`, `no_solution_with_eq9_first_word`, `paper_eq9_characteristic_not_expanded`, `paper_eq9_not_collision` |
| `BooleanVariant.lean` | Section IV: Eq. (10), Table 2, Eq. (11), Table 3, exact bitwise obstructions & positive 9-step witness | `paperEq10_from_eq9`, `paperEq10_wordsWeight`, `table2_ch_probs`, `table2_maj_probs`, `table2_maj_conditions`, `table2_ch_conditions`, `table2_ch_101_counterexample`, `eq11_single_disturbance_cancels`, `table3_matches_paper`, `table3_sum_all`, `table3_sum_from_16`, `eq11_single_disturbance_ch_inconsistent`, `paper_eq10_superposition_impossible_step45`, `real_noSbox_local_collision_eq11` |
| `MessageExpansion.lean` | Sections V--VI: `σ₀, σ₁` weight & non-rotation properties, binary linear code for XOR-linearised SHA-256 | `wordWeight_smallSigma0_le`, `wordWeight_smallSigma1_le`, `singleBit_sigma_weight_comparison`, `sha1Expand_rotateRight`, `xorSha256Expand_not_rotateRight_invariant`, `xorSha256Code_isGeneratorMatrix`, `xorSha256Code_finrank`, `sha256_not_xor_linear` |
| `ExpansionWeights.lean` | Section VI: Table 4 single-bit weights, Table 5 low-weight codeword & 64-step extension, perturbation threshold | `table4_orig_sha1`, `table4_mod_sha1`, `table4_mod_sha256`, `table4_orig_sha256`, `table5_isXorSha256Expanded`, `table5_hammingNorm`, `xorSha256Code40_hammingMinDist_le`, `table5_extended64_low_weight`, `table5_backward_step_nonzero`, `perturbation_weight_threshold` |

## Formalization Notes

During formalization of `arXiv:1402.1314` (`paper.md`), several
statement discrepancies and presentation details were identified and verified with compiling
theorems under standard Lean axioms:

1. **Section III, Equation (9) and solution-space cardinality (`paper.md:148–160`)**:
   - Theorem III.B (`paper.md:118–150`) is completely valid as stated (noting only the minor
     typographical `N = 68` for `64 + 8 = 72` at `paper.md:148`): if `Δ_M` satisfies both
     `A^3[8..15] · Δ_M = 0` (Eq. (6)) and `A⁻¹[8..15] · Δ_M = 0` (Eq. (7)), then `Delay^8(Δ)` is a
     valid 72-word expansion (`delay8_isAddLinearExpanded_iff`), the Equation (8) combination `C` is
     a valid 64-word expansion, and `M + C[:16]` collides with `M` under ADD-linearised SHA-256
     (`theorem_iii_b`).
   - Over `Word32 = BitVec 32`, however, the true linear system `(6) ∧ (7)` has exact solution set
     `{0, trueDisturbance}` of cardinality **2** (`true_kernel_iff`, `true_kernel_card`), rather
     than 16. Using the unique nonzero solution `trueDisturbance`, `addLinear_collision_exists`
     establishes genuine collisions `M + trueCollisionDiff ≠ M` for every initial state, round
     constant schedule, and message block.
   - The explicit vector of Equation (9) (`paperEq9Vector`, with its four OCR-garbled hex entries at
     indices `1, 2, 3, 4` uniquely determined from Equation (10) and the linear recurrence) instead
     generates the order-**16** kernel of the mismatched system `A^3[8..15] · Δ_M = 0 ∧
     A⁻¹[0..7] · Δ_M = 0`, which constrains backward words `W_{-16}..W_{-9}` rather than
     `W_{-8}..W_{-1}` (`mismatched_kernel_iff`, `mismatched_kernel_card`). Consequently,
     `paperEq9Vector` fails Equation (7) (`paper_eq9_fails_eq7`), its Equation (8) characteristic is
     not a valid 64-word expansion (`paper_eq9_characteristic_not_expanded`), and expanding its head
     does not yield an ADD-linear collision (`paper_eq9_not_collision`). Moreover,
     `no_solution_with_eq9_first_word` proves that no vector with first word `0x10000000` satisfies
     `(6) ∧ (7)`.

2. **Section IV, Table 2 condition for `Ch` at `(1, 0, 1)` (`paper.md:183`)**:
   - All fourteen probabilities in Table 2 are exact (`table2_ch_probs`, `table2_maj_probs`,
     `table2_probs_ge_half`). In row `(1, 0, 1)` for `Ch`, `paper.md:183` prints the condition
     `x + y = 0`, which holds at `(x, y, z) = (0, 0, 0)` even though `Ch(1, 0, 1) ⊕ Ch(0, 0, 0) = 0`
     (`table2_ch_101_counterexample`). The exact necessary-and-sufficient condition is
     `x + y + z = 1` (`table2_ch_101_iff`), which preserves the probability `1/2`.

3. **Section IV, Equation (11) and Table 3 heuristic vs. exact bitwise `Ch` (`paper.md:189–217`)**:
   - Under the idealized active-Boolean-outputs-1 step model (`idealBooleanStep`), the single-bit
     correction sequence `{0, 0, 1, 1, 0, 0, 0, 1}` cancels in 9 steps
     (`eq11_single_disturbance_cancels`), and superposing the resulting register-difference patterns
     over `paperEq10MSBs` matches all 64 rows of Table 3 (`table3_matches_paper`) with sums `84`
     over steps `0..63` (`table3_sum_all`) and `64` over steps `16..63` (`table3_sum_from_16`). For
     the valid kernel vector `trueDisturbanceMSBs`, the corresponding Table 3 sums are `88` and
     `63` (`table3_trueDisturbance_sums`).
   - Three formal obstructions separate this independent-step heuristic from an actual collision
     characteristic for the S-box-free SHA-256 compression function:
     (a) `paper_eq10_booleanCharacteristic_not_expanded`: the Equation (11) combination built from
     Equation (10) is not a valid 64-word expansion (failing at step `17`), whereas the same
     combination built from `trueDisturbance` is a valid expansion
     (`trueDisturbance_booleanCharacteristic_isExpanded`);
     (b) `eq11_single_disturbance_ch_inconsistent`: because consecutive `Ch` calls share chaining
     registers `(E_s, F_s, G_s) = (e_s, e_{s-1}, e_{s-2})`, no bit trajectory simultaneously
     satisfies steps `i + 2`, `i + 4`, and `i + 5` of the all-active single-disturbance `Ch` trail
     (note that alternative non-all-active internal trails with the same Equation (11) message
     difference do admit concrete 9-step local collisions on `noSboxStep`, witnessed by
     `real_noSbox_local_collision_eq11`);
     (c) `paper_eq10_superposition_impossible_step45`: at steps `45` and `49`,
     `(ΔE, ΔF, ΔG) = (0, 1, 1)` deterministically forces `ΔCh = 1`, whereas linear superposition of
     the single-disturbance `Ch` outputs requires `ΔCh = 0`.

4. **Section VI, Table 5 formatting and empirical plots (`paper.md:253–288`)**:
   - The 40 hexadecimal words of Table 5 satisfy the standard XOR-linearised SHA-256 message
     expansion when read column-major with MSB-first (bit-reversed) 32-bit word orientation
     (`table5Words`), yielding a nonzero codeword of `xorSha256Code 40` of exact Hamming weight
     `26 < 110` (`table5_isXorSha256Expanded`, `table5_hammingNorm`,
     `xorSha256Code40_hammingMinDist_le`) whose 64-step extension has weight `362 < 467`
     (`table5_extended64_low_weight`) and whose backward word `W_{-1} = 0x33002800` is nonzero
     (`table5_backward_step_nonzero`).
   - The 42-step codeword of weight `35` (extending to weight `356` at 64 steps) and Figure 2's
     empirical search curve (`paper.md:253–267`) are not printed explicitly in the source text and
     are represented here via the verified explicit codeword of Table 5 and its 64-step extension.
