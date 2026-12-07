# An Improved Apriori Algorithm for Association Rules (`arXiv:1403.3948`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Improved Apriori Algorithm for Association Rules*
- **Author(s)**: Mohammed Al-Maolegi, Bassam Arkok
- **Copyright**: Copyright © 2014 Mohammed Al-Maolegi, Bassam Arkok (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.3948 (`arXiv:1403.3948v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, algorithms, correctness proofs, transaction-scan complexity guarantees, combinatorial candidate-explosion bounds, and the full 9-transaction worked example (Section 6.3, Tables 1–6) from Mohammed Al-Maolegi and Bassam Arkok, *An Improved Apriori Algorithm for Association Rules* (`arXiv:1403.3948`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Both Original Apriori and the paper's Improved Apriori algorithm (which indexes each frequent 1-itemset with its transaction-ID list `get_Transaction_ID` and counts each candidate `c ∈ C_k` by scanning only the TID list of a minimum-support item in `c`) are instrumented with `Cslib.Algorithms.Lean.TimeM ℕ` to record exact transaction-scan counts alongside their computed frequent itemsets.

**Scope note:** The empirical wall-clock runtime measurements in Section 6.3–6.4 (Figures 2–3 and Tables 7–8, comparing implemented execution times across five synthetic transaction groups `T1`–`T5` and five support thresholds `0.02`–`0.10`) are experimental benchmarks rather than mathematical theorems and are not formalized; all formal mathematical definitions, algorithmic correctness/optimality properties, analytical scan-count monotonicity laws, and exact discrete tables (Tables 1–6) are formalized and proved.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1403_3948.Defs` | `TransactionDB`, TID sets, support counts `σ(X)`, `k`-itemsets, frequent itemsets `L_k`, Apriori downward closure, `AssociationRule`, confidence, and partition rules (`2^n - 2`). |
| `Papers.arxiv_1403_3948.Apriori` | Minimum-support pivot selection (`Get_item_min_sup`), Original and Improved Apriori in `Cslib.Algorithms.Lean.TimeM ℕ`, exactness, completeness, optimality, scan-cost dominance, pruned vs. unpruned equivalence, and Phase 2 strong-rule equivalence. |
| `Papers.arxiv_1403_3948.ScanComplexity` | Per-candidate and level-wise scan savings, relative scan-reduction rate, monotonicity in itemset size `k` and threshold `min_sup`, exact binomial order-statistic formula, and Section 5 candidate-explosion bounds. |
| `Papers.arxiv_1403_3948.WorkedExample` | Exact verification of Section 6.3 (Tables 1–6: `45, 54, 36; sum = 135` vs. `45, 25, 14; sum = 84`, plus pruned `108` vs. `75`), joint non-vacuity witness, and compiling counterexamples for the source notes below. |
| `Papers.arxiv_1403_3948` | Top-level re-export module for all definitions and theorems. |

## Main Formalized Results

| Source reference (`arXiv:1403.3948`) | Lean declaration(s) (under `Papers.arxiv_1403_3948`) |
| :--- | :--- |
| §2: Association rules, confidence, partition-rule count | `AssociationRule`, `TransactionDB.confidence`, `TransactionDB.IsStrongRule`, `partitionRules`, `card_partitionRules`, `TransactionDB.confidence_le_one` |
| §4: Apriori downward closure (anti-monotonicity) | `TransactionDB.isFrequent_of_subset`, `TransactionDB.not_isFrequent_of_superset`, `TransactionDB.supportCount_lt_of_superset` |
| §5: Candidate explosion (`C(10⁴, 2) > 10⁷`, `2^100 - 1` subsets) | `card_two_itemset_candidates_ten_thousand`, `TransactionDB.card_aprioriCandidates_two`, `TransactionDB.card_frequentItemsets_ge_two_pow_sub_one`, `TransactionDB.card_frequentItemsets_ge_of_card_hundred` |
| §6.1 Definitions 1–3: Transactions, support `σ`, `C_k`, `L_k` | `TransactionDB`, `TransactionDB.IsKItemset`, `TransactionDB.supportCount`, `TransactionDB.frequentKItemsets`, `aprioriCandidates`, `unprunedCandidates` |
| §6.1–§6.2 Steps (1)–(10): Minimum-support TID scan exactness & optimality | `TransactionDB.improvedCountWithM_ret_eq_supportCount`, `TransactionDB.improvedCountM_ret_eq_original`, `TransactionDB.improvedCountM_time_le_any_item`, `TransactionDB.improvedCountM_time_le_original`, `TransactionDB.improvedCountM_time_lt_original_iff` |
| §6.1–§6.2 Steps (1)–(10): Full Original vs. Improved Apriori correctness, early termination, scan dominance & Phase 2 rules | `TransactionDB.frequentKItemsets_empty_of_le`, `TransactionDB.improvedAprioriM_ret_eq_originalAprioriM_ret`, `TransactionDB.improvedAprioriM_ret_eq_frequentItemsets`, `TransactionDB.improvedAprioriM_time_le_originalAprioriM_time`, `TransactionDB.improvedUnprunedAprioriM_ret_eq_improvedAprioriM_ret`, `TransactionDB.improvedAprioriM_time_le_improvedUnprunedAprioriM_time`, `TransactionDB.improvedAprioriM_strongRules_eq_groundTruth` |
| §6.3, §6.4, §7: Scan-gap monotonicity in `k` and `min_sup` & order-statistic formula | `TransactionDB.candidateScanSavings_mono`, `TransactionDB.levelAvgScans_powersetCard_succ_le`, `TransactionDB.levelReductionRate_powersetCard_le_succ`, `sum_min_powersetCard_eq_orderStatistic`, `TransactionDB.levelReductionRate_le_one_sub_minSup_div`, `TransactionDB.levelReductionRate_frequentItems_anti_minSup`, `TransactionDB.aprioriM_savings_anti_minSup`, `TransactionDB.unprunedAprioriM_savings_anti_minSup` |
| §6.3 Tables 1–6: 9-transaction worked example & scan counts | `exampleDB`, `exampleDB_table2_table3_itemTidSets`, `exampleDB_table2_table3_supports`, `exampleDB_table3_L1`, `exampleDB_table4_candidates`, `exampleDB_table4_supports`, `exampleDB_table4_minItems_and_scans`, `exampleDB_table4_L2`, `exampleDB_table5_candidates`, `exampleDB_table5_supports`, `exampleDB_table5_minItems_and_scans`, `exampleDB_table5_L3`, `exampleDB_table6_level_scans`, `exampleDB_table6_total_unpruned`, `exampleDB_table6_total_pruned`, `exampleDB_nonvacuity` |

## Formalization Notes

During formalization of `arXiv:1403.3948`, four literal discrepancies and one candidate-generation convention in the source text were clarified and documented with compiling Lean 4 theorems under standard Lean axioms:

1. **Number of partition association rules from an `n`-itemset (§2):** Section 2 lists 6 partition rules for `{I₁, I₂, I₃}` (with a typographical consequent `{I₁, I₃ → I₁}` for `{I₁, I₃ → I₂}`) and writes that the number of rules is `n² - 1`. The exact count of nonempty proper partitions `X → S \ X` (`∅ ⊂ X ⊂ S`) is `2^n - 2` (`Papers.arxiv_1403_3948.card_partitionRules`), which equals `6` at `n = 3` and differs from `n² - 1` for every `n ≥ 2` (`Papers.arxiv_1403_3948.section2_rule_count_formula_ne`: `2^n - 2 ≠ n² - 1` for all `n ≥ 2`, and `6 ≠ 8` at `n = 3`).
2. **Downward-closure wording (§4):** Section 4 writes *"If an itemset is not frequent, any large subset from it is also non-frequent."* The Apriori anti-monotonicity property applies to *supersets* of an infrequent itemset (`Papers.arxiv_1403_3948.TransactionDB.not_isFrequent_of_superset`), whereas proper subsets of an infrequent itemset can be frequent; `Papers.arxiv_1403_3948.subset_of_infrequent_can_be_frequent` witnesses this directly on Table 1 (`{I₁, I₄}` is infrequent with support `1 < 3`, while `{I₁} ⊂ {I₁, I₄}` is frequent with support `6 ≥ 3`).
3. **Per-candidate loop omitted in Section 6.2 pseudocode (§6.2, Steps (4)–(7)):** Section 6.1 and Section 6.3 (Tables 4–5) select the minimum-support pivot item `x` and scan `get_Transaction_ID(x)` separately for each candidate itemset `c ∈ C_k`. In contrast, the pseudocode in Section 6.2 Steps (4)–(7) omits the outer `for each c ∈ C_k` loop and writes `x = Get_item_min_sup(C_k, L₁)`. `Papers.arxiv_1403_3948.section62_global_min_item_unsound` shows on Table 1 that scanning only a single global minimum-support item across `C₂` (`I₄`, with support `3`) undercounts `{I₁, I₂}` as `1` instead of its true support `4`, falsely discarding `{I₁, I₂}`. The per-candidate formulation of Sections 6.1 and 6.3 is formalized and proved exact (`Papers.arxiv_1403_3948.TransactionDB.improvedAprioriM_ret_eq_frequentItemsets`).
4. **Absolute vs. relative scan gap as `k` increases (§6.3, Table 6; §7):** Because `|C_k|` can decrease with `k`, the *absolute* scan gap `origScans - imprScans` need not increase monotonically in `k`—indeed, on Table 6 itself it decreases from `54 - 25 = 29` at `k = 2` to `36 - 14 = 22` at `k = 3`. However, the *per-candidate* saving along chains (`Papers.arxiv_1403_3948.TransactionDB.candidateScanSavings_mono`) and the *relative* scan-reduction rate `1 - imprScans / origScans` on `powersetCard k S` (`Papers.arxiv_1403_3948.TransactionDB.levelReductionRate_powersetCard_le_succ`) are provably monotonically non-decreasing in `k`, increasing strictly from `29/54` to `22/36 = 11/18` on Table 6 (`Papers.arxiv_1403_3948.table6_absolute_gap_decreases_while_relative_increases`).
5. **Unpruned `L₁`-subset candidates in Table 5 vs. Apriori pruning (§6.3, Tables 5–6):** Table 5 evaluates all `C(4, 3) = 4` candidate 3-itemsets from `L₁ = {I₁, I₂, I₃, I₄}`, producing Table 6's `36` vs. `14` scans (`135` vs. `84` total), whereas standard Apriori downward-closure pruning from `L₂` retains only `{I₁, I₂, I₃}` (`9` vs. `5` scans at `k = 3`, `108` vs. `75` total). Both variants are formalized and proved to produce the exact same frequent itemsets (`Papers.arxiv_1403_3948.TransactionDB.improvedUnprunedAprioriM_ret_eq_improvedAprioriM_ret`), with Apriori pruning never increasing scan counts (`Papers.arxiv_1403_3948.TransactionDB.improvedAprioriM_time_le_improvedUnprunedAprioriM_time`).
