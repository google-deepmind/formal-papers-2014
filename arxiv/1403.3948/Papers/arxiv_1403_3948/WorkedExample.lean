module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Maolegi, Bassam Arkok, "An
   Improved Apriori Algorithm for Association Rules", arXiv:1403.3948,
   https://arxiv.org/abs/1403.3948. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_3948.ScanComplexity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Example (Section 6.3, Tables 1–6), Non-Vacuity Witnesses, and Formalization Notes

This module formally verifies the complete 9-transaction worked example in Section 6.3
(Tables 1–6) of Mohammed Al-Maolegi and Bassam Arkok, *An Improved Apriori Algorithm for
Association Rules* (`arXiv:1403.3948`), proves joint non-vacuity of the main definitions and
theorems on this concrete database, and establishes compiling counterexamples for the literal
source discrepancies documented in `Papers/arxiv_1403_3948/README.md` (`## Formalization Notes`),
all under standard Lean axioms.

## Main definitions

- `exampleTxn` and `exampleDB`: The 9-transaction, 5-item database from Section 6.3, Table 1
  (`T₁, ..., T₉` indexed by `Fin 9`, items `I₁, ..., I₅` indexed by `Fin 5`).
- `exampleC2`, `exampleC3Unpruned`, `exampleC3Pruned`: The candidate 2-itemsets (Table 4),
  unpruned candidate 3-itemsets (Table 5), and Apriori-pruned candidate 3-itemsets.

## Main results

- `exampleDB_table2_table3_itemTidSets`, `exampleDB_table2_table3_supports`,
  `exampleDB_table3_frequentItems`, `exampleDB_table3_L1`: Exact verification of Tables 2 and 3.
- `exampleDB_table4_supports`, `exampleDB_table4_minItems_and_scans`, `exampleDB_table4_L2`:
  Exact verification of Table 4.
- `exampleDB_table5_supports`, `exampleDB_table5_minItems_and_scans`, `exampleDB_table5_L3`,
  `exampleDB_table5_candidates`: Exact verification of Table 5 and comparison with Apriori
  pruning.
- `exampleDB_table6_level_scans`, `exampleDB_table6_total_unpruned`,
  `exampleDB_table6_total_pruned`: Exact verification of Table 6 (`45, 54, 36; sum = 135` vs.
  `45, 25, 14; sum = 84`, and `108` vs. `75` with Apriori pruning).
- `exampleDB_nonvacuity`: Unconditional intended-domain joint non-vacuity witness.
- `section2_rule_count_formula_ne`, `subset_of_infrequent_can_be_frequent`,
  `section62_global_min_item_unsound`, `table6_absolute_gap_decreases_while_relative_increases`:
  Compiling counterexamples for the four literal source discrepancies noted in `README.md`.
-/

public section

namespace Papers.arxiv_1403_3948

open Cslib.Algorithms.Lean

/-! ### Section 6.3, Table 1: The 9-transaction database -/

/-- Transaction contents from Section 6.3, Table 1 of `arXiv:1403.3948`, encoding
`T₁, ..., T₉` as `0, ..., 8 : Fin 9` and `I₁, ..., I₅` as `0, ..., 4 : Fin 5`.
Note that `T₂` (`1`) and `T₃` (`2`) both equal `{I₂, I₄}` (`{1, 3}`). -/
public def exampleTxn : Fin 9 → Finset (Fin 5)
  | 0 => {0, 1, 4}
  | 1 => {1, 3}
  | 2 => {1, 3}
  | 3 => {0, 1, 3}
  | 4 => {0, 2}
  | 5 => {1, 2}
  | 6 => {0, 2}
  | 7 => {0, 1, 2, 4}
  | 8 => {0, 1, 2}

/-- The worked-example transaction database `D` from Section 6.3, Table 1 (`|T| = 9`, `|I| = 5`,
minimum support threshold `3`). -/
public def exampleDB : TransactionDB (Fin 9) (Fin 5) where
  items := Finset.univ
  tids := Finset.univ
  txn := exampleTxn
  txn_subset := fun _ _ ↦ Finset.subset_univ _

/-- Candidate 2-itemsets `C₂` from Table 4 (all 6 pairs from `{I₁, I₂, I₃, I₄}`). -/
public def exampleC2 : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}

/-- Unpruned candidate 3-itemsets `C₃` evaluated in Table 5 (all 4 triples from
`{I₁, I₂, I₃, I₄}`). -/
public def exampleC3Unpruned : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

/-- Apriori-pruned candidate 3-itemsets from `L₂`: only `{I₁, I₂, I₃}` survives downward-closure
pruning because `{I₁, I₄}` and `{I₃, I₄}` are infrequent. -/
public def exampleC3Pruned : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}}

/-- Helper reducing `Finset (Fin 5)` extensionality to membership in `Finset.univ.powerset` so
concrete set-family equalities close via `decide`. -/
private theorem finset_fin5_family_ext {A B : Finset (Finset (Fin 5))}
    (h : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset, c ∈ A ↔ c ∈ B) : A = B := by
  ext c
  exact h c (Finset.mem_powerset.mpr (Finset.subset_univ c))

/-- Helper evaluating `exampleDB.itemTidSet i` concretely. -/
private theorem exampleDB_itemTidSet_eq (i : Fin 5) :
    exampleDB.itemTidSet i = Finset.univ.filter (fun t : Fin 9 ↦ i ∈ exampleTxn t) := by
  rw [exampleDB.itemTidSet_eq_filter]
  rfl

/-- Helper evaluating `exampleDB.tidSet X` concretely. -/
private theorem exampleDB_tidSet_eq (X : Finset (Fin 5)) :
    exampleDB.tidSet X = Finset.univ.filter (fun t : Fin 9 ↦ X ⊆ exampleTxn t) := by
  rw [exampleDB.tidSet_eq_filter]
  rfl

/-- Helper evaluating `exampleDB.itemSupport i` concretely. -/
private theorem exampleDB_itemSupport_eq (i : Fin 5) :
    exampleDB.itemSupport i = (Finset.univ.filter (fun t : Fin 9 ↦ i ∈ exampleTxn t)).card := by
  rw [exampleDB.itemSupport_eq_card_itemTidSet, exampleDB_itemTidSet_eq]

/-- Helper evaluating `exampleDB.supportCount X` concretely. -/
private theorem exampleDB_supportCount_eq (X : Finset (Fin 5)) :
    exampleDB.supportCount X = (Finset.univ.filter (fun t : Fin 9 ↦ X ⊆ exampleTxn t)).card := by
  rw [exampleDB.supportCount_eq_card_tidSet, exampleDB_tidSet_eq]

/-- Helper computing `exampleDB.candidateMinSupport c` for concrete nonempty subsets `c`. -/
private theorem exampleDB_candidateMinSupport_eq {c : Finset (Fin 5)} (hc : c.Nonempty) :
    exampleDB.candidateMinSupport c =
      c.inf' hc (fun i ↦ (Finset.univ.filter (fun t : Fin 9 ↦ i ∈ exampleTxn t)).card) := by
  rw [exampleDB.candidateMinSupport_of_nonempty hc, exampleDB.minSupportCount_eq_inf']
  refine Finset.inf'_congr hc rfl (fun i _ ↦ exampleDB_itemSupport_eq i)

/-- Helper proving `exampleDB.minSupportItemLinear c hc = x` via `decide` on the strict-minimum
condition. -/
private theorem exampleDB_minSupportItemLinear_of_decide {c : Finset (Fin 5)} (hc : c.Nonempty)
    {x : Fin 5} (hx : x ∈ c)
    (hstrict : ∀ y ∈ c, y ≠ x →
      (Finset.univ.filter (fun t : Fin 9 ↦ x ∈ exampleTxn t)).card <
        (Finset.univ.filter (fun t : Fin 9 ↦ y ∈ exampleTxn t)).card) :
    exampleDB.minSupportItemLinear c hc = x := by
  refine exampleDB.minSupportItemLinear_eq_of_strict_min hc hx (fun y hy hne ↦ ?_)
  rw [exampleDB_itemSupport_eq, exampleDB_itemSupport_eq]
  exact hstrict y hy hne

/-! ### Tables 2 & 3: Candidate and frequent 1-itemsets -/

/-- Exact verification of the `T_IDs` column in Table 3 (`arXiv:1403.3948`, Section 6.3). -/
public theorem exampleDB_table2_table3_itemTidSets :
    exampleDB.itemTidSet 0 = {0, 3, 4, 6, 7, 8} ∧
    exampleDB.itemTidSet 1 = {0, 1, 2, 3, 5, 7, 8} ∧
    exampleDB.itemTidSet 2 = {4, 5, 6, 7, 8} ∧
    exampleDB.itemTidSet 3 = {1, 2, 3} ∧
    exampleDB.itemTidSet 4 = {0, 7} := by
  simp only [exampleDB_itemTidSet_eq]
  decide

/-- Exact verification of the 1-itemset support counts in Tables 2 and 3:
`σ(I₁) = 6`, `σ(I₂) = 7`, `σ(I₃) = 5`, `σ(I₄) = 3`, `σ(I₅) = 2`. -/
public theorem exampleDB_table2_table3_supports :
    exampleDB.itemSupport 0 = 6 ∧
    exampleDB.itemSupport 1 = 7 ∧
    exampleDB.itemSupport 2 = 5 ∧
    exampleDB.itemSupport 3 = 3 ∧
    exampleDB.itemSupport 4 = 2 := by
  simp only [exampleDB_itemSupport_eq]
  decide

/-- Exact verification of frequent items at `min_sup = 3` (Table 3: `I₁, I₂, I₃, I₄` retained;
`I₅` deleted). -/
public theorem exampleDB_table3_frequentItems :
    exampleDB.frequentItems 3 = {0, 1, 2, 3} := by
  rw [exampleDB.frequentItems_eq_filter]
  have h : (Finset.univ : Finset (Fin 5)).filter (fun i ↦ 3 ≤ exampleDB.itemSupport i) =
      (Finset.univ : Finset (Fin 5)).filter
        (fun i ↦ 3 ≤ (Finset.univ.filter (fun t : Fin 9 ↦ i ∈ exampleTxn t)).card) := by
    refine Finset.filter_congr (fun i _ ↦ ?_)
    rw [exampleDB_itemSupport_eq]
  change (Finset.univ : Finset (Fin 5)).filter (fun i ↦ 3 ≤ exampleDB.itemSupport i) = _
  rw [h]
  decide

/-- Exact verification of `L₁ = {{I₁}, {I₂}, {I₃}, {I₄}}` (Table 3). -/
public theorem exampleDB_table3_L1 :
    exampleDB.frequentKItemsets 3 1 = {{0}, {1}, {2}, {3}} := by
  rw [exampleDB.frequentKItemsets_one_eq_image_frequentItems, exampleDB_table3_frequentItems]
  decide

/-! ### Table 4: Candidate and frequent 2-itemsets -/

/-- Both Apriori candidate generation and unpruned `L₁`-pairs produce the exact 6 candidates in
Table 4 (`exampleC2`). -/
public theorem exampleDB_table4_candidates :
    unprunedCandidates (exampleDB.frequentItems 3) 2 = exampleC2 ∧
    aprioriCandidates (exampleDB.frequentKItemsets 3 1) 2 = exampleC2 := by
  have h1 : unprunedCandidates (exampleDB.frequentItems 3) 2 = exampleC2 := by
    rw [unprunedCandidates_eq, exampleDB_table3_frequentItems]
    decide
  refine ⟨h1, finset_fin5_family_ext ?_⟩
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      (c ⊆ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 5))).biUnion id ∧
        c.card = 2 ∧ c.powersetCard (2 - 1) ⊆ {{0}, {1}, {2}, {3}}) ↔ c ∈ exampleC2 := by
    decide
  intro c hc
  rw [mem_aprioriCandidates, exampleDB_table3_L1]
  exact hdec c hc

/-- Exact verification of Table 4 support counts:
`σ({I₁,I₂}) = 4`, `σ({I₁,I₃}) = 4`, `σ({I₁,I₄}) = 1`, `σ({I₂,I₃}) = 3`, `σ({I₂,I₄}) = 3`,
`σ({I₃,I₄}) = 0`. -/
public theorem exampleDB_table4_supports :
    exampleDB.supportCount {0, 1} = 4 ∧
    exampleDB.supportCount {0, 2} = 4 ∧
    exampleDB.supportCount {0, 3} = 1 ∧
    exampleDB.supportCount {1, 2} = 3 ∧
    exampleDB.supportCount {1, 3} = 3 ∧
    exampleDB.supportCount {2, 3} = 0 := by
  simp only [exampleDB_supportCount_eq]
  decide

/-- Exact verification of Table 4 minimum-support pivot items (`Min` column) and per-candidate
scan counts (`|Found in|` column):
`({I₁,I₂} ↦ I₁, 6)`, `({I₁,I₃} ↦ I₃, 5)`, `({I₁,I₄} ↦ I₄, 3)`, `({I₂,I₃} ↦ I₃, 5)`,
`({I₂,I₄} ↦ I₄, 3)`, `({I₃,I₄} ↦ I₄, 3)`. -/
public theorem exampleDB_table4_minItems_and_scans :
    exampleDB.minSupportItemLinear {0, 1} (by decide) = 0 ∧
    exampleDB.minSupportItemLinear {0, 2} (by decide) = 2 ∧
    exampleDB.minSupportItemLinear {0, 3} (by decide) = 3 ∧
    exampleDB.minSupportItemLinear {1, 2} (by decide) = 2 ∧
    exampleDB.minSupportItemLinear {1, 3} (by decide) = 3 ∧
    exampleDB.minSupportItemLinear {2, 3} (by decide) = 3 ∧
    exampleDB.candidateMinSupport {0, 1} = 6 ∧
    exampleDB.candidateMinSupport {0, 2} = 5 ∧
    exampleDB.candidateMinSupport {0, 3} = 3 ∧
    exampleDB.candidateMinSupport {1, 2} = 5 ∧
    exampleDB.candidateMinSupport {1, 3} = 3 ∧
    exampleDB.candidateMinSupport {2, 3} = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide

/-- Exact verification of `L₂ = {{I₁,I₂}, {I₁,I₃}, {I₂,I₃}, {I₂,I₄}}` (Table 4). -/
public theorem exampleDB_table4_L2 :
    exampleDB.frequentKItemsets 3 2 = {{0, 1}, {0, 2}, {1, 2}, {1, 3}} := by
  refine finset_fin5_family_ext ?_
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      (c ⊆ Finset.univ ∧ c.card = 2 ∧
        3 ≤ (Finset.univ.filter (fun t : Fin 9 ↦ c ⊆ exampleTxn t)).card) ↔
        c ∈ ({{0, 1}, {0, 2}, {1, 2}, {1, 3}} : Finset (Finset (Fin 5))) := by
    decide
  intro c hc
  rw [TransactionDB.mem_frequentKItemsets, exampleDB_supportCount_eq]
  exact hdec c hc

/-! ### Table 5: Candidate and frequent 3-itemsets -/

/-- Exact verification of the unpruned candidate 3-itemsets in Table 5 (`exampleC3Unpruned`, 4
triples) versus Apriori-pruned candidate 3-itemsets (`exampleC3Pruned`, 1 triple `{I₁,I₂,I₃}`). -/
public theorem exampleDB_table5_candidates :
    unprunedCandidates (exampleDB.frequentItems 3) 3 = exampleC3Unpruned ∧
    aprioriCandidates (exampleDB.frequentKItemsets 3 2) 3 = exampleC3Pruned := by
  have h1 : unprunedCandidates (exampleDB.frequentItems 3) 3 = exampleC3Unpruned := by
    rw [unprunedCandidates_eq, exampleDB_table3_frequentItems]
    decide
  refine ⟨h1, finset_fin5_family_ext ?_⟩
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      (c ⊆ ({{0, 1}, {0, 2}, {1, 2}, {1, 3}} : Finset (Finset (Fin 5))).biUnion id ∧
        c.card = 3 ∧
        c.powersetCard (3 - 1) ⊆ {{0, 1}, {0, 2}, {1, 2}, {1, 3}}) ↔
        c ∈ exampleC3Pruned := by
    decide
  intro c hc
  rw [mem_aprioriCandidates, exampleDB_table4_L2]
  exact hdec c hc

/-- Exact verification of Table 5 support counts:
`σ({I₁,I₂,I₃}) = 2`, `σ({I₁,I₂,I₄}) = 1`, `σ({I₁,I₃,I₄}) = 0`, `σ({I₂,I₃,I₄}) = 0`. -/
public theorem exampleDB_table5_supports :
    exampleDB.supportCount {0, 1, 2} = 2 ∧
    exampleDB.supportCount {0, 1, 3} = 1 ∧
    exampleDB.supportCount {0, 2, 3} = 0 ∧
    exampleDB.supportCount {1, 2, 3} = 0 := by
  simp only [exampleDB_supportCount_eq]
  decide

/-- Exact verification of Table 5 minimum-support pivot items (`Min` column) and per-candidate
scan counts (`|Found in|` column):
`({I₁,I₂,I₃} ↦ I₃, 5)`, `({I₁,I₂,I₄} ↦ I₄, 3)`, `({I₁,I₃,I₄} ↦ I₄, 3)`,
`({I₂,I₃,I₄} ↦ I₄, 3)`. -/
public theorem exampleDB_table5_minItems_and_scans :
    exampleDB.minSupportItemLinear {0, 1, 2} (by decide) = 2 ∧
    exampleDB.minSupportItemLinear {0, 1, 3} (by decide) = 3 ∧
    exampleDB.minSupportItemLinear {0, 2, 3} (by decide) = 3 ∧
    exampleDB.minSupportItemLinear {1, 2, 3} (by decide) = 3 ∧
    exampleDB.candidateMinSupport {0, 1, 2} = 5 ∧
    exampleDB.candidateMinSupport {0, 1, 3} = 3 ∧
    exampleDB.candidateMinSupport {0, 2, 3} = 3 ∧
    exampleDB.candidateMinSupport {1, 2, 3} = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · exact exampleDB_minSupportItemLinear_of_decide (by decide) (by decide) (by decide)
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide
  · rw [exampleDB_candidateMinSupport_eq (by decide)]; decide

/-- Exact verification of `L₃ = ∅` (Table 5: all 4 candidates deleted). -/
public theorem exampleDB_table5_L3 :
    exampleDB.frequentKItemsets 3 3 = ∅ := by
  refine finset_fin5_family_ext ?_
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      (c ⊆ Finset.univ ∧ c.card = 3 ∧
        3 ≤ (Finset.univ.filter (fun t : Fin 9 ↦ c ⊆ exampleTxn t)).card) ↔
        c ∈ (∅ : Finset (Finset (Fin 5))) := by
    decide
  intro c hc
  rw [TransactionDB.mem_frequentKItemsets, exampleDB_supportCount_eq]
  exact hdec c hc

/-- Exact full frequent-itemset output for Table 1 at `min_sup = 3`: the 8 frequent itemsets
`L₁ ∪ L₂`. -/
public theorem exampleDB_frequentItemsets :
    exampleDB.frequentItemsets 3 =
      {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}} := by
  rw [exampleDB.frequentItemsets_eq_biUnion_frequentKItemsets]
  have hIcc : Finset.Icc 1 exampleDB.items.card = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  have h4 : exampleDB.frequentKItemsets 3 4 = ∅ :=
    exampleDB.frequentKItemsets_empty_of_le (by omega) exampleDB_table5_L3
  have h5 : exampleDB.frequentKItemsets 3 5 = ∅ :=
    exampleDB.frequentKItemsets_empty_of_le (by omega) exampleDB_table5_L3
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, exampleDB_table3_L1,
    exampleDB_table4_L2, exampleDB_table5_L3, h4, h5]
  decide

/-! ### Table 6: Exact transaction-scan counts -/

/-- Exact level-by-level scan counts matching Table 6 of `arXiv:1403.3948`:
- 1-itemsets: `45` (Original) vs. `45` (Improved),
- 2-itemsets: `54` (Original) vs. `25` (Improved),
- 3-itemsets (Table 5 unpruned): `36` (Original) vs. `14` (Improved),
- 3-itemsets (Apriori-pruned): `9` (Original) vs. `5` (Improved). -/
public theorem exampleDB_table6_level_scans :
    (exampleDB.level1M 3).time = 45 ∧
    (exampleDB.originalLevelM 3 exampleC2).time = 54 ∧
    (exampleDB.improvedLevelM 3 exampleC2).time = 25 ∧
    (exampleDB.originalLevelM 3 exampleC3Unpruned).time = 36 ∧
    (exampleDB.improvedLevelM 3 exampleC3Unpruned).time = 14 ∧
    (exampleDB.originalLevelM 3 exampleC3Pruned).time = 9 ∧
    (exampleDB.improvedLevelM 3 exampleC3Pruned).time = 5 := by
  obtain ⟨_, _, _, _, _, _, hs01, hs02, hs03, hs12, hs13, hs23⟩ :=
    exampleDB_table4_minItems_and_scans
  obtain ⟨_, _, _, _, hs012, hs013, hs023, hs123⟩ := exampleDB_table5_minItems_and_scans
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleDB.level1M_time]; decide
  · rw [exampleDB.originalLevelM_time]; decide
  · rw [exampleDB.improvedLevelM_time]
    have hsum : ∑ c ∈ exampleC2, exampleDB.candidateMinSupport c =
        exampleDB.candidateMinSupport {0, 1} + exampleDB.candidateMinSupport {0, 2} +
        exampleDB.candidateMinSupport {0, 3} + exampleDB.candidateMinSupport {1, 2} +
        exampleDB.candidateMinSupport {1, 3} + exampleDB.candidateMinSupport {2, 3} := by
      rw [exampleC2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    rw [hsum, hs01, hs02, hs03, hs12, hs13, hs23]
  · rw [exampleDB.originalLevelM_time]; decide
  · rw [exampleDB.improvedLevelM_time]
    have hsum : ∑ c ∈ exampleC3Unpruned, exampleDB.candidateMinSupport c =
        exampleDB.candidateMinSupport {0, 1, 2} + exampleDB.candidateMinSupport {0, 1, 3} +
        exampleDB.candidateMinSupport {0, 2, 3} + exampleDB.candidateMinSupport {1, 2, 3} := by
      rw [exampleC3Unpruned, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    rw [hsum, hs012, hs013, hs023, hs123]
  · rw [exampleDB.originalLevelM_time]; decide
  · rw [exampleDB.improvedLevelM_time, exampleC3Pruned, Finset.sum_singleton, hs012]

/-- Helper proving level-2 filtering of `exampleC2` produces `L₂`. -/
private theorem exampleDB_originalLevelM_C2_ret :
    (exampleDB.originalLevelM 3 exampleC2).ret = exampleDB.frequentKItemsets 3 2 := by
  rw [exampleDB.originalLevelM_ret, exampleDB_table4_L2]
  refine finset_fin5_family_ext ?_
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      (c ∈ exampleC2 ∧ 3 ≤ (Finset.univ.filter (fun t : Fin 9 ↦ c ⊆ exampleTxn t)).card) ↔
        c ∈ ({{0, 1}, {0, 2}, {1, 2}, {1, 3}} : Finset (Finset (Fin 5))) := by
    decide
  intro c hc
  rw [Finset.mem_filter, exampleDB_supportCount_eq]
  exact hdec c hc

/-- Helper proving level-3 filtering of a subset `C ⊆ exampleC3Unpruned` produces `∅`. -/
private theorem exampleDB_originalLevelM_C3_ret_empty {C : Finset (Finset (Fin 5))}
    (hC : C ⊆ exampleC3Unpruned) :
    (exampleDB.originalLevelM 3 C).ret = ∅ := by
  rw [exampleDB.originalLevelM_ret]
  refine finset_fin5_family_ext ?_
  have hdec : ∀ c ∈ (Finset.univ : Finset (Fin 5)).powerset,
      c ∈ exampleC3Unpruned →
        (Finset.univ.filter (fun t : Fin 9 ↦ c ⊆ exampleTxn t)).card < 3 := by
    decide
  intro c hc
  rw [Finset.mem_filter, exampleDB_supportCount_eq]
  simp only [Finset.notMem_empty, iff_false, not_and, not_le]
  intro hcC
  exact hdec c hc (hC hcC)

/-- Exact verification of the `sum` row of Table 6 (`arXiv:1403.3948`, Section 6.3):
Original Apriori (unpruned Table 5 candidates) scans `45 + 54 + 36 = 135` transactions, while
Improved Apriori scans `45 + 25 + 14 = 84` transactions. -/
public theorem exampleDB_table6_total_unpruned :
    (exampleDB.originalUnprunedAprioriM 3).time = 135 ∧
    (exampleDB.improvedUnprunedAprioriM 3).time = 84 := by
  obtain ⟨_, h2o, h2i, h3o, h3i, _, _⟩ := exampleDB_table6_level_scans
  have hitems : exampleDB.items.card = 5 := by decide
  have htids : exampleDB.tids.card = 9 := by decide
  have hL1ne : exampleDB.frequentKItemsets 3 1 ≠ ∅ := by
    rw [exampleDB_table3_L1]; decide
  have hL2ne : exampleDB.frequentKItemsets 3 2 ≠ ∅ := by
    rw [exampleDB_table4_L2]; decide
  have hret2 := exampleDB_originalLevelM_C2_ret
  have hret3 := exampleDB_originalLevelM_C3_ret_empty (Finset.Subset.refl exampleC3Unpruned)
  have hc2 := exampleDB_table4_candidates.1
  have hc3 := exampleDB_table5_candidates.1
  constructor
  · rw [exampleDB.originalUnprunedAprioriM_time_eq, hitems, htids]
    rw [exampleDB.originalAprioriLoopM_succ_time_of_ne_empty _ _ 2 4 hL1ne]
    rw [hc2, h2o, hret2]
    rw [exampleDB.originalAprioriLoopM_succ_time_of_ne_empty _ _ 3 3 hL2ne]
    rw [hc3, h3o, hret3, exampleDB.originalAprioriLoopM_empty_time]
  · rw [exampleDB.improvedUnprunedAprioriM_time_eq, hitems, htids]
    rw [exampleDB.improvedAprioriLoopM_succ_time_of_ne_empty _ _ 2 4 hL1ne]
    rw [hc2, h2i, exampleDB.improvedLevelM_ret_eq_originalLevelM_ret, hret2]
    rw [exampleDB.improvedAprioriLoopM_succ_time_of_ne_empty _ _ 3 3 hL2ne]
    rw [hc3, h3i, exampleDB.improvedLevelM_ret_eq_originalLevelM_ret, hret3,
      exampleDB.improvedAprioriLoopM_empty_time]

/-- Exact total scan counts on Table 1 with Apriori downward-closure pruning at level 3:
Original Apriori scans `45 + 54 + 9 = 108` transactions, while Improved Apriori scans
`45 + 25 + 5 = 75` transactions. -/
public theorem exampleDB_table6_total_pruned :
    (exampleDB.originalAprioriM 3).time = 108 ∧
    (exampleDB.improvedAprioriM 3).time = 75 := by
  obtain ⟨_, h2o, h2i, _, _, h3o, h3i⟩ := exampleDB_table6_level_scans
  have hitems : exampleDB.items.card = 5 := by decide
  have htids : exampleDB.tids.card = 9 := by decide
  have hL1ne : exampleDB.frequentKItemsets 3 1 ≠ ∅ := by
    rw [exampleDB_table3_L1]; decide
  have hL2ne : exampleDB.frequentKItemsets 3 2 ≠ ∅ := by
    rw [exampleDB_table4_L2]; decide
  have hret2 := exampleDB_originalLevelM_C2_ret
  have hret3 := exampleDB_originalLevelM_C3_ret_empty
    (by decide : exampleC3Pruned ⊆ exampleC3Unpruned)
  have hc2 := exampleDB_table4_candidates.2
  have hc3 := exampleDB_table5_candidates.2
  constructor
  · rw [exampleDB.originalAprioriM_time_eq, hitems, htids]
    rw [exampleDB.originalAprioriLoopM_succ_time_of_ne_empty _ _ 2 4 hL1ne]
    rw [hc2, h2o, hret2]
    rw [exampleDB.originalAprioriLoopM_succ_time_of_ne_empty _ _ 3 3 hL2ne]
    rw [hc3, h3o, hret3, exampleDB.originalAprioriLoopM_empty_time]
  · rw [exampleDB.improvedAprioriM_time_eq, hitems, htids]
    rw [exampleDB.improvedAprioriLoopM_succ_time_of_ne_empty _ _ 2 4 hL1ne]
    rw [hc2, h2i, exampleDB.improvedLevelM_ret_eq_originalLevelM_ret, hret2]
    rw [exampleDB.improvedAprioriLoopM_succ_time_of_ne_empty _ _ 3 3 hL2ne]
    rw [hc3, h3i, exampleDB.improvedLevelM_ret_eq_originalLevelM_ret, hret3,
      exampleDB.improvedAprioriLoopM_empty_time]

/-! ### Joint non-vacuity witness on intended-domain objects -/

/-- **Unconditional Joint Non-Vacuity Witness**: `exampleDB` is a concrete non-degenerate
transaction database (`|T| = 9` with distinct transactions `T₂ ≠ T₃` sharing the same itemset
`{I₂, I₄}`, `|I| = 5`, nontrivial frequent and infrequent itemsets) witnessing:
1. A strong association rule `I₄ → I₂` with support `3` and confidence `1` (`100%`),
2. Exact equality of Improved and Original Apriori outputs with `exampleDB.frequentItemsets 3`,
3. Strict total transaction-scan reduction (`84 < 135` unpruned and `75 < 108` pruned). -/
public theorem exampleDB_nonvacuity :
    exampleDB.tids.card = 9 ∧
    exampleDB.items.card = 5 ∧
    exampleDB.txn 1 = exampleDB.txn 2 ∧
    (∃ r : AssociationRule (Fin 5),
      exampleDB.IsStrongRule 3 1 r ∧ exampleDB.ruleSupport r = 3 ∧
        exampleDB.confidence r = 1) ∧
    (exampleDB.improvedAprioriM 3).ret = exampleDB.frequentItemsets 3 ∧
    (exampleDB.improvedUnprunedAprioriM 3).time < (exampleDB.originalUnprunedAprioriM 3).time ∧
    (exampleDB.improvedAprioriM 3).time < (exampleDB.originalAprioriM 3).time := by
  have hunp := exampleDB_table6_total_unpruned
  have hpr := exampleDB_table6_total_pruned
  have h13 : exampleDB.supportCount ({3} ∪ {1}) = 3 := by
    rw [show ({3} : Finset (Fin 5)) ∪ {1} = {1, 3} by decide]
    exact exampleDB_table4_supports.2.2.2.2.1
  have h3 : exampleDB.supportCount {3} = 3 := by
    rw [← exampleDB.itemSupport_eq_supportCount_singleton]
    exact exampleDB_table2_table3_supports.2.2.2.1
  refine ⟨by decide, by decide, rfl, ?_, exampleDB.improvedAprioriM_ret_eq_frequentItemsets 3,
    by omega, by omega⟩
  refine ⟨⟨{3}, {1}, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rw [TransactionDB.isStrongRule_iff, TransactionDB.isFrequent_iff,
      TransactionDB.confidence_eq]
    dsimp only
    rw [h13, h3]
    exact ⟨⟨Finset.subset_univ _, le_rfl⟩, by omega, by norm_num⟩
  · rw [TransactionDB.ruleSupport_eq]
    dsimp only
    exact h13
  · rw [TransactionDB.confidence_eq]
    dsimp only
    rw [h13, h3]
    norm_num

/-! ### Formalization-note counterexamples (discrepancies in `arXiv:1403.3948`) -/

/-- Auxiliary exponential-vs-quadratic bound: `n² + 1 < 2^n` for all `n ≥ 5`. -/
private theorem sq_add_one_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n ^ 2 + 1 < 2 ^ n
  | 5, _ => by norm_num
  | n + 1, hn => by
    by_cases h5 : 5 ≤ n
    · have ih := sq_add_one_lt_two_pow n h5
      have hquad : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by nlinarith
      omega
    · have hn4 : n = 4 := by omega
      subst hn4
      norm_num

/-- **Formalization Note 1 (Section 2, line 25 of `arXiv:1403.3948`)**:
Section 2 states that an `n`-itemset yields `n² - 1` partition association rules (listing 6 rules
for the 3-itemset `{I₁, I₂, I₃}`). The exact number of partition rules `X → S \ X`
(`∅ ⊂ X ⊂ S`) is `2^n - 2` (`card_partitionRules`), which disagrees with `n² - 1` for every
`n ≥ 2` (in particular, `2³ - 2 = 6 ≠ 8 = 3² - 1`). -/
public theorem section2_rule_count_formula_ne :
    (∀ n : ℕ, 2 ≤ n → 2 ^ n - 2 ≠ n ^ 2 - 1) ∧
    (partitionRules ({0, 1, 2} : Finset (Fin 5))).card = 6 ∧
    3 ^ 2 - 1 = 8 := by
  refine ⟨fun n hn ↦ ?_, ?_, by norm_num⟩
  · by_cases h5 : 5 ≤ n
    · have hlt := sq_add_one_lt_two_pow n h5
      have hsq : 1 ≤ n ^ 2 := by nlinarith
      omega
    · obtain rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 := by omega
      · norm_num
      · norm_num
      · norm_num
  · rw [card_partitionRules (by decide)]
    decide

/-- **Formalization Note 2 (Section 4, line 39 of `arXiv:1403.3948`)**:
Section 4 writes "If an itemset is not frequent, any large subset from it is also non-frequent."
Mathematically, downward closure (`TransactionDB.not_isFrequent_of_superset`) applies to
*supersets*, not subsets: in `exampleDB` at `min_sup = 3`, `{I₁, I₄}` is infrequent
(`σ = 1 < 3`), yet its proper subset `{I₁}` is frequent (`σ = 6 ≥ 3`). -/
public theorem subset_of_infrequent_can_be_frequent :
    ({0} : Finset (Fin 5)) ⊂ {0, 3} ∧
    ¬ exampleDB.IsFrequent 3 {0, 3} ∧
    exampleDB.IsFrequent 3 {0} := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [TransactionDB.isFrequent_iff, exampleDB_table4_supports.2.2.1]
    omega
  · rw [TransactionDB.isFrequent_iff, ← exampleDB.itemSupport_eq_supportCount_singleton,
      exampleDB_table2_table3_supports.1]
    exact ⟨Finset.subset_univ _, by omega⟩

/-- **Formalization Note 3 (Section 6.2, Steps (4)–(7) of `arXiv:1403.3948`)**:
In the pseudocode of Section 6.2, Steps (4)–(7) write `x = Get_item_min_sup(C_k, L₁)` and
`Tgt = get_Transaction_ID(x)` without an explicit outer loop over individual candidates
`c ∈ C_k`. Executing Steps (4)–(7) with a single global minimum-support item across all of `C₂`
(namely `I₄`, which has minimum support `3` in `L₁`) undercounts `{I₁, I₂}` on `exampleDB` as
`1` instead of its true support `4`, falsely pruning the frequent 2-itemset `{I₁, I₂}`.
By contrast, the per-candidate loop described in Section 6.1 and executed in Section 6.3 is
provably exact (`TransactionDB.improvedAprioriM_ret_eq_frequentItemsets`). -/
public theorem section62_global_min_item_unsound :
    (∀ i ∈ exampleDB.frequentItems 3, exampleDB.itemSupport 3 ≤ exampleDB.itemSupport i) ∧
    (exampleDB.improvedCountWithM {0, 1} 3).ret = 1 ∧
    exampleDB.supportCount {0, 1} = 4 ∧
    (exampleDB.improvedCountWithM {0, 1} 3).ret < 3 ∧
    3 ≤ exampleDB.supportCount {0, 1} := by
  have hsupp01 : exampleDB.supportCount {0, 1} = 4 := exampleDB_table4_supports.1
  have hglobal : (exampleDB.improvedCountWithM {0, 1} 3).ret = 1 := by
    rw [exampleDB.improvedCountWithM_ret_eq, exampleDB_itemTidSet_eq]
    decide
  refine ⟨?_, hglobal, hsupp01, by omega, by omega⟩
  intro i hi
  rw [exampleDB_table3_frequentItems] at hi
  rw [exampleDB_itemSupport_eq, exampleDB_itemSupport_eq]
  have hdec : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      (Finset.univ.filter (fun t : Fin 9 ↦ (3 : Fin 5) ∈ exampleTxn t)).card ≤
        (Finset.univ.filter (fun t : Fin 9 ↦ j ∈ exampleTxn t)).card := by
    decide
  exact hdec i hi

/-- **Formalization Note 4 (Sections 6.3 and 7 of `arXiv:1403.3948`)**:
On the paper's own Table 6, the *absolute* scan gap decreases from `k = 2` (`54 - 25 = 29`) to
`k = 3` (`36 - 14 = 22`) because `|C₃| = 4 < 6 = |C₂|`, whereas the *relative* scan-reduction
rate strictly increases from `29 / 54` to `22 / 36 = 11 / 18` (consistent with the general
monotonicity theorem `TransactionDB.levelReductionRate_powersetCard_le_succ`). -/
public theorem table6_absolute_gap_decreases_while_relative_increases :
    exampleDB.levelScanSavings exampleC2 = 29 ∧
    exampleDB.levelScanSavings exampleC3Unpruned = 22 ∧
    exampleDB.levelScanSavings exampleC3Unpruned < exampleDB.levelScanSavings exampleC2 ∧
    exampleDB.levelReductionRate exampleC2 = 29 / 54 ∧
    exampleDB.levelReductionRate exampleC3Unpruned = 11 / 18 ∧
    exampleDB.levelReductionRate exampleC2 < exampleDB.levelReductionRate exampleC3Unpruned := by
  obtain ⟨_, h2o, h2i, h3o, h3i, _, _⟩ := exampleDB_table6_level_scans
  have hsav2 : exampleDB.levelScanSavings exampleC2 = 29 := by
    rw [exampleDB.levelScanSavings_eq_time_sub 3, h2o, h2i]
  have hsav3 : exampleDB.levelScanSavings exampleC3Unpruned = 22 := by
    rw [exampleDB.levelScanSavings_eq_time_sub 3, h3o, h3i]
  have hrate2 : exampleDB.levelReductionRate exampleC2 = 29 / 54 := by
    rw [exampleDB.levelReductionRate_eq_savings_div (by decide) (by decide), hsav2]
    have hcard : exampleC2.card * exampleDB.tids.card = 54 := by decide
    rw [hcard]
    norm_num
  have hrate3 : exampleDB.levelReductionRate exampleC3Unpruned = 11 / 18 := by
    rw [exampleDB.levelReductionRate_eq_savings_div (by decide) (by decide), hsav3]
    have hcard : exampleC3Unpruned.card * exampleDB.tids.card = 36 := by decide
    rw [hcard]
    norm_num
  refine ⟨hsav2, hsav3, by omega, hrate2, hrate3, ?_⟩
  rw [hrate2, hrate3]
  norm_num

end Papers.arxiv_1403_3948
