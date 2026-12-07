# A Study on Sprout Graphs (`arXiv:1403.8109v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs* (`arXiv:1403.8109v2`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies observed while formalizing Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs* (`main.tex`, `arXiv:1403.8109v2`), together with the amended Lean statements and machine-checked counterexamples on connected, finite, simple, non-trivial graphs (`2 ≤ n` vertices).

### Summary of Discrepancies

1. **Proposition 4.1 (`arXiv:1403.8109v2`, `main.tex` line 264) — Complete graph `K_n` middle summation**:
   - **Source statement**: Writes $mw(\mathbb{K}_{n,\mathscr{I}}) = \sum_{j=1}^{n-1} \sum_{i=1}^{n-j} (n - i) = \sum_{j=1}^{n-1} \sum_{i=1}^{n-j} i$.
   - **Observation**: The third expression $\sum_{j=1}^{n-1} \sum_{i=1}^{n-j} i = \binom{n+1}{3}$ agrees with the true maturity weight for every index pattern on `K_n` (and evaluates to `4` on `K_3`), whereas the middle expression has `n - i` in place of `n - j + 1 - i` (or simply `i`, matching the third sum) and evaluates to `(3 - 1) + (3 - 2) + (3 - 1) = 5` on `K_3`.
   - **Lean formalization & witness**: Amended in `maturityWeight_completeGraph_toIndexPattern` and `maturityWeight_top_eq_choose` ([PrinciplesAndFamilies.lean](Papers/arxiv_1403_8109/PrinciplesAndFamilies.lean)); counterexample on `K_3` proved in `prop_3_1_middle_sum_erratum` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

2. **Proposition 4.4(ii) (`arXiv:1403.8109v2`, `main.tex` line 287) — Maximum maturity weight of paths `P_n`**:
   - **Source statement**: States $\max(mw(\mathbb{P}_{n,\mathscr{I}'_2})) = \sum_{i=0}^{\lceil n/2 \rceil - 2} (2n - 3 - 4i)$ for $n \ge 2$.
   - **Observation**: At $n = 2$, the upper limit $\lceil 2/2 \rceil - 2 = -1$ gives an empty sum `0`, whereas the unique edge has weight `1`. At $n = 4$, the sum gives `2(4) - 3 = 5`, whereas the spiral permutation `[2, 4, 1, 3]` yields `|4 - 2| + |1 - 4| + |3 - 1| = 2 + 3 + 2 = 7`. At $n = 5$, the sum gives `7 + 3 = 10`, whereas `[3, 1, 5, 2, 4]` yields `2 + 4 + 3 + 2 = 11`.
   - **Lean formalization & witness**: The exact maximum for every `2 ≤ n` is `n ^ 2 / 2 - 1` (`maxMaturityWeight_pathGraph` in [PrinciplesAndFamilies.lean](Papers/arxiv_1403_8109/PrinciplesAndFamilies.lean)); counterexamples for `P_2`, `P_4`, and `P_5` are proved in `prop_3_4_path_two_erratum`, `prop_3_4_path_four_erratum`, and `prop_3_4_path_five_erratum` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

3. **Proposition 4.7(ii) and Corollary 4.8 (`arXiv:1403.8109v2`, `main.tex` lines 324, 335) — Cycles `C_n` and `C_3` notation**:
   - **Source statement**: Proposition 4.7(ii) states $\max(mw(\mathbb{C}_{n,\mathscr{I}'_2})) = \max(mw(\mathbb{P}_{k+1,\mathscr{I}'_2})) + 1 = \sum_{i=0}^{\lceil n/2 \rceil - 2} (2n - 3 - 4i) + 1$ for $n \ge 4$, and Corollary 4.8 writes $\min(mw(\mathbb{C}_{3, t=1})) = \max(mw(\mathbb{C}_{3, t=1}^s))$.
   - **Observation**: Besides the indexing typo `P_{k+1}` for `P_n`, Proposition 4.7(ii) inherits the path-maximum offset (`6` instead of `8` on `C_4`), while Corollary 4.8 writes `t = 1` instead of the maturation time `t = 2` on `C_3` (at `t = 1`, `C_3` has at most `2` unit-weight arcs, never reaching `4`).
   - **Lean formalization & witness**: Proved for all `3 ≤ n` with exact values `2 * (n - 1)` and `n ^ 2 / 2 = max(P_n) + 1` in `minMaturityWeight_cycleGraph` and `maxMaturityWeight_cycleGraph` ([PrinciplesAndFamilies.lean](Papers/arxiv_1403_8109/PrinciplesAndFamilies.lean)); counterexamples proved in `prop_4_7_cycle_four_erratum` and `cor_4_8_cycle_three_sprouting_one_erratum` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

4. **Proposition 4.11 (`arXiv:1403.8109v2`, `main.tex` lines 475–487) — Complete bipartite graphs `K_{n,m}`**:
   - **Source statement**: For $n, m \ge 2$, states:
     - (i) $\min(mw) = \frac{nm}{2}(n+m-1) + \frac{m}{2}(m+1)$ ($n+m$ odd) and $\frac{nm}{2}(n+m)$ ($n+m$ even);
     - (ii) $\max(mw) = (n(n-1) + \frac{nm}{2}(n+m)$ ($n+m$ even, with unmatched parenthesis) and $(n(\lfloor \frac{n+m}{2} \rfloor - 1) + \frac{n}{2}(n+1))(n+m)$ ($n+m$ odd).
   - **Observation**: On `K_{2,2}`, the true minimum and maximum maturity weights are `6` and `8` (whereas the stated formulas evaluate to `8` for min, and `10` or `16` for max). On `K_{2,3}` (resp. `K_{3,2}`), the true minimum and maximum are `10` and `15` (whereas the stated formulas give `18` / `15` for min, and `25` / `45` for max). For the minimum, placing the smaller part `a = min n m` centered and alternating with the larger part `b = max n m` gives `(3 a b^2 + 6 a^2 b - a^3 + 4a) / 12` (when `a + b` is even) or `+ a` in place of `+ 4a` (when `a + b` is odd). For the maximum, by complement duality on `K_{n,m}^c = K_n ⊔ K_m`, packing the two parts into `{1, ..., n}` and `{n+1, ..., n+m}` yields $\binom{n+m+1}{3} - \binom{n+1}{3} - \binom{m+1}{3} = \frac{nm(n+m)}{2}$.
   - **Lean formalization & witness**: Exact closed forms proved for all `n, m : ℕ` in `minMaturityWeight_completeBipartiteGraph` and `maxMaturityWeight_completeBipartiteGraph` ([CompleteBipartite.lean](Papers/arxiv_1403_8109/CompleteBipartite.lean)); counterexamples proved in `witness_completeBipartiteGraph_two_two` and `witness_completeBipartiteGraph_two_three` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

5. **Proposition 5.2 (`arXiv:1403.8109v2`, `main.tex` line 598) — Ladder graph `L_n` minimum maturity weight**:
   - **Source statement**: States $\min(mw(\mathbb{L}_{n,\mathscr{I}^\ast_1})) = 2\min(mw(\mathbb{P}_{n,\mathscr{I}^\ast_1})) + n(n - 2)$ for $n \ge 3$.
   - **Observation**: The formula matches the true minimum at `n = 3` (`7`) and `n = 4` (`14`), but fails for `n ≥ 5`: interleaving the two rails as `(1, 3, ..., 2n - 1)` and `(2, 4, ..., 2n)` gives weight `2` on each of the `2(n - 1)` rail edges and `1` on each of the `n - 2` rungs, yielding total weight `5n - 6` (e.g., `19 < 23` at `n = 5`), which is optimal by a parity cut lower bound.
   - **Lean formalization & witness**: Exact values proved in `minMaturityWeight_ladderGraph_three` (`7`) and `minMaturityWeight_ladderGraph` (`5 * n - 6` for `4 ≤ n`) ([Ladders.lean](Papers/arxiv_1403_8109/Ladders.lean)); `L_5` counterexample proved in `witness_ladderGraph_five` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

6. **Open Problem 6.1 (`arXiv:1403.8109v2`, `main.tex` line 616) — Pattern conjecture**:
   - **Source statement**: Asks to prove or disprove whether $\mathsf{T}_{\mathscr{I}_1} \subset \mathsf{T}_{\mathscr{I}_2} \implies mw(\mathbb{G}_{\mathscr{I}_1}) < mw(\mathbb{G}_{\mathscr{I}_2})$ for distinct index patterns on `G`.
   - **Observation**: False even on the connected graph `P_6`: permutations `[1, 3, 5, 6, 4, 2]` and `[1, 2, 3, 6, 5, 4]` yield timelines `{0, 1, 2} ⊂ {0, 1, 2, 3}` while their maturity weights satisfy `9 > 7`.
   - **Lean formalization & witness**: Proved in `exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight` and `not_patternConjecture` ([PrinciplesAndFamilies.lean](Papers/arxiv_1403_8109/PrinciplesAndFamilies.lean)), and strengthened to connected non-trivial graphs in `not_patternConjecture_connected` ([ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean)).

## Source & Attribution

- **Title**: *A Study on Sprout Graphs*
- **Author(s)**: Johan Kok, Naduvath Sudev
- **Copyright**: Copyright © 2014 Johan Kok, Naduvath Sudev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1403.8109 (`arXiv:1403.8109v2`, 2015-09-17; originally submitted 2014-03-27); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All definitions, propositions, lemmas, theorems, and corollaries from Sections 2–5 of `main.tex` (`arXiv:1403.8109v2`), together with a formal refutation of Open Problem 6.1 (the pattern conjecture) and machine-checked counterexamples for every statement discrepancy found during formalization. Open research Questions 6.2–6.4 (complete $n$-partite maturity weights, a tree maximization algorithm, and a general MMAW algorithm) remain open problems in the paper rather than formal claims.
- **Statement repairs**: Discrepancies in Proposition 4.1, Proposition 4.4(ii), Proposition 4.7(ii) / Corollary 4.8, Proposition 4.11, and Proposition 5.2 are amended to the exact true formulas in Lean and documented alongside explicit counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_1403_8109/Basic.lean) | Section 2 | `IndexPattern`, `sproutDigraph`, `sproutTimeLine`, `sproutingDigraph`, adult/initiator vertices (`exists_adult_and_initiator_of_nontrivial`, `disjointUnion_adult_initiator_count` on `SimpleGraph.disjointUnion`, `exists_two_indexPatterns_tree`, `exists_two_indexPatterns_connected`), `maturityWeight`, cut-decomposition (`maturityWeight_eq_sum_cutEdgeCount`), shift invariance, `maturityWeight_disjointUnion`, `t = 1` Hamilton-path theorem (`sproutingDigraph_one_iso_directedPath_iff`), and acyclicity |
| [PrinciplesAndFamilies.lean](Papers/arxiv_1403_8109/PrinciplesAndFamilies.lean) | Section 3, 4.1–4.3, Prob. 6.1 | Complement duality (`compl_min_max_maturityWeight`), unit-time characterization (`maturityWeight_eq_min_of_sproutTimeLine_eq_zero_one`), path characterization (`minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph`), Problem 6.1 disproof (`not_patternConjecture`), complete graphs `K_n`, paths `P_n`, Zan'e's theorem (`minMaturityWeight_eq_sInf_iff_nonempty_iso_pathGraph`), cycles `C_n`, equal-timeline counterexample |
| [StarsAndEdgeJoint.lean](Papers/arxiv_1403_8109/StarsAndEdgeJoint.lean) | Sections 4.4, 4.6 | Star graphs `K_{1,n}` (`minMaturityWeight_completeBipartite_one_odd`, `_even`, `maxMaturityWeight_completeBipartite_one`, optimal center characterizations `eq_minMaturityWeight_completeBipartite_one_iff_*`) and edge-joint graphs on `SimpleGraph.bridgeJoin` (`maturityWeight_bridgeJoin_eq_add`, `maturityWeight_bridgeJoin`, `maturityWeight_bridgeJoin_swap`) |
| [CompleteBipartite.lean](Papers/arxiv_1403_8109/CompleteBipartite.lean) | Section 4.5 | Repaired minimum (`minMaturityWeight_completeBipartiteGraph`) and maximum (`maxMaturityWeight_completeBipartiteGraph`) maturity weights of `K_{n,m}` |
| [Wheels.lean](Papers/arxiv_1403_8109/Wheels.lean) | Section 5.1 | Minimum (`minMaturityWeight_wheelGraph_eq_add`, `minMaturityWeight_wheelGraph`) and maximum (`maxMaturityWeight_wheelGraph_eq_add`, `maxMaturityWeight_wheelGraph`) maturity weights of wheels `W_{n+1}` for `3 ≤ n` |
| [Ladders.lean](Papers/arxiv_1403_8109/Ladders.lean) | Section 5.2 | Ladder graph `ladderGraph`, connectivity, exact minimum `7` for `L_3` (`minMaturityWeight_ladderGraph_three`), and repaired minimum `5 * n - 6` for `4 ≤ n` (`minMaturityWeight_ladderGraph`) |
| [ErrataCounterexamples.lean](Papers/arxiv_1403_8109/ErrataCounterexamples.lean) | Formalization notes & Witnesses | Compiling counterexamples on connected finite graphs for Propositions 4.1, 4.4(ii), 4.7(ii), Corollary 4.8, Propositions 4.11 & 5.2, Problem 6.1, plus `connected_bridgeJoin`, `witness_bridgeJoin_path_three_cycle_three`, and intended-domain witnesses |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1403_8109
lake exe axioms --module Papers.arxiv_1403_8109
```
