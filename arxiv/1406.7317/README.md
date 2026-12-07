# Combinatorial Interpretation of General Eulerian Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tingyao Xiong, Jonathan I. Hall, and Hung-ping Tsao, *Combinatorial Interpretation of General Eulerian Numbers* (`arXiv:1406.7317v1`).

## Source & Attribution

- **Title**: *Combinatorial Interpretation of General Eulerian Numbers*
- **Author(s)**: Tingyao Xiong, Jonathan I. Hall, Hung-ping Tsao
- **Copyright**: Copyright © 2014 Tingyao Xiong, Jonathan I. Hall, Hung-ping Tsao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.7317 (`arXiv:1406.7317v1`); DOI: https://doi.org/10.1155/2014/870596
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Discrepancies

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and worked examples in Sections 1–3 of `main.tex` (`arXiv:1406.7317v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

All permutation, inversion, and Eulerian-number statements are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Equiv.Perm (Fin n)`, `Finset.inversions`, `Equiv.Perm.weakExcedanceSet`, `Equiv.Perm.weakExcedanceCount`, `Equiv.Perm.ascentCount`, `Equiv.Perm.majorIndex`, `Equiv.Perm.leftToRightMaxima`, and `Nat.eulerianNumber`).

Several small boundary, notation, and worked-example discrepancies in `arXiv:1406.7317v1` are resolved with explicit counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) | Section 1, §2 opening | `weakExcFinset`, Eulerian recurrences & sums, `qEulerianCoeff`, `qEulerian`, `generalEulerian`, `eulerianCoeff`, `posOfMax` |
| [`FundamentalBijection.lean`](Papers/arxiv_1406_7317/FundamentalBijection.lean) | Section 2 | Standard cycle form, `fundamentalBijection`, `ascentsEquivWeakExc`, `n = 7` example |
| [`BarArrangements.lean`](Papers/arxiv_1406_7317/BarArrangements.lean) | Section 2 | `compElements`, `barSequence`, `IsExtraneousBar`, `IsGapExtraneousBar`, `n = 7, k = 4` bar example, `compAvoidEquivGapBars` |
| [`MainTheorem.lean`](Papers/arxiv_1406_7317/MainTheorem.lean) | Section 2 | `hasExtraBarAt`, inclusion-exclusion proof of `eulerianCoeff_eq_card_weakExcFinset`, `revComplementInvolution`, factorial row sum, reflection symmetry |
| [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean) | Section 3 | `awFinset`, `bwFinset`, `Finset.inversions` bridges, end-swap theorem (`n ≥ 2`), `AW`/`BW` symmetry and computational recurrences (`n ≥ 3`), boundary counterexamples, `n = 4, k = 2` set check |
| [`SwapExtensions.lean`](Papers/arxiv_1406_7317/SwapExtensions.lean) | Section 3 | `extLast`, `restrictOfFixLast`, and weak-excedance transition lemmas for the five swap insertion patterns |
| [`BoundaryRecurrenceAW.lean`](Papers/arxiv_1406_7317/BoundaryRecurrenceAW.lean) | Section 3 | Nine-case Table 1 combinatorial bijection `awRecEquiv`, `card_awFinset_rec_bijective` (`n ≥ 3`), `awRecEquiv_witness_fin3`, Table 1 Case `a.3`/`a.4` counterexample |
| [`BoundaryRecurrenceBW.lean`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) | Section 3 | Eight-case Table 2 combinatorial bijection `bwRecEquiv`, `card_bwFinset_rec_bijective` (`n ≥ 3`), all seven `n = 4, k = 2` Table 2 arrows (`example3_table2_fin4`) |

## Source Correspondence

Every definition, proposition, lemma, theorem, remark, equation, and worked example in `main.tex` (`arXiv:1406.7317v1`) is mapped below using compiled TeX numbers and `main.tex:line` spans:

| Source Item | `main.tex` Span | Lean Declarations | Module |
| :--- | :--- | :--- | :--- |
| Definition 1.1 | `main.tex:45-47` | `isAscentAt_and_isWeakExcedanceAt_iff`, `Equiv.Perm.IsAscentAt`, `Equiv.Perm.IsWeakExcedanceAt` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Eq. (1)–(2) | `main.tex:50-61` | `card_weakExcFinset_one`, `card_weakExcFinset_of_gt`, `card_weakExcFinset_rec`, `cast_card_weakExcFinset_eq_sum` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Definition 1.2 | `main.tex:62-70` | `Equiv.Perm.majorIndex`, `qEulerianCoeff` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Eq. (3) | `main.tex:72-76` | `qEulerian`, `qEulerian_one`, `qEulerian_eq_sum_qEulerianCoeff`, `qEulerian_literal_counterexample` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Eq. (4)–(5) | `main.tex:79-90` | `generalEulerian` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Definition 2.1 | `main.tex:98-100` | `weakExcFinset`, `posOfMax` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Proposition 2.2 | `main.tex:104-106` | `fundamentalBijection`, `ascentsEquivWeakExc`, `posOfMax_fundamentalInvFun` | [`FundamentalBijection.lean`](Papers/arxiv_1406_7317/FundamentalBijection.lean) |
| Example 1 | `main.tex:108-110` | `fundamentalBijection_example_fin7` | [`FundamentalBijection.lean`](Papers/arxiv_1406_7317/FundamentalBijection.lean) |
| Definition 2.3 | `main.tex:114-120` | `IsExtraneousBar`, `IsGapExtraneousBar`, `isGapExtraneousBar_iff_isExtraneousBar_of_not_preceded` | [`BarArrangements.lean`](Papers/arxiv_1406_7317/BarArrangements.lean) |
| Example 2 | `main.tex:122-128` | `example_bars_fin7`, `example_bars_fin7_literal_discrepancy` | [`BarArrangements.lean`](Papers/arxiv_1406_7317/BarArrangements.lean) |
| Eq. (6)–(7) | `main.tex:131-164` | `eulerianCoeff`, `generalEulerian_eq_sum_eulerianCoeff` | [`Basic.lean`](Papers/arxiv_1406_7317/Basic.lean) |
| Theorem 2.4, Eq. (8)–(10) | `main.tex:169-216` | `hasExtraBarAt`, `hasExtraBarAt_comp_of_lt`, `eulerianCoeff_eq_card_weakExcFinset` | [`MainTheorem.lean`](Papers/arxiv_1406_7317/MainTheorem.lean) |
| Theorem 2.5 | `main.tex:221-227`, `248-261` | `sum_eulerianCoeff_eq_factorial`, `eulerianCoeff_symm` | [`MainTheorem.lean`](Papers/arxiv_1406_7317/MainTheorem.lean) |
| Lemma 2.6 | `main.tex:230-243` | `revComplementInvolution`, `card_weakExcFinset_filter_posOfMax_eq` | [`MainTheorem.lean`](Papers/arxiv_1406_7317/MainTheorem.lean) |
| Section 2 Remark | `main.tex:263-275` | `eulerianCoeff_symm_sum` | [`MainTheorem.lean`](Papers/arxiv_1406_7317/MainTheorem.lean) |
| Definition 3.1 | `main.tex:291-293` | `awFinset`, `bwFinset`, `mem_awFinset_iff_not_mem_inversions`, `mem_bwFinset_iff_mem_inversions` | [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean) |
| Theorem 3.2 | `main.tex:295-305` | `eulerianCoeff_one_eq_two_mul_card_awFinset`, `eulerianCoeff_pred_eq_two_mul_card_bwFinset`, `cnk_aw_bw_counterexample_n1` | [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean) |
| Theorem 3.3 | `main.tex:308-311` | `card_awFinset_eq_card_bwFinset`, `card_awFinset_ne_card_bwFinset_fin3` | [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean) |
| Theorem 3.4, Eq. (11)–(12) | `main.tex:315-461` | `card_awFinset_rec`, `card_bwFinset_rec`, `recursive_aw_bw_counterexample_n2`, `awRecEquiv`, `card_awFinset_rec_bijective`, `table1_literal_a3_counterexample`, `bwRecEquiv`, `card_bwFinset_rec_bijective` | [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean), [`BoundaryRecurrenceAW.lean`](Papers/arxiv_1406_7317/BoundaryRecurrenceAW.lean), [`BoundaryRecurrenceBW.lean`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) |
| Example 3 | `main.tex:464-491` | `example3_fin4`, `example3_table2_fin4` | [`BoundarySets.lean`](Papers/arxiv_1406_7317/BoundarySets.lean), [`BoundaryRecurrenceBW.lean`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) |

## Formalization Notes

All line citations below refer to `main.tex` (`arXiv:1406.7317v1`).

### 1. Carlitz $q$-Eulerian Equation (Eq. (3)) in Section 1 (`main.tex:72-76`)

- **Source text**: Eq. (3) (`main.tex:73-75`) writes
  $$A_{n,k}(q)=q^{\frac{(m-k+1)(m-k)}{2}}\sum_{i=0}^{k(n-k-1)}a(n,n-k,i)q^i,$$
  where $a(n, k, i) = \#\{\pi \in \Omega_n \mid \mathrm{maj}\,\pi = i \text{ and } \pi \text{ has } k \text{ ascents}\}$ (`main.tex:68`).
- **Discrepancies**:
  1. The exponent contains an unbound symbol `m` (a misprint for `n` in Carlitz's $q^{\frac{(n-k+1)(n-k)}{2}}$ factor when indexing by $k - 1$ ascents; for $n - k$ ascents, i.e., $k - 1$ descents, the minimum major index is $\frac{k(k-1)}{2}$).
  2. The upper summation limit `k(n-k-1)` is misprinted and omits valid major-index values; for $n = 3, k = 2$, $k(n - k - 1) = 0$, whereas the four permutations in $\Omega_3$ with $3 - 2 = 1$ ascent (`132, 213, 231, 312`) have major indices $1$ and $2$ ($a(3, 1, 0) = 0, a(3, 1, 1) = 2, a(3, 1, 2) = 2$).
  3. Because $a(n, r, i)$ in Definition 1.2 (`main.tex:62-70`) is indexed by the unshifted major index $\mathrm{maj}\,\pi$ rather than $\mathrm{maj}\,\pi - \frac{k(k-1)}{2}$, the summation index must be shifted by $\frac{k(k-1)}{2}$ when factoring out $q^{\frac{k(k-1)}{2}}$:
     $$A_{n,k}(q) = \sum_{\substack{\pi \in \Omega_n \\ \mathrm{asc}(\pi) = n - k}} q^{\mathrm{maj}(\pi)} = q^{\frac{k(k-1)}{2}} \sum_{i=0}^{(k-1)(n-k)} a\!\left(n, n-k, i + \frac{k(k-1)}{2}\right) q^i.$$
- **Lean verification & repair**: [`qEulerian_literal_counterexample`](Papers/arxiv_1406_7317/Basic.lean) proves on `Fin 3` (`n = 3, k = 2`) that the literal sum over `0 ≤ i ≤ k(n - k - 1)` vanishes (`0 ≠ 4 = |W_{3,2}|`), while [`qEulerian`](Papers/arxiv_1406_7317/Basic.lean), [`qEulerian_eq_sum_qEulerianCoeff`](Papers/arxiv_1406_7317/Basic.lean), and [`qEulerian_one`](Papers/arxiv_1406_7317/Basic.lean) formalize Carlitz's $q$-Eulerian polynomial, its sharp major-index summation bounds for `1 ≤ k ≤ n`, and its `q = 1` specialization `A_{n,k}(1) = |W_{n,k}|`.

### 2. Extraneous Bars in Section 2, Example 2 (`main.tex:122-128`)

- **Source text**: For $n = 7$, $k = 4$, and the bar-and-integer arrangement `32 | 1 || 7654 |`, the example states that "the $1$st, $2$nd, and the $4$th bars are extraneous."
- **Discrepancy**: Under Definition 2.3 (`main.tex:114-120`), a bar is extraneous if (a) it is immediately followed by another bar, or (b) after removing it, each remaining compartment either is empty or consists of integers in decreasing order. Removing the $3$rd bar (index `2` in $0$-based indexing) from `32 | 1 || 7654 |` leaves `32 | 1 | 7654 |`, because the adjacent bars around the empty middle compartment `||` occupy indices `1` and `2` (`compElements c 1 = [0]`, `compElements c 2 = []`, `compElements c 3 = [6, 5, 4, 3]`). Every remaining compartment is empty or decreasing (`7 > 6 > 5 > 4`), so all four bars satisfy condition (b) (and the $2$nd bar also satisfies (a)).
- **Lean verification & repair**: [`example_bars_fin7_literal_discrepancy`](Papers/arxiv_1406_7317/BarArrangements.lean) proves on `Fin 7` that `barSequence c` equals `[3, 2, |, 1, |, |, 7, 6, 5, 4, |]` and `IsExtraneousBar c b` holds for every `b ∈ {0, 1, 2, 3}` (and that literal clause (a) implies clause (b)). Replacing clause (b) by Bóna's gap-consistent condition (b')—a bar sits at a non-ascent gap of the underlying permutation—gives [`IsGapExtraneousBar`](Papers/arxiv_1406_7317/BarArrangements.lean), which agrees with `IsExtraneousBar` whenever a bar is not immediately preceded by another bar ([`isGapExtraneousBar_iff_isExtraneousBar_of_not_preceded`](Papers/arxiv_1406_7317/BarArrangements.lean)), matches the inclusion-exclusion gap condition ([`exists_isGapExtraneousBar_at_gap_iff`](Papers/arxiv_1406_7317/BarArrangements.lean)), and verifies in [`example_bars_fin7`](Papers/arxiv_1406_7317/BarArrangements.lean) that precisely the 1st, 2nd, and 4th bars (`0, 1, 3`) are extraneous while the 3rd bar (`2`) is not.

### 3. Missing $n \ge 2$ Hypothesis in Theorem 3.2 (`main.tex:295-301`)

- **Source text**: States $c_{n,k}(1) = 2|AW_{n,k+1}|$ and $c_{n,k}(n-1) = 2|BW_{n,k}|$ under the section's standing assumption of a positive integer $n$ (`main.tex:292`), without requiring $n \ge 2$.
- **Discrepancy**: When $n = 1$, the first and last positions coincide ($p_1 = p_n$), so the end-swap $p_1 \leftrightarrow p_n$ used in the proof (`main.tex:302`) acts trivially. On `Fin 1`, `awFinset 1 k = ∅` for all `k` and `bwFinset 1 1 = {1}`, `bwFinset 1 0 = ∅`, whereas `c_{1,1}(1) = 1 ≠ 0 = 2|AW_{1,2}|`, `c_{1,0}(0) = 1 ≠ 0 = 2|BW_{1,0}|`, and `c_{1,1}(0) = 0 ≠ 2 = 2|BW_{1,1}|`.
- **Lean counterexample & repair**: [`cnk_aw_bw_counterexample_n1`](Papers/arxiv_1406_7317/BoundarySets.lean) proves those three `n = 1` disproofs (`0 ≤ k ≤ n`). Adding the sharp hypothesis `2 ≤ n` yields [`eulerianCoeff_one_eq_two_mul_card_awFinset`](Papers/arxiv_1406_7317/BoundarySets.lean) and [`eulerianCoeff_pred_eq_two_mul_card_bwFinset`](Papers/arxiv_1406_7317/BoundarySets.lean).

### 4. Missing $n \ge 3$ Hypothesis in Theorem 3.4 (`main.tex:315-320`)

- **Source text**: States that for a fixed positive integer $n$,
  $$k|AW_{n-1,k}| + (n+1-k)|AW_{n-1,k-1}| = |AW_{n,k}| \quad\text{and}\quad k|BW_{n-1,k}| + (n+1-k)|BW_{n-1,k-1}| = |BW_{n,k}|$$
  without requiring $n \ge 3$.
- **Discrepancy**: When $n = 2$ and $k = 2$, $|AW_{1,2}| = |AW_{1,1}| = 0$ and $|AW_{2,2}| = 1$, so $2|AW_{1,2}| + 1|AW_{1,1}| = 0 \ne 1 = |AW_{2,2}|$; likewise $|BW_{1,2}| = 0$, $|BW_{1,1}| = 1$, and $|BW_{2,2}| = 0$, so $2|BW_{1,2}| + 1|BW_{1,1}| = 1 \ne 0 = |BW_{2,2}|$.
- **Lean counterexample & repair**: [`recursive_aw_bw_counterexample_n2`](Papers/arxiv_1406_7317/BoundarySets.lean) disproves both recurrences at `n = 2, k = 2` (`1 ≤ k ≤ n`). Adding the sharp hypothesis `3 ≤ n` yields the computational proofs [`card_awFinset_rec`](Papers/arxiv_1406_7317/BoundarySets.lean) and [`card_bwFinset_rec`](Papers/arxiv_1406_7317/BoundarySets.lean) as well as the direct combinatorial bijective proofs [`card_awFinset_rec_bijective`](Papers/arxiv_1406_7317/BoundaryRecurrenceAW.lean) and [`card_bwFinset_rec_bijective`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) for all `k : ℕ`.

### 5. Case-Split and Table Guard Adjustments in Section 3 (`main.tex:325-461`)

- **Source text**: The proof of Theorem 3.4 partitions $AW_{n,k}$ into Cases `a.1`–`a.5`, `b.1`–`b.4` (Table 1) and $BW_{n,k}$ into Cases `c.1`–`c.6`, `d.1`–`d.2` (Table 2).
- **Discrepancies**:
  - In `main.tex:331-332`, Cases `a.3` and `a.4` split on $\pi_n \ge i$ vs $\pi_n < i$, whereas Table 1 (`main.tex:356, 379`) places $p_i$ at position $n - 1$ ($\pi_{n-1} = p_i$) and $p_{n-1}$ at position $n$ ($\pi_n = p_{n-1}$), so the inverse split is $\pi_{n-1} \ge i$ vs $\pi_{n-1} < i$. Additionally, Table 1 rows `a.3` and `b.2` (`main.tex:357, 362`) omit the $p_{n-1} < n - 1$ / $p_{n-1} = n - 1$ guards (which appear in rows `a.4`/`b.3`), and row `a.5` (`main.tex:366`) reuses $i$ for the index $j = A^{-1}(n - 1)$ alongside $i = 1$.
  - In `main.tex:398, 407-413`, the prose writes $B_1', B_2' \in AW_{n,k}$ instead of $BW_{n,k}$, Case `c` writes $1 < i \le n - 1$ although Table 2 row `c.5` (`main.tex:455`) uses $1 \le i < n - 1$, and Case `d` omits $\pi_n$ and writes $\pi_{n-2} < \pi_{n-1}$ / $\pi_{n-2} > \pi_{n-1}$ instead of $\pi_{n-1} < \pi_n$ / $\pi_{n-1} > \pi_n$ (with $\pi_{n-1} < n - 1$ in `d.2`).
- **Lean verification & repair**: [`table1_literal_a3_counterexample`](Papers/arxiv_1406_7317/BoundaryRecurrenceAW.lean) exhibits $A = 2413 \in AW_{4,2}$ at $i = 3$ ($p_3 = 1 < 3$) whose Table 1 image $A' = 24513 \in AW_{5,3}$ satisfies $\pi_4 = 1 < 3$ while $\pi_5 = 3 \ge 3$, confirming that the inverse split must test $\pi_{n-1}$ against $i$. For Table 2, [`example3_table2_fin4`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) verifies all seven Example 3 arrows, including `312 ↦ 4132` (Case `c.5` at $i = 1$ with $\pi_1 = 4, \pi_3 = 3$) and `321 ↦ 4213` (Case `d.1` with $\pi_3 = 1 < 3 = \pi_4$ whereas $\pi_2 = 2 > 1 = \pi_3$). The repaired explicit bijections are formalized as [`awRecEquiv`](Papers/arxiv_1406_7317/BoundaryRecurrenceAW.lean) and [`bwRecEquiv`](Papers/arxiv_1406_7317/BoundaryRecurrenceBW.lean) for all `2 ≤ m` (`3 ≤ n`).
