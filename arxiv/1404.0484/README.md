# Characteristics of Finite Jaco Graphs, $J_n(1), n \in \mathbb{N}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1404.0484v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and boundary formalization notes encountered while
formalizing `main.tex` (`arXiv:1404.0484v1`, submitted 2014-04-02),
together with the corresponding compiling counterexamples on finite Jaco graphs and repaired
statements in `namespace Papers.arxiv_1404_0484`.

1. **Single-vertex boundary $n = 1$ in Property 1 (`main.tex` line 75), Proposition 2.8 (`main.tex`
   line 185), Theorem 2.11 (`main.tex` lines 209–213), and Lemma 2.13 (`main.tex` lines 229–231),
   `arXiv:1404.0484v1`**:
   - **Note**: By Definition 1.2 (`main.tex` line 58), $J_n(1)$ is defined for all
     $n \in \mathbb{N} = \{1, 2, \dots\}$. As noted in the proof of Proposition 3.2 (`main.tex`
     line 273), the one-vertex graph $J_1(1)$ has $\Delta(J_1(1)) = 0$, $d(v_1) = 0$, and
     $\mathbb{J}(J_1(1)) = \{v_1\}$ (with prime Jaconian vertex $v_1$). Whereas Lemma 1.2, Theorem
     2.3, and Corollary 2.5 explicitly exclude $J_1(1)$ via $n \ge 2$ (or $i \ge 2$), the lower
     bound $n \ge 2$ (respectively $k \ge 3$ in Proposition 2.8) is omitted in Property 1,
     Proposition 2.8, Theorem 2.11, and Lemma 2.13:
     - Property 1 at $n = 1$: $v_1$ is the prime Jaconian vertex of $J_1(1)$, yet $d(v_1) = 0 \neq
       1$ (`not_jacoDegree_one_eq_val` in `Defs.lean`).
     - Proposition 2.8 at $k = 2, l = 2$: $\mathbb{J}(J_1(1)) = \{v_1\}$ holds while $d^+(v_2) = 1
       \neq 2$ (`not_outDegree_eq_of_jaconianSet_sub_one_two` in `FisherAlgorithm.lean`).
     - Theorem 2.11 at $n = 1$: $\mathbb{J}(J_1(1)) = \{v_1\}$ is a singleton, yet $J_1(1)$ has no
       self-loop $(v_1, v_1)$ and $\Delta(J_1(1)) + d(v_1) = 0 \neq 1$
       (`not_adj_last_and_sum_ne_one_at_one` in `Zeckendorf.lean`).
     - Lemma 2.13 at $n = 1, i = 1$: $v_1$ is the prime Jaconian vertex of $J_1(1)$, yet
       $d(v_1) = 0 \neq 1$ (`not_lemma_primeJaconian_at_one` in `Zeckendorf.lean`).
   - **Amended statements**: All four results hold unconditionally for $n \ge 2$ (and $k \ge 3,
     l \ge 2$ in Proposition 2.8): `jacoDegree_eq_val_of_le_primeJaconian`,
     `jaconianSet_sub_one_eq_singleton_iff_outDegree_eq`,
     `adj_last_and_jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton`, and
     `primeJaconian_eq_iff_jacoDegree_eq_and_forall_gt_le`.

2. **Theorem 2.3 / Morrie's Theorem (`main.tex` lines 128–152, `arXiv:1404.0484v1`)**:
   - **Note**: For $J_n(1)$ ($n \ge 2$) with prime Jaconian vertex $v_k$, Theorem 2.3 states
     both (a) and (b) as unconditional biconditionals whose left-hand sides depend only on $k$
     ($d^-(v_k) = d^-(v_{k+1})$ and $d^-(v_{k+2}) = d^-(v_{k+1}) + 1$ in (a); $d^-(v_k) =
     d^-(v_{k+1}) = d^-(v_{k+2})$ in (b)), whereas the proof of the forward direction (`main.tex`
     line 134) additionally assumes $\mathbb{J}(J_n(1)) = \{v_k\}$ (equivalently $n = 2k -
     d^-(v_k)$). Because $v_k$ remains the prime Jaconian vertex at $n_0 + 1$ after $n_0 = 2k -
     d^-(v_k)$, the unguarded forward implications do not hold at $n = n_0 + 1$:
     - Counterexample to (a) (`⇒`): at $n = 6$, $v_3$ is the prime Jaconian vertex of $J_6(1)$,
       $d^-(v_3) = d^-(v_4) = 1$, and $d^-(v_5) = 2 = d^-(v_4) + 1$, while $\mathbb{J}(J_6(1)) =
       \{v_3, v_4, v_5\} \neq \{v_3\}$ and $\mathbb{J}(J_7(1)) = \{v_4, v_5\} \neq \{v_3, v_4,
       v_5\}$ (`not_morrie_part_a_forward_six` in `FisherAlgorithm.lean`).
     - Counterexample to (b) (`⇒`): at $n = 4$, $v_2$ is the prime Jaconian vertex of $J_4(1)$ and
       $d^-(v_2) = d^-(v_3) = d^-(v_4) = 1$, while $\mathbb{J}(J_4(1)) = \{v_2, v_3\} \neq \{v_2\}$
       and $\mathbb{J}(J_5(1)) = \{v_3\} \neq \{v_2, v_3\}$ (`not_morrie_part_b_forward_four` in
       `FisherAlgorithm.lean`).
   - **Amended statements**: Both converse implications hold unconditionally (`morrie_part_a_of_jaconianSet`,
     `morrie_part_b_of_jaconianSet`), and both biconditionals hold either under the proof's
     uniqueness hypothesis $\mathbb{J}(J_n(1)) = \{v_k\}$
     (`morrie_part_a_iff_of_jaconianSet_eq_singleton`,
     `morrie_part_b_iff_of_jaconianSet_eq_singleton`) or with $2k - d^-(v_k) = n$ conjoined on the
     left-hand side (`morrie_part_a_iff`, `morrie_part_b_iff`).

3. **Corollary 2.5 (`main.tex` lines 160–168, `arXiv:1404.0484v1`)**:
   - **Note**: Corollary 2.5 states that for $i \ge 2$, $\mathbb{J}(J_{i-1}(1)) = \{v_k\}$
     if and only if $\mathbb{J}(J_i(1))$ equals $\{v_k, v_{k+1}\}$ or $\{v_k, v_{k+1}, v_{k+2}\}$.
     In Case 1 of the converse proof (`main.tex` line 166), from $\mathbb{J}(J_i(1)) = \{v_k,
     v_{k+1}\}$ the argument assumes $\Delta(J_{i-1}(1)) = k$, overlooking the case where
     $\Delta(J_{i-1}(1)) = k - 1$ and $\mathbb{J}(J_{i-1}(1)) = \{v_{k-1}, v_k, v_{k+1}\}$. At
     $i = 7, k = 4$, $\mathbb{J}(J_7(1)) = \{v_4, v_5\}$, whereas $\mathbb{J}(J_6(1)) = \{v_3, v_4,
     v_5\} \neq \{v_4\}$ (`not_jaconianSet_sub_one_eq_singleton_of_pair_seven` in
     `FisherAlgorithm.lean`).
   - **Amended statements**: The forward implication holds unconditionally for all $i \ge 2$
     (`jaconianSet_eq_pair_or_triple_of_sub_one_eq_singleton`), the three-element converse holds
     unconditionally (`jaconianSet_sub_one_eq_singleton_of_eq_triple`), the biconditional holds
     when $v_k$ is also the prime Jaconian vertex of $J_{i-1}(1)$
     (`jaconianSet_sub_one_eq_singleton_iff`), and the two-element case satisfies
     $\mathbb{J}(J_i(1)) = \{v_k, v_{k+1}\} \iff \mathbb{J}(J_{i-1}(1)) = \{v_k\} \lor
     (k \ge 2 \land \mathbb{J}(J_{i-1}(1)) = \{v_{k-1}, v_k, v_{k+1}\})$
     (`jaconianSet_eq_pair_iff_sub_one`).

4. **Conjectured Theorem 2.10 (`main.tex` lines 199–208 and line 287, `arXiv:1404.0484v1`)**:
   - **Note**: Theorem 2.10 (explicitly labeled `[Conjectured]` in the paper and posed as an
     open problem on line 287, then cited in the proof of Proposition 3.2(c)–(d) on lines 282–283)
     proposes a two-value piecewise formula for $\Delta(J_{n+m}(1))$ ($n, m \ge 3, n \neq m$). Both
     branches admit counterexamples:
     - First branch: at $(n, m) = (3, 11)$, $\mathbb{J}(J_3(1)) = \{v_2\}$ and $\mathbb{J}(J_{11}(1))
       = \{v_7\}$ are singletons, yet $\Delta(J_{14}(1)) = 8 \neq 2 + 7 = 9$
       (`counterexample_conjecturedMaxDegreeAddFormula_branch_one` in `Zeckendorf.lean`).
     - Second branch: at $(n, m) = (7, 10)$, $\mathbb{J}(J_7(1)) = \{v_4, v_5\}$ and
       $\mathbb{J}(J_{10}(1)) = \{v_6, v_7\}$ are non-singletons, yet $\Delta(J_{17}(1)) = 10 \neq
       4 + 6 + 1 = 11$ (`counterexample_conjecturedMaxDegreeAddFormula_branch_two` and
       `not_conjecturedMaxDegreeAddFormula` in `Zeckendorf.lean`).
   - **Sharp replacement**: For all $n, m \in \mathbb{N}_+$, $\Delta(J_n(1)) + \Delta(J_m(1)) - 1
     \le \Delta(J_{n+m}(1)) \le \Delta(J_n(1)) + \Delta(J_m(1)) + 1$, with all three differences
     $-1, 0, +1$ attained (`jacoMaxDegree_add_bounds`, `jacoMaxDegree_add_mem_three`, and
     `exists_jacoMaxDegree_add_all_three_defects` in `Zeckendorf.lean`).

5. **Theorem 2.12, Part 1 (`main.tex` lines 222–228, `arXiv:1404.0484v1`)**:
   - **Note**: For $m < i < k \le n$, Part 1 of Theorem 2.12 asserts that the arc $(v_m, v_i)$ can
     exist in $J_n(1)$ only if the arc $(v_m, v_{i-1})$ exists. When $i = m + 1$, the condition
     $m < i$ holds and $(v_m, v_{m+1}) \in E(J_n(1))$ always exists, whereas
     $(v_m, v_{i-1}) = (v_m, v_m) \notin E(J_n(1))$ because $J_n(1)$ is loopless (e.g. at
     $m = 1, i = 2, n = 3$, $(v_1, v_2) \in E(J_3(1))$ while $(v_1, v_1) \notin E(J_3(1))$,
     witnessed by `not_adj_jacoGraph_sub_one_at_two` in `Zeckendorf.lean`).
   - **Amended statements**: Part 1 holds unconditionally for $m + 1 < i \le n$
     (`adj_jacoGraph_sub_one_of_adj`, deduced from the general outgoing prefix-contiguity theorem
     `adj_jacoGraph_of_adj_of_lt_of_lt` for $m < j < i \le n$), and Part 2 holds verbatim
     (`adj_jacoGraph_of_lt_of_lt_of_adj`).

6. **Theorem 2.15, second clause (`main.tex` lines 244–252, `arXiv:1404.0484v1`)**:
   - **Note**: For $n = 7 + 3k$ ($k \ge 0$), Theorem 2.15 asserts both
     $\Delta(J_n(1)) \le n - (3 + k)$ and that the arc $(v_{\Delta(J_n(1))}, v_n)$ exists in
     $J_n(1)$. While the degree bound holds for every $k \ge 0$, the inductive step (`main.tex`
     line 251) omits verification of the arc $(v_{\Delta(J_n(1))}, v_n)$. At $k = 4$ ($n = 19$),
     $\Delta(J_{19}(1)) = 11$ and $2 \cdot 11 - d^-(v_{11}) = 22 - 4 = 18 < 19$, so
     $(v_{11}, v_{19}) \notin E(J_{19}(1))$ (`counterexample_adj_primeJaconian_last_nineteen` in
     `Zeckendorf.lean`).
   - **Amended statements**: The inequality $\Delta(J_n(1)) \le n - (3 + k)$ holds unconditionally
     (`jacoMaxDegree_le_sub_of_eq_seven_add_three_mul`); for $n \ge 2$, the prime Jaconian arc
     $(v_{\Delta(J_n(1))}, v_n)$ exists if and only if $n$ lies in the range of `jacoReach`
     (equivalently $\Delta(J_n(1)) + d(v_n) = n$, `adj_primeJaconian_last_iff_jacoReach_eq` and
     `adj_primeJaconian_last_iff_jacoMaxDegree_add_jacoDegree_last_eq`); and for every $n \ge 3$,
     the maximal Jaconian vertex in $\mathbb{J}(J_n(1))$ always sends an arc to $v_n$
     (`adj_max_jaconianSet_last`).

7. **Proposition 3.2(d) (`main.tex` lines 264–284, `arXiv:1404.0484v1`)**:
   - **Note**: For Fibonacci numbers $t = f_{n-1} \ge 3$, $h = f_n \ge 3$, and $l = f_m \ge
     3$, the proof of Proposition 3.2(c)–(d) (`main.tex` lines 282–283) appeals to conjectured
     Theorem 2.10 without imposing its distinctness hypothesis $h \neq l$. While parts (a), (b),
     and (c) in fact hold unconditionally for all such Fibonacci numbers (including $h = l$), part
     (d) does not hold at the equal pair $n = m = 5$ ($t = f_4 = 3$, $h = l = f_5 = 5$), where
     $\Delta(J_5(1)) + \Delta(J_5(1)) = 6$ yet $\mathbb{J}(J_{10}(1)) = \{v_6, v_7\} \neq \{v_6\}$
     (`counterexample_jaconianSet_fib_add_fib_five_five` in `Zeckendorf.lean`).
   - **Amended statements**: Parts (a), (b), and (c) are proved unconditionally via Zeckendorf
     representations (`jacoMaxDegree_fib`, `jaconianSet_fib`, `jacoMaxDegree_fib_add_fib`), and
     part (d) holds for all valid Fibonacci parameters with $(h, l) \neq (5, 5)$ — and in
     particular whenever $h \neq l$ (`jaconianSet_fib_add_fib_of_not_five_five`,
     `jaconianSet_fib_add_fib_of_ne`).

## Source & Attribution

- **Title**: *Characteristics of Finite Jaco Graphs, $J_n(1), n \in \Bbb N$*
- **Author(s)**: Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, Vivian Mukungunugwa
- **Copyright**: Copyright © 2014 Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, Vivian Mukungunugwa (retained under CC BY 3.0; original open-access notice: *"This paper is distributed under the terms of the Creative Commons Attribution License which permits any use, distribution and reproduction in any medium, provided the original author(s) and the source are credited."*).
- **Source**: https://arxiv.org/abs/1404.0484 (`arXiv:1404.0484v1`, submitted 2014-04-02; arXiv math.CO, 2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, properties, lemmas, propositions, corollaries, theorems,
and algorithmic constructions in Sections 1–3 of `arXiv:1404.0484v1` inside
`namespace Papers.arxiv_1404_0484`, proved under standard Lean axioms and no external
megatheorem axioms:

1. **Infinite and finite Jaco graphs (`Defs.lean`)**:
   - Construction of the infinite order-1 Jaco digraph $J_\infty(1)$ (`jacoInf : Digraph ℕ+`) and
     verification of its recursive degree-reach equivalence $(v_i, v_j) \in E(J_\infty(1)) \iff
     i < j \land j \le 2i - d^-(v_i)$ (`jacoInf_adj_iff`) against the intrinsic neighborhood
     cardinalities `jacoInfInDegree` and `jacoInfOutDegree`.
   - Finite induced Jaco subdigraphs and digraphs $J_n(1)$ (`jacoSubgraph`, `jacoGraph`),
     underlying simple graphs (`jacoUnderlyingGraph`), vertex degrees (`jacoDegree`), maximum
     degrees $\Delta(J_n(1))$ (`jacoMaxDegree`), Jaconian vertex sets $\mathbb{J}(J_n(1))$
     (`jaconianVertices`, `jaconianSet`), prime Jaconian vertices (`primeJaconian`), tournament
     Hope subgraphs $\mathbb{H}(J_n(1))$ (`hopeSubgraph`, `hopeDigraph`,
     `isTournament_hopeDigraph`, `toSimpleGraphInclusive_hopeDigraph`), and at-degrees
     $d^*(v_i)@v_k$ (`atDegree`).
   - Properties 1–3, Lemmas 1.1–1.2, and Corollary 1.3.

2. **Directed shortest paths, the Fisher Algorithm, and Jaconian transitions (`FisherAlgorithm.lean`)**:
   - Truncation invariance and monotonicity of directed shortest-path distance from $v_1$ in
     $J_n(1)$, and the greedy Step 7 shortest-path recurrence
     (`jacoGraph_dist_one_eq_succ_of_least_reach`).
   - Computable 6-column Fisher Algorithm (`FisherRow`, `fisherRow`, `fisherTable`) with Step 5
     early exit and full 6-column soundness (`fisherRow_spec`, `fisherRow_ent1`–`fisherRow_ent6`).
   - Proposition 2.1, an unconditional proof of conjectured Lemma 2.2 (resolving Open Problem 2),
     Theorem 2.3 (Morrie's Theorem), Proposition 2.4 ($\lvert \mathbb{J}(J_n(1))\rvert \le 3$),
     Corollary 2.5, Corollary 2.6, Proposition 2.7, Proposition 2.8, and Theorem 2.9.

3. **Beatty closed forms, late Section 2 results, and Zeckendorf theory (`Zeckendorf.lean`)**:
   - Golden-ratio Beatty closed forms $d^+(v_n) = \lfloor (n + 1)/\varphi \rfloor$,
     $\mathrm{reach}(v_n) = \lfloor (n + 1)\varphi \rfloor - 1$, and
     $\Delta(J_n(1)) = \lfloor (n + 2)/\varphi \rfloor - 1$.
   - Formalization and refutation on both branches of conjectured Theorem 2.10 (Open Problem 3),
     paired with the sharp universal three-value theorem
     $\Delta(J_{n+m}(1)) - (\Delta(J_n(1)) + \Delta(J_m(1))) \in \{-1, 0, 1\}$.
   - Theorem 2.11 (and the converse non-implication note on line 221), Theorem 2.12, Lemma 2.13,
     Theorem 2.14, and Theorem 2.15.
   - Theorem 3.1 (Bettina's Zeckendorf out-degree theorem), exact agreement of `jacoReach` with the
     Carlitz–Knuth Fibonacci successor shift `Nat.fibSuccShift`, Proposition 3.2(a)–(d) (with (a)–(c)
     proved unconditionally via Zeckendorf representations and (d) proved for all valid Fibonacci
     pairs except $(h, l) = (5, 5)$), and Open Problem 1 ($n = 5k$ maximum-degree partition on
     $P_0$, $P_1$, and general Beatty intervals).
   - Note on Open Problem 4 (`main.tex` line 288, *"Determine the number of spanning trees of
     $J_n(1)$"*): this final prompt proposes no candidate formula or conjecture and is therefore
     outside formal theorem scope.

See `## Formalization Notes` for statement discrepancies and formalization notes on `arXiv:1404.0484v1`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv-1404.0484.lean` | Public re-export of all paper modules |
| Section 1 (lines 52–97) | `Papers/arxiv_1404_0484/Defs.lean` | Definitions 1.1–1.7, Properties 1–3, Lemmas 1.1–1.2, Corollary 1.3 |
| Section 2, Part I (lines 98–198, 286) | `Papers/arxiv_1404_0484/FisherAlgorithm.lean` | Fisher Algorithm, Prop. 2.1, Lemma 2.2 (Open Problem 2), Thm. 2.3, Prop. 2.4, Cor. 2.5–2.6, Prop. 2.7–2.8, Thm. 2.9 |
| Section 2, Part II & Section 3 (lines 199–288) | `Papers/arxiv_1404_0484/Zeckendorf.lean` | Conjectured Thm. 2.10 (Open Problem 3), Thm. 2.11–2.12, Lemma 2.13, Thm. 2.14–2.15, Thm. 3.1, Prop. 3.2, Open Problem 1 |
