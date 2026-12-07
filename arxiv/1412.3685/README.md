# Acyclic Orientations and Poly-Bernoulli Numbers (`arXiv:1412.3685v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, and R. U. Schumacher,
*"Acyclic orientations and poly-Bernoulli numbers"* (`arXiv:1412.3685v3`).

## Formalization Notes

The notes below record implicit domain bounds and minor typographical adjustments encountered when
formalizing `arXiv:1412.3685v3` (`https://arxiv.org/abs/1412.3685`, submitted December 11, 2014;
revised November 7, 2022). Every repaired statement is paired with a concrete witness showing why
the guard or adjustment is needed.

### 1. Lemma 2.3 (Stirling Log-Concavity): Implicit Domain Guard

- **Location**: Section 2 (*Preliminary results*), Lemma 2.3, Equation (2).
- **Note**: The strict inequality $S(n - 1, k - 1)^2 > S(n - 1, k - 2)\, S(n - 1, k)$ requires
  $2 \le k \le n$ (equivalently $1 \le k' \le n'$ in $S(n', k')^2 > S(n', k' - 1)\, S(n', k' + 1)$).
  Outside this range both sides vanish when $k = 1$ or $k > n$ (for example, at $n = 4$, $k = 1$
  gives $0^2 = 0 \cdot 1$, and $k = 5$ gives $0^2 = 1 \cdot 0$).
- **Formalization**: `Papers.arxiv_1412_3685.stirlingSecond_logConcave` (and
  `stirlingSecond_sq_gt_mul`) states the inequality with explicit domain guards, and
  `stirlingSecond_logConcave_boundary_counterexample` records the boundary cases at $k = 1$ and
  $k = 5$ for $n = 4$.

### 2. Lemma 3.8 (Stirling Ratio Inequality): Sign Typo and Domain Guard

- **Location**: Section 3.4 (*Unimodality of $B_k^{(-n+k)}$ and of $a(K_{k, n-k})$*), Lemma 3.8.
- **Note**: The printed first line writes a minus sign in the middle expression,
  $$\frac{S(n - 1, k - 1)}{S(n - 1, k)} > \frac{S(n, k - 1)}{S(n, k)} - \frac{S(n - 1, k - 1)}{S(n, k)} > \frac{S(n, k - 1)}{S(n, k)},$$
  whereas the proof immediately below Equation (3) establishes
  $S(n - 1, k - 1)\, S(n, k) - S(n - 1, k)\, S(n, k - 1) > S(n - 1, k)\, S(n - 1, k - 1)$,
  which upon dividing by $S(n - 1, k)\, S(n, k) > 0$ yields a **plus** sign:
  $$\frac{S(n - 1, k - 1)}{S(n - 1, k)} > \frac{S(n, k - 1)}{S(n, k)} + \frac{S(n - 1, k - 1)}{S(n, k)} > \frac{S(n, k - 1)}{S(n, k)},$$
  for $2 \le k \le n - 1$ (so both denominators are positive and Lemma 2.3 applies). With the
  printed minus sign, the second inequality fails at $(n, k) = (4, 3)$, where
  $\frac{S(4, 2)}{S(4, 3)} - \frac{S(3, 2)}{S(4, 3)} = \frac{7 - 3}{6} = \frac{2}{3} < \frac{7}{6} = \frac{S(4, 2)}{S(4, 3)}$.
- **Formalization**: `Papers.arxiv_1412_3685.stirlingSecond_ratio_gt_add` and
  `stirlingSecond_ratio_strictAnti` formalize the proof's intended `+` form for $2 \le k \le n - 1$,
  paired with `lemma3_8_literal_sign_counterexample` at $(n, k) = (4, 3)$.

### 3. Lemma 3.9 (Shifted Stirling Product Inequality): Implicit Bounds

- **Location**: Section 3.4, Lemma 3.9.
- **Note**: For $n_1 \le n_2$, the strict inequality
  $S(n_1, k)\, S(n_2, k) > S(n_1 - m, k)\, S(n_2 + m, k)$ requires $1 \le m \le n_1 - 1$ and
  $2 \le k \le n_1$. Equality holds at $m = 0$, at $k = 1$ (where both sides equal $1$), and for
  $k > n_1$ (where both sides vanish); the weak inequality $\ge$ holds for all $k \in \mathbb{N}$
  and $m \le n_1$.
- **Formalization**: `Papers.arxiv_1412_3685.stirlingSecond_mul_lt_of_shift` proves the strict
  inequality under `1 ≤ m`, `m ≤ n₁ - 1`, `2 ≤ k`, `k ≤ n₁`, `stirlingSecond_mul_le_of_shift`
  proves the unrestricted weak inequality for `m ≤ n₁`, and `lemma3_9_boundary_counterexamples`
  witnesses equality at `k = 1`, `m = 0`, and `k > n₁`.

### 4. Corollary 4.8 (Join Chromatic Polynomial in Falling-Factorial Form): Printed Typo and Range

- **Location**: Section 4.3 (*An algorithm to compute the number of acyclic orientations of
  $r$-partite graphs*), Corollary 4.8.
- **Note**: Corollary 4.8 prints
  $$P_{G + H}(q) = (-1)^q \sum \binom{q}{s + 1} \frac{(-1)^s}{s!} P_G(s) \frac{(-1)^t}{t!} P_H(t),$$
  omitting the summation bound $s + t \le q$ and printing the binomial coefficient
  $\binom{q}{s + 1}$ in place of the falling factorial $(q)_{s + t} = q! / (q - s - t)!$ (both the
  bound $s + t \le q$ and the falling factorial $(q)_{s + t}$ appear as intended in the immediately
  following Corollary 4.9). On $G = N_2$, $H = N_1$ (so $G + H \cong K_{2, 1}$) at $q = 2$, the
  literal sum with $\binom{q}{s + 1}$ (or even $\binom{q}{s + t}$) evaluates to $1$, whereas
  $P_{K_{2, 1}}(2) = 2$.
- **Formalization**: `Papers.arxiv_1412_3685.eval_chromaticPolynomial_join_descFactorial`
  proves the repaired falling-factorial identity over $s + t \le q$, paired with
  `corollary4_8_literal_typo_counterexample` witnessing $1 \ne 2$ on $K_{2, 1}$ at $q = 2$.

### 5. Minor Editorial Notes

- **Corollary 4.5** repeats the statement of **Corollary 4.4** verbatim; both are represented by
  `acyclicOrientationCount_completeBipartiteGraph_eq_sup_delete_add_tripartite_sub` (and its
  additive and integer rearrangements).
- **Theorem 4.6** refers in prose to $K_{n_1 - 1, n_2 - 1, 1}$ as a "complete bipartite graph";
  this denotes the complete tripartite graph $K_{n_1 - 1, n_2 - 1, 1}$ of Section 4.2 and Lemma 4.2.
- The open conjectures of Sections 3.4 and 5 (Conjecture 3.10, Conjecture 3.11, the Section 5
  balanced-neighbor conjecture, and the Hanging Curtains Conjecture) are formalized as `Prop`
  definitions in `ExtremalConjecture.lean` (for the Hanging Curtains Conjecture, the two precise
  clauses — Turán maximality and discrete strict concavity at Turán points — are stated formally,
  while the informal "roughly convex between successive Turán points" remark is left in prose).

## Source & Attribution

- **Title**: *Acyclic orientations and poly-Bernoulli numbers*
- **Authors / Creators**: Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, and R. U. Schumacher
- **Source e-print**: [https://arxiv.org/abs/1412.3685](https://arxiv.org/abs/1412.3685)
  (formalized version: `arXiv:1412.3685v3`, submitted December 11, 2014; revised November 7, 2022)
- **Copyright**: Copyright © 2014–2022 Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, and
  R. U. Schumacher (retained under the source license).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is licensed "as-is" without warranties of any kind,
  as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0.
- **Adaptation & Modification Notice**: The Lean 4 modules under `Papers/arxiv-1412.3685/` (and
  `Papers/arxiv-1412.3685.lean`) together with `README.md` constitute an AI-generated formal
  mathematical adaptation modified from `arXiv:1412.3685v3`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission or
  endorsement by the original authors or licensors.

## Mathematical Scope & Foundations

Every lemma, theorem, corollary, cited external theorem, closed-form identity, and numerical table
in `arXiv:1412.3685v3` is formalized unconditionally in **Lean with standard axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and all
paper declarations scoped inside `namespace Papers.arxiv_1412_3685`:

1. **Preliminaries (Section 2)**:
   - Lemma 2.1 (Stanley's deletion–contraction formula) and Stanley's chromatic-reciprocity theorem
     $(-1)^n P_G(-1) = a(G)$ from `PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial`.
   - Lemma 2.2 (Stirling recurrence) from Mathlib (`Nat.stirlingSecond_succ_succ`), and Lemma 2.3
     (strict log-concavity of Stirling numbers of the second kind) proved unconditionally in
     `Unimodality.lean`.
2. **Complete bipartite graphs, poly-Bernoulli numbers, lonesum matrices, and unimodality
   (Section 3)**:
   - Theorem 3.1:
     $$a(K_{n_1, n_2}) = \sum_{j=1}^{\min\{n_1+1, n_2+1\}} (j - 1)!^2\, S(n_1 + 1, j)\, S(n_2 + 1, j),$$
     proved via the dummy-augmented alternating-block bijection `completeBipartiteBlockEquiv`.
   - Theorem 3.2 (Kaneko's formula and duality $B_n^{(-m)} = B_m^{(-n)}$) from
     `PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder` and Theorem 3.3 identifying
     $a(K_{n_1, n_2}) = B_{n_1}^{(-n_2)} = B_{n_2}^{(-n_1)}$.
   - Theorem 3.4 (Brewbaker's poly-Bernoulli enumeration of lonesum matrices) and Theorem 3.5
     (directed $4$-cycle chord shortening and explicit bijection between acyclic orientations of
     $K_{\alpha, \beta}$ and lonesum matrices via Ryser's theorem in
     `PaperLib.Combinatorics.GaleRyser.Lonesum`).
   - Theorem 3.6, Corollary 3.7, Lemma 3.8, and Lemma 3.9: unimodality of $a(K_{k, n-k})$ and
     $B_k^{(-(n-k))}$ and unique maximality of the Turán graph $T_2(n)$ among complete bipartite
     graphs on $n$ vertices.
   - Conjectures 3.10 and 3.11 formalized as `Prop` predicates, with the $r = 2$ case of
     Conjecture 3.10 proved unconditionally in `completeRPartiteTuranMaxConjecture_two`.
3. **Local optimality, complete tripartite graphs $K_{n_1-1, n_2-1, 1}$, and join chromatic
   polynomials (Section 4)**:
   - Theorem 4.1, Lemma 4.2, Lemma 4.3 (Equations (4)–(6)), and Corollaries 4.4–4.5: graph
     identities $K_{n_1, n_2, 1} \cong K_{n_1+1, n_2+1}/e \cong K_{n_1, n_2} + N_1 \cong
     K_{n_1, n_2+1} \cup E_2$, deletion–contraction relations for $K_{n_1, n_2} + e_1$,
     $K_{n_1, n_2} + e_1 - e$, and $K_{n_1, n_2} - e$, and local optimality
     $a(K_{n_1, n_2}) > a(K_{n_1, n_2} + e_1 - e)$ for $n_1, n_2 \ge 2$.
   - Theorem 4.6: flippable-edge enumeration $X$ and exact formulas
     $a(K_{n_1-1, n_2-1, 1}) = \frac{1}{2} X$ and $a(K_{n_1, n_2} - e) = a(K_{n_1, n_2}) - \frac{1}{2} X$.
   - Theorem 4.7, Corollary 4.8 (repaired), and Corollary 4.9: Inclusion–Exclusion for exact-color
     counts $P_G^*(q)$, symmetric trinomial and falling-factorial formulas for $P_{G + H}(q)$ on
     `SimpleGraph.join`, and the complete bipartite specialization $P_{K_{m, n}}(q)$.
4. **Computational evidence, tables, and Hanging Curtains Conjecture (Section 5 & Appendix A)**:
   - Closed forms $a(K_{1, n}) = 2^n$, $a(K_{2, n} + e_1) = 2 \cdot 3^n$, and
     $a(K_{2, n}) = 2 \cdot 3^n - 2^n$, full verification of Table 1 ($a(K_{n_1, n_2})$), Table 3
     ($a(K_{n_1, n_2} + e_1)$), and Table 4 ($a(K_{n_1, n_2} - e)$) across $2 \le n_1, n_2 \le 7$,
     and Table 2 separation witness $a(K_{3, 5}) = 4718 < 5000 = a(K_{4, 4} - e)$.
   - Hanging Curtains Conjecture and balanced-bipartite maximization conjectures formalized as
     `Prop` predicates, with unconditional proofs for $n_1 + n_2 \le 4$ and sharpness of
     $|n_1 - n_2| \le 1$ at $(2, 4)$ via $K_{3, 3} - e$.

## Module Organization

All declarations below live inside `namespace Papers.arxiv_1412_3685` unless noted as `PaperLib`.

| Section in `arXiv:1412.3685v3` | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv-1412.3685.lean` | Re-exports all seven paper modules |
| Sections 3.1, 3.2, 4.1 (Eq. 4), 5 (Table 1), App. A (Table 3) | `Papers/arxiv_1412_3685/BipartiteCount.lean` | `completeBipartiteBlockEquiv`, `acyclicOrientationCount_completeBipartiteGraph_fin`, `acyclicOrientationCount_completeBipartiteGraph_sup_edge`, `acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli`, `acyclicOrientationCount_completeBipartiteGraph_table_one`, `acyclicOrientationCount_completeBipartiteGraph_sup_edge_table_three` |
| Sections 2 (Lemma 2.3), 3.4 (Thm 3.6, Cor 3.7, Lemmas 3.8–3.9) | `Papers/arxiv_1412_3685/Unimodality.lean` | `stirlingSecond_logConcave`, `stirlingSecond_ratio_gt_add`, `stirlingSecond_mul_lt_of_shift`, `acyclicOrientationCount_completeBipartiteGraph_le_turanGraph`, `isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph`, `isUnimodalOn_intPolyBernoulli_diag` |
| Sections 4.2 ($X$ and $K_{n_1, n_2} - e$), App. A (Table 4) | `Papers/arxiv_1412_3685/EdgeDeletion.lean` | `bipartiteEdgeFlipFormula`, `bipartiteFlippableCount_fin_eq_formula`, `acyclicOrientationCount_completeBipartiteGraph_deleteEdge`, `acyclicOrientationCount_completeBipartiteGraph_deleteEdge_table_four` |
| Sections 4.1 (Thm 4.1, Lemmas 4.2–4.3, Cors 4.4–4.5), 4.2 (Thm 4.6) | `Papers/arxiv_1412_3685/TripartiteAndLocalOptimality.lean` | `completeTripartiteGraph`, `completeBipartiteContractEdgeIsoTripartite`, `completeTripartiteGraphIsoJoinBot`, `acyclicOrientationCount_completeBipartiteGraph_gt_sup_edge_deleteEdge`, `acyclicOrientationCount_completeTripartiteGraph_one` |
| Section 4.3 (Thm 4.7, Cors 4.8–4.9) | `Papers/arxiv_1412_3685/JoinChromatic.lean` | `exactChromaticCount`, `exactChromaticCount_eq_sum_alternating`, `eval_chromaticPolynomial_join`, `eval_chromaticPolynomial_join_descFactorial`, `corollary4_8_literal_typo_counterexample`, `eval_chromaticPolynomial_completeBipartiteGraph_descFactorial` |
| Section 3.3 (Thm 3.5) | `Papers/arxiv_1412_3685/LonesumBijection.lean` | `isAcyclic_iff_not_hasBipartiteFourCycle`, `completeBipartiteAcyclicOrientationEquivLonesum`, `card_lonesum_fin_eq_acyclicOrientationCount` |
| Sections 3.3 (Thm 3.4), 3.4 (Conjs 3.10–3.11), 5 (Table 2, Hanging Curtains) | `Papers/arxiv_1412_3685/ExtremalConjecture.lean` | `card_isLonesum_eq_intPolyBernoulli`, `CompleteRPartiteTuranMaxConjecture`, `completeRPartiteTuranMaxConjecture_two`, `JoinMonotoneAcyclicOrientationConjecture`, `HangingCurtainsConjecture`, `BalancedBipartiteMaxAcyclicOrientationConjecture`, `balancedBipartiteMaxAcyclicOrientationConjecture_of_add_le_four`, `not_balancedBipartiteMaxAcyclicOrientationAt_two_four` |
| Shared foundations (`PaperLib`) | `PaperLib/NumberTheory/BernoulliPolynomial/NegativeOrder.lean`, `PaperLib/Combinatorics/GaleRyser/Lonesum.lean`, `PaperLib/Combinatorics/SimpleGraph/ChromaticPolynomial.lean`, `PaperLib/Combinatorics/StructuralDecomposition/Modular.lean` | `Bernoulli.intPolyBernoulli`, `Bernoulli.intPolyBernoulli_neg_natCast`, `Matrix.IsLonesum`, `Matrix.isLonesum_iff_not_hasAlternatingTwoByTwo`, `SimpleGraph.acyclicOrientationCount`, `SimpleGraph.chromaticPolynomial`, `SimpleGraph.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one`, `SimpleGraph.join` |
