# Formalization of *Limits of Random Trees* (`arXiv:1401.2521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Attila Deák, *"Limits of random trees"*
(`arXiv:1401.2521v1`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero additional axioms. Every compiled definition, equation, remark, lemma, and theorem of the
paper is formalized inside `namespace Papers.arxiv_1401_2521`, together with repaired versions and
concrete counterexamples for eight minor statement discrepancies documented in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Limits of Random Trees*
- **Author(s)**: Attila Deák
- **Copyright**: Copyright © 2014 Attila Deák (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.2521 (`arXiv:1401.2521v1`); DOI:
  https://doi.org/10.1007/s10474-013-0321-0; *Acta Mathematica Hungarica*, 2013, Vol. 141, Issue
  1–2, pp. 185–201.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY
  3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

| Module | Contents |
|---|---|
| [`Papers/arxiv-1401.2521.lean`](Papers/arxiv_1401_2521/) | Root umbrella importing all 14 modules |
| [`Defs.lean`](Papers/arxiv_1401_2521/Defs.lean) | Local convergence (`HasRandomLocalLimit`), `deakTreeMeasure` (`Π_n`), Eq. (1), Lemma 1, Remark 1, Lemma 2 |
| [`Asymptotics.lean`](Papers/arxiv_1401_2521/Asymptotics.lean) | `forestBinomFactor` two-term Laurent expansion, fourth-moment cancellation, Stirling bounds, geometric sums |
| [`MarkovChain.lean`](Papers/arxiv_1401_2521/MarkovChain.lean) | Section 1 edge-swap Markov chain `(A_t^n)`: reversibility, stationarity of `Π_n`, irreducibility |
| [`MaxDegree.lean`](Papers/arxiv_1401_2521/MaxDegree.lean) | Section 3 Lemma 3, Lemma 4, Theorem 2 (`E[D(X_n)] ~ log_3 n`), Remark 5 (`3 log_3 n` tail), Notes 1–2 |
| [`ForestDefs.lean`](Papers/arxiv_1401_2521/ForestDefs.lean) | Labeled forest indicators, `forestCount`, `centeredForestIndicator`, `forestConst` (`H(r, F)`), Remark 3 |
| [`ForestProb.lean`](Papers/arxiv_1401_2521/ForestProb.lean) | Component-contraction bijection, Lemma 6, Eq. (29) |
| [`Gluing.lean`](Papers/arxiv_1401_2521/Gluing.lean) | Forest gluing `IsValidGluing`, repaired Lemma 7 (Eq. (4)), Remark 4 (Eqs. (5)–(7)), Notes 3–5 |
| [`LimitBallProb.lean`](Papers/arxiv_1401_2521/LimitBallProb.lean) | Section 5 `limitBallProb` (Eq. (32)), projective consistency (Eq. (33)), Note 8 counterexample |
| [`LimitMeasure.lean`](Papers/arxiv_1401_2521/LimitMeasure.lean) | Kolmogorov construction of `deakLimitMeasure` (`μ`, Lemma 8) |
| [`FourthMomentPatterns.lean`](Papers/arxiv_1401_2521/FourthMomentPatterns.lean) | Finite-family gluing, overlap graph component bound, inductive potential bound, block covariance |
| [`FourthMoment.lean`](Papers/arxiv_1401_2521/FourthMoment.lean) | Disjoint `j`-fold moments, Lemma 5, Theorem 3 / Remark 2, Note 6 counterexample |
| [`BallCounting.lean`](Papers/arxiv_1401_2521/BallCounting.lean) | Closed-ball counting via `leafRemExt` (Eqs. (30)–(31)), Note 7 counterexample |
| [`BallExpectation.lean`](Papers/arxiv_1401_2521/BallExpectation.lean) | Dominated convergence for truncated `forestCount` expectations (Eq. (32)) |
| [`RandomLocalLimit.lean`](Papers/arxiv_1401_2521/RandomLocalLimit.lean) | Theorem 1: `deakTree_hasRandomLocalLimit` and `deakTree_hasRandomLocalLimit_max` |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1401_2521`:

| Paper item (`main.tex`, `arXiv:1401.2521v1`) | Lean declaration(s) |
|---|---|
| Sec. 1 Markov chain `(A_t^n)` | `swapEdgeGraph_isTree`, `deakStepProb_stationary`, `deakChainStep_irreducible` |
| Sec. 2 Def. 1 (`ballProb`, `U(G)`, limit) | `ballProb`, `SimpleGraph.empiricalRootMeasure`, `HasRandomLocalLimit` |
| Sec. 2 Theorem 1 | `deakTree_hasRandomLocalLimit`, `deakTree_hasRandomLocalLimit_max` |
| Sec. 2 Eq. (1) | `sum_deakTreeWeight_degSeq`, `deakTreeMeasure_real_degSeq` |
| Sec. 2 Lemma 1 & Remark 1 | `sum_prod_posCompositions`, `deakTreeConst`, `sum_deakTreeWeight_eq_const` |
| Sec. 3 Lemma 2 | `deakTreeMeasure_real_deg_eq`, `deakTreeMeasure_real_deg_prefix`, `deakTreeMeasure_real_deg_singleton` |
| Sec. 3 Lemma 3 | `deakTreeMeasure_real_maxTreeDeg_gt_lt`, `lemma_maximum_also_becsles_counterexample` |
| Sec. 3 Lemma 4 | `deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`, `deakTreeMeasure_real_maxTreeDeg_le_eventually`, `lemma_maximum_felso_becsles_counterexample` |
| Sec. 3 Theorem 2 (`E[D(X_n)] ~ log_3 n`) | `tendsto_expect_maxTreeDeg_div_logb`, `expect_maxTreeDeg_asymptotic` |
| Sec. 4 Theorem 3 & Remark 2 | `labeled_tree_deviation` |
| Sec. 4 Lemma 5 | `fourth_moment_forestCount_le_eventually`, `fourth_moment_forestCount_le`, `fourth_moment_forestCount_isBigO`, `caseIV_gluing_overlap_counterexample` |
| Sec. 4 Lemma 6 | `deakTreeMeasure_real_hasLabeledForest`, `exists_const_hasLabeledForest_le` |
| Sec. 4 Lemma 7 (Eq. (4)), Remark 3, Remark 4 (Eqs. (5)–(7)) | `forestConst_disjointUnion`, `deakTreeMeasure_real_hasLabeledForest_cond`, `disjoint_forest_cond_sub_isBigO`, `exists_gluing_eq_remDeg_false_pos`, `exists_gluing_valid_ne_sum_remDeg`, `remark4_poly_P_ne` |
| Sec. 5 Eq. (29) | `integral_forestCount`, `integral_forestCount_tree` |
| Sec. 5 Eqs. (30)–(31), Remark 5 | `deakTreeMeasure_real_maxTreeDeg_ge_three_log_le`, `sum_forestCount_leafRemExt_eq_card`, `ballProb_empiricalRootMeasure_eq_sum_forestCount`, `neigh_stat_zero_remDeg_counterexample` |
| Sec. 5 Eq. (32) | `limitBallProb`, `tendsto_sum_forestCount_div_n`, `tendsto_integral_ballProb_empiricalRootMeasure` |
| Sec. 5 Eq. (33) & Lemma 8 | `tsum_limitBallProb_succ_eq`, `deakLimitMeasure`, `isProbabilityMeasure_deakLimitMeasure`, `deakLimitMeasure_compl_isInfiniteTree_eq_zero`, `exists_depthTwo_autCard_ne_parent_mul_fact` |

## Upstream Carriers & Dependencies

Built directly on canonical shared carriers (`PaperLib.Combinatorics.LabeledTree.Cayley`,
`PaperLib.Combinatorics.LocalGraphTopology.Completeness`,
`PaperLib.Combinatorics.LocalGraphTopology.LocalWeakConvergence`,
`PaperLib.Combinatorics.SimpleGraph.RootedTree`, and
`TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat`) without introducing external axioms (`#print
axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`).

## Verification

Verified on the full module target `'Papers.arxiv_1401_2521'`:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_1401_2521'`
- `lake exe axioms --module 'Papers.arxiv_1401_2521'`

## Formalization Notes

Eight minor statement and proof discrepancies observed while formalizing Attila Deák, *"Limits of
random trees"* (`arXiv:1401.2521v1`, *Acta Math. Hungar.* 141 (2013), 185–201;
`main.tex`) are documented below. Every repaired result and explicit
counterexample is formally proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Lemma 3 lower bound on $k$ (`main.tex:181, 189–191`)**:
   The statement
   $$\mathbb{P}(D > k) < (1 + \delta)\frac{4}{3}\frac{k}{3^k}n$$
   implicitly requires $k \ge 1$: at $k = 0$, every tree on $n \ge 2$ vertices has
   $D(T) \ge 1 > 0$, so $\mathbb{P}(D > 0) = 1$ whereas the right-hand side evaluates to $0$.
   Furthermore, the proof's intermediate inequality $(2k + 3)/3^{k+1} \le (4/3)(k/3^k)$ requires
   $k \ge 2$ ($2k + 3 \le 4k$), whereas at $k = 1$ the claimed bound holds for every $n \ge 2$
   (trivially at $n = 2$, where $D(T) = 1$ gives $\mathbb{P}(D > 1) = 0 < (8/9)(1 + \delta)$, and
   for $n \ge 3$ directly from the coarse bound $\mathbb{P}(D > 1) \le 1 < (4/9)(1 + \delta)n$).
   - Counterexample: [`Papers.arxiv_1401_2521.lemma_maximum_also_becsles_counterexample`](Papers/arxiv_1401_2521/MaxDegree.lean#L236-L248)
   - Repaired theorem: [`Papers.arxiv_1401_2521.deakTreeMeasure_real_maxTreeDeg_gt_lt`](Papers/arxiv_1401_2521/MaxDegree.lean#L197-L230) (requiring `1 ≤ k`, with `n > n₀` and `2 ≤ n`).

2. **Lemma 4 small-$n$ constant (`main.tex:195, 211–213`)**:
   The unquantified inequality
   $$\mathbb{P}(D \le k) < \frac{1}{9}\sqrt{n}\,\exp\left\{-n\frac{4}{9}\frac{k+1}{3^k}\right\}$$
   does not hold for small $n$: at $n = 2, k = 1$, $\mathbb{P}(D \le 1) = 1$, while
   $\frac{1}{9}\sqrt{2}\exp(-16/27) < \frac{2}{9} < 1$, because Stirling's asymptotic for
   $\frac{1}{9}(27/4)^n / \binom{3n-3}{n-2}$ carries leading constant $\sqrt{3\pi}$ rather than
   $1/9$.
   - Counterexample: [`Papers.arxiv_1401_2521.lemma_maximum_felso_becsles_counterexample`](Papers/arxiv_1401_2521/MaxDegree.lean#L601-L622)
   - Repaired theorems: [`Papers.arxiv_1401_2521.deakTreeMeasure_real_maxTreeDeg_le_const_sqrt_exp`](Papers/arxiv_1401_2521/MaxDegree.lean#L517-L532)
     (uniform positive constant $C$ for all $n \ge 2$) and
     [`Papers.arxiv_1401_2521.deakTreeMeasure_real_maxTreeDeg_le_eventually`](Papers/arxiv_1401_2521/MaxDegree.lean#L537-L596)
     (exact constant $1/9$ for sufficiently large $n$).

3. **Section 4 gluing degree-feasibility condition (`main.tex:252–253`, Lemma 7)**:
   In addition to acyclicity of $F_{1,2} = g(F_1, F_2)$ and total target-degree consistency
   $d_i^{F_1} + r_i = d_j^{F_2} + r'_j$ at overlapping vertices, a valid gluing requires the merged
   graph degree at every vertex not to exceed its target degree:
   $d_v^{F_{1,2}} \le d_v^{\mathrm{target}}$ (equivalently, non-negative remainder degree
   $r_{1,2}(v) \ge 0$). On $n = 6$ with $F_1 = F_2 = K_2$ and $r_1 = r_2 = (0, 1)$ glued at vertex
   $0$, the glued graph $P_3$ is a tree and target degrees agree, yet vertex $0$ has glued degree
   $2 > 1$, so the joint occurrence event is empty (conditional probability $0$) whereas the naive
   ratio in Eq. (4) evaluates to $2/15 > 0$.
   - Counterexample: [`Papers.arxiv_1401_2521.exists_gluing_eq_remDeg_false_pos`](Papers/arxiv_1401_2521/Gluing.lean#L760-L794)
   - Repaired predicate: [`Papers.arxiv_1401_2521.IsValidGluing`](Papers/arxiv_1401_2521/Gluing.lean#L92-L94).

4. **Section 4 glued remainder degrees in Lemma 7 (`main.tex:349–358`, Eq. (4))**:
   When two labeled forests share a vertex $v$ through overlapping edges, edges present in only one
   of $F_1, F_2$ contribute to the remainder degree of that factor and become internal edges of
   $F_{1,2}$. Thus the true remainder degree of $F_{1,2}$ at $v$ is
   $$r_{1,2}(v) = \bigl(d_v^{F_1} + r_v^{(1)}\bigr) - d_v^{F_{1,2}},$$
   rather than taking $r_{1,2}(v) = r_v^{(1)}$. On $n = 6$ with $F_1 = F_2 = K_2$,
   $r_1 = r_2 = (1, 1)$ glued at vertex $0$, the true parameters are
   $(R_{1,2}, H_{1,2}, \text{cond}) = (2, 16, 1/9)$, whereas retaining $r_{1,2} = (1, 1, 1)$ gives
   $(3, 72, 1/12)$.
   - Counterexample: [`Papers.arxiv_1401_2521.exists_gluing_valid_ne_sum_remDeg`](Papers/arxiv_1401_2521/Gluing.lean#L798-L843)
   - Repaired conditional formula: [`Papers.arxiv_1401_2521.deakTreeMeasure_real_hasLabeledForest_cond`](Papers/arxiv_1401_2521/Gluing.lean#L199-L218).

5. **Remark 4 rational expansion coefficients (`main.tex:373–390`, Eq. (5))**:
   In the binomial expression (`main.tex:375–376`), the lower indices omit the factor of $2$ on $c$
   ($n - R - m + c - 2$ instead of $n - R - m + 2c - 2$), and the displayed formula for the
   $n^{\deg - 1}$ coefficient in $P(n; x_1, \dots, x_6)$ (`main.tex:387–390`, captured in
   `deakPolyPCoeff`) differs by $+1$ at $(3, 3, 1, 2, 2, 1)$, giving $31/2$ instead of the true
   coefficient $29/2$ in the $n^3$ term (equivalently, $-29/2$ in the subtracted expression).
   - Counterexample: [`Papers.arxiv_1401_2521.remark4_poly_P_ne`](Papers/arxiv_1401_2521/Gluing.lean#L847-L883)
   - Repaired two-term expansion and asymptotic bounds:
     [`Papers.arxiv_1401_2521.forestBinomFactor_asymptotic_two_terms`](Papers/arxiv_1401_2521/Asymptotics.lean#L441-L478) and
     [`Papers.arxiv_1401_2521.disjoint_forest_cond_sub_isBigO`](Papers/arxiv_1401_2521/Gluing.lean#L628-L644).

6. **Lemma 5 Case IV overlap claim (`main.tex:636, 639`)**:
   Case IV assumes $|S_2 \cap S_3| = i \ge 1$ and $|S_3 \cap S_4| = j \ge 1$ with $S_1$ disjoint
   from $S_2 \cup S_3 \cup S_4$, and remarks that $(S_2 \cup S_4) \setminus S_3 = \emptyset$ and
   $|S_1 \cup S_2 \cup S_3 \cup S_4| = 4k - i - j + l$. In fact, two copies $S_2, S_4$ can intersect
   $S_3$ and also share vertices outside $S_3$ while gluing into a valid tree. For instance, on
   $T = P_3$ ($0 - 1 - 2$) with $S_1 = [4, 5, 6]$, $S_2 = [0, 1, 2]$, $S_3 = [0, 1, 3]$, and
   $S_4 = [2, 1, 3]$ in $[7]$, $g(T_{S_2}, T_{S_3}, T_{S_4})$ is a valid 4-star tree, yet
   $(S_2 \cup S_4) \setminus S_3 = \{2\} \neq \emptyset$,
   $(S_2 \cap S_4) \setminus S_3 = \{2\} \neq \emptyset$, and
   $|S_1 \cup S_2 \cup S_3 \cup S_4| = 7 \neq 4 \cdot 3 - 2 - 2 + 1 = 9$.
   - Counterexample: [`Papers.arxiv_1401_2521.caseIV_gluing_overlap_counterexample`](Papers/arxiv_1401_2521/FourthMoment.lean#L1368-L1474)
   - Repaired proof of Lemma 5: the inductive overlap-graph potential inequality
     [`Papers.arxiv_1401_2521.card_familyVerts_sub_card_connectedComponent_le`](Papers/arxiv_1401_2521/FourthMomentPatterns.lean#L724-L761)
     bounds all overlap configurations uniformly across component counts $c \le 2$, $c = 3$, and
     $c = 4$, establishing
     [`Papers.arxiv_1401_2521.fourth_moment_forestCount_isBigO`](Papers/arxiv_1401_2521/FourthMoment.lean#L1097-L1107).

7. **Section 5 boundary remainder-degree lower index (`main.tex:736–738, 751–753`, Eqs. (30)–(31))**:
   The summation over boundary remainder degrees $r_i$ at leaves of $T_x^l$ is written starting at
   $r_i = 1$, whereas a leaf of $T_x^l$ mapped to a degree-$1$ leaf in $X_n$ has $r_i = 0$. On the
   $3$-path $0 - 1 - 2$ rooted at $1$ with radius $l = 1$, summing over $r_i \ge 1$ gives $0$,
   whereas summing over $r_i \ge 0$ yields $|\mathrm{Aut}(G_0, 1)| \cdot 1 = 2$ (matching the
   $r_i \ge 0$ geometric series giving Eq. (32)).
   - Counterexample: [`Papers.arxiv_1401_2521.neigh_stat_zero_remDeg_counterexample`](Papers/arxiv_1401_2521/BallCounting.lean#L700-L900)
   - Repaired counting identity: [`Papers.arxiv_1401_2521.sum_forestCount_leafRemExt_eq_card`](Papers/arxiv_1401_2521/BallCounting.lean#L532-L547).

8. **Section 5 Eq. (33) ball radius and automorphism factorization in Lemma 8 (`main.tex:791, 796–797`)**:
   In Eq. (33) (`main.tex:791`), the summation index writes $B_{T_x^l}(x, l) \cong T_x^{l-1}$,
   a minor radius-index typo for $B_{T_x^l}(x, l-1) \cong T_x^{l-1}$. Moreover, in the proof of
   projective consistency, the stated intermediate identity
   $$|\mathrm{Aut}(T_x^l)| = |\mathrm{Aut}(T_x^l \setminus T_l)| \prod_{i \in T_l} (d_i - 1)!$$
   indexes the product by $T_l$ (whose vertices have degree $1$, so $(d_i - 1)! = 1$) rather than
   $T_{l-1}$, and omits the stabilizer reduction: an automorphism of $T_x^{l-1}$ extends to $T_x^l$
   if and only if it stabilizes the child-count assignment on $T_{l-1}$. For a depth-$2$ tree with
   root degree $2$ whose two children have $1$ and $0$ children respectively,
   $|\mathrm{Aut}(T_x^2)| = 1$ while
   $|\mathrm{Aut}(T_x^1)| \prod_{i \in T_1} (d_i - 1)! = 2 \cdot 1 = 2$. Grouping isomorphism
   classes by orbit-stabilizer replaces $|\mathrm{Aut}(T_x^{l-1})|$ with $|\mathrm{Stab}(c)|$, which
   cancels the orbit cardinality $|\mathrm{Aut}(T_x^{l-1})| / |\mathrm{Stab}(c)|$ in Eq. (33).
   - Counterexample: [`Papers.arxiv_1401_2521.exists_depthTwo_autCard_ne_parent_mul_fact`](Papers/arxiv_1401_2521/LimitBallProb.lean#L1210-L1280)
   - Repaired projective consistency: [`Papers.arxiv_1401_2521.tsum_limitBallProb_succ_eq`](Papers/arxiv_1401_2521/LimitBallProb.lean#L1055-L1183).
