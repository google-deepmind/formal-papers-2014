# Formalization of *On univoque points for self-similar sets* (`arXiv:1406.3263v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record three minor definitional and boundary discrepancies in the compiled LaTeX source of Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar sets* (`arXiv:1406.3263v2`, `univoquecoding.tex`, submitted 2014-06-12, updated 2014-06-30), together with compiling counterexamples and sharp amended formulations in `namespace Papers.arxiv_1406_3263`.

### 1. Greedy Digit Clamping at $x \ge 1$ and Integer Bases $\beta$ (Section 4, Definition 4.1)

- **Source location**: `univoquecoding.tex`, Section 4, Definition 4.1 (lines 339–349).
- **Note**: The preprint defines $G(x) = \beta x - [\beta]$ on $[1, (\lceil \beta \rceil - 1)/(\beta - 1)]$ and sets $a_n(x) = [\beta G^{n-1}(x)]$, where $[\cdot]$ denotes the integer part.
  1. For non-integer $\beta > 1$ and $x \in [(\lceil \beta \rceil - 1)/\beta, (\lceil \beta \rceil - 1)/(\beta - 1)]$, the un-clamped integer part $[\beta x]$ can equal $\lceil \beta \rceil$, which lies outside the digit alphabet $\{0, \dots, \lceil \beta \rceil - 1\}$. For instance, at $\beta = 3/2$ ($\lceil 3/2 \rceil = 2$, $\mathcal{A}_{3/2} = [0, 2]$) and $x = 2 \in \mathcal{A}_{3/2}$, $\lfloor (3/2) \cdot 2 \rfloor_+ = 3 \notin \{0, 1\}$.
  2. For integer $\beta \ge 2$ and $x = 1 \in \mathcal{A}_\beta = [0, 1]$, $[\beta] = \beta$ exceeds the maximum alphabet digit $\lceil \beta \rceil - 1 = \beta - 1$, yielding $\beta \cdot 1 - [\beta] = 0$ instead of $\beta \cdot 1 - (\beta - 1) = 1$.
- **Compiling counterexample**: `Papers.arxiv_1406_3263.errata_preprint_greedyDigit_three_halves` in [`BetaExpansions.lean`](Papers/arxiv_1406_3263/BetaExpansions.lean).
- **Formalized statement**: Clamp the greedy digit at $\lceil \beta \rceil_+ - 1$ via $a_1(x) = \min(\lfloor \beta x \rfloor_+, \lceil \beta \rceil_+ - 1)$ and $G(x) = \beta x - a_1(x)$ (`betaGreedyDigitNat` and `betaGreedyMap` in [`BetaExpansions.lean`](Papers/arxiv_1406_3263/BetaExpansions.lean)), which coincides with $\lfloor \beta x \rfloor_+$ on $[0, (\lceil \beta \rceil_+ - 1)/\beta)$ and maps $[(\lceil \beta \rceil_+ - 1)/\beta, (\lceil \beta \rceil_+ - 1)/(\beta - 1)]$ into $\mathcal{A}_\beta$ with digit $\lceil \beta \rceil_+ - 1$.

### 2. Left Endpoint of the Invariant Core Interval $U_\beta$ (Section 4)

- **Source location**: `univoquecoding.tex`, Section 4 (lines 388 and 409–410).
- **Note**: The preprint writes $[(\lceil \beta \rceil - 1 - \beta)(\beta - 1)^{-1}, 1]$ for the invariant core subinterval on which $U_\beta$ and $\widetilde{U}_\beta$ are defined. At $\beta = 3/2$ ($\lceil 3/2 \rceil = 2$, $\mathcal{A}_{3/2} = [0, 2]$), $(\lceil \beta \rceil - 1 - \beta)/(\beta - 1) = (2 - 1 - 3/2)/(1/2) = -1 \notin \mathcal{A}_{3/2}$. Under the digit-complement symmetry $x \mapsto (\lceil \beta \rceil - 1)/(\beta - 1) - x$ sending $1$ to the left endpoint, the numerator is $\lceil \beta \rceil - \beta$ rather than $\lceil \beta \rceil - 1 - \beta$.
- **Compiling counterexample**: `Papers.arxiv_1406_3263.errata_preprint_coreInterval_three_halves` in [`BetaGeneric.lean`](Papers/arxiv_1406_3263/BetaGeneric.lean).
- **Formalized statement**: Define the core left endpoint as $c_\beta = (\lceil \beta \rceil_+ - 1)/(\beta - 1) - 1 = (\lceil \beta \rceil_+ - \beta)/(\beta - 1) \ge 0$ (`betaCoreLeft` and `betaCoreInterval` in [`BetaSubshift.lean`](Papers/arxiv_1406_3263/BetaSubshift.lean)), which lies in $\mathcal{A}_\beta = [0, d_\beta]$ for all $\beta > 1$ (with $c_\beta \in [0, 1)$ for $\beta > 3/2$, $c_{3/2} = 1$, and $c_\beta > 1$ for $\beta \in (1, 3/2)$).

### 3. Strict Lexicographic Inequalities at the Closed-Interval Endpoints $\{c_\beta, 1\}$ (Section 4, Theorem 4.5)

- **Source location**: `univoquecoding.tex`, Section 4, Theorem 4.5 (lines 409–411).
- **Note**: Theorem 4.5 states that for any coding $(a_n)_{n=1}^\infty$ of $x \in [c_\beta, 1]$, $(a_n)_{n=1}^\infty \in \widetilde{U}_\beta$ if and only if $(\varepsilon_n)_{n=1}^\infty < \sigma^k((a_n)_{n=1}^\infty) < (\alpha_n)_{n=1}^\infty$ for all $k \ge 0$. Whenever $1 \in U_\beta$ (and hence $c_\beta \in U_\beta$ by reflection), the greedy expansion $\alpha = (\alpha_n)_{n=1}^\infty$ of $1$ satisfies $\pi(\alpha) = 1 \in [c_\beta, 1]$ and $\alpha \in \widetilde{U}_\beta$, yet the strict inequality $\sigma^0(\alpha) <_{\mathrm{lex}} \alpha$ fails at $k = 0$ because $\alpha <_{\mathrm{lex}} \alpha$ is false (and symmetrically $\varepsilon <_{\mathrm{lex}} \varepsilon$ fails at $x = c_\beta$). In particular, for the root $\beta_0 \in (1.9, 1.91)$ of $t^4 - t^3 - 2t^2 + 1 = 0$, $\alpha(\beta_0) = 11(10)^\infty$ has infinitely many $1$'s and $1 \in U_{\beta_0}$.
- **Compiling counterexample**: `Papers.arxiv_1406_3263.errata_uniquecodings_closed_endpoint_one` in [`BetaGeneric.lean`](Papers/arxiv_1406_3263/BetaGeneric.lean).
- **Formalized statement**: State the strict lexicographic characterization on the open core interval $(c_\beta, 1)$ (`betaCoreOpenInterval β`, formalized in `mem_betaCoreUniqueCodingSet_iff_lexLt` in [`BetaSubshift.lean`](Papers/arxiv_1406_3263/BetaSubshift.lean)), where $(\varepsilon_n) <_{\mathrm{lex}} \sigma^k(a) <_{\mathrm{lex}} (\alpha_n)$ for all $k \ge 0$ holds if and only if $x \in U_\beta \cap (c_\beta, 1)$ (on the closed interval $[c_\beta, 1]$, the exact equivalence is non-strict $\varepsilon \le_{\mathrm{lex}} a \le_{\mathrm{lex}} \alpha$ at $k = 0$ and strict $\varepsilon <_{\mathrm{lex}} \sigma^k(a) <_{\mathrm{lex}} \alpha$ for all $k \ge 1$).

## Source & Attribution

- **Title**: *On univoque points for self-similar sets*
- **Author(s)**: Simon Baker, Karma Dajani, Kan Jiang
- **Copyright**: Copyright © 2014 Simon Baker, Karma Dajani, Kan Jiang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.3263 (`arXiv:1406.3263v2`, `univoquecoding.tex`, submitted 2014-06-12, updated 2014-06-30); arXiv math.DS (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, worked example, and higher-dimensional remark of Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar sets* (`arXiv:1406.3263v2`, `univoquecoding.tex`).

All declarations live inside `namespace Papers.arxiv_1406_3263` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor definitional/boundary discrepancies in Section 4 of the preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Preliminaries.lean`](Papers/arxiv_1406_3263/Preliminaries.lean): One-dimensional contracting-similarity iterated function systems (`simMap`, `simProj`, `attractorSet`, `firstLevelSet`, `IsHomogeneousIFS`), univoque sets (`univoqueSet`), unique symbolic codings (`uniqueCodingSet`), homeomorphism `uniqueCodingHomeomorph`, expanding inverse branches (`invBranch`, `invWordMap`), dynamical coding characterizations (Lemma 2.1, Proposition 2.2, Equation (2)), and the two-branch non-injective switch example (Example 2.3).
- [`MainTheorem.lean`](Papers/arxiv_1406_3263/MainTheorem.lean): Subshift-of-finite-type predicates (`IsSFTSet`, `blockAvoidSet`), switch locus (`switchLocus`), enlarged switch covers, the finite-time switch-endpoint escape criterion for $\widetilde{U}$ being an SFT (Theorem 2.4), generic universal coding and almost-everywhere switch-interior escape via the Lebesgue density theorem (Corollary 3.1), and the equivalence between closedness of $U$ and $\widetilde{U}$ being an SFT (Theorem 3.5).
- [`BetaExpansions.lean`](Papers/arxiv_1406_3263/BetaExpansions.lean): Base-$\beta$ IFS parameters (`betaRatio`, `betaTrans`, `betaMax`, `betaInterval`), clamped greedy and lazy maps and symbolic codings (`betaGreedyDigitNat`, `betaGreedyMap`, `betaGreedyCoding`, `betaLazyDigit`, `betaLazyMap`, `betaLazyCoding`, Definitions 4.1–4.2), switch regions (`betaSwitchRegion`), characterization of $U_\beta$ via equality of greedy and lazy expansions (Proposition 4.3), and the greedy-clamping formalization note witness (`errata_preprint_greedyDigit_three_halves`).
- [`BetaSubshift.lean`](Papers/arxiv_1406_3263/BetaSubshift.lean): Core interval $[c_\beta, 1]$ (`betaCoreLeft`, `betaCoreInterval`, `betaCoreOpenInterval`), core univoque sets $U_\beta$ and $\widetilde{U}_\beta$, Hausdorff dimension invariance $\dim_H(U) = \dim_H(U_\beta)$, greedy expansion $\alpha$ of $1$ (`alphaSeq`, `epsSeq`, `HasInfiniteGreedyOne`), open-core lexicographic characterization of $\widetilde{U}_\beta$ (Theorem 4.5), and the lexicographic SFT presentation $\widetilde{U}_\beta$ (Theorem 4.4).
- [`BetaGeneric.lean`](Papers/arxiv_1406_3263/BetaGeneric.lean): Zero Lebesgue measure of bases $\beta > 1$ for which $1$ has a unique $\beta$-expansion (`uniqueOneBaseSet`, `volume_uniqueOneBaseSet_eq_zero`), the generic-$\beta$ corollary (Corollary 4.8, `ae_beta_mainTheorem1_hypotheses`), and compiling counterexamples for the core left endpoint and closed-endpoint strict inequality (`errata_preprint_coreInterval_three_halves`, `errata_uniquecodings_closed_endpoint_one`).
- [`GraphDirected.lean`](Papers/arxiv_1406_3263/GraphDirected.lean): One-dimensional Mauldin–Williams graph-directed constructions (`IsGraphDirectedConstruction`) and existence/uniqueness of the compact attractor family $(C_1, \dots, C_n)$ and $K^* = \bigcup_u C_u$ (Theorem 5.1).
- [`GraphDirectedDimension.lean`](Papers/arxiv_1406_3263/GraphDirectedDimension.lean): Weighted incidence matrices $A^t$ (`gdWeightMatrix`), Perron spectral radius function $\Phi(t)$ (`gdPhi`), unique root $\Phi(t_0) = 1$, and the Hausdorff dimension formula $\dim_H(K^*) = t_0$ in the strongly connected case (Theorem 5.2).
- [`GraphDirectedGeneral.lean`](Papers/arxiv_1406_3263/GraphDirectedGeneral.lean): Strongly connected component decomposition $SC(G)$ (`gdSCCSet`, `gdSCCFinset`, `gdComponentDim`), general graph-directed dimension formula $\dim_H(K^*) = \max_{C \in SC(G)} t_C$ (Theorem 5.3), homogeneous contraction-ratio specialization $\dim_H(K^*) = \log \lambda / \log \beta$, and a concrete 3-vertex non-strongly-connected witness.
- [`DimensionAlgorithm.lean`](Papers/arxiv_1406_3263/DimensionAlgorithm.lean): Constructive $(L - 1)$-block SFT directed graph with iterative sink pruning (`sftRawVertices`, `sftPruneStep`, `sftEssentialVertices`, `SFTVertex`, `sftGraphEdges`), identification $\widetilde{U} = X_G$ (Theorem 5.4), convex-hull separation $J_u \cap J_v = \emptyset$ (Lemma 5.5), graph-directed structure on $K^*$ (Lemma 5.6), identification $U = K^*$ (Lemma 5.7), and end-to-end Hausdorff dimension formulas for $U$.
- [`KongLiStability.lean`](Papers/arxiv_1406_3263/KongLiStability.lean): Local stability of length-$L$ forbidden-block SFT presentations under perturbation of non-integer $\beta_0 > 1$, constant-$\lambda$ dimension formula $\dim_H(U_\beta) = \log \lambda / \log \beta$, and existence of a nondegenerate open interval on which $\beta \mapsto \dim_H(U_\beta)$ is strictly decreasing (Theorem 5.8).
- [`WorkedExample.lean`](Papers/arxiv_1406_3263/WorkedExample.lean): Section 6 worked example for the base $\beta^* \in (1.84, 1.85)$ with greedy expansion $111(00001)^\infty$ (`exampleBetaStar`, `card_sftVertex_exampleForbidden7Ceil` $= 26$, Perron root bounds $55/34 \le \lambda < 162/100$, dimension bounds $0.78 < \dim_H(U_{\beta^*}) < 0.80$), and Section 7 / Remark 3.4 extension of the SFT frontier-escape criterion to contracting similarities in $\mathbb{R}^d$.

## Source-to-Lean Correspondence

| Source Item (`univoquecoding.tex`) | Lean Declaration(s) in `Papers.arxiv_1406_3263` |
|:--- |:--- |
| Section 2, Lemma 2.1 (`Dynamical lemma`) | `simProj_eq_iff_forall_invWordMap_mem` |
| Section 2, Proposition 2.2 (`non unique prop`) | `not_mem_univoqueSet_iff_exists_invWordMap` |
| Section 2, Equation (2) & Example 2.3 | `univoqueSet_eq_avoid_firstLevel_inter`, `switch_subset_diff_univoqueSet_exampleTwoBranch` |
| Section 2, Theorem 2.4 (`MainTheorem`) | `isSFTSet_uniqueCodingSet_of_endpoint_escape` |
| Section 3, Corollary 3.1 (`Universal coding`) | `ae_exists_isUniversalCoding`, `ae_exists_invWordMap_mem_interior_switch` |
| Section 3, Theorem 3.5 (`Closedset`) | `isClosed_univoqueSet_iff_isSFTSet` |
| Section 4, Definitions 4.1–4.2 & Proposition 4.3 | `betaGreedyDigitNat`, `betaGreedyMap`, `betaGreedyCoding`, `betaLazyMap`, `betaLazyCoding`, `mem_betaUnivoqueSet_iff_greedy_eq_lazy` |
| Section 4, Theorem 4.4 (`MainTheorem1`) | `betaCoreUniqueCodingSet_sft`, `isSFTSet_betaCoreUniqueCodingSet` |
| Section 4, Theorem 4.5 (`Uniquecodings`) | `mem_betaCoreUniqueCodingSet_iff_lexLt` (on $(c_\beta, 1)$; see `## Formalization Notes`) |
| Section 4, Corollary 4.8 (`beta corollary`) | `volume_uniqueOneBaseSet_eq_zero`, `ae_beta_mainTheorem1_hypotheses` |
| Section 5.1, Theorems 5.1–5.3 (`Existence`, `SC`, `NSC`) | `existsUnique_gdVertexCompactFamily`, `dimH_gdAttractor_of_isStronglyConnected`, `dimH_gdAttractor_eq_sup_scc`, `dimH_gdAttractor_homogeneous` |
| Section 5.2, Theorem 5.4 (`LM theorem`) & Lemmas 5.5–5.7 | `blockAvoidSet_eq_sftGraphShiftSet`, `disjoint_sftHullPiece`, `isGraphDirectedConstruction_sft`, `sftCodingPiece_eq_biUnion`, `univoqueSet_eq_gdAttractor`, `dimH_univoqueSet_homogeneous` |
| Section 5.2, Theorem 5.8 (`KongLi`) | `exists_delta_uniqueCodingSet_eq_blockAvoidSet`, `exists_Ioo_strictAntiOn_dimH_betaUnivoqueSet` |
| Section 6, Example 6.1 ($\beta^* \approx 1.848$, 26 vertices, $\dim_H \approx 0.79$) | `exampleBetaStar`, `exampleBetaStar_bounds`, `card_sftVertex_exampleForbidden7Ceil`, `perronRoot_exampleForbidden7_bounds`, `dimH_exampleBetaStar_bounds` |
| Remark 3.4 (`Highdimension`) & Section 7 (`Final remark`) | `higherDimUnivoqueSet`, `higherDimUniqueCodingSet`, `isSFTSet_higherDimUniqueCodingSet_of_frontier_escape` |
