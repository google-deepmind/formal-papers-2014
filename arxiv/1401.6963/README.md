# Optimal Spread in Network Consensus Models (`arXiv:1401.6963`)

Lean 4 formalization of Fern Y. Hunt, *Optimal Spread in Network Consensus Models*
(`arXiv:1401.6963`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal Spread in Network Consensus Models*
- **Author(s)**: Fern Y. Hunt
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1401.6963 (`arXiv:1401.6963`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite connected undirected graph $G = (V, E)$ and an irreducible finite Markov chain $P$
(in particular the simple random walk on $G$), the spread objective $F(A) = \sum_{i \notin A} h(i, A)$
sums the expected first arrival times $h(i, A) = \mathbb{E}_i[T_A]$ from nodes outside $A$ to $A$.
This package formalizes all mathematical definitions, equations, lemmas, propositions, and
curvature bounds in `main.tex` under standard Lean axioms, building
on `Mathlib.Combinatorics.SimpleGraph.{VertexCover,Matching}`,
`Mathlib.LinearAlgebra.Matrix.Stochastic`, `Mathlib.Probability.Process.HittingTime`,
`TauCeti.Probability.Process.MarkovChain`, `TauCeti.Order.Lattice.Submodular`, and
`CslibFrontier.Probability.MarkovChain.{HittingTime,RandomWalk}`.

All compiled mathematical results in Sections 1–4 are proved unconditionally under standard Lean
axioms, including an unconditional pathwise proof of the Borkar–Nair–Sanketh supermodularity
theorem for $F$ cited in Sections 1 and 3. The illustrative figures (`fig:JW8K1`–`fig:JW8K5`,
`fig:SVertexCover`, `fig:BiggsK4B`, `fig:BiggsGREEDOID`) whose external image assets are absent
from the staged TeX source are empirical visualizations rather than mathematical claims; concrete
computational witnesses on $K_3$ and the 4-vertex paw graph are proved in `Witnesses.lean`.

## Modules

- `Papers/arxiv_1401_6963.lean`: Umbrella entry point re-exporting all submodules.
- `Papers/arxiv_1401_6963/Defs.lean`: Markov chain irreducibility (`IsIrreducible`), graph support
  (`IsSupportedOn`), transition matrices (`transitionMatrix`, `subTransitionMatrix`), path-space
  law (`pathLaw`) and events (`setHittingTimeRV`, `avoidEvent`, `avoidHitEvent`), set survival and
  hitting times (`setSurvival`, `setHittingTime`, `meanHittingTime`, `spreadObjectiveENN`,
  `spreadObjective`), greedoids (`Greedoid`, `HasGreedoidG1`–`HasGreedoidG3`), and paving closure
  (`IsPavingComplement`).
- `Papers/arxiv_1401_6963/HittingTimes.lean`: Path-space law bridge, Lemma 1 (monotonicity of $F$)
  and its event-decomposition identities (`E:seteq`–`E:hitsumineq`), finiteness and unique
  solvability of the linear equation $H = \mathbf{1} + \mathbb{P}_A H$ (`E:lineq`), and
  unconditional supermodularity of $F$.
- `Papers/arxiv_1401_6963/VertexCoverAndRank.lean`: Section 2.1 vertex-cover optimality and
  maximal-matching 2-approximation bound; Section 2.2 extrema `fMax`/`fMin`, rank function `rankFn`
  (`E:rank`), near-optimal class `nearOptimalClass` (`E:Lck`), and greedy extension quality
  guarantee.
- `Papers/arxiv_1401_6963/GreedoidClosure.lean`: Greedoid chain properties, Lemma 2 (paving
  closure), Lemma 3 (augmentation from paving complements), Proposition 1 (upward extension
  property), failure of **G2** on $L_{c, K}$, and minimum-cardinality characterization.
- `Papers/arxiv_1401_6963/Curvature.lean`: Marginal rank increase (`marginalRank`, `E:rankincr`),
  elemental curvature (`IsElementalCurvatureOn`, `elementalCurvatureOn`, `E:curvature`),
  telescoping difference (`E:setdiff`), curvature rank bounds (`E:rankineq`, `E:ranklower`), and
  the $(\nu, m)$ quality–effort trade-off (`E:rank&nu`, $m(\nu) = C - r(\nu)$).
- `Papers/arxiv_1401_6963/Witnesses.lean`: Non-degenerate intended-domain witnesses (a non-matroid
  greedoid on `Fin 3`, exact evaluations on $K_3$, and a joint witness on the 4-vertex paw graph)
  together with compiling counterexamples for the Section 4 formalization notes.

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1401_6963` |
| :--- | :--- |
| §1, eqs. `E:probtrans`, `E:hitnumber` (`main.tex:105-126`) | `IsSupportedOn`, `transitionMatrix`, `setHittingTime`, `meanHittingTime`, `spreadObjective`, `lintegral_setHittingTimeRV_eq_setHittingTime` |
| §1, eq. `E:lineq` (`main.tex:134-140`) | `subTransitionMatrix`, `hittingVec`, `hittingVec_eq_one_add_mulVec`, `hittingVec_unique` |
| §1, supermodularity of $F$ (`main.tex:143-145`) | `spreadObjectiveENN_supermodular`, `spreadObjective_supermodular` |
| §2.1, vertex covers & optimality (`main.tex:247`) | `meanHittingTime_eq_one_of_isVertexCover`, `spreadObjective_eq_card_compl_of_isVertexCover`, `isOptimal_of_isVertexCover` |
| §2.1, maximal matching 2-approx (`main.tex:247`) | `IsMaximalMatching`, `exists_isMaximalMatching`, `IsMaximalMatching.isVertexCover_verts`, `ncard_verts_le_two_mul_card_of_isVertexCover`, `IsMaximalMatching.encard_verts_le_two_mul_vertexCoverNum` |
| §2.2, eqs. `E:rank`, `E:Lck` & greedy extension (`main.tex:262-277`) | `fMax`, `fMin`, `fMax_eq_sup_singletons`, `fMin_eq_of_isVertexCover`, `rankFn`, `nearOptimalClass`, `greedyExtend_mem_nearOptimalClass`, `exists_bestGreedyExtension_mem_nearOptimalClass` |
| §3, Definition 1 & remarks (`main.tex:284-294`) | `HasGreedoidG1`, `HasGreedoidG2`, `HasGreedoidG3`, `Greedoid`, `Greedoid.exists_accessible_chain`, `exists_augment_chain_of_G1_G3` |
| §3, Lemma 1, eqs. `E:seteq`–`E:hitsumineq` (`main.tex:299-339`) | `avoidEvent_eq_union`, `disjoint_avoidEvent_avoidHitEvent`, `indicator_avoidEvent_eq_add`, `indicator_avoidEvent_le`, `pathLaw_lt_setHittingTimeRV_eq_sum_avoidEvent`, `meanHittingTime_insert_le`, `spreadObjectiveENN_insert_le`, `spreadObjective_insert_le` |
| §3, Lemma 2 (`main.tex:342-365`) | `isPavingComplement_superlevel_enn`, `isPavingComplement_superlevel_enn_gt`, `paving_closure_real` |
| §3, Lemma 3 (`main.tex:369-380`) | `hasGreedoidG3_compl_of_isPavingComplement` |
| §3, Proposition 1 (`main.tex:383-391`) | `hasGreedoidG3_nearOptimalClass` |
| §3, failure of **G2** & minimum cardinality $m$ (`main.tex:394-396`) | `not_hasGreedoidG2_nearOptimalClass`, `maxRankOfCardLe`, `minCard_nearOptimalClass_eq` |
| §4, eqs. `E:rankincr`, `E:curvature` (`main.tex:431-439`) | `marginalRank`, `IsElementalCurvatureOn`, `elementalCurvatureOn`, `isElementalCurvatureOn_rankFn`, `elementalCurvatureOn_rankFn_le_one` |
| §4, eqs. `E:setdiff`, `E:rankineq`, `E:ranklower` (`main.tex:443-458`) | `rank_sub_eq_sum_marginalRank`, `rank_sub_le_sum_pow_mul_marginalRank`, `rankFn_sub_le_of_mem_nearOptimalClass`, `rank_ge_one_sub_mul_geom_sum` |
| §4, eq. `E:rank&nu`, $m(\nu) = C - r(\nu)$ & converse (`main.tex:459-469`) | `qualityLowerBound`, `maxGapForQuality`, `minSizeForQuality`, `minSizeForQuality_le_iff`, `rank_ge_of_minSizeForQuality_le`, `isGreatest_guaranteedQuality` |

## Formalization Notes

1. **Normalization $\rho(\emptyset) = 0$ and submodularity on disjoint pairs (`main.tex:428`,
   `arXiv:1401.6963`)**: Section 4 remarks that $F$ is supermodular and non-increasing, that $\rho$
   is therefore submodular and non-decreasing, and that one can define $F(\emptyset)$ so that
   $\rho(\emptyset) = 0$. While $\rho$ is indeed monotone on all subsets of cardinality $\le C$
   (`rankFn_mono_of_le_card`) and submodular on all pairs with nonempty intersection
   (`rankFn_submodular_of_inter_nonempty`, plus `isSubmodular_rankFn_insert` via
   `TauCeti.IsSubmodular`), setting $\rho(\emptyset) = 0$ breaks submodularity on disjoint pairs
   in general. On $K_3$ with $C = 2$ ($F(\{v\}) = 4$, $F(\{0, 1\}) = 1$),
   $\rho(\emptyset) = \rho(\{0\}) = \rho(\{1\}) = 0$ while $\rho(\{0, 1\}) = 1$, so
   $\rho(\{0\} \cup \{1\}) + \rho(\{0\} \cap \{1\}) = 1 > 0 = \rho(\{0\}) + \rho(\{1\})$
   (proved in `Papers.arxiv_1401_6963.not_isSubmodular_rankFn_completeGraph_fin_three`). In the
   extended objective `spreadObjectiveENN` ($\mathbb{R}_{\ge 0}^\infty$), $F(\emptyset) = \infty$,
   and supermodularity holds unconditionally for all pairs $A, B \subseteq V$
   (`spreadObjectiveENN_supermodular`), which directly supports Lemma 2 and Proposition 1 without
   excluding $A \cap B = \emptyset$.
2. **Condition for $\gamma < 1$ (`main.tex:454`, `arXiv:1401.6963`)**: Section 4 assumes
   $\gamma < 1$ and remarks that this holds, for example, when $S \ne \emptyset$. When $S$ is a
   nonempty worst-performing subset ($\rho(S) = 0$) contained in an optimal set $T = S \cup \{j\}$
   ($\rho(T) = 1$), the marginal increase is $\rho_j(S) = 1 - 0 = 1$. On $K_3$ with $C = 2$,
   $S = \{0\}$ and $T = \{0, 1\}$ give $\rho_1(\{0\}) = 1$
   (`Papers.arxiv_1401_6963.exists_nonempty_marginalRank_eq_one_completeGraph_fin_three`). The
   strict bound $\rho_j(S) < 1$ holds whenever $\rho(S) > 0$ (`marginalRank_rankFn_lt_one_of_pos`),
   and the curvature rank lower bound (`rank_ge_one_sub_mul_geom_sum`) itself does not require
   $\gamma < 1$.
3. **Minor notation conventions**: Proposition 1 (`main.tex:383-391`) uses the standing assumption
   $F_{\max} \ne F_{\min}$ from `main.tex:265` (equivalently `fMin P K < fMax P K`) so that
   $\rho$ is well-defined, and is proved via the strict-inequality superlevel complement
   $\{X : F(X) > \bar{c}\}$ matching $\rho(A) \ge c \iff F(A) \le \bar{c}$. In Section 4,
   `main.tex:438` writes $S \subset L_{\nu, C}$ for $S \in L_{\nu, C}$ and `main.tex:449` writes
   $\kappa^{t-1} \rho_{j_r}(S)$ for $\kappa^{r-1} \rho_{j_r}(S)$; our statements formalize the
   mathematically intended forms.
