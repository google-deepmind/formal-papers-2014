# Contemplating Some Invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$ (`arXiv:1410.8328v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Johan Kok and Susanth C, *"Contemplating some invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*,
`arXiv:1410.8328v1` (`main.tex`). Each item below is accompanied
by a machine-checked Lean counterexample inside `namespace Papers.arxiv_1410_8328` on canonical
finite `SimpleGraph` types satisfying all standing hypotheses of the paper, together with a proved
sharpened statement under standard Lean axioms.

---

### 1. Theorem 2.4: Lower Bound $m(G) \in \{\theta - 1, \theta\}$ Requires Removing $v_1$ to Realize $m(G)$

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.3, Theorem 2.4 (`main.tex`, lines 102–116): for $|D_{1,i}| = \theta$ in a compact
  $\gamma$-set $X_i$ of a simple connected graph $G$, the statement claims $m(G) = \theta$ iff
  $v_1$ is non-adjacent to every $v_j \in X_i$, and $m(G) = \theta - 1$ iff $v_1$ is adjacent to
  some $v_j \in X_i$.
- **Mathematical note**:
  Removing $v_1$ from $X_i$ (when $\gamma(G) \ge 2$; note that when $\gamma(G) = 1$, $m(G) = 0$ by
  line 101 whereas $\theta(G) = |V(G)| \ge 1$) leaves at most $\theta$ uncovered vertices when
  $v_1$ has no neighbor in $X_i$ (`murtageNumber_le_murtageTheta`), and at most $\theta - 1$
  uncovered vertices when $v_1$ is adjacent to another vertex of $X_i$
  (`murtageNumber_le_murtageTheta_sub_one_of_adj`). However, in general
  $m(G) = \min_{|S| = \gamma(G) - 1} |V \setminus N_G[S]|$ (`murtageNumber_eq_sInf_uncovered`),
  and a minimum-uncovering $(\gamma(G) - 1)$-set $S$ need not be obtained by removing $v_1$ from
  any $\gamma$-set $X_i$, so $m(G)$ can be strictly smaller than $\theta$ even when $v_1$ has no
  neighbor in $X_i$. (Note also on line 95 that the secondary compactness condition "$d(v_1, v_i)$
  is minimum for all $v_i \in X_\ell$" is formalized in `IsCompactGammaPartition` as minimizing
  $\sum_{y \in X} d_G(x_0, y)$, which coincides identically with $d_G(x_0, x_1)$ whenever
  $\gamma(G) = 2$, guarantees existence on all finite connected graphs, and agrees with pointwise
  minimization whenever a componentwise-minimum partition exists via
  `isCompactGammaPartition_of_forall_dist_le`.)
- **Concrete counterexample**:
  Let `murtageCounterexampleGraph` (`DomExamples.lean`) be the 6-vertex connected graph formed
  from the 4-cycle $0 - 1 - 3 - 2 - 0$ and the 2-edge path $3 - 4 - 5$.
  - `murtageCounterexampleGraph.Connected` holds (`murtageCounterexampleGraph_properties`).
  - $\{0, 4\}$ is its unique (hence compact) $\gamma$-set ($\gamma = 2$), with `0` and `4`
    non-adjacent and $\theta = 3$ (`isCompactGammaSet_murtageCounterexampleGraph`).
  - Taking $S = \{3\}$ (cardinality $1 = \gamma - 1$, not a subset of $\{0, 4\}$) leaves only
    $\{0, 5\}$ uncovered, so $m = 2 < 3 = \theta$ (`murtageCounterexampleGraph_properties`;
    explicit universal refutation in `not_literal_murtageTheta_theorem`).
- **Formalized statement**:
  For every finite graph $G$, $m(G) \le \theta(G)$, and $m(G) \le \theta(G) - 1$ when $v_1$ is
  adjacent to another vertex of $X_i$ in a primary-optimal domination partition. Whenever removing
  $v_1$ from $X_i$ realizes $m(G)$ (`(G.setClosedNeighborSet ((X : Set V) \ {x ⟨0, h0⟩}))ᶜ.ncard = murtageNumber G`),
  both two-branch equivalences hold (`murtageNumber_eq_murtageTheta_iff_of_card_eq_murtageTheta`,
  `murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition`), with both branches witnessed on
  connected graphs in `murtageTheta_iff_both_branches_witness` (`DomExamples.lean`).

---

### 2. Theorem 2.6: Spanning Tree Simultaneously Preserving $\Delta$, $\gamma$, and $m$

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.3, Theorem 2.6 (`main.tex`, lines 126–134).
- **Mathematical note**:
  Every finite connected graph $G$ has a spanning tree $T \le G$ preserving $\gamma(G)$
  (`exists_isTree_le_dominationNumber_eq`) and a spanning tree preserving $\Delta(G)$
  (`exists_isTree_le_maxDegree_eq`). However, if no $\gamma$-set of $G$ contains a maximum-degree
  vertex, preserving $\Delta(G)$ in a spanning tree can force edges to be deleted in a way that
  increases $\gamma$.
- **Concrete counterexample**:
  On the 6-vertex connected graph `murtageCounterexampleGraph` (`DomExamples.lean`), vertex `3` is
  the unique vertex of maximum degree $\Delta = 3$, and its unique $\gamma$-set is $\{0, 4\}$
  ($\gamma = 2$). Any spanning tree $T$ preserving $\Delta(T) = 3$ must retain all three edges
  incident to `3`, and being acyclic must delete either edge `0–1` or edge `0–2`; neither resulting
  spanning tree admits a 2-element dominating set, so no spanning tree preserves both $\Delta$ and
  $\gamma$ (and hence none preserves $(\Delta, \gamma, m)$ simultaneously), proved in
  `murtageCounterexampleGraph_properties` (explicit universal refutation in
  `not_literal_spanningTree_preserves_invariants`).
- **Formalized statement**:
  A spanning tree $T \le G$ preserves both $\Delta$ and $\gamma$ whenever some $\gamma$-set
  contains a maximum-degree vertex (`exists_isTree_le_maxDegree_dominationNumber_eq_of_mem`), and
  preserves $(\Delta, \gamma, m)$ simultaneously whenever $\gamma(G) \le 1$ or some $\gamma$-set
  $X$ contains both a maximum-degree vertex $v_{\max}$ and a distinct vertex $v_0 \ne v_{\max}$
  whose removal realizes $m(G)$ (`exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq` in
  `MurtageTrees.lean`, witnessed on the non-tree graphs $C_5$ and $J_6(1)$ in
  `cycleGraph_five_spanningTree_witness` and `jacoGraph_six_spanningTree_witness`).

---

### 3. Disjoint-Union Murtage Formula (`main.tex`, Line 135)

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.3, concluding paragraph (`main.tex`, line 135): for simple connected graphs
  $G_1, \dots, G_\ell$, it states $\gamma(\bigcup_i G_i) = \sum_i \gamma(G_i)$ and similarly
  $m(\bigcup_i G_i) = \sum_i m(G_i)$.
- **Mathematical note**:
  Domination number is additive over disjoint unions (`SimpleGraph.dominationNumber_sum`,
  `SimpleGraph.dominationNumber_sigmaGraph`). However, to reduce the domination number of a
  disjoint union by $1$, edges only need to be added within a single component (or across
  components to absorb a single uncovered component), so the murtage number of a disjoint union is
  governed by a minimum over components rather than a sum.
- **Concrete counterexample**:
  For two copies of $P_4$ (`pathGraph 4`), each summand is connected with $\gamma(P_4) = 2$ and
  $m(P_4) = 1$, yet $m(P_4 \sqcup P_4) = 1 \ne 2 = m(P_4) + m(P_4)$
  (`murtageNumber_pathGraph_four_sum_ne_add` and `not_literal_murtageNumber_sum_eq_add` in
  `DomExamples.lean`).
- **Formalized statement**:
  For nonempty finite graphs $G$ and $H$,
  $$m(G \sqcup H) = \min\bigl((\text{if } \gamma(G) = 1 \text{ then } |V(G)| \text{ else } m(G)),\; (\text{if } \gamma(H) = 1 \text{ then } |V(H)| \text{ else } m(H))\bigr)$$
  (`murtageNumber_sum` in `MurtageTrees.lean`), and more generally for any indexed family over
  $|\iota| \ge 2$ nonempty finite graphs (`murtageNumber_sigmaGraph`).

---

### 4. Bondage Number of Finite Jaco Graphs $J_n(1)$ for $n \ge 2$ (`main.tex`, Line 137)

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.4, line 137 (`main.tex`, line 137): *"all Jaco Graphs on $n \ge 2$ has at least one
  leaf (vertex with degree = 1). Hence, the bondage number is $b(J_n(1))_{n \ge 2} = 1$."*
- **Mathematical note**:
  Vertex $v_1$ indeed has degree $1$ for every $n \ge 2$ (`exists_degree_eq_one_jacoGraph`).
  Removing the single leaf edge $v_1 v_2$ isolates $v_1$, forcing $v_1$ into every dominating set of
  $J_n(1) - v_1 v_2$, which implies $\gamma(J_n(1) - v_1 v_2) > \gamma(J_n(1))$ whenever
  $m(J_n(1)) \ne 1$, and removing the at most two edges $v_1 v_2$ and $v_2 v_3$ isolates both $v_1$
  and $v_2$, always increasing $\gamma$ (`bondageNumber_jacoGraph_bounds`). However, when
  $m(J_n(1)) = 1$, a single $\gamma$-set can contain $v_1$ while dominating the remaining vertices,
  so deleting any single edge can leave $\gamma$ unchanged.
- **Concrete counterexamples**:
  At $n = 4$ and $n = 5$, `jacoGraph 4` and `jacoGraph 5` satisfy $b(J_4(1)) = 2$ and
  $b(J_5(1)) = 2$ (`bondageNumber_jacoGraph_four`, `bondageNumber_jacoGraph_five`, and
  `not_literal_bondageNumber_jacoGraph_eq_one` in `JacoBondage.lean`):
  - Deleting edge $v_3 v_4$ leaves $\{v_2, v_4\}$ dominating $J_4(1) - v_3 v_4$ (and $\{v_2, v_4\}$
    dominates $J_5(1) - v_3 v_4$ and $J_5(1) - v_3 v_5$), while deleting any other single edge leaves
    $\{v_1, v_3\}$ dominating both graphs, so $\gamma$ stays $2$ after deleting any single edge.
- **Formalized statement**:
  For every $n \ge 2$, $1 \le b(J_n(1)) \le 2$ (`bondageNumber_jacoGraph_bounds`), and
  $b(J_n(1)) = 1$ whenever $m(J_n(1)) \ne 1$
  (`bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one`); in particular, $b(J_n(1)) = 1$ for
  $n \in \{2, 3, 6, 7, 8, 9, 10, 11\}$ (`bondageNumber_jacoGraph_two_three_six_to_eleven`).

---

### 5. Second Block Sizes in the $d_{om}$-Sequences of $J_4(1)$ and $J_5(1)$ (`main.tex`, Line 140)

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.4, line 140 (`main.tex`, line 140): states that $\{v_1, v_3\}$ is a compact
  $\gamma$-set of $J_4(1)$ and $J_5(1)$ with $d_{om}$-sequences $(1, 2)$ and $(1, 3)$, respectively.
- **Mathematical note**:
  By definition of a domination partition (`IsDomPartition`), the blocks partition $V(G)$, so the
  entries of any $d_{om}$-sequence must sum to $|V(G)|$ (`IsDomSequence.sum_eq_card`). Since $v_1$
  has first block $\{v_1\}$ of size $1$, the second block size must be $n - 1$.
- **Concrete verification**:
  In `jacoGraph_four_five_dom_compact` (`JacoMurtage.lean`), `{0, 2}` ($\{v_1, v_3\}$) is a compact
  $\gamma$-set of both $J_4(1)$ and $J_5(1)$ with $d_{om}$-sequences `[1, 3]` on $J_4(1)$ and
  `[1, 4]` on $J_5(1)$, whereas `[1, 2]` on $J_4(1)$ and `[1, 3]` on $J_5(1)$ are proved impossible
  (`1 + 2 ≠ 4`, `1 + 3 ≠ 5`). Notice that $m(J_4(1)) = m(J_5(1)) = 1$ holds as stated.

---

### 6. Enumerations of $\gamma$-Sets for $J_6(1)$, $J_7(1)$, and $J_8(1)$ (`main.tex`, Line 141)

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.4, line 141 (`main.tex`, line 141): pools $J_6(1)$ and $J_7(1)$ and lists
  $\{v_1, v_4\}, \{v_1, v_5\}, \{v_2, v_4\}, \{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}$ as their
  $\gamma$-sets; for $J_8(1)$, lists $\{v_2, v_5\}, \{v_2, v_6\}, \{v_2, v_7\}$ as the $\gamma$-sets.
- **Mathematical note**:
  - Vertex $v_7$ does not belong to $V(J_6(1)) = \{v_1, \dots, v_6\}$. The six listed pairs are the
    exact $\gamma$-sets of $J_7(1)$ (`dominatingSetsOfCard_jacoGraph_seven_two` in
    `JacoGammaSets.lean`), whereas the exact $\gamma$-sets of $J_6(1)$ are the five pairs excluding
    $\{v_2, v_7\}$ (`dominatingSetsOfCard_jacoGraph_six_two`).
  - In $J_8(1)$, $v_1$ dominates $\{v_1, v_2\}$ and $v_5$ dominates $\{v_3, \dots, v_8\}$
    ($r(5) = 8$, $5 - d^-(v_5) = 3$), so $\{v_1, v_5\}$ is also a $\gamma$-set of cardinality $2$
    (`isDominatingSet_jacoGraph_eight_zero_four`, `dominatingSetsOfCard_jacoGraph_eight_two`).
  All compact $\gamma$-set conclusions (`isCompactGammaSet_jacoGraph_six_iff`,
  `isCompactGammaSet_jacoGraph_seven_iff`, `isCompactGammaSet_jacoGraph_eight_iff`,
  `isDomSequence_jacoGraph_eight_one_four_iff`) and murtage numbers
  $m(J_6(1)) = m(J_7(1)) = m(J_8(1)) = 2$ in line 141 remain valid.

---

### 7. Compact and Non-$v_1$ $\gamma$-Sets for $J_{12}(1)$ and $J_{13}(1)$ (`main.tex`, Line 144)

- **Source location (`arXiv:1410.8328v1`)**:
  Subsection 2.4, line 144 (`main.tex`, line 144): states that for $J_{12}(1)$ and $J_{13}(1)$,
  $\{v_1, v_3, v_8\}, \{v_1, v_3, v_9\}, \{v_1, v_3, v_{10}\}$ are "the $\gamma$-sets" with
  $\{v_1, v_3, v_8\}$ the unique compact $\gamma$-set, $d_{om}$-sequences $(1, 3, 8)$ and
  $(1, 3, 9)$, and $m(J_{12}(1)) = m(J_{13}(1)) = 1$.
- **Mathematical note**:
  - The sets $\{v_1, v_3, v_8\}, \{v_1, v_3, v_9\}, \{v_1, v_3, v_{10}\}$ are precisely the
    $\gamma$-sets of $J_{12}(1)$ and $J_{13}(1)$ that contain $\{v_1, v_3\}$
    (`mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff` in `JacoGammaSets.lean`), whereas
    additional $\gamma$-sets of cardinality $3$ not containing $v_1$ also exist, such as
    $\{v_2, v_5, v_8\}$ (`isDominatingSet_jacoGraph_one_four_seven`) and $\{v_2, v_4, v_8\}$
    (`jacoGraph_twelve_thirteen_dom_compact` in `JacoMurtage.lean`).
  - Furthermore, on both $J_{12}(1)$ and $J_{13}(1)$, $\{v_2, v_4, v_8\}$ achieves the primary
    minimum $|D_1| = 1$ (at $v_4$, whose open neighborhood $\{v_3, v_5, v_6, v_7\}$ is
    covered by $v_2$ and $v_8$, leaving $D_1 = \{v_4\}$) with $d_{om}$-sequences $(1, 3, 8)$ and $(1, 3, 9)$ and strictly
    smaller distance vector componentwise $(0, 2, 2) \le (0, 2, 4)$ as well as strictly smaller
    distance sum
    $$d(v_4, v_2) + d(v_4, v_4) + d(v_4, v_8) = 2 + 0 + 2 = 4 < 6 = d(v_1, v_1) + d(v_1, v_3) + d(v_1, v_8),$$
    so $\{v_2, v_4, v_8\}$ is compact under both the pointwise and sum secondary conditions while
    $\{v_1, v_3, v_8\}$ is not (`jacoGraph_twelve_thirteen_dom_compact`). The murtage numbers
    $m(J_{12}(1)) = m(J_{13}(1)) = 1$ hold as stated (`murtageNumber_jacoGraph_twelve`,
    `murtageNumber_jacoGraph_thirteen`).

## Source & Attribution

- **Title**: Contemplating some invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$
- **Authors**: Johan Kok and Susanth C
- **Copyright**: Copyright © 2014 Johan Kok and Susanth C (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1410.8328 (`arXiv:1410.8328v1`, staged TeX source
  `main.tex`, submitted 2014-10-30)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 3.0 without
  warranties of any kind, as set forth in Sections 5 and 6 (Disclaimer and Limitation on Liability)
  of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1410_8328.lean` and
  `Papers/arxiv_1410_8328/*.lean`) and companion documentation (`README.md`) constitute
  an AI-generated formalization adapted from the source preprint, translating its mathematical
  definitions, lemmas, propositions, theorems, corollaries, and examples into machine-checked Lean 4
  code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Johan Kok and Susanth C, *"Contemplating some invariants of the Jaco
Graph, $J_n(1), n \in \mathbb{N}$"* (`arXiv:1410.8328v1`, `main.tex`),
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero external axioms, and zero unproved hypotheses. All declarations reside inside
`namespace Papers.arxiv_1410_8328` on canonical `Mathlib` and `PaperLib` `Digraph`,
`SimpleGraph`, and `Finset` types:

1. **Infinite and finite Jaco graphs, independence, covering, and chromatic number** (Section 2
   introduction and Subsections 2.1–2.2, `JacoGraph.lean` and `JacoColoring.lean`):
   Formalizes the 1-based Jaco in-degree sequence $d^-(v_j)$ (`jacoInDegree`), the infinite
   oriented Jaco digraph $J_\infty(1)$ (`jacoInfDigraph`), the finite directed Jaco graph
   $J_n(1)$ (`jacoDigraph`), and its underlying inclusive simple graph (`jacoGraph`), together with
   all four structural properties of $J_\infty(1)$. Proves Theorem 2.1 via the recursive greedy
   independent set (`jacoGreedyIndepFinset`, `card_jacoGreedyIndepFinset_eq_indepNum`), Gallai's
   Corollary 2.2 for the vertex covering number (`vertexCoverNum_jacoGraph`), the Hope graph
   isomorphism $\mathbb{H}_n(1) \simeq K_{n-i}$ (`jacoHopeGraphIsoComplete`), and Theorem 2.3's
   chromatic number dichotomy (`chromaticNumber_jacoGraph_of_two_le`,
   `chromaticNumber_jacoGraph_eq_add_one_iff`, `chromaticNumber_jacoGraph`,
   `chromaticNumber_jacoGraph_eq_add_one_iff_mem_closedNeighborSet`). For `n = 1` in Theorem 2.3,
   the paper explicitly adopts the closed-neighborhood self-adjacency convention $v_1 \in N[v_1]$,
   and both the strict adjacency equivalences for `2 ≤ n` and the closed-neighborhood equivalences
   for all `0 < n` are proved.
2. **Domination stability, bondage number, murtage number, spanning trees, and disjoint unions**
   (Section 1 and Subsection 2.3, `MurtageNumber.lean` and `MurtageTrees.lean`):
   Defines $\gamma^-(G)$, $\gamma^+(G)$, $\gamma^0(G)$, the bondage number $b(G)$ (`bondageNumber`),
   and the murtage number $m(G)$ (`murtageNumber`), proving $m(G) = 0 \iff \gamma(G) = 1$,
   Proposition 2.5 ($m(G) = \gamma^-(G)$ when $m(G) \ge 1$), repaired sufficient hypotheses for the
   joint $(\Delta, \gamma, m)$-preserving spanning-tree theorem (Theorem 2.6,
   `exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq`), and the exact disjoint-union
   murtage formula (`murtageNumber_sum`, `murtageNumber_sigmaGraph`).
3. **$d_{om}$-sequences, compact $\gamma$-sets, murtage partitions, and benchmarks** (Subsection 2.3,
   `DomSequences.lean` and `DomExamples.lean`):
   Builds on canonical $\gamma$-sets (`SimpleGraph.IsMinDominatingSet`) and external private
   neighborhoods (`SimpleGraph.extPrivateNeighborFinset` from
   `PaperLib.Combinatorics.Domination.Unique`) to formalize ordered domination partitions,
   $d_{om}$-sequences, the global first-block minimum $\theta(G)$ (`murtageTheta`), compact
   $\gamma$-sets (`IsCompactGammaSet`), and murtage partitions (`IsMurtagePartition`).
   Establishes the sharp universal upper bounds $m(G) \le \theta(G)$ and $m(G) \le \theta(G) - 1$
   alongside the repaired two-branch equivalence
   `murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition` for Theorem 2.4, worked
   $P_4, P_5, C_4, C_5$ examples, non-vacuity witnesses (`murtageTheta_iff_both_branches_witness`,
   `cycleGraph_five_spanningTree_witness`), and explicit counterexamples
   (`murtageCounterexampleGraph` and $P_4 \sqcup P_4$) for the literal statements of Theorem 2.4,
   Theorem 2.6, and the disjoint-union murtage formula.
4. **Domination recurrence, murtage bounds, small-order invariants, and bondage on $J_n(1)$**
   (Subsection 2.4, `JacoDomination.lean`, `JacoGammaSets.lean`, `JacoMurtage.lean`, and
   `JacoBondage.lean`):
   Proves the recursive domination formula (Corollary 2.8, `dominationNumber_jacoGraph_recurrence`),
   the 3-vertex prefix-deletion strict decrease supporting Theorem 2.7, the sharp bounds
   $0 \le m(J_n(1)) \le 3$ (`murtageNumber_jacoGraph_bounds`, `murtageNumber_jacoGraph_sharp`),
   exact domination numbers, murtage numbers, $d_{om}$-sequences, and exact compact $\gamma$-set
   classifications for $1 \le n \le 13$ (`isCompactGammaSet_jacoGraph_six_iff` through
   `isCompactGammaSet_jacoGraph_eleven_iff`), a non-tree Jaco spanning-tree witness on $J_6(1)$
   (`jacoGraph_six_spanningTree_witness`), leaf existence for $2 \le n$, the universal bondage
   bounds $1 \le b(J_n(1)) \le 2$ (`bondageNumber_jacoGraph_bounds`), $b(J_n(1)) = 1$ whenever
   $m(J_n(1)) \ne 1$, and the $n = 4, 5$ counterexamples where $b(J_n(1)) = 2$.

All definitions take finiteness `[Fintype V]` where finite graph invariants are studied, and all
compiled-source statements that fail literally (in Subsections 2.3 and 2.4) are accompanied by
machine-checked counterexamples and amended theorems documented in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations below are in `namespace Papers.arxiv_1410_8328`.

| Source Location (`arXiv:1410.8328v1`, `main.tex`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| §2 intro (line 57): $J_\infty(1)$ & $J_n(1)$ | [`JacoGraph.lean`](Papers/arxiv_1410_8328/JacoGraph.lean) | `jacoInDegree`, `jacoReach`, `jacoInfDigraph`, `jacoInfDigraph_totalDegree_eq`, `ncard_neighborSet_jacoInfDigraph_toSimpleGraphInclusive`, `jacoDigraph`, `jacoDigraphIsoInduce`, `jacoGraph` |
| §2.1 Theorem 2.1, Corollary 2.2 & §2.2 Hope graph, Theorem 2.3 (lines 58–92) | [`JacoColoring.lean`](Papers/arxiv_1410_8328/JacoColoring.lean) | `jacoGreedyIndepFinset`, `card_jacoGreedyIndepFinset_eq_indepNum`, `vertexCoverNum_jacoGraph`, `IsJaconianVertex`, `primeJaconianVertex`, `jacoHopeGraphIsoComplete`, `chromaticNumber_jacoGraph_of_two_le`, `chromaticNumber_jacoGraph_eq_add_one_iff`, `chromaticNumber_jacoGraph` |
| §1 (line 55), §2.3 Def 2.1 & Prop 2.5 (lines 94, 98–101, 117–125) | [`MurtageNumber.lean`](Papers/arxiv_1410_8328/MurtageNumber.lean) | `domMinusStability`, `domPlusStability`, `domStability`, `bondageNumber`, `murtageNumber`, `murtageNumber_eq_zero_iff`, `murtageNumber_eq_domMinusStability` |
| §2.3 Theorem 2.6 & disjoint union (lines 126–135) | [`MurtageTrees.lean`](Papers/arxiv_1410_8328/MurtageTrees.lean) | `exists_isTree_le_dominationNumber_eq`, `exists_isTree_le_maxDegree_eq`, `exists_isTree_le_maxDegree_dominationNumber_murtageNumber_eq`, `murtageNumber_sum`, `murtageNumber_sigmaGraph` |
| §2.3 $d_{om}$-sequences, compact $\gamma$-sets & Theorem 2.4 (lines 95, 102–116) | [`DomSequences.lean`](Papers/arxiv_1410_8328/DomSequences.lean) | `IsDomPartition`, `IsDomSequence`, `murtageTheta`, `IsCompactGammaSet`, `IsMurtagePartition`, `murtageNumber_le_murtageTheta`, `murtageNumber_eq_murtageTheta_iff_of_isCompactGammaPartition` |
| §2.3 $P_4/P_5$ examples, non-vacuity checks & counterexamples (lines 96–97, 102–135) | [`DomExamples.lean`](Papers/arxiv_1410_8328/DomExamples.lean) | `pathGraph_four_dom_examples`, `pathGraph_five_dom_examples`, `murtageTheta_iff_both_branches_witness`, `cycleGraph_five_spanningTree_witness`, `murtageCounterexampleGraph_properties`, `not_literal_spanningTree_preserves_invariants`, `isCompactGammaSet_murtageCounterexampleGraph`, `not_literal_murtageTheta_theorem`, `murtageNumber_pathGraph_four_sum_ne_add`, `not_literal_murtageNumber_sum_eq_add` |
| §2.4 Corollary 2.8, prefix-deletion bound & $\gamma(J_n(1))$ (lines 139–159) | [`JacoDomination.lean`](Papers/arxiv_1410_8328/JacoDomination.lean) | `jacoDomPrev`, `dominationNumber_jacoGraph_recurrence`, `dominationNumber_induce_three_le_jacoGraph_lt`, `dominationNumber_jacoGraph_one`–`thirteen` |
| §2.4 $\gamma$-set classifications for $4 \le n \le 13$ (lines 140–144) | [`JacoGammaSets.lean`](Papers/arxiv_1410_8328/JacoGammaSets.lean) | `isDominatingSet_jacoGraph_pair_iff`, `isDominatingSet_jacoGraph_triple_iff`, `dominatingSetsOfCard_jacoGraph_four_two`–`eleven_two`, `mem_dominatingSetsOfCard_jacoGraph_three_zero_two_iff` |
| §2.4 Theorem 2.7, $m(J_n(1))$ & compact $\gamma$-sets ($1 \le n \le 13$) (lines 138–151) | [`JacoMurtage.lean`](Papers/arxiv_1410_8328/JacoMurtage.lean) | `murtageNumber_jacoGraph_bounds`, `murtageNumber_jacoGraph_sharp`, `murtageNumber_jacoGraph_one`–`thirteen`, `jacoGraph_four_five_dom_compact`, `isCompactGammaSet_jacoGraph_six_iff`–`eleven_iff`, `isDomSequence_jacoGraph_eight_one_four_iff`, `jacoGraph_twelve_thirteen_dom_compact`, `jacoGraph_six_spanningTree_witness` |
| §2.4 Leaf existence & bondage number $b(J_n(1))$ (line 137) | [`JacoBondage.lean`](Papers/arxiv_1410_8328/JacoBondage.lean) | `exists_degree_eq_one_jacoGraph`, `bondageNumber_jacoGraph_bounds`, `bondageNumber_jacoGraph_eq_one_of_murtageNumber_ne_one`, `bondageNumber_jacoGraph_two_three_six_to_eleven`, `bondageNumber_jacoGraph_four`, `bondageNumber_jacoGraph_five`, `not_literal_bondageNumber_jacoGraph_eq_one` |
| Umbrella re-export | [`Papers/arxiv_1410_8328.lean`](Papers/arxiv_1410_8328/) | Re-exports all ten modules above |
