# Interval Total Colorings of Complete Multipartite Graphs and Hypercubes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system)
formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
theorems and corollaries in Petros A. Petrosyan and Nerses A. Khachatryan, *"Interval Total
Colorings of Complete Multipartite Graphs and Hypercubes"* (`arXiv:1408.2317v1`,
`main.tex`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: Interval Total Colorings of Complete Multipartite Graphs and Hypercubes
- **Authors**: Petros A. Petrosyan, Nerses A. Khachatryan
- **Copyright**: Copyright © 2014 Petros A. Petrosyan and Nerses A. Khachatryan (retained under the
  Creative Commons license below)
- **Source**: [arXiv:1408.2317v1](https://arxiv.org/abs/1408.2317) (`math.CO`, dated 2014-08-11)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  <https://creativecommons.org/licenses/by/3.0/> (legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without
  warranties or liability of any kind, to the extent permitted by applicable law (see Sections 5–6
  of `CC BY 3.0`, <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, `Papers/arxiv-1408.2317.lean`,
  `Papers/arxiv-1408.2317/README.md` constitute an
  AI-generated formalization adapted from the source preprint `arXiv:1408.2317v1`, translating its
  definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, preliminary theorems (Theorems 1–7),
complete bipartite results (Theorems 8–9), complete balanced
multipartite results (Theorem 10, universal colorability corollary,
Theorem 11), and hypercube results (Theorem 12 and full spectrum
equivalence) from `main.tex` are proved unconditionally over the
canonical `SimpleGraph` carriers (`SimpleGraph.totalGraph`, `completeBipartiteGraph`,
`SimpleGraph.completeEquipartiteGraph`, `(⊤ : SimpleGraph (Fin n))`, and
`SimpleGraph.hypercubeGraph`). Colors $\{1, \ldots, t\}$ are represented canonically by shifting by
$-1$ to `Fin t`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
no custom axioms or `sorry`s are used.

## Module & Theorem Mapping

| Source Location / Label | Content | Lean File & Declarations |
|:--- |:--- |:--- |
| `main.tex` L93–190, L699–703 | Definitions of $S(v,\alpha)$, $S[v,\alpha]$, $\mathcal{N}$, $w$, $W$, $\mathcal{T}$, $w_\tau$, $W_\tau$, $\chi'' \le w_\tau \le W_\tau \le \lvert V\rvert+\lvert E\rvert$, regular-graph $w_\tau = \chi''$ | [`Defs.lean`](Papers/arxiv_1408_2317/Defs.lean): `IsIntervalEdgeColoring`, `IsIntervalTotalColoring`, `minIntervalTotalSpan`, `maxIntervalTotalSpan`, `intervalTotalSpan_bounds`, `minIntervalTotalSpan_eq_of_isRegularOfDegree` |
| Theorem 1 (`main.tex` L134–144) | $\chi''(K_n) = n$ ($n$ odd) or $n + 1$ ($n$ even) | [`CompleteGraph.lean`](Papers/arxiv_1408_2317/CompleteGraph.lean): `chromaticNumber_totalGraph_top` |
| Theorem 2 (`main.tex` L146–156) | $\chi''(K_{m,n}) = \max(m,n) + 1$ ($m \ne n$) or $n + 2$ ($m = n$) | [`CompleteBipartite.lean`](Papers/arxiv_1408_2317/CompleteBipartite.lean): `chromaticNumber_totalGraph_completeBipartiteGraph` |
| Shared equipartite helpers (`main.tex` L161–1124) | Equipartite modular cancellation, cyclic differences, $K_{n,n} \simeq K_2(n)$, $K_r \simeq K_r(1)$, and `mkEquipartiteTotalColoring` | [`EquipartiteBasics.lean`](Papers/arxiv_1408_2317/EquipartiteBasics.lean): `completeEquipartiteGraphTwoIso`, `completeEquipartiteGraphOneIso`, `mkEquipartiteTotalColoring`, `closedStarSpectrum_mkEquipartite` |
| Theorem 3 (`main.tex` L161–172) | $\chi''(K_{n,\ldots,n}) = (r-1)n + 2$ ($r=2$ or $r$ even, $n$ odd) or $(r-1)n + 1$ | [`MultipartiteChromatic.lean`](Papers/arxiv_1408_2317/MultipartiteChromatic.lean): `chromaticNumber_totalGraph_completeEquipartiteGraph` |
| Theorem 4 (`main.tex` L198–208) | $K_{m,n} \in \mathcal{T}$ and $W_\tau(K_{m,n}) = m + n + 1$ ($m=n=1$) or $m + n + 2$ | [`CompleteBipartite.lean`](Papers/arxiv_1408_2317/CompleteBipartite.lean): `isIntervalTotalColorable_completeBipartiteGraph`, `maxIntervalTotalSpan_completeBipartiteGraph` |
| Theorem 5 (`main.tex` L210–227) | $K_{n,n} \in \mathcal{T}$, $w_\tau = \chi'' = n + 2$, $W_\tau$, full interval $[w_\tau, W_\tau]$ | [`CompleteBipartite.lean`](Papers/arxiv_1408_2317/CompleteBipartite.lean): `isIntervalTotalColorable_completeBipartiteGraph_same`, `minIntervalTotalSpan_completeBipartiteGraph_same`, `maxIntervalTotalSpan_completeBipartiteGraph_same`, `hasIntervalTotalColoring_completeBipartiteGraph_same_of_le` |
| Theorem 6 (`main.tex` L233–247) | $K_n \in \mathcal{T}$, $w_\tau(K_n)$, $W_\tau(K_n) = 2n - 1$ | [`CompleteGraph.lean`](Papers/arxiv_1408_2317/CompleteGraph.lean): `isIntervalTotalColorable_top`, `minIntervalTotalSpan_top`, `maxIntervalTotalSpan_top` |
| Theorem 7 (`main.tex` L249–266) | $Q_n \in \mathcal{T}$, $w_\tau(Q_n) = \chi''(Q_n)$, $W_\tau(Q_n) \ge \frac{(n+1)(n+2)}{2}$, interval existence | [`Hypercube.lean`](Papers/arxiv_1408_2317/Hypercube.lean): `isIntervalTotalColorable_hypercubeGraph`, `chromaticNumber_totalGraph_hypercubeGraph`, `minIntervalTotalSpan_hypercubeGraph`, `le_maxIntervalTotalSpan_hypercubeGraph`, `hasIntervalTotalColoring_hypercubeGraph_of_le` |
| Theorem 8 (`main.tex` L311–400) | $w_\tau(K_{n,nl}) = \chi''(K_{n,nl})$ | [`CompleteBipartite.lean`](Papers/arxiv_1408_2317/CompleteBipartite.lean): `minIntervalTotalSpan_completeBipartiteGraph_mul` |
| Theorem 9 (`main.tex` L406–433) | $\forall l \ge 1,\,\exists G \in \mathcal{T},\; w_\tau(G) - \chi''(G) \ge l$ | [`CompleteBipartite.lean`](Papers/arxiv_1408_2317/CompleteBipartite.lean): `le_sub_chromaticNumber_completeBipartiteGraph_family`, `exists_isIntervalTotalColorable_sub_chromaticNumber_ge` |
| Theorem 10 (`main.tex` L438–694) | $K_{n,\ldots,n} \in \mathcal{T}$ and $w_\tau(K_{n,\ldots,n}) \le (\frac{3}{2}r - 2)n + 2$ ($r=2$ or $r$ even, $n$ odd) | [`Multipartite.lean`](Papers/arxiv_1408_2317/Multipartite.lean): `isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd`, `minIntervalTotalSpan_completeEquipartiteGraph_le` |
| `main.tex` L696–702 | Sharpness at $r=2$ or $n=1$ ($r$ even), $\forall r \ge 2, n \ge 1,\, K_{n,\ldots,n} \in \mathcal{T}$, and $w_\tau(K_{n,\ldots,n}) = (r-1)n + 1$ otherwise | [`Multipartite.lean`](Papers/arxiv_1408_2317/Multipartite.lean): `isIntervalTotalColorable_completeEquipartiteGraph`, `minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd`, `minIntervalTotalSpan_completeEquipartiteGraph_eq_of_eq_two_or_one` |
| Theorem 11 (`main.tex` L706–1124) | $W_\tau(K_{n,\ldots,n}) \ge (\frac{3}{2}r - 1)n + 1$ whenever $n \cdot r$ is even | [`Multipartite.lean`](Papers/arxiv_1408_2317/Multipartite.lean): `le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul` |
| `main.tex` L1134–1180 | Coordinate lifts and $W(Q_m) \le m(m+1)/2$ | [`HypercubeLifts.lean`](Papers/arxiv_1408_2317/HypercubeLifts.lean): `hasIntervalEdgeColoring_hypercubeGraph_succ_of_total`, `le_div_two_of_hasIntervalEdgeColoring_hypercubeGraph` |
| Theorem 12 (`main.tex` L1139–1182) | $W_\tau(Q_n) = \frac{(n+1)(n+2)}{2}$ | [`Hypercube.lean`](Papers/arxiv_1408_2317/Hypercube.lean): `maxIntervalTotalSpan_hypercubeGraph` |
| `main.tex` L69–70, L1184–1186 | $Q_n$ has an interval total $t$-coloring iff $w_\tau(Q_n) \le t \le W_\tau(Q_n)$ | [`Hypercube.lean`](Papers/arxiv_1408_2317/Hypercube.lean): `hasIntervalTotalColoring_hypercubeGraph_iff`, `hasIntervalTotalColoring_hypercubeGraph_iff_of_three_le` |
