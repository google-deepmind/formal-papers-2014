# Sequential Edge-Coloring on the Subset of Vertices of Almost Regular Graphs (`arXiv:1401.0836v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petros A. Petrosyan, *Sequential edge-coloring on the subset of vertices of almost regular graphs* (`arXiv:1401.0836v1`, `main.tex`).

## Scope & Axiom Status

All compiled definitions, theorems, and corollaries of `arXiv:1401.0836v1` are formalized completely inside `namespace Papers.arxiv_1401_0836` on canonical `SimpleGraph`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsProperEdgeColoring`, and `SimpleGraph.EdgeLabeling.incidentColorSet` carriers, with zero `sorry`s and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Following West (*Introduction to Graph Theory*, cited in Section 1 of the paper), Theorem 2 and Corollary 1 (`exists_isSequentialEdgeColoring_biregular_bipartite`) include `[Nonempty V]`, since on an empty vertex set `G.edgeSet` is empty and no `R`-sequential `r`-coloring (`r ≥ 3`) can realize colors `{1, ..., r}`. In Theorem 3 and Corollary 2, the explicit hypothesis `G.maxDegree = r` with `3 ≤ r` forces `V` to be nonempty automatically.

## Formalization Notes

- **Nonempty vertex set in Theorem 2 / Corollary 1 (`main.tex` lines 82–85, 154–157)**: Section 1 of the paper explicitly adopts graph terminology from D. B. West (*Introduction to Graph Theory*, 2001), in which graphs have nonempty vertex sets. Because an `(r - 1, r)`-biregular bipartite graph condition holds vacuously on the empty vertex type `Empty` while no edge coloring of an empty edge set can achieve color range `{1, ..., r}` (`r ≥ 3`), `exists_isSequentialEdgeColoring_biregular_bipartite` explicitly carries `[Nonempty V]`. In Theorem 3 and Corollary 2, the hypothesis `G.maxDegree = r` with `3 ≤ r` rules out empty `V` automatically (`G.maxDegree = 0` when `V` is empty).

## Source & Attribution

- **Title**: *Sequential edge-coloring on the subset of vertices of almost regular graphs*
- **Author(s)**: Petros A. Petrosyan
- **Copyright**: Copyright © 2014 Petros A. Petrosyan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.0836 (`arXiv:1401.0836v1`); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Mapping

| Source Item (`main.tex`) | Lean Module | Main Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (lines 43–66): `(a,b)`-biregular, `R`-sequential `t`-coloring, `Σ'(G, α)`, `Σ'(G)` | `Papers/arxiv_1401_0836/Defs.lean` | `IsBiregularBipartite`, `IsSequentialEdgeColoring`, `edgeColoringSum`, `edgeChromaticSum`, `two_mul_edgeColoringSum_eq_sum_incidentColorSet` |
| Section 1, Theorem 1 (lines 71–73) | `Papers/arxiv_1401_0836/Asratian.lean` | `exists_isSequentialEdgeColoring_of_isBipartiteWith_degree_ge` |
| Section 2, Theorem 3 (lines 96–152) | `Papers/arxiv_1401_0836/AlmostRegular.lean` | `exists_isSequentialEdgeColoring_almostRegular` |
| Section 1, Theorem 2 (lines 82–85) & Section 2, Corollary 1 (lines 154–157) | `Papers/arxiv_1401_0836/AlmostRegular.lean` | `exists_isSequentialEdgeColoring_biregular_bipartite` |
| Section 2, Corollary 2 (lines 159–183) | `Papers/arxiv_1401_0836/AlmostRegular.lean` | `edgeChromaticSum_le_almostRegular` |
| Top-level package | `Papers/arxiv_1401_0836.lean` | Re-exports `Defs`, `Asratian`, `AlmostRegular` |
