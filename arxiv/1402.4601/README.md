# Effective Representations of Path Semigroups (`arXiv:1402.4601v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Love Forsberg, *Effective Representations of Path Semigroups* (`arXiv:1402.4601v1`). All declarations are placed inside `namespace Papers.arxiv_1402_4601` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Effective Representations of Path Semigroups*
- **Author(s)**: Love Forsberg
- **Copyright**: Copyright © 2014 Love Forsberg (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.4601 (`arXiv:1402.4601v1`; staged manuscript `main.tex`); arXiv math.RT (February 2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:1402.4601v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Defs.lean](Papers/arxiv_1402_4601/Defs.lean): minimal effective dimension (`effectiveDim`), path semigroup (`PathSemigroup`), arrow ideal powers (`arrowIdealPowSet`), truncated path semigroup (`TruncatedPathSemigroup` via `Semigroup.ReesQuotient`), effective modules (`IsEffectivePathModule`, `IsEffectiveTruncatedModule`), and matrix-to-module reductions (`exists_effectivePathModule_of_injective`, `exists_effectiveTruncatedModule_of_injective`).
- [FreeLoopMonoid.lean](Papers/arxiv_1402_4601/FreeLoopMonoid.lean): loop monoid `VertexLoop` ($P_x$), unique irreducible generating set `irreducibleCycles` ($M_x$), freeness `freeMonoidEquivVertexLoop` (Lemma 1), lower bound `le_effectiveDim_pathSemigroup` (Lemma 2), and mutual-reachability invariance `mem_noncommVertices_iff_of_mutualReach` (Lemma 4).
- [PathSemigroupEffectiveDim.lean](Papers/arxiv_1402_4601/PathSemigroupEffectiveDim.lean): injective $2 \times 2$ upper-triangular representation `freeWordRep` / `lem105` (Lemma 3), block-matrix representation `pathSemigroupMatrixRep`, exact formula `thm21` and `effectiveDim_pathSemigroup_eq_of_algebraicIndependent` (Theorem 5), plus joint non-vacuity witness `witness_pathSemigroupEffectiveDim`.
- [TruncatedEffectiveDim.lean](Papers/arxiv_1402_4601/TruncatedEffectiveDim.lean): path-length filtration `pathImageSubmodule` ($W^{(i)}$) and complement lower bound `finrank_gradedComplement_ge_one` (Lemma 6), local invariants `truncIndices`, `lMinus`, `lPlus`, `truncTargetDim`, global lower bound `sum_truncTargetDim_le_effectiveDim` and sharp construction `effectiveDim_truncatedPathSemigroup_eq` (Theorem 7), and eventual linearity `effectiveDim_truncatedPathSemigroup_eventually_linear` (Corollary 8).
- [Examples.lean](Papers/arxiv_1402_4601/Examples.lean): cycles at every vertex `effectiveDim_truncatedPathSemigroup_of_forall_cycle` (Subsection 4.1), repaired type-$A_n$ formula `effectiveDim_typeA_truncatedPathSemigroup` and `effectiveDim_truncatedPathSemigroup_of_pathGraph_iso` (Subsection 4.2), literal-$P$ counterexample `typeA_pathSemigroup_effectiveDim_ne_formula`, and joint non-vacuity witnesses over $\mathbb{Q}$ and $\mathbb{R}$.
- [../arxiv-1402.4601.lean](Papers/arxiv_1402_4601/): umbrella module re-exporting all five components.

## Scope & Source Notes

- Every compiled definition, lemma, proposition, theorem, corollary, and example in `main.tex` is formalized on canonical shared carriers (`Quiver`, `TauCeti.Quiver.TotalPath`, `TauCeti.pathAlgebra`, `TauCeti.arrowIdeal`, `Semigroup.ReesQuotient`, `FreeMonoid`, `FractionRing (MvPolynomial ι K)`, `SimpleGraph.pathGraph`).
- The equality theorems (`thm21`, `effectiveDim_truncatedPathSemigroup_eq`, `effectiveDim_truncatedPathSemigroup_eventually_linear`, `effectiveDim_truncatedPathSemigroup_of_forall_cycle`, and the repaired type-$A_n$ formula) explicitly include the paper's standing assumption that the quiver is finite and nonempty (`[Nonempty Q]`, plus `[∀ a b : Q, Finite (a ⟶ b)]` where finiteness of the arrow set is used).
- One minor typographical discrepancy in Subsection 4.2 (`main.tex:516`), which writes $\mathcal{P}$ instead of $\mathcal{P}_N$ and omits the field assumption on $k$, is documented in [Formalization Notes](#formalization-notes), proved false as written (`typeA_pathSemigroup_effectiveDim_ne_formula`), and proved in sharp repaired form for `TruncatedPathSemigroup` (`effectiveDim_typeA_truncatedPathSemigroup`, `effectiveDim_truncatedPathSemigroup_of_pathGraph_iso`).

## Formalization Notes

This note records mathematical discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:1402.4601v1`) and the formalized results in `Papers.arxiv_1402_4601`.

### 1. Subsection 4.2 (`main.tex:516`) — Untruncated $\mathcal{P}$ vs. Truncated $\mathcal{P}_N$

- **Compiled statement (`main.tex:515–516`)**: For a quiver $Q$ of type $A_n$ whose ordered segments have vertex counts $(n_1, n_2, \dots, n_k)$, the displayed equation reads:
  $$\mathrm{eff.dim}_{\Bbbk}(\mathcal{P}) = 1 + \sum_{N < n_i} (N(n_i + 1 - N) - 1) + \sum_{n_i \le N} (n_i - 1)$$
  without explicitly repeating the field hypothesis ($\Bbbk$ of characteristic zero or uncountable) from Theorem 7(ii).
- **Discrepancy**: The left-hand side writes the untruncated path semigroup $\mathcal{P}$ rather than the truncated path semigroup $\mathcal{P}_N$ (even though the formula depends on the truncation parameter $N$ and the proof immediately below at `main.tex:517–524` uses the truncated layers $V_x^{(0)}, \dots, V_x^{(N-1)}$ from Section 3).
- **Counterexample for the literal statement (`Papers/arxiv_1402_4601/Examples.lean`)**:
  - For the linearly oriented type-$A_3$ quiver $0 \to 1 \to 2$ (`TypeAVertex [true, true]`, single ordered segment $[3]$) and $N = 2$, the displayed right-hand side evaluates to $1 + (2(3 + 1 - 2) - 1) = 4$.
  - `Papers.arxiv_1402_4601.typeA_pathSemigroup_effectiveDim_eq_three` proves under standard Lean axioms that $\mathrm{eff.dim}_k(\mathcal{P}) = 3$ over every field $k$.
  - `Papers.arxiv_1402_4601.typeA_pathSemigroup_effectiveDim_ne_formula` proves $\mathrm{eff.dim}_k(\mathcal{P}) \neq 4$ over every field $k$ (and `Papers.arxiv_1402_4601.witness_typeA3_pathGraph_and_counterexample` exhibits this jointly on $\mathbb{Q}$).
- **Sharp repair (`Papers/arxiv_1402_4601/Examples.lean`)**:
  - Replacing $\mathcal{P}$ by $\mathcal{P}_N$ (`TruncatedPathSemigroup`) and adding the hypothesis `CharZero k ∨ Uncountable k` yields the exact equality proved in `Papers.arxiv_1402_4601.effectiveDim_typeA_truncatedPathSemigroup` and in general graph-isomorphism form in `Papers.arxiv_1402_4601.effectiveDim_truncatedPathSemigroup_of_pathGraph_iso`.

### 2. Typographical Notes in Intermediate Text (Resolved Within Section Assumptions)

- **Lemma 6 (`main.tex:336`)**: The statement refers to "every effective $\mathcal{P}$-module $V$" under the standing Section 3 convention (`main.tex:319`) fixing $V$ to be a representation of $\mathcal{P}_N$ (used at `main.tex:342` via $W_z^{(N)} = 0$). Our formalization `Papers.arxiv_1402_4601.finrank_gradedComplement_ge_one` explicitly takes `IsEffectiveTruncatedModule k Q N V`.
- **Subscript and orientation notation in Section 2 proofs (`main.tex:186`, `203`, `222–226`)**:
  - In Lemma 3 (`main.tex:186`), the summand $\tau_1 \cdots \tau_{i-1}\eta_i\zeta_{i+1}\cdots\zeta_l$ stands for $\tau_{i_1}\cdots\tau_{i_{j-1}}\eta_{i_j}\zeta_{i_{j+1}}\cdots\zeta_{i_l}$; formalized accurately in `freeWordRep_01_ofList`.
  - In Lemma 4 (`main.tex:203`), $\mathcal{P}_x$ is printed where $\mathcal{P}_y$ is meant; formalized accurately in `mem_noncommVertices_iff_of_mutualReach`.
  - In Theorem 5 (`main.tex:222–226`), the $1 \times 2$ and $2 \times 1$ off-diagonal block shapes swap $h(\alpha)$ and $t(\alpha)$ relative to $D_{h(\alpha)} \times D_{t(\alpha)}$; formalized with exact $D_{h(\alpha)} \times D_{t(\alpha)}$ dimensions in `arrowMatrix`.
