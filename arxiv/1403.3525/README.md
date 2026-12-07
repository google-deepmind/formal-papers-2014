# Additive Solvability and Linear Independence of the Solutions of a System of Functional Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eszter Gselmann and Zsolt Páles, *"Additive solvability and linear independence of the solutions of a system of functional equations"*, `arXiv:1403.3525v1` (`arXiv:1403.3525`, submitted March 14, 2014).

## Source & Attribution

- **Title**: *Additive solvability and linear independence of the solutions of a system of functional equations*
- **Author(s)**: Eszter Gselmann, Zsolt Páles
- **Copyright**: Copyright © 2014 Eszter Gselmann, Zsolt Páles (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.3525 (`arXiv:1403.3525`, version `arXiv:1403.3525v1`); arXiv math.AC (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

Every definition, lemma, theorem, corollary, and prose consequence in `GsePal14.tex` (`arXiv:1403.3525v1`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven hypotheses.

In particular, the cited characterization of coupled Cauchy and Leibniz differences due to Jessen–Karpf–Thorup (1968) and Ebanks (1979) (Lemma 1 in Section 2) is proved in full under standard Lean axioms using `ℤ`-divisible Baer extension splitting for the Cauchy 2-cocycle together with formal smoothness of `ℝ` over `ℚ` on square-zero commutative `ℚ`-algebra extensions for the symmetric Hochschild 2-cocycle.

Following standard mathematical convention in the functional-equations literature, the authors' $\mathbb{N}$ denotes $\{1, 2, \dots\}$ (explicitly written `1 ≤ n` in Lean where $n \ge 1$ is used, while $\{0, 1, \dots, n\}$ is represented by `Fin (n + 1)` or `Set.Icc (0 : ℤ) (n : ℤ)`). Several results hold under strictly weaker assumptions than stated in the source and are proved in that natural generality:
- Section 2: the recursive solvability theorem and its coboundary corollary hold for all $n \ge 1$ (generalizing $n \ge 2$), and the coboundary factorization of nowhere-zero cocycles on $\Delta_n$ holds for all $n \in \mathbb{N}$ (including $n = 0, 1$).
- Section 3: the locally convex Hahn–Banach / upper-semicontinuous / range-density equivalence holds for arbitrary locally convex real topological vector spaces without requiring Hausdorffness (`T2Space`), and its $\mathbb{R}^n$ linear-dependence corollary holds for all $n \ge 0$.
- Section 4: the 4-way equivalence characterizing linear dependence of $(d_0, d_1, \dots, d_n)$ under the $\Gamma$-weighted Leibniz equations holds without requiring symmetry or the cocycle identity on $\Gamma$, using only boundary normalization $\Gamma(i, j) = 1$ ($i j = 0$) and existence of a nonzero interior weight at each degree $2 \le k \le n$ (and with real-valued $d_1, \dots, d_n : \mathbb{R} \to \mathbb{R}$, matching the linear combination and graph in $\mathbb{R}^{n+1}$).

## Module Structure

All declarations reside in `namespace Papers.arxiv_1403_3525` and are re-exported by `Papers/arxiv-1403.3525.lean`:

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers/arxiv-1403.3525/Defs.lean` | `IsAdditive`, `IsDerivation`, vanishing on $\mathbb{Q}$ and automatic vanishing of continuous derivations into Hausdorff spaces (`IsDerivation.eq_zero_of_continuous`), unique extension from any transcendence basis of $\mathbb{R}/\mathbb{Q}$ into an arbitrary real vector space (`existsUnique_isDerivation_extending`), existence of nonzero discontinuous derivations (`exists_isDerivation_ne_zero`), higher-order Leibniz rule for iterates (`IsDerivation.iterate_mul`), derivations of order $n$ (`IsHigherOrderDerivation`) and non-iterate perturbations (`IsDerivation.isHigherOrderDerivation_iterate_add_last`), and $\Delta_n$ (`deltaTriangle`) with `IsSymmetricOnDelta`, `HasBoundaryOne`, `IsDeltaCocycle`, `IsGammaLeibnizAt`, `IsGammaLeibniz`, and `binomialDelta`. |
| Section 2 (Additive solvability) | `Papers/arxiv-1403.3525/AdditiveSolvability.lean` | Coupled Cauchy/Leibniz difference characterization (`exists_cauchy_and_leibnizDiff_iff`), additive Leibniz-difference characterization (`exists_isAdditive_leibnizDiff_iff`), recursive additive solvability (`exists_isAdditive_step_of_isDeltaCocycle`), nowhere-zero cocycle coboundary factorization $\Gamma(i, j) = \gamma(i+j)/(\gamma(i)\gamma(j))$ (`isDeltaCocycle_iff_exists_coboundary`), coboundary recursive solvability (`exists_isAdditive_step_of_coboundary`), and step-by-step extension of higher-order derivations (`exists_isHigherOrderDerivation_step`). |
| Sections 3 & 4 (Linear dependence & iterates) | `Papers/arxiv-1403.3525/LinearDependence.lean` | Locally convex characterization of additive maps with non-dense range (`isAdditive_not_dense_tfae`), $\mathbb{R}^n$ linear-dependence characterization (`isAdditive_fin_linearDependent_tfae`), Maksa–Rätz nonnegativity corollary (`exists_linear_comb_of_isAdditive_mul_nonneg`), 4-way equivalence reducing linear dependence of $(d_0, \dots, d_n)$ to $d_1 = 0$ (`isGammaLeibniz_linearDependent_tfae`), derivation iterate equivalence (`isDerivation_iterate_linearDependent_tfae`), linear independence and $\mathbb{R}^{n+1}$ graph density of iterates of any nonzero real derivation (`IsDerivation.linearIndependent_iterate_of_ne_zero`, `IsDerivation.dense_range_iterate_of_ne_zero`), and intended-domain non-vacuity witnesses (`exists_nonzero_isDerivation_linearIndependent_and_dense`, `exists_nonbinomial_isGammaLeibniz_witness`). |
