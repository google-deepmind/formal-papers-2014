# Mutual Information of Contingency Tables and Related Inequalities (`arXiv:1402.0092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peter Harremoës, *"Mutual information of Contingency Tables and Related Inequalities"* (`arXiv:1402.0092v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `mutualarXiv.tex` (`arXiv:1402.0092v1`).

### 1. Omitted `1/2` Exponent and Variable Typo in Corollary 13, Eq. (5)

- **Compiled location**: Section 5, Corollary 13, Eq. (5) (`mutualarXiv.tex`, lines 650–657).
- **Source statement**: For a hypergeometric random variable $X$ with parameters $(N, n, r)$ and $x \le nr/N$, the paper prints
  $$\Pr(X < \ell) < \Phi\left(-\left(2n D\left(\left.\left(\frac{x}{n}, 1 - \frac{x}{n}\right)\right\Vert \left(\frac{r}{N}, 1 - \frac{r}{N}\right)\right)\right)\right).$$
- **Note**:
  1. The outer square-root exponent `1/2` (`\nicefrac{1}{2}`) on `2n D(...)` was omitted in Eq. (5) (compare the definition of the signed log-likelihood $G = \pm (2 N \cdot I)^{1/2}$ in Section 3, Definition 2, line 431). Without the `1/2` power, the bound fails on valid parameters: for $(N, r, n, x) = (20, 10, 10, 1)$, we have $1 \le 10 \cdot 10 / 20 = 5$, $\Pr(X < 1) = \Pr(X = 0) = 1 / 184756 \approx 5.41 \times 10^{-6}$, while $2 \cdot 10 \cdot D(0.1 \Vert 0.5) = 20 \left(-\frac{1}{10}\ln 5 + \frac{9}{10}\ln \frac{9}{5}\right) = 20 \left(\ln 2 - \frac{1}{10}\ln 10 + \frac{9}{10}\ln \frac{9}{10}\right) \approx 7.36 > 6$, so $\Phi(-2 n D) \le \frac{1}{2} e^{-18} < 10^{-8} < \Pr(X < 1)$.
  2. The left-hand side writes `\ell` instead of `x` (a carryover from the preceding binomial theorem at line 627), whereas the hypothesis and right-hand side use `x`.
- **Formalized counterexample & repair**:
  - Counterexample to the literal formula without the `1/2` power: `Papers.arxiv_1402_0092.errata_chvatal_missing_sqrt_counterexample` (`Papers/arxiv_1402_0092/BinomialHypergeometric.lean`).
  - Amended theorem with `x` on the left-hand side and `-√(2 n D(...))` on the right-hand side: `Papers.arxiv_1402_0092.chvatal_sharpened_hypergeometric_lt` (`Papers/arxiv_1402_0092/BinomialHypergeometric.lean`).

### 2. Linearized Upper Factor in Robbins' Stirling Bounds

- **Compiled location**: Appendix, Proof of Theorem 1 (`mutualarXiv.tex`, line 853).
- **Source statement**: The appendix writes
  $$n^n \mathrm{e}^{-n} (\tau n)^{1/2} \left(1 + \frac{1}{12n + 1}\right) \le n! \le n^n \mathrm{e}^{-n} (\tau n)^{1/2} \left(1 + \frac{1}{12n}\right).$$
- **Note**: Whereas Robbins' upper bound is $n^n \mathrm{e}^{-n} (\tau n)^{1/2} \exp\left(\frac{1}{12n}\right)$ (or with factor $1 + \frac{1}{12n - 1}$), replacing $\exp\left(\frac{1}{12n}\right)$ by $1 + \frac{1}{12n}$ yields a strict underestimate of $n!$ for every $n \ge 1$ by Stirling's expansion, since $n! > n^n \mathrm{e}^{-n} (\tau n)^{1/2} \exp\left(\frac{1}{12n} - \frac{1}{360 n^3}\right)$ and $\exp\left(\frac{1}{12n} - \frac{1}{360 n^3}\right) > 1 + \frac{1}{12n}$ for all $n \ge 1$. At $n = 1$, $1^1 \mathrm{e}^{-1} \sqrt{2\pi} (1 + \frac{1}{12}) \approx 0.99898 < 1 = 1!$.
- **Formalized counterexample & repair**:
  - Counterexample at `n = 1`: `Papers.arxiv_1402_0092.robbins_linear_upper_counterexample_one` (`Papers/arxiv_1402_0092/GeneralContingency.lean`).
  - Amended bounds `Papers.arxiv_1402_0092.robbins_stirling_lower` and `Papers.arxiv_1402_0092.robbins_stirling_exp_upper` (using `exp(1 / (12 * n))`), from which `tableProb_le_exp_neg_mutualInfo_mul_sqrt` follows unconditionally (`Papers/arxiv_1402_0092/GeneralContingency.lean`).

### 3. Minor Typographical Misprints in Source Expressions

- **Section 3 (`mutualarXiv.tex`, line 399)**: The bottom-right entry of the `2 × 2` contingency table is printed as $N - r + X$; from the row sum $N - r$ and column sum $N - n$ (and line 1204 / line 1250), the entry is $N - r - n + X$ (formalized in Lean natural-number arithmetic as `table2x2 N r n x 1 1 = N + x - r - n` to avoid `Nat.sub` underflow when `r + n > N`).
- **Section 5, Theorem 10 (`mutualarXiv.tex`, line 589)**: The inequality is printed with argument $k$ ($\Phi(G_{IG(\mu,\lambda)}(k)) \le \Pr(W \le k)$) while quantifying over $x \in [0, \infty[$; formalized with argument `x` (for $x > 0$, where $G_{IG(\mu,\lambda)}(x)$ is finite) in `Phi_inverseGaussianSignedLogLik_lt` and `Phi_inverseGaussianSignedLogLik_le`.
- **Appendix (`mutualarXiv.tex`, line 907)**: The fourth denominator in the `2 × 2` $\chi^2$ expansion is printed as $\frac{(N-r)(N-r)}{N}$ instead of $\frac{(N-r)(N-n)}{N}$, simplifying on line 908 to $\frac{(X - nr/N)^2}{nr(N-r)(N-n)/N^3}$ (`pearsonChiSq_table2x2_eq`).

## Source & Attribution

- **Title**: *Mutual information of Contingency Tables and Related Inequalities*
- **Author(s)**: Peter Harremoës
- **Copyright**: Copyright © 2014 Peter Harremoës (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.0092 (`arXiv:1402.0092v1`); arXiv math.ST (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- Every mathematical definition, lemma, proposition, theorem, corollary, and concrete table example in `mutualarXiv.tex` is formalized in `namespace Papers.arxiv_1402_0092` under standard Lean axioms.
- The open *Hypergeometric Intersection Conjecture* (Conjecture 3) is defined as the predicate `hypergeometricIntersectionConjecture : Prop` in `Papers/arxiv_1402_0092/Defs.lean`, with its proved special cases at `x = 0` (Theorem 17) and `x = n * r / N` (Theorem 18) established unconditionally in `Papers/arxiv_1402_0092/BinomialHypergeometric.lean`.
- Two compiled-source formula discrepancies (in Corollary 13, Eq. (5) and Robbins' Stirling upper bound in the proof of Theorem 1) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.
- The R numerical scripts (`mutualarXiv.tex`, lines 1248–1309) and simulation QQ-plots (Figures 1–8) are computational/visual illustrations rather than theorem statements and are not formalized.

## Module Map

| Module | Source Coverage (`mutualarXiv.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1402_0092/Defs.lean) | Sections 1–5 (lines 110–666) | `tau`, `phi`, `Phi`, `Phi_neg_le_half_exp`, `tableProb`, `empMeasure`, `empiricalMutualInfo`, `pearsonChiSq`, `gSquared`, `csiszarDiv`, `table2x2`, `signedLogLikelihood2x2`, `hypergeometricIntersectionConjecture`, `expFamilyMember`, `expFamilySignedLogLik`, `negBinSignedLogLik`, `gammaSignedLogLik`, `inverseGaussianSignedLogLik`, `binomialSignedLogLik`, `poissonSignedLogLik` |
| [`GeneralContingency.lean`](Papers/arxiv_1402_0092/GeneralContingency.lean) | Sections 1–2 & Appendix (lines 110–376, 830–925, 1312–1470) | `totalCount_mul_empiricalMutualInfo_eq`, `prod_one_add_inv_ge`, `prod_one_add_inv_eq_iff`, `robbins_stirling_lower`, `robbins_stirling_exp_upper`, `robbins_linear_upper_counterexample_one`, `tableProb_le_exp_neg_mutualInfo_mul_sqrt`, `pearsonChiSq_table2x2_eq`, `signedChi2x2_eq_standardized`, `exampleTableAsym2x2_properties`, `exampleTableSym2x3_properties`, `exampleTableSym3x3_properties` |
| [`ExponentialFamily.lean`](Papers/arxiv_1402_0092/ExponentialFamily.lean) | Section 4 & Appendix (lines 494–543, 927–946, 1097–1174) | `toReal_klDiv_expFamilyMember_zero`, `hasDerivAt_Phi_expFamilySignedLogLik`, `pgf_poissonBinomialMeasure_eq`, `tilted_poissonBinomialMeasure_eq`, `poissonBinomial_Iio_le_binomial_Iio`, `poissonBinomial_median_strict` |
| [`WaitingTimes.lean`](Papers/arxiv_1402_0092/WaitingTimes.lean) | Section 5 & Appendix (lines 545–596, 948–1095) | `hasDerivAt_negativeBinomialWeightReal_mean`, `hasDerivAt_negativeBinomialMeasure_real_Iic_mean`, `Phi_negBinSignedLogLik_lt`, `Phi_negBinSignedLogLik_le`, `Phi_gammaSignedLogLik_lt`, `Phi_gammaSignedLogLik_le`, `inverseGaussianPDFReal_eq_phi_mul`, `Phi_inverseGaussianSignedLogLik_lt`, `Phi_inverseGaussianSignedLogLik_le` |
| [`BinomialHypergeometric.lean`](Papers/arxiv_1402_0092/BinomialHypergeometric.lean) | Section 5 & Appendix (lines 521–528, 597–644, 650–666, 1186–1240) | `binomial_Ici_eq_negativeBinomial_Iic`, `binomialSignedLogLik_eq_neg_negBinSignedLogLik`, `binomial_intersection_property_strict`, `binomial_intersection_property`, `chvatal_sharpened_hypergeometric_lt`, `errata_chvatal_missing_sqrt_counterexample`, `hypergeometric_intersection_zero`, `hypergeometric_intersection_at_mean` |
| [`PoissonIntersection.lean`](Papers/arxiv_1402_0092/PoissonIntersection.lean) | Section 4 & Section 5 (lines 521–528 & 645–647) | `poisson_intersection_property`, `poisson_intersection_property_le` |
