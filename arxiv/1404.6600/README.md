# On an Inequality Concerning the Polar Derivative of a Polynomial with Restricted Zeros

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. A. Rather and Suhail Gulzar, *"On an inequality concerning the polar derivative of a polynomial with restricted zeros"*, `arXiv:1404.6600v1` (2014).

## Formalization Notes

Source audited: N. A. Rather and Suhail Gulzar, *"On an inequality concerning the polar derivative of a polynomial with restricted zeros"*, `arXiv:1404.6600v1` (`main.tex`).

### 1. Monomial Boundary Case in Lemma 2.3 (Equation (2.8)) and Denominator of $A_\mu$ (Equation (1.6), Lemma 2.7, Theorem 1.1)

- **Source location**: `arXiv:1404.6600v1`, Section 2, Lemma 2.3 (`main.tex` lines 121–145, specifically Equation (2.8) on line 128 and its proof on lines 132–143), together with Equation (1.6) (line 61), Lemma 2.7 (lines 217–223), and Theorem 1.1 (lines 53–63).
- **Note**: Lemma 2.3 states that if $P(z) = \sum_{j = 1}^n a_j z^j$ is a polynomial of degree $n$ having all its zeros in $|z| \le k$ ($k \le 1$) and $m = \min_{|z| = k} |P(z)|$, then $\max_{|z| = 1} |P(z)| \ge m / k^n$ (Equation (2.7)) and, in particular, strict inequality $|a_n| > m / k^n$ (Equation (2.8)) holds. In the proof (line 138), strict inequality $|a_n| = |Q(0)| > k^{-n} \min_{|z| = k} |P(z)|$ is deduced by applying the Minimum Modulus Principle to $Q(z) = z^n \overline{P(1 / \overline{z})}$ on $|z| \le 1 / k$. However, when $P(z) = a_n z^n$ ($a_n \ne 0$, $n \ge 1$) is a pure monomial, $Q(z) = \overline{a_n}$ is a nonzero constant polynomial, so $|Q(z)|$ is constant on $|z| \le 1 / k$ and equality $|a_n| = m / k^n$ holds. On this same monomial locus, both $|a_n| - m / k^n = 0$ and $a_{n - \mu} = 0$ ($1 \le \mu \le n$), so the denominator $n (|a_n| - m / k^n) k^{\mu - 1} + \mu |a_{n - \mu}|$ of $A_\mu$ in Equation (1.6) vanishes.
- **Counterexample in Lean**: `Papers.arxiv_1404_6600.lemma_Mm_counterexample_monomial` (`Papers/arxiv-1404.6600/MinimumModulus.lean`) instantiates $P(z) = z^2 \in \mathbb{C}[X]$ ($n = 2$, $a_1 = 0$, $a_2 = 1$) and $k = 1 / 2 \in (0, 1]$, verifying that $P(z) = \sum_{j = 1}^2 a_j z^j$ has degree $2$ with all complex roots in $|z| \le 1 / 2$ (strictly inside $|z| < 1 / 2$), yet $m = \min_{|z| = 1 / 2} |z^2| = 1 / 4$, $m / k^2 = 1 = |a_2|$, strict inequality $m / k^2 < |a_2|$ fails, and the denominator of $A_2$ equals $0$.
- **Sharp amended statements**:
  - `Papers.arxiv_1404_6600.circleInfNorm_div_pow_le_circleSupNorm` and `Papers.arxiv_1404_6600.circleInfNorm_div_pow_le_norm_coeff` (`Papers/arxiv-1404.6600/MinimumModulus.lean`) prove the non-strict bounds $m / k^n \le \max_{|z| = 1} |P(z)|$ and $m / k^n \le |a_n|$ for all degree-$n$ polynomials $P \in \mathbb{C}[X]$ (dropping the unnecessary $a_0 = 0$ restriction).
  - `Papers.arxiv_1404_6600.circleInfNorm_div_pow_lt_norm_coeff_iff` and `Papers.arxiv_1404_6600.polarRefinementRatio_denom_pos_iff` prove the exact equivalences $m / k^n < |a_n| \iff P(z) \ne a_n z^n$ and $n (|a_n| - m / k^n) k^{\mu - 1} + \mu |a_{n - \mu}| > 0 \iff P(z) \ne a_n z^n$.
  - `Papers.arxiv_1404_6600.polarRefinementRatio_le_pow_of_ne_monomial` (`Papers/arxiv-1404.6600/MinimumModulus.lean`) proves Lemma 2.7 ($A_\mu \le k^\mu$ together with strict positivity of the denominator of $A_\mu$) for all non-monomials $P(z) \ne a_n z^n$.
  - `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge_of_ne_monomial` (`Papers/arxiv-1404.6600/MainTheorem.lean`) proves Theorem 1.1 alongside strict positivity of the denominator of $A_\mu$ for $P(z) \ne a_n z^n$, while `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge` proves Theorem 1.1 unconditionally for all $P$ by observing that when $P(z) = a_n z^n$, $\max_{|z| = 1} |P(z)| = |a_n| = m / k^n$ makes the two $A_\mu$ summands in Equation (1.5) cancel identically.

### 2. Minor Typographical Note (No Statement Change Needed)

- **Section 3, final display of the proof of Theorem 1.1 (`main.tex` line 268)**: The unnumbered concluding display writes $-\frac{n (|\alpha| + 1)}{k^{n - \mu} (1 + k^\mu)} m$ with a minus sign, whereas the immediately preceding inequality on line 264 and the statement of Theorem 1.1 itself (`main.tex` line 56, Equation (1.5)) carry the correct plus sign $+\frac{n (|\alpha| + 1)}{k^{n - \mu} (1 + k^\mu)} m$. No repair to the statement of Theorem 1.1 is needed.

## Source & Attribution

- **Title**: On an inequality concerning the polar derivative of a polynomial with restricted zeros
- **Authors**: N. A. Rather and Suhail Gulzar (Department of Mathematics, University of Kashmir, Srinagar, India)
- **Source**: https://arxiv.org/abs/1404.6600 (formalized version: `arXiv:1404.6600v1`, submitted 2014-04-26)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors via the arXiv Creative Commons Public Domain Dedication (https://creativecommons.org/licenses/publicdomain/).
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties or conditions of any kind under the public-domain dedication.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1404.6600/`, `Papers/arxiv-1404.6600.lean`, and `README.md` constitute an AI-generated formalization adapted from `arXiv:1404.6600v1`. No endorsement by or affiliation with the original authors is implied.

## Scope & Axioms

Every theorem, lemma, auxiliary inequality, and counterexample in `arXiv:1404.6600v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Axioms

The formalization operates directly on univariate complex polynomials `ℂ[X]`, the order-$n$ polar derivative `Polynomial.polarDeriv`, the degree-$n$ conjugate-reciprocal reflection `Polynomial.conjReverse`, the unit-circle supremum norm `Polynomial.circleSupNorm`, and the circle minimum modulus `Papers.arxiv_1404_6600.circleInfNorm`.

## Mathematical Summary

For a lacunary complex polynomial

$$P(z) = a_n z^n + \sum_{j = \mu}^n a_{n - j} z^{n - j} \in \mathbb{C}[X], \qquad 1 \le \mu \le n,$$

of degree $n$ having all its zeros in the closed disk $|z| \le k$ ($0 < k \le 1$), let $m = \min_{|z| = k} |P(z)|$ and define

$$A_\mu = \frac{n (|a_n| - m / k^n) k^{2\mu} + \mu |a_{n - \mu}| k^{\mu - 1}}{n (|a_n| - m / k^n) k^{\mu - 1} + \mu |a_{n - \mu}|}.$$

Rather and Gulzar observe that an earlier argument of Dewan, Singh, and Mir (2009) invoked Laguerre's polar-derivative root-containment theorem for $|\alpha| \ge k^\mu$ when $1 < \mu \le n$, which fails on $P(z) = 4 z^2 - 1$ at $k = 3 / 5$ and $\alpha = 2 / 5 > k^2$ (`Papers.arxiv_1404_6600.dewan_polarDeriv_root_counterexample`). Combining the Aziz–Rather lacunary derivative inequality, minimum-modulus perturbation, and the Gardner–Govil–Weems growth ratio bound without Laguerre's theorem, they prove that for all $\alpha \in \mathbb{C}$ with $|\alpha| \ge k^\mu$,

$$\max_{|z| = 1} |D_\alpha P(z)| \ge \frac{n (|\alpha| - k^\mu)}{1 + k^\mu} \max_{|z| = 1} |P(z)| + \frac{n (|\alpha| + 1)}{k^{n - \mu} (1 + k^\mu)} m + n \left(\frac{k^\mu - A_\mu}{1 + k^\mu}\right) \max_{|z| = 1} |P(z)| + \frac{n (A_\mu - k^\mu)}{k^n (1 + k^\mu)} m.$$

## Section-to-Module Mapping

| Source section (`arXiv:1404.6600v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: Equations (1.1)–(1.4), polar derivative scaling limit, quadratic counterexample, Theorem 1.1 with Equations (1.5)–(1.6)) | `Papers/arxiv-1404.6600/Defs.lean`, `Papers/arxiv-1404.6600/AzizRather.lean`, `Papers/arxiv-1404.6600/MainTheorem.lean` | `Papers.arxiv_1404_6600.circleInfNorm`, `Papers.arxiv_1404_6600.polarRefinementRatio`, `Papers.arxiv_1404_6600.tendstoUniformlyOn_polarDeriv_div`, `Papers.arxiv_1404_6600.dewan_polarDeriv_root_counterexample`, `Papers.arxiv_1404_6600.circleSupNorm_derivative_ge_aziz_shah`, `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge_dewan`, `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge_of_ne_monomial`, `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge` |
| Section 2 (Lemmas 2.1 & 2.2, Equations (2.1)–(2.6): Aziz–Rather lacunary derivative bound and polar derivative bound for $\lvert \alpha \rvert \ge S_\mu$) | `Papers/arxiv-1404.6600/AzizRather.lean` | `Papers.arxiv_1404_6600.azizRatherRatio`, `Papers.arxiv_1404_6600.mul_norm_coeff_sub_le_natDegree_mul_pow`, `Papers.arxiv_1404_6600.div_mul_norm_coeff_div_le_pow`, `Papers.arxiv_1404_6600.azizRatherRatio_le_pow`, `Papers.arxiv_1404_6600.norm_eval_derivative_conjReverse_le_azizRatherRatio_mul`, `Papers.arxiv_1404_6600.aziz_rather_lemma`, `Papers.arxiv_1404_6600.norm_eval_polarDeriv_ge_of_azizRatherRatio_le` |
| Section 2 (Lemmas 2.3, 2.4, 2.6, 2.7, Equations (2.7)–(2.9), (2.16)–(2.17): minimum modulus bounds, antitonicity of $S_\mu(x)$, Gardner–Govil–Weems bound $s_0 \ge k^\mu$, and $A_\mu \le k^\mu$) | `Papers/arxiv-1404.6600/Defs.lean`, `Papers/arxiv-1404.6600/MinimumModulus.lean` | `Papers.arxiv_1404_6600.antitoneOn_lacunaryScaleFn`, `Papers.arxiv_1404_6600.antitoneOn_lacunaryScaleFn_Ioi`, `Papers.arxiv_1404_6600.circleInfNorm_div_pow_le_circleSupNorm`, `Papers.arxiv_1404_6600.circleInfNorm_div_pow_le_norm_coeff`, `Papers.arxiv_1404_6600.circleInfNorm_div_pow_lt_norm_coeff_iff`, `Papers.arxiv_1404_6600.lemma_Mm_counterexample_monomial`, `Papers.arxiv_1404_6600.pow_le_gardnerGovilWeemsRatio`, `Papers.arxiv_1404_6600.polarRefinementRatio_denom_pos_iff`, `Papers.arxiv_1404_6600.polarRefinementRatio_le_pow_of_ne_monomial` |
| Section 2 (Lemma 2.5, Equations (2.10)–(2.15)) & Section 3 (Proof of Theorem 1.1, Equations (3.1)–(3.7), and strict-refinement witness) | `Papers/arxiv-1404.6600/MainTheorem.lean` | `Papers.arxiv_1404_6600.circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative`, `Papers.arxiv_1404_6600.norm_eval_polarDeriv_ge_mul_circleInfNorm`, `Papers.arxiv_1404_6600.norm_eval_polarDeriv_ge_refined_of_ne_monomial`, `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge_of_ne_monomial`, `Papers.arxiv_1404_6600.circleSupNorm_polarDeriv_ge`, `Papers.arxiv_1404_6600.theorem_t1_strict_refinement_witness` |
