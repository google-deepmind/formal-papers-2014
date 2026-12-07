# More Properties on Multi Poly-Euler Polynomials (`arXiv:1401.6271v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing the compiled LaTeX source
(`main.tex`, `arXiv:1401.6271v3`) of Hassan Jolany and Roberto B.
Corcino, *"More Properties on Multi Poly-Euler Polynomials"*. Every item below is accompanied by a
compiling counterexample on genuine real parameters and a proved amended theorem inside
`namespace Papers.arxiv_1401_6271`.

### 1. Section 2 (lines 207–213): Spurious `1 / m!` in Rising-Factorial Expansion

- **Source location**: Section 2, unnumbered rising-factorial identity for $E_n^{(k)}(x; a, b)$
  (`main.tex`, lines 207–213).
- **Note**: Expanding $e^{xt} = (1 - (1 - e^{-t}))^{-x} = \sum_{m=0}^\infty (x)^{(m)} e^{-mt}
  \frac{(e^t - 1)^m}{m!}$ and substituting $\frac{(e^t - 1)^m}{m!} = \sum_{l=m}^\infty
  \genfrac{\{}{\}}{0pt}{}{l}{m} \frac{t^l}{l!}$ absorbs the $1 / m!$ factor directly into the
  Stirling exponential generating function, giving
  $E_n^{(k)}(x; a, b) = \sum_{m=0}^n \sum_{l=m}^n \genfrac{\{}{\}}{0pt}{}{l}{m} \binom{n}{l}
  E_{n-l}^{(k)}(-m; a, b) (x)^{(m)}$ with no extra $1 / m!$ denominator; the printed identity
  retains an extraneous $1 / m!$ factor.
- **Counterexample**: `Papers.arxiv_1401_6271.genPolyEulerTwo_ascPochhammer_paper_counterexample`
  at $k = 0, n = 3, x = 1, a = 1, b = e$ (where the left-hand side is $E_3^{(0)}(1; 1, e) = 5/2$
  and the printed right-hand side evaluates to $-1/2$).
- **Formalized statement**: `Papers.arxiv_1401_6271.genPolyEulerTwo_eq_sum_ascPochhammer`
  (alongside the falling-factorial form `genPolyEulerTwo_eq_sum_descPochhammer`).

### 2. Section 2, Theorem 2.8 (lines 263–301): Divergent Alternating Exponential Series

- **Source location**: Theorem 2.8 (unnumbered display), `main.tex`, lines 263–301.
- **Note**: The derivation expands $(1 + e^t)^{-1}$ as the formal geometric series
  $\sum_{i=0}^\infty (-1)^i e^{it}$ and extracts coefficients term-by-term at $t = 0$. Since
  $|e^t| = 1$ at $t = 0$, the resulting inner alternating series over $i \in \mathbb{N}$ diverges
  for every $n \ge 1$ (specifically for all $l < n$) and evaluates to $0$ under Lean's totalized
  `tsum`.
- **Counterexamples**:
  - `Papers.arxiv_1401_6271.symPolyEuler_paper_not_summable` (non-summability of the inner
    $i$-series at $n = 1, l = 0, x = 0, a = 1, b = e, c = e$, where the $i$-th summand is
    $(-1)^i$).
  - `Papers.arxiv_1401_6271.symPolyEuler_paper_tsum_ne` (at $m = 0, n = 1, x = 0, y = 0, a = 1,
    b = e, c = e$, the left-hand side is $D_1^{(0)}(0, 0; 1, e, e) = 1$, whereas the totalized
    infinite-series right-hand side evaluates to $0$ because the $l = 0$ inner $i$-sum diverges
    and the $l = 1$ inner $i$-sum has identically zero terms).
- **Formalized statement**: `Papers.arxiv_1401_6271.symPolyEuler_eq_repaired`, obtained by writing
  $(1 + e^t)^{-1} = \frac{1}{2}\left(1 + \frac{e^t - 1}{2}\right)^{-1}$ and truncating at degree
  $n$ in $e^t - 1$ (summing $0 \le q \le n$).

### 3. Section 3, Theorem 3.2(ii) (unnumbered display, line 328): Spurious Factor of `r`

- **Source location**: Theorem 3.2(ii) (unnumbered second display of Theorem 3.2; only part (iii)
  is numbered as Eq. (16)), `main.tex`, lines 324–331.
- **Note**: In the defining generating function (Definition 3.1, Eq. (15), `main.tex`, line 308),
  the parameter $x$ enters through $c^{rxt} = e^{(r x \ln c) t}$, and the base case
  $E_n^{(k_1,\dots,k_r)}(y) = E_n^{(k_1,\dots,k_r)}(y; 1, e, e)$ likewise carries $e^{ryt}$.
  Setting $y = \frac{x \ln c + \ln a}{\ln a + \ln b}$ and rescaling $t \mapsto (\ln a + \ln b) t$
  already produces $e^{r (x \ln c + \ln a) t} = a^{rt} c^{rxt}$; multiplying $x \ln c$ by an
  additional factor of $r$ in Theorem 3.2(ii) yields $r^2 x \ln c$ instead of $r x \ln c$.
- **Counterexample**: `Papers.arxiv_1401_6271.multiGenPolyEuler_rescaling_paper_counterexample`
  at $r = 2, k = (0, 0), n = 3, x = 1, a = 1, b = e, c = e$ (where the left-hand side is $6$ and
  the printed right-hand side is $12$).
- **Amended statements**: `Papers.arxiv_1401_6271.multiGenPolyEulerSeries_eq_rescale_multiPolyEulerSeries`
  and `Papers.arxiv_1401_6271.multiGenPolyEuler_eq_mul_multiPolyEuler`.

### 4. Section 3, Theorem 3.4 (Eq. (17), lines 357–391): Divergent Series for `(1 + (ab)^t)^{-r}`

- **Source location**: Theorem 3.4, Eq. (17), `main.tex`, lines 357–391.
- **Note**: The proof expands $(1 + (ab)^t)^{-r}$ via $(\sum_{n=0}^\infty (-1)^n (ab)^{nt})^r$
  and extracts Taylor coefficients at $t = 0$. Since $(ab)^0 = 1$ for all $a, b > 0$, this
  geometric series diverges at $t = 0$ for all $a, b > 0$ (and the resulting infinite $s$-series
  diverges for every $r \ge 1, i \ge 0$, evaluating to $0$ under Lean's totalized `tsum`). In
  addition, the displayed formula omits $c_0$ from the multinomial condition $c_1 + c_2 + \dots = r$
  and writes weak inequalities $0 \le m_1 \le \dots \le m_r$ in the multiple polylogarithm index
  range rather than $0 < m_1 < \dots < m_r$.
- **Counterexamples**:
  - `Papers.arxiv_1401_6271.multiGenPolyEuler_paper_not_summable` (non-summability of the inner
    $s$-series at $r = 1, i = 1, a = 1, b = e$, where the $s$-th summand is $(-1)^s s$).
  - `Papers.arxiv_1401_6271.multiGenPolyEuler_paper_tsum_ne` (at $r = 1, k = (0), n = 1, x = 0,
    a = 1, b = e, c = e$, the left-hand side is $E_1^{(0)}(0; 1, e, e) = 1$, whereas the totalized
    infinite-series right-hand side evaluates to $0$ because both the $i = 0$ and $i = 1$ inner
    $s$-sums diverge).
- **Formalized statement**: `Papers.arxiv_1401_6271.multiGenPolyEuler_eq_repaired`, obtained from
  $(1 + (ab)^t)^{-r} = 2^{-r}\left(1 + \frac{(ab)^t - 1}{2}\right)^{-r}$ truncated at degree $i$
  in $(ab)^t - 1$ (summing $0 \le q \le i$ for each $0 \le i \le n$).

### 5. Section 3, Theorems 3.6–3.7 and Remark (Eq. (19) and lines 406–497): Generating Function Factor, Remark Index, and Explicit Expansion

- **Source locations**: Theorem 3.6 (Eq. (19), lines 406–442), unnumbered remark (line 445), and
  Theorem 3.7 (unnumbered display, lines 489–497; derivation on lines 446–485) of `main.tex`.
- **Discrepancies**:
  1. **Theorem 3.6 (Eq. (19))**: Invoking the misstated Theorem 3.2(ii) introduces an extra factor
     of $r - 1$ inside $(r - 1)\frac{(r - 1) x \ln c + \ln a}{\ln a + \ln b} t$; the true exponent
     factor is $(r - 1)\frac{x \ln c + \ln a}{\ln a + \ln b} t$.
     - **Counterexample**:
       `Papers.arxiv_1401_6271.multiSymPolyEulerDoubleSeries_paper_counterexample` at $r = 3$
       ($r' = 2$), $x = 1, y = 0, a = 1, b = e, c = e$ (comparing the $(3, 0)$-coefficients yields
       $c_3 \neq c_3 + 1$).
     - **Formalized statement**: `Papers.arxiv_1401_6271.multiSymPolyEulerDoubleSeries_eq`.
  2. **Unnumbered remark (line 445)**: States that setting $r = 1$ reduces Eq. (19) for
     $\mathcal{D}_n^{(m)}(x, y; a, b, c)$ to Eq. (14) for $D_n^{(m)}(x, y; a, b, c)$; because the
     order in Definition 3.5 (Eq. (18)) is $r - 1$, the specialization to `symPolyEuler` occurs at
     $r - 1 = 1$, i.e., $r = 2$ (formalized in `Papers.arxiv_1401_6271.multiSymPolyEuler_one`).
  3. **Theorem 3.7 (lines 489–497)**: The displayed explicit formula has six discrepancies relative
     to Definition 3.5:
     - Expanding $(1 + e^t)^{-(r-1)}$ via $(\sum_{n=0}^\infty (-1)^n e^{nt})^{r-1}$ yields
       divergent inner $q$-series (`Papers.arxiv_1401_6271.multiSymPolyEuler_paper_not_summable`
       at $r = 2, k = 0, n = 1, p = 0, x = 0, a = 1, b = e, c = e$, and
       `Papers.arxiv_1401_6271.multiSymPolyEuler_paper_tsum_ne` at $r = 2, m = 0, n = 1, x = 0,
       y = 0, a = 1, b = e, c = e$, where $\mathcal{D}_1^{(0)}(0, 0; 1, e, e) = 1$ and the
       totalized right-hand side is $0$).
     - The negative-binomial coefficient $\binom{r - 2 + q}{q}$ is written as the $r$-independent
       expression $(\prod_{j=0}^{q-2} (q + 1 + j)) / (q - 1)!$, which does not depend on $r$,
       collides with the outer summation index $j$, and involves an undefined $(-1)!$ at $q = 0$.
     - The overall prefactor $2$ from Eq. (19) is dropped between lines 479 and 491.
     - The binomial coefficient $\binom{m}{l}$ is omitted in the $u$-variable Cauchy product
       (lines 476–491).
     - The numerator factor $e^{(r-1)t}$ of Eq. (19) is dropped on line 461, losing
       $(r - 1)(\ln a + \ln b)$ from the $t$-exponent so that
       $(q - k) \ln b + (q - k + r - 1) \ln a$ appears instead of
       $(q - k + r - 1) \ln b + (q - k + 2(r - 1)) \ln a$.
     - The extra factor of $r - 1$ on $x \ln c$ is inherited from Theorem 3.6.
     - **Formalized statement**: `Papers.arxiv_1401_6271.multiSymPolyEuler_eq_repaired` (in
       `MultiSymPolyEulerExplicit.lean`), obtained by truncating
       $(1 + e^t)^{-(r-1)} = 2^{-(r-1)}(1 + \frac{e^t - 1}{2})^{-(r-1)}$ at degree $n - l$ in
       $e^t - 1$.

## Source & Attribution

- **Title**: *More Properties on Multi Poly-Euler Polynomials*
- **Author(s)**: Hassan Jolany, Roberto B. Corcino
- **Copyright**: Copyright © 2014 Hassan Jolany, Roberto B. Corcino (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.6271 (`arXiv:1401.6271v3`); DOI: https://doi.org/10.1007/s40590-015-0061-y; Boletin de la Sociedad Matematica Mexicana, 2015, Volume 21, Issue 2, pp. 149-162
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

This formalization covers all definitions, theorems, propositions, and corollaries of the compiled
LaTeX source `main.tex` (`arXiv:1401.6271v3`), formalized inside
`namespace Papers.arxiv_1401_6271` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Five mathematical discrepancies in the source
preprint are documented with compiling Lean counterexamples and amended theorem statements in
`## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_1401_6271`) |
|:--- |:--- |:--- |
| Section 1: Polylogarithm & multiple polylogarithm series (lines 84, 113; Eq. (6)) | `PolylogSeries.lean` | `formalPolylog`, `formalMultiplePolylog`, `realPolylog`, `realPolylog_nat_add_one_eq_multipleZeta_polylog`, `coeff_formalMultiplePolylog_one_sub_exp_mul_exp`, `negMultiPolylogBivar_eq` |
| Sections 1–2: Single-index, generalized, & symmetrized poly-Euler definitions (Eqs. (3)–(4), (12); Definition 2.6 / Eq. (13)) | `PolylogSeries.lean` | `polyEulerSeries`, `polyEuler`, `genPolyEulerSeries`, `genPolyEuler`, `genPolyEulerNum`, `genPolyEulerTwo`, `symPolyEuler` |
| Section 2: Theorem 2.1 (Eq. (7)) | `GenPolyEuler.lean` | `genPolyEuler_eq_sum_genPolyEulerNum` |
| Section 2: Theorem 2.2 (Eq. (8)) | `GenPolyEuler.lean` | `genPolyEulerSeries_eq_rescale_polyEulerSeries`, `genPolyEuler_eq_mul_polyEuler` |
| Section 2: Theorem 2.3 (Eq. (9)) & Corollary 2.4 (Eq. (10)) | `GenPolyEuler.lean` | `hasDerivAt_genPolyEuler`, `deriv_genPolyEuler`, `hasDerivAt_genPolyEulerTwo`, `deriv_genPolyEulerTwo` |
| Section 2: Corollary 2.5 (Eq. (11)) | `GenPolyEuler.lean` | `genPolyEulerTwo_add` |
| Section 2: Rising/falling factorial & Bernoulli/Frobenius–Euler expansions (lines 207–213) | `GenPolyEuler.lean` | `genPolyEulerTwo_ascPochhammer_paper_counterexample`, `genPolyEulerTwo_eq_sum_ascPochhammer`, `genPolyEulerTwo_eq_sum_descPochhammer`, `genPolyEulerTwo_eq_sum_higherBernoulli`, `genPolyEulerTwo_eq_sum_higherFrobeniusEuler` |
| Section 2: Theorem 2.7 (Eq. (14)) | `SymPolyEuler.lean` | `symPolyEulerDoubleSeries_eq` |
| Section 2: Theorem 2.8 (lines 263–301) | `SymPolyEuler.lean` | `symPolyEuler_paper_not_summable`, `symPolyEuler_paper_tsum_ne`, `symPolyEuler_eq_repaired` |
| Section 3: Definition 3.1 (Eq. (15); multi-index poly-Euler polynomials/numbers) | `MultiPolyEuler.lean` | `multiGenPolyEulerSeries`, `multiGenPolyEuler`, `multiPolyEuler`, `multiGenPolyEulerTwo`, `multiGenPolyEulerNum` |
| Section 3: Theorem 3.2(i)–(iii) (part (iii) is Eq. (16)) | `MultiPolyEuler.lean` | `multiGenPolyEuler_eq_sum_multiGenPolyEulerNum`, `multiGenPolyEuler_rescaling_paper_counterexample`, `multiGenPolyEuler_eq_mul_multiPolyEuler`, `hasDerivAt_multiGenPolyEuler`, `deriv_multiGenPolyEuler` |
| Section 3: Theorem 3.3 (lines 336–351) | `MultiPolyEuler.lean` | `multiGenPolyEuler_add` |
| Section 3: Theorem 3.4 (Eq. (17)) | `MultiPolyEuler.lean` | `multiGenPolyEuler_paper_not_summable`, `multiGenPolyEuler_paper_tsum_ne`, `multiGenPolyEuler_eq_repaired` |
| Section 3: Definition 3.5 (Eq. (18)), Remark (`r = 2`, line 445), Theorem 3.6 (Eq. (19)), Theorem 3.7 divergence counterexamples | `MultiSymPolyEuler.lean` | `multiSymPolyEuler`, `multiSymPolyEuler_one`, `multiSymPolyEulerDoubleSeries_paper_counterexample`, `multiSymPolyEulerDoubleSeries_eq`, `multiSymPolyEuler_paper_not_summable`, `multiSymPolyEuler_paper_tsum_ne` |
| Section 3: Theorem 3.7 (repaired finite formula, lines 489–497) | `MultiSymPolyEulerExplicit.lean` | `multiSymPolyEuler_eq_repaired` |
