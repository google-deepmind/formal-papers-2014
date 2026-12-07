# Formalization of Jin Li, *Large Even Number Represent The Sum Of Odd Primes* (`arXiv:1404.3296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1404.3296v1`, establishing via Hardy–Littlewood–Vinogradov's circle
method, the Siegel–Walfisz theorem, and Vinogradov's prime exponential-sum estimate that every
sufficiently large even integer $N$ admits a representation
$$N = p_1 + p_2 + 2p_3$$
in odd primes $p_1, p_2, p_3$ satisfying $p_1 \sim N/2$, $p_2 \sim N/2$, and $p_3 = o(N)$ (with
window $A = N e^{-\varepsilon\sqrt{\log N}}$).

All declarations under `Papers/arxiv_1404_3296/` live in `namespace Papers.arxiv_1404_3296`,
building on shared library modules including the paper-independent Siegel–Walfisz leaves in
`PaperLib/NumberTheory/Analytic/SiegelWalfisz/{ZeroFree,Equidistribution}.lean`. Every result is
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
additional axioms or conditional hypotheses, including formal refutations and adjusted formulations for the
factor-of-$2$ discrepancy in $J(N, A)$ and its propagation to the major-arc and main asymptotic
formulas (see `## Formalization Notes`).

## Formalization Notes

1. **Factor of $2$ in the Archimedean singular integral $J(N, A)$ and its propagation to the
   major-arc integral and weighted representation sum (`main.tex:138-171`, `main.tex:227-285`,
   `main.tex:73-79`, and `main.tex:320-326` of `arXiv:1404.3296v1`)**:
   - In Section 3.4, Theorem 3 (`main.tex:138-144`) states
     $J(N, A) = 2A^2 + O(A)$. In the accompanying lattice-point count (`main.tex:162-170`), for
     each fixed $d_1$ the condition $-A < d_2 \le A$ along $d_2 + 2n_3 = \pm d_1$ with
     $2 < n_3 \le A$ restricts $n_3$ to $2 < n_3 < (A \pm d_1)/2$, which has $(A \pm d_1)/2 + O(1)$
     integer solutions rather than $A \pm d_1 + O(1)$ (`main.tex:169`, where $A - d_3$ is a
     typographical slip for $A - d_1$). Equivalently, for each $3 \le n_3 \le \lfloor A \rfloor$,
     there are $2(A - n_3) + O(1)$ integer pairs $(n_1, n_2)$ in $(N/2 - A, N/2 + A]^2$ with
     $n_1 + n_2 + 2n_3 = N$ when $N$ is even, and $\sum_{3 \le n_3 \le A} 2(A - n_3) = A^2 + O(A)$.
   - Consequently, for even $N$ and $A \ge 1$, the true asymptotic is
     $J(N, A) = A^2 + O(A)$, proved in
     `Papers.arxiv_1404_3296.abs_archimedeanSingularIntegral_sub_sq_le` and
     `Papers.arxiv_1404_3296.exists_archimedeanSingularIntegral_asymptotic`. On the paper's
     standing scale parameters $A = N e^{-\varepsilon\sqrt{\log N}}$, $Q = (\log N)^\lambda$, and
     $\tau = A^2 N^{-1} Q^{-1}$ ($\varepsilon > 0$), the coefficient $2A^2$ is shown not to hold as stated by
     `Papers.arxiv_1404_3296.not_exists_archimedeanSingularIntegral_two_mul_sq`.
   - Substituting $J(N, A) = A^2 + O(A)$ into the truncated major-arc kernel integral
     (`main.tex:273-276`, `Papers.arxiv_1404_3296.exists_norm_majorArcKernelIntegral_sub_sq_le`)
     and multiplying by $D(N, Q) = D(N) + O(Q^{-(1-\varepsilon)})$ in Theorem 6
     (`main.tex:227-285`) gives
     $$\int_{\mathcal{M}} F(\alpha, A)^2 \tilde{F}(\alpha, A) e(-N\alpha)\,d\alpha
       = D(N) A^2 + O\!\left(\frac{A^2}{(\log N)^{(1-\varepsilon)\lambda}}\right)$$
     (`Papers.arxiv_1404_3296.exists_majorArc_integral_asymptotic` and
     `Papers.arxiv_1404_3296.exists_eps_majorArc_integral_asymptotic`), because the singular
     series $D(N) = 2 \prod_{p \mid N,\, p\text{ odd}} (1 - (p-1)^{-2}) \prod_{p \nmid N} (1 + (p-1)^{-3})$
     of Section 3.2 (`main.tex:85, 91`) already contains the $2$-adic parity factor of $2$; the
     coefficient $2 D(N) A^2$ on the major arcs is refuted on even $N$ by
     `Papers.arxiv_1404_3296.not_exists_majorArc_integral_two_mul`.
   - Combining the major-arc asymptotic with the minor-arc estimate of Theorem 9 in the proof of
     Theorem 1 (`main.tex:320-326`) yields, for the singular series $D(N)$ of Section 3.2,
     $$R(N, A) = D(N) A^2 + O\!\left(\frac{A^2}{(\log N)^c}\right)$$
     (`Papers.arxiv_1404_3296.exists_evenTernaryRepWeight_asymptotic`), whereas
     $R(N, A) = 2 D(N) A^2 + O(A^2 / (\log N)^c)$ does not hold for `evenSingularSeriesD` on even
     $N$ (`Papers.arxiv_1404_3296.not_exists_evenTernaryRepWeight_two_mul`). When the arithmetic
     function in Theorem 1 (`main.tex:73`) is existentially quantified, taking
     $\tilde{D}(N) = \frac{1}{2} D(N) = \sum_{q\text{ odd}} \mu(q) C_q(-N)/\varphi(q)^3 \in (1/2, 2)$
     also satisfies $R(N, A) = 2 \tilde{D}(N) A^2 + O(A^2 / (\log N)^c)$ literally
     (`Papers.arxiv_1404_3296.exists_arithFunc_evenTernaryRepWeight_asymptotic`). Since
     $D(N) > 1$ for every nonzero even $N$, the qualitative main theorem of the abstract
     (`main.tex:30-32`) — representing every sufficiently large even integer as $N = p_1 + p_2 + 2p_3$
     with odd primes $p_1 \sim N/2$, $p_2 \sim N/2$, and $p_3 = o(N)$ — holds unchanged
     (`Papers.arxiv_1404_3296.exists_odd_primes_add_two_mul_eq_of_even` and
     `Papers.arxiv_1404_3296.exists_even_sum_odd_primes_asymptotic`).

2. **Modulus cutoff in Theorem 4 (Siegel–Walfisz, Section 3.4, `main.tex:173-180` of
   `arXiv:1404.3296v1`)**:
   - In Section 3.4, Theorem 4 (`main.tex:173-180`) states the Siegel–Walfisz estimate
     $\theta(t; q, r) = t / \varphi(q) + O(t e^{-c_3\sqrt{\log t}})$ for
     $1 \le q \le Q = (\log N)^\lambda$ and $t \ge 2$, without explicitly coupling the summation
     limit $t$ to the scale parameter $N$. In the classical Siegel–Walfisz theorem the modulus
     cutoff is linked to $t$ (if $t$ is held fixed, e.g., $t = 2$, while $N \to \infty$, then
     $q \le (\log N)^\lambda$ grows without bound independently of $t$).
   - In the proof of Lemma 5 (`main.tex:211-214`, `main.tex:224-225`), Theorem 4 is applied only at
     summation limits $t$ of polynomial scale in $N$ (namely $t \in [N/2 - A, N/2 + A]$ and
     $t \in (2, A]$ with $A = N e^{-\varepsilon\sqrt{\log N}}$).
   - Accordingly, `Papers.arxiv_1404_3296.ProgressionBounds` formalizes both the classical
     Siegel–Walfisz theorem with modulus bound $1 \le q \le (\log t)^\lambda$ for all $t \ge 2$
     (`Papers.arxiv_1404_3296.exists_progChebyshevTheta_siegelWalfisz` and
     `Papers.arxiv_1404_3296.exists_progChebyshevTheta_siegelWalfisz_nat`) and the scale-$N$
     version with $1 \le q \le Q = (\log N)^\lambda$ under the explicit polynomial coupling
     $N^\delta \le t$ for any $\delta > 0$, $N \ge 2$, and $t \ge 2$
     (`Papers.arxiv_1404_3296.exists_progChebyshevTheta_of_le_majorCutoffQ`), which directly
     supplies all major-arc applications in Lemma 5.

## Source & Attribution

- **Title**: *Large Even Number Represent The Sum Of Odd Primes*
- **Author(s)**: Jin Li
- **Copyright**: Copyright © 2014 Jin Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.3296 (`arXiv:1404.3296v1`); arXiv math.NT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint `arXiv:1404.3296v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_1404_3296/Defs.lean` (`Papers.arxiv_1404_3296.Defs`): Scale parameters $A$, $Q$,
  $\tau$, $H$; Ramanujan sum bridges; constrained prime triples `evenTernaryPrimeTriples` and
  logarithmic representation weight `evenTernaryRepWeight` ($R(N, A)$, with concrete benchmark
  $R(16, 4) > 0$); singular series `evenSingularSeriesD`, `evenSingularSeriesG`, and
  `evenSingularSeriesTruncD`; shifted Farey major and minor arcs in $[-1/\tau, 1 - 1/\tau]$; prime
  and integer exponential sums $F(\alpha, A)$, $\tilde{F}(\alpha, A)$, $u(\beta, A)$,
  $\tilde{u}(\beta, A)$; Archimedean singular integral `archimedeanSingularIntegral` ($J(N, A)$);
  and Chebyshev sums $\theta(t; q, r)$ and $\theta(N, A)$.
- `Papers/arxiv_1404_3296/SingularSeries.lean` (`Papers.arxiv_1404_3296.SingularSeries`):
  Uniform absolute convergence, coprime multiplicativity, Euler product factorizations of $G(N)$
  and $D(N)$ (`evenSingularSeriesG_eq_eulerProduct`, `evenSingularSeriesD_eq_eulerProduct`), parity
  identities $G(N) = 0$ and $D(N) = 2\sum_{q\text{ odd}} \mu(q) C_q(-N)/\varphi(q)^3$ for even $N$,
  uniform positive bounds $1 < D(N) < 4$ (`exists_bounds_evenSingularSeriesD`), uniform truncation
  asymptotics for $G(N)$ and $D(N, Q) = D(N) + O(Q^{-(1-\varepsilon)})$
  (`exists_abs_evenSingularSeriesG_sub_trunc_le`, `exists_abs_evenSingularSeriesD_sub_trunc_le`),
  and Hölder's parity evaluation reducing the
  major-arc arithmetic sum to $D(N, Q)$ (`sum_moebius_sq_intRamanujanSum_two_mul_stdExp_eq_truncD`).
- `Papers/arxiv_1404_3296/ArchimedeanIntegral.lean`
  (`Papers.arxiv_1404_3296.ArchimedeanIntegral`): Circle-method orthogonality representation of
  $R(N, A)$ and decomposition over shifted major and minor arcs
  (`evenTernaryRepWeight_eq_major_add_minor_integral`, `integral_shiftedMajorArcUnion_eq_sum`),
  exact lattice-point evaluation and asymptotic $J(N, A) = A^2 + O(A)$ for even $N$
  (`abs_archimedeanSingularIntegral_sub_sq_le`, `exists_archimedeanSingularIntegral_asymptotic`,
  plus counterexample `not_exists_archimedeanSingularIntegral_two_mul_sq` to the factor-of-$2$
  slip in Section 3.4), geometric-progression bounds for $u(\beta, A)$ and $\tilde{u}(\beta, A)$,
  and the truncated kernel asymptotic on $[-1/\tau, 1/\tau]$
  (`exists_norm_majorArcKernelIntegral_sub_sq_le`).
- `Papers/arxiv_1404_3296/ProgressionBounds.lean` (`Papers.arxiv_1404_3296.ProgressionBounds`):
  Siegel–Walfisz equidistribution bounds for `progChebyshevTheta`
  (`exists_progChebyshevTheta_siegelWalfisz`, `exists_progChebyshevTheta_of_le_majorCutoffQ`),
  imported from `PaperLib.NumberTheory.Analytic.SiegelWalfisz.Equidistribution`, together with
  step-function integration by parts and oscillatory Euler–Maclaurin comparisons.
- `Papers/arxiv_1404_3296/MajorArcApprox.lean` (`Papers.arxiv_1404_3296.MajorArcApprox`):
  Major-arc exponential-sum approximations on $\mathcal{M}(q, a)$ for $F(\alpha, A)$ and
  $\tilde{F}(\alpha, A)$ (`exists_majorArc_expSum_approx`,
  `exists_windowPrimeExpSum_majorArc_approx`, `exists_doubledPrimeExpSum_majorArc_approx`).
- `Papers/arxiv_1404_3296/MajorArcIntegral.lean` (`Papers.arxiv_1404_3296.MajorArcIntegral`):
  Asymptotic evaluation of the ternary integral over the union of shifted major arcs $\mathcal{M}$
  (`exists_majorArc_integral_asymptotic`, `exists_eps_majorArc_integral_asymptotic`, and
  refutation `not_exists_majorArc_integral_two_mul`).
- `Papers/arxiv_1404_3296/MinorArcs.lean` (`Papers.arxiv_1404_3296.MinorArcs`): Vinogradov's
  bound for $\tilde{F}(\alpha, A)$ (`norm_doubledPrimeExpSum_le_of_rat_approx`,
  `exists_vinogradov_doubledPrimeExpSum_bound`), Farey-neighbor Dirichlet rational approximation on
  shifted minor arcs (`exists_rat_approx_of_mem_shiftedMinorArcs`), short-interval Chebyshev bound
  $\theta(N, A) \ll A$ (`exists_windowChebyshevTheta_le`), $L^2$ Parseval identity for
  $F(\alpha, A)$, and the minor-arc integral bound (`exists_minorArc_integral_bound`).
- `Papers/arxiv_1404_3296/MainTheorem.lean` (`Papers.arxiv_1404_3296.MainTheorem`): Main
  asymptotic formula for $R(N, A)$ (`exists_evenTernaryRepWeight_asymptotic`,
  `exists_arithFunc_evenTernaryRepWeight_asymptotic`, and refutation
  `not_exists_evenTernaryRepWeight_two_mul`), together with the odd-prime representation theorems
  for all sufficiently large even integers (`exists_odd_primes_add_two_mul_eq_of_even` and
  `exists_even_sum_odd_primes_asymptotic`).

See `## Formalization Notes` for details on the factor-of-$2$ discrepancy in $J(N, A)$ (and its
propagation to the major-arc and main asymptotic formulas) and the Siegel–Walfisz modulus-cutoff
alignment in Theorem 4.
