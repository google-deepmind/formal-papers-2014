# Globally Optimal Cooperation in Dense Cognitive Radio Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmed M. Alaa and Omar A. Nasr, *Globally Optimal Cooperation in Dense Cognitive Radio Networks* (`arXiv:1402.6243v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of Ahmed M. Alaa and Omar A. Nasr, *Globally Optimal Cooperation in Dense Cognitive Radio Networks*, `arXiv:1402.6243v1` (`template.tex`).

### 1. Non-Log-Concavity of `Q_d(n)` and Sign/Typo Issues in Equation (18) (`template.tex:251-328`)

#### Source Location
`arXiv:1402.6243v1`, Section 3, `template.tex:251-328` (Equations (17)–(18) and the bulleted log-concavity proof of $F_1, F_2, F_3, F_4$).

#### Note
The paper states that the reduced 1D global detection probability
$$Q_d(n) = \mathcal{I}\!\left(\overline{P}_D(\Phi_M^{-1}(\alpha; n, N));\, n,\, N - n + 1\right)$$
is log-concave on $n \in \{1, \dots, N\}$ for all problem parameters, so that $-\ln Q_d(n)$ is convex (`template.tex:251, 327`). The proof decomposes $Q_d(n)$ into a sum over $k$ of terms $\Xi(n, k)$ proportional to $F_1(n, k) F_2(n, k) F_3(n, k) F_4(n, k)$ (`template.tex:271`) and argues that each factor is positive and log-concave:

1. **Failure of global log-concavity and unimodality of $Q_d(n)$**: Along the false-alarm curve $\lambda(n) = \Phi_M^{-1}(\alpha; n, N)$, the local threshold $\lambda(n)$ varies with $n$, so $F_4(n, k) = \overline{P}_D(\lambda(n))^{n+k}$ is coupled nonlinearly to $n$. In addition, a sum of log-concave functions is not log-concave in general (log-convexity, rather than log-concavity, is preserved under nonnegative integration/summation). Consequently, $Q_d(n)$ is neither log-concave nor unimodal in general.
2. **Sign of $F_1(n, k) = (n - N)_k$ (`template.tex:271, 276-280`)**: For $1 \le n < N$ and odd $1 \le k \le N - n$, the rising factorial $(n - N)_k = (n - N)(n - N + 1)\cdots(n - N + k - 1)$ is strictly negative (and vanishes for $k > N - n$), so $\ln(F_1(n, k))$ in `template.tex:277` is evaluated at a negative real number and the terms $\Xi(n, k)$ alternate in sign rather than forming a nonnegative sum.
3. **Minor algebraic typos in Equation (18) and derivative expressions (`template.tex:271, 284`)**: Simplifying the ratio $\frac{\Gamma(N + 1)}{n \Gamma(n) \Gamma(N - n + 1)} \cdot \frac{(n)_k (n - N)_k}{(n + 1)_k k!}$ using $(n)_k / (n + 1)_k = n / (n + k)$ cancels $n$ from $n \Gamma(n)$ (leaving $\Gamma(n)$) and retains $\Gamma(N - n + 1)$ and $k!$ in the denominator rather than $\Gamma(N - n)$ without $k!$. Additionally, `template.tex:284` writes $\frac{\partial^2 \ln F_2}{\partial n^2} = \psi^{(1)}(n + 1) - 2\psi^{(1)}(n)$, whereas the true second derivative of $\ln(1/(n\Gamma(n))) = -\ln\Gamma(n+1)$ is $-\psi^{(1)}(n+1)$ (both are strictly negative for $n > 0$), and $F_3(n, k) = 1/((n+k)\Gamma(N-n))$ is not log-concave in $n$ in general (e.g., at $N = 10, k = 0$).

#### Lean Counterexamples
- `Papers.arxiv_1402_6243.not_logConcave_reducedDetectionObj_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_1402_6243/ErrataCounterexamples.lean): for $N = 8$ secondary users, $M = 20$ samples, Rayleigh average SNR $\overline{\gamma} = 1$, and false-alarm target $\alpha = 10^{-5}$, $Q_d(n)$ has a strict local minimum at $n = 2$:
  $$Q_d(2) < Q_d(1), \qquad Q_d(2) < Q_d(3), \qquad Q_d(2)^2 < Q_d(1)\,Q_d(3),$$
  and $-\ln Q_d(1) + (-\ln Q_d(3)) < 2(-\ln Q_d(2))$, violating discrete log-concavity of $Q_d(n)$ and midpoint convexity of $-\ln Q_d(n)$.
- `Papers.arxiv_1402_6243.ascPochhammer_sub_nat_neg_of_odd` in [`ErrataCounterexamples.lean`](Papers/arxiv_1402_6243/ErrataCounterexamples.lean): proves $(n - N)_k < 0$ for every $1 \le n < N$ and odd $1 \le k \le N - n$.

#### Amended Statements
- `Papers.arxiv_1402_6243.regularizedIncompleteBeta_nat_eq_pochhammer_sum` in [`HypergeometricLogConcavity.lean`](Papers/arxiv_1402_6243/HypergeometricLogConcavity.lean) establishes the exact terminating Pochhammer–Gamma series identity with denominator $(n + k)\,\Gamma(N - n + 1)\,k!$.
- `Papers.arxiv_1402_6243.exists_global_neymanPearson_opt` in [`HypergeometricLogConcavity.lean`](Papers/arxiv_1402_6243/HypergeometricLogConcavity.lean) establishes unconditional existence of a globally optimal Neyman–Pearson pair $(n_{\mathrm{opt}}, \lambda_{\mathrm{opt}})$ over $n \in \{1, \dots, N\}$ without requiring log-concavity of $Q_d(n)$.

---

### 2. Non-Integer Step Sizes in Algorithm 1 (`template.tex:330-362`)

#### Source Location
`arXiv:1402.6243v1`, Section 3, `template.tex:330-362` (Algorithm 1, lines 4 and 13).

#### Note
Algorithm 1 (`template.tex:330`) assumes $N$ is odd, initializes the integer voting threshold to $j \gets N / 2$ (line 4), and updates $j \gets j + \operatorname{sign}(F(j - 1) - F(j + 1)) \frac{N}{2^i}$ at iteration $i$ (line 13) without floor/ceiling rounding or interval bounds. When $N$ is odd, $N / 2 \notin \mathbb{Z}$; more generally, whenever $N < 2^i$ (or $N$ is not divisible by $2^i$), $N / 2^i \notin \mathbb{Z}$, so $j$ leaves the integer domain $\{1, \dots, N\}$ where $F(j)$ is defined.

#### Lean Counterexamples
- `Papers.arxiv_1402_6243.algorithm1_initial_half_not_int` in [`ErrataCounterexamples.lean`](Papers/arxiv_1402_6243/ErrataCounterexamples.lean): proves $N / 2 \notin \mathbb{Z}$ for every odd $N \in \mathbb{N}$.
- `Papers.arxiv_1402_6243.algorithm1_step_not_int_of_large_iter` in [`ErrataCounterexamples.lean`](Papers/arxiv_1402_6243/ErrataCounterexamples.lean): proves $N / 2^i \notin \mathbb{Z}$ for every $1 \le N$ and $i$ with $N < 2^i$.

#### Amended Statement
- `Papers.arxiv_1402_6243.integerBisection`, `Papers.arxiv_1402_6243.integerBisection_isMinOn`, and `Papers.arxiv_1402_6243.integerBisection_steps_le` in [`HypergeometricLogConcavity.lean`](Papers/arxiv_1402_6243/HypergeometricLogConcavity.lean) formalize an explicit integer interval-halving search on $[1, N]$ whose iterates remain in $\{1, \dots, N\}$ and which finds a global minimizer in at most $\lceil \log_2(N + 1) \rceil + 1$ midpoint comparisons whenever the discrete objective is midpoint-convex on $\{1, \dots, N\}$.

---

### 3. SNR Normalization in Equations (2)–(3) (`template.tex:147-163`)

#### Source Location
`arXiv:1402.6243v1`, Section 2, `template.tex:147-163` (Equations (2)–(3)).

#### Note
Literal Equation (2) writes $r_{ji} \sim \mathcal{N}(\sqrt{\gamma_j}, 1)$ across $M$ samples, which gives total noncentrality $M \gamma_j$ for $Y_j = \sum_{i=1}^M r_{ji}^2$ and matches Equation (3)'s $Q_{M/2}(\sqrt{2\gamma_j}, \sqrt{\lambda})$ only when $M = 2$. Following the standard energy-detection convention (e.g., Ghasemi–Sousa [2]), `alt_energy_tail_eq_localDetectionProb` in [`SystemModel.lean`](Papers/arxiv_1402_6243/SystemModel.lean) normalizes the per-sample Gaussian mean to $\sqrt{2\gamma / M}$ so that the total noncentrality parameter is $2\gamma$ and Equation (3) holds for all $M \ge 1$.

## Source & Attribution

- **Title**: *Globally Optimal Cooperation in Dense Cognitive Radio Networks*
- **Author(s)**: Ahmed M. Alaa, Omar A. Nasr
- **Copyright**: Copyright © 2014 Ahmed M. Alaa, Omar A. Nasr (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.6243 (`arXiv:1402.6243v1`); arXiv cs.NI (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all analytical definitions, probability identities, special-function representations, optimization reductions, and algorithmic guarantees in Sections 2 and 3 of `arXiv:1402.6243v1` (Equations (1)–(18), Figure 1, and Algorithm 1), under standard Lean axioms. Section 4 consists of empirical Monte Carlo simulation plots (Figures 4–8) and is outside the scope of deductive formalization.

As documented in `## Formalization Notes`, the paper's claim that the reduced 1D global detection probability `Q_d(n)` is log-concave for all parameters (`arXiv:1402.6243v1`, Section 3, Equations (17)–(18)) does not hold universally: we commit a verified counterexample at `(N, M, γ̄, α) = (8, 20, 1, 10⁻⁵)` where `Q_d(n)` has a strict local minimum at `n = 2`. Accordingly, we formalize both:
1. The paper's valid sub-identities (the terminating Gauss hypergeometric and Pochhammer expansion, second-derivative trigamma log-concavity of positive rising factorials and gamma reciprocals, discrete convexity implies local-to-global optimality, and `O(log₂ N)` convergence of repaired integer bisection on discretely convex objectives), and
2. Unconditional existence of a globally optimal threshold pair `(n_opt, λ_opt)` for the 2D Neyman–Pearson problem over `n ∈ {1, ..., N}` for all parameter regimes (`exists_global_neymanPearson_opt`).

## Section-to-Module Mapping

| Paper Section (`arXiv:1402.6243v1`) | Lean Module | Key Definitions & Theorems |
|---|---|---|
| Section 2 (`template.tex:129-171`), Eq. (1)–(4) | [`SystemModel.lean`](Papers/arxiv_1402_6243/SystemModel.lean) | `localFalseAlarmProb`, `marcumQ`, `localDetectionProb`, `hasLaw_sum_sq_null`, `null_energy_tail_eq_localFalseAlarmProb`, `hasLaw_sum_sq_alt`, `alt_energy_tail_eq_localDetectionProb`, `localFalseAlarmProb_lt_localDetectionProb` |
| Section 3 Eq. (6) (`template.tex:184-187`) | [`SystemModel.lean`](Papers/arxiv_1402_6243/SystemModel.lean) | `rayleighSnrPDF`, `avgLocalDetectionProb`, `localFalseAlarmProb_lt_avgLocalDetectionProb`, `strictAntiOn_avgLocalDetectionProb`, `avgLocalDetectionProb_two_mul_succ_eq_tsum`, `avgLocalDetectionProb_two`, `avgLocalDetectionProb_two_mul_succ` |
| Section 3 Part 1 (`template.tex:174-257`), Eq. (7)–(17), Fig. 1 | [`IncompleteBetaFusion.lean`](Papers/arxiv_1402_6243/IncompleteBetaFusion.lean) | `globalFalseAlarmProb`, `globalDetectionProb`, `globalFalseAlarmProb_eq_regularizedIncompleteBeta`, `globalDetectionProb_eq_regularizedIncompleteBeta`, `zetaAux`, `zetaAuxInv`, `phiAux`, `phiAuxInv`, `globalFalseAlarmProb_eq_alpha_iff`, `strictAntiOn_phiAuxInv_threshold`, `reducedDetectionObj`, `reducedNegLogObj`, `neymanPearson_reduction_to_1d` |
| Section 3 Part 2 (`template.tex:260-368`), Eq. (18), Algorithm 1 | [`HypergeometricLogConcavity.lean`](Papers/arxiv_1402_6243/HypergeometricLogConcavity.lean) | `gaussHypergeomTerminating`, `regularizedIncompleteBeta_nat_eq_gaussHypergeom`, `regularizedIncompleteBeta_nat_eq_pochhammer_sum`, `hasDeriv2At_log_ascPochhammer`, `polygamma_one_add_one_sub_two_mul_neg`, `strictLogConcave_inv_n_mul_factorial`, `logConvexOn_integral_rayleigh`, `DiscreteConvexOnIcc`, `discreteConvexOnIcc_neg_log_of_logConcave`, `discreteConvexOnIcc_isMinOn_of_localMin`, `integerBisection`, `integerBisection_isMinOn`, `integerBisection_steps_le`, `exists_global_neymanPearson_opt`, `integerBisection_global_neymanPearson_opt` |
| Section 3 Counterexamples (`template.tex:251-362`) | [`ErrataCounterexamples.lean`](Papers/arxiv_1402_6243/ErrataCounterexamples.lean) | `ascPochhammer_sub_nat_neg_of_odd`, `not_logConcave_reducedDetectionObj_counterexample`, `algorithm1_initial_half_not_int`, `algorithm1_step_not_int_of_large_iter` |
