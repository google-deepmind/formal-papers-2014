# Formalization of *The Mahler measure of the Rudin-Shapiro polynomials* (`arXiv:1406.2233v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Mahler measure of the Rudin-Shapiro polynomials*
- **Author(s)**: Tamas Erdelyi
- **Copyright**: Copyright © 2014 Tamas Erdelyi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.2233 (`arXiv:1406.2233v1`); arXiv math.CV (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Axiom Scope

This project formalizes Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, 2014) in Lean 4 inside the
namespace `Papers.arxiv_1406_2233`.

All definitions, intermediate lemmas, main theorems (Theorems 2.1, 2.2, and 2.3; Lemmas 3.1, 3.4,
and 3.5), repaired statements of Lemmas 3.2, 3.3, and 3.6, and the Fekete polynomial definitions
and Gauss root-of-unity identities of Section 5 are proved completely without `sorry` and depend
strictly on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms or conditional conjectures. Four statement discrepancies identified during
formalization are documented—together with Lean counterexamples and repaired statements—in
[Formalization Notes](#formalization-notes).

## Main Results Formalized

- **Theorem 2.1** (`mahlerMeasure_rudinShapiro_ge_exp_neg_227`,
  `exists_mahlerMeasure_rudinShapiro_ge` in `MainTheorems.lean`):
  for every $n \in \mathbb{N}$ with $N = 2^n = \deg P_n + 1 = \deg Q_n + 1$
  (`natDegree_rudinShapiroP_add_one`, `natDegree_rudinShapiroQ_add_one`),
  $M_0(P_n, [0, 2\pi]) = M_0(Q_n, [0, 2\pi]) \ge e^{-227}\sqrt{2^n}$.
- **Theorem 2.2** (`exists_tsum_circleMoment_div_lt` in `MainTheorems.lean`):
  there exists a constant $L < \infty$ independent of $n$ (explicitly $L = 457$) such that
  $\sum_{k=1}^\infty I_k(\widetilde{P}_n)/k$ converges and is strictly less than $L$ for all
  $n \in \mathbb{N}$.
- **Theorem 2.3** (`exists_subarc_mahlerMeasure_rudinShapiro_ge`,
  `exists_subarc_satisfying_theorem_2_3` in `MainTheorems.lean`, using `SubarcLowerBound.lean`):
  there exists an absolute constant $c_2 > 0$ (explicitly $c_2 = e^{-1890002}$) such that
  whenever $32\pi / 2^n \le (\log 2^n)^{3/2} / 2^{n/2} \le \beta - \alpha \le 2\pi$ (a condition
  satisfied for all $n \ge 7$ on $[0, 2\pi]$), both
  $M_0(P_n, [\alpha, \beta]) \ge c_2\sqrt{2^n}$ and
  $M_0(Q_n, [\alpha, \beta]) \ge c_2\sqrt{2^n}$ hold.
- **Section 3 & 4 Lemmas**: root-of-unity reduction (`eval_rudinShapiroP_root_even`,
  `eval_rudinShapiroP_root_odd`), trigonometric zero counting and consecutive-node lower bound
  (`ge_sin_sq_pi_div_eight_of_mem_realTrigPolys`, `max_norm_sq_rudinShapiroP_consecutive_roots`),
  full-circle and subarc logarithmic quadrature sieve inequalities (`FullCircleSieve.lean`,
  `SubarcSieve.lean`), and dense high-modulus sample node selection (`RudinShapiroRoots.lean`).
- **Section 5 (Fekete Polynomials)**: definitions of `feketePoly` $f_p$ and `shiftedFeketePoly`
  $g_p \in \mathcal{L}_{p-2}$, equality $M_0(f_p) = M_0(g_p)$, and Gauss's modulus formula
  $|f_p(z_p^j)| = \sqrt{p}$ and $f_p(1) = 0$ for odd primes $p \ne 2$ (`Fekete.lean`, plus
  explicit `p = 2` counterexamples; the remaining paragraphs of Section 5, lines 418–441 of
  `main.tex`, summarize earlier literature results [13, 14, 15, 19] for expository comparison).

## Module Map

| Source Section (`main.tex`) | Module | Contents |
| :--- | :--- | :--- |
| Preamble / Root | `Papers/arxiv_1406_2233.lean` | Public root export module for the paper |
| Section 1 (lines 58–143) | `Defs.lean` | `arcLpMean`, `arcMahlerMeasure`, Jensen & subarc multiplicativity, `littlewoodClass`, `unimodularClass`, `rudinShapiroP`/`Q`, normalized `normRudinShapiroP`/`Q`, `circleMoment`, (1.1)–(1.2), Parseval |
| Section 3, Lemmas 3.3–3.4 (lines 218–254) | `TrigZeroCounting.lean` | Real trigonometric polynomials `realTrigPolys`, zero counting ($\le 2k$), repaired Lemma 3.3 + `S = T` counterexample, Lemma 3.4 |
| Section 3, Lemma 3.2 kernel (lines 204–216) | `SinLogKernel.lean` | $2\pi$-periodic logarithmic sine kernel, monotonicity, trapezoidal/Simpson quadrature bounds |
| Section 3, Lemma 3.2 (lines 204–216) | `FullCircleSieve.lean` | Full-circle quadrature sieve (`B = 9A`), `B = 9A^2` validity for $A \ge 1$, counterexample for small $A > 0$ |
| Section 3, Lemma 3.6 setup (lines 295–315) | `RootDiscrepancy.lean` | Unit-circle root nonvanishing/integrability, Fourier–Poisson sum, Erdős–Turán subarc root discrepancy |
| Section 3, Lemma 3.6 nodes (lines 298–316) | `SubarcNodes.lean` | Reflected partition `θExt`, mesh `meshSubarc`, weights `subarcWeight`, error envelope `subarcSieveError` |
| Section 3, Lemma 3.6 near roots (lines 298–312) | `SubarcNearRoots.lean` | Near-root subarc quadrature excess $O(\delta)$ bounds |
| Section 3, Lemma 3.6 far roots (lines 298–312) | `SubarcFarRoots.lean` | Far-root subarc excess decay $O(\delta^2 / \mathrm{distSubarc})$ |
| Section 3, Lemma 3.6 (lines 298–312) | `SubarcSieve.lean` | Dyadic-shell proof of Lemma 3.6 (`exists_subarc_log_quadrature_bound`, `subarc_log_quadrature_bound_Icc_one`), counterexample without boundary term |
| Sections 3–4, Lemmas 3.1, 3.5 & (4.1)–(4.4) | `RudinShapiroRoots.lean` | Lemma 3.1, Lemma 3.5 consecutive root-of-unity lower bound, full-circle and subarc sample selection |
| Section 4, Theorem 2.3 helper estimates (lines 360–393) | `SubarcLowerBound.lean` | Numerical logarithm/sine bounds and short-subarc ($\beta - \alpha \le \pi$) lower bound for Theorem 2.3 |
| Sections 2 & 4, Theorems 2.1–2.3 (lines 147–188, 319–393) | `MainTheorems.lean` | Theorems 2.1, 2.2, and 2.3, shift symmetry `M_0(Q_n, [\alpha,\beta]) = M_0(P_n, [\alpha+\pi,\beta+\pi])`, and Theorem 2.3 non-vacuity check |
| Section 5 (lines 397–429) | `Fekete.lean` | Fekete polynomials `feketePoly`, shifted `shiftedFeketePoly`, Gauss modulus formula for odd primes, `p = 2` counterexamples |

## Formalization Notes

This section records the mathematical statement discrepancies found while formalizing Tamás Erdélyi,
*The Mahler measure of the Rudin-Shapiro polynomials* (`main.tex`,
`arXiv:1406.2233v1`). Each entry cites the exact compiled location in `main.tex`, proves a
refutation in Lean on genuine carriers satisfying all stated assumptions, and references the
repaired theorem(s) proved in `Papers/arxiv_1406_2233/`.

### 1. Quadratic Constant `B = 9 A^2` in Lemma 3.2 (`main.tex`, lines 207–216)

- **Source statement (`arXiv:1406.2233v1`, Lemma 3.2, line 215)**: For sample nodes
  $0 < \tau_1 \le \cdots \le \tau_m \le 2\pi$ with periodic mesh $\delta \le A N^{-1}$ ($A > 0$)
  and real polynomials $P \in \mathcal{P}_N$, Lemma 3.2 states that there exists $B > 0$ depending
  only on $A$ such that
  $$\sum_{j=1}^m \frac{\tau_{j+1} - \tau_{j-1}}{2} \log |P(e^{i\tau_j})| \le \int_0^{2\pi} \log |P(e^{i\tau})|\,d\tau + B,$$
  and remarks: *"Moreover, the choice $B = 9A^2$ is appropriate."*
- **Discrepancy**: For $0 < A < 1$, the quadratic expression $9 A^2$ vanishes faster than the
  linear-in-$A$ quadrature excess as $A \to 0^+$.
- **Lean counterexample**: `not_forall_fullCircle_log_quadrature_nine_sq` in
  `Papers/arxiv_1406_2233/FullCircleSieve.lean` takes $N = 1$, $m = 100$, $P(X) = X - 1$,
  $\tau_j = 2\pi (j - 1/2)/100$, and $A = 2\pi / 100$. Every weight $(\tau_{j+1} - \tau_{j-1})/2$
  equals $A$, the Mahler integral vanishes, and $\sum_{j=1}^{100} A \log |e^{i\tau_j} - 1| =
  A \log 2 > 9 A^2$.
- **Repaired statements**: `fullCircle_log_quadrature_bound_nine_mul_complex` and
  `exists_fullCircle_log_quadrature_bound` in `Papers/arxiv_1406_2233/FullCircleSieve.lean`
  prove the linear bound $B = 9 A$ unconditionally for all $A > 0$ (and all $P \in \mathbb{C}[X]$),
  and `fullCircle_log_quadrature_bound_nine_sq_of_one_le` proves $B = 9 A^2$ whenever $A \ge 1$
  (covering $A = 4\pi$ used in the proof of Theorem 2.1).

### 2. Missing Non-Equality Hypothesis `S ≠ T` in Lemma 3.3 (`main.tex`, lines 221–236)

- **Source statement (`arXiv:1406.2233v1`, Lemma 3.3, lines 221–231)**: For
  $T(t) = \frac{M}{2}(1 - \cos(k(t - t_0))) \in \mathcal{T}_k$ and $S \in \mathcal{T}_k$ with
  $S(a) = T(a) > 0$ and $0 \le S(t) \le M$ for all $t \in \mathbb{R}$, Lemma 3.3 concludes the
  strict inequality $S(t) > T(t)$ on $(y, a)$ when $T$ is increasing on $(y, a)$ and on $(a, y)$
  when $T$ is decreasing on $(a, y)$, without assuming $S \ne T$.
- **Discrepancy**: The hypotheses allow $S = T$, in which case $S - T \equiv 0$ does not have
  finitely many zeros and $S(t) = T(t)$ everywhere, violating the strict inequality.
- **Lean counterexample**: `not_forall_strict_gt_of_mem_realTrigPolys` in
  `Papers/arxiv_1406_2233/TrigZeroCounting.lean` instantiates $k = 1$, $M = 1$, $t_0 = 0$,
  $y = 0$, $a = \pi / 2$, and $S = T$, verifying all hypotheses of Lemma 3.3 while
  $\neg (T(\pi/4) < S(\pi/4))$.
- **Repaired statements**: `strict_gt_of_mem_realTrigPolys_left` and
  `strict_gt_of_mem_realTrigPolys_right` add the sharp hypothesis `S ≠ T`, while
  `le_of_mem_realTrigPolys_left` and `le_of_mem_realTrigPolys_right` establish the non-strict
  inequality $T(t) \le S(t)$ unconditionally (used in `ge_sin_sq_pi_div_eight_of_mem_realTrigPolys`
  for Lemma 3.4).

### 3. Lower Summation Index `j = 0` vs `j = 1` in Lemma 3.6 (`main.tex`, lines 298–312)

- **Source statement (`arXiv:1406.2233v1`, Lemma 3.6, lines 298–312, quoting Theorem 2.1 of [13])**:
  With $\theta_0 := \omega_1 - (\theta_1 - \omega_1)$ and
  $\theta_{\mu+1} := \omega_2 + (\omega_2 - \theta_\mu)$, Lemma 3.6 states
  $$\sum_{j=0}^{\mu} \frac{\theta_{j+1} - \theta_{j-1}}{2} \log |P(e^{i\theta_j})| \le \int_{\omega_1}^{\omega_2} \log |P(e^{i\theta})|\,d\theta + c_3 E(N, \delta, \omega_1, \omega_2)$$
  for every polynomial $P(z) = \sum_{j=0}^N b_j z^j$ with $b_0 b_N \ne 0$ (where
  $\theta_{-1} := \theta_0$ in the $j = 0$ weight, or equivalently $w_0 = \theta_1 - \omega_1$).
- **Discrepancy**: The weights $\sum_{j=0}^\mu w_j = (\omega_2 - \omega_1) + (\theta_1 - \omega_1)$
  exceed the integration interval length $\omega_2 - \omega_1$ by $\theta_1 - \omega_1$, while
  $R = |b_0 b_N|^{-1/2} \|P\|_{\partial D}$ and $E(N, \delta, \omega_1, \omega_2)$ are
  scale-invariant. Scaling $P$ by a large constant $M > 1$ increases the left-hand side by
  $(\theta_1 - \omega_1) \log M$ more than the right-hand side whenever $\theta_1 > \omega_1$.
- **Lean counterexample**: `not_forall_subarc_log_quadrature_Icc_zero` in
  `Papers/arxiv_1406_2233/SubarcSieve.lean` takes $[\omega_1, \omega_2] = [0, 2]$, $\mu = 8$,
  uniform interior nodes $\theta_j = (2j - 1)/8$ (mesh $\delta = 1/4$, left weight
  $\theta_1 - \omega_1 = 1/8$), and $P(z) = M(z - 2)$ with $R = 3/\sqrt{2}$ independent of $M$
  and $M$ chosen large relative to $c_3 E_0$.
- **Repaired statements**: `exists_subarc_log_quadrature_bound` in
  `Papers/arxiv_1406_2233/SubarcSieve.lean` proves the unconditional $0\dots\mu$ bound with the
  exact additional term `+(θ 1 - ω₁) * Real.log P.circleSupNorm`;
  `subarc_log_quadrature_bound_of_circleSupNorm_le_one` recovers the literal inequality whenever
  `P.circleSupNorm ≤ 1`; and `subarc_log_quadrature_bound_Icc_one` sums over interior indices
  `1 ≤ j ≤ μ` (whose weights `sum_subarcWeight_Icc_one_eq` sum to `ω₂ - ω₁`), yielding an
  unconditional bound for all polynomials `P : ℂ[X]` (used in `SubarcLowerBound.lean` for
  Theorem 2.3).

### 4. Even-Prime Exception `p = 2` for Fekete Polynomial Identities (`main.tex`, lines 403, 426–429)

- **Source statement (`arXiv:1406.2233v1`, Section 5, lines 403 and 426–429)**: Defining the
  $p$-th Fekete polynomial $f_p(z) := \sum_{k=1}^{p-1} (k/p) z^k$ for a prime $p$, Section 5
  states Gauss's property $|f_p(z_p^j)| = p^{1/2}$ ($1 \le j \le p - 1$) and $f_p(1) = 0$, where
  $z_p := \exp(2\pi i / p)$, without excluding $p = 2$.
- **Discrepancy**: For $p = 2$, $f_2(z) = z$, so $f_2(1) = 1 \ne 0$ and
  $|f_2(z_2^1)| = |f_2(-1)| = 1 \ne \sqrt{2}$.
- **Lean counterexamples**: `eval_feketePoly_two_one`,
  `not_forall_prime_eval_feketePoly_one_eq_zero`, and
  `not_forall_prime_norm_eval_feketePoly_root_eq_sqrt` in `Papers/arxiv_1406_2233/Fekete.lean`.
- **Repaired statements**: `eval_feketePoly_one` and `norm_eval_feketePoly_exp_pow` in
  `Papers/arxiv_1406_2233/Fekete.lean` prove both identities for all odd primes `p ≠ 2`.

### Editorial and Notational Formalization Notes

- Minor typographical slips in `main.tex` are resolved transparently in the formalization:
  Lemma 3.2 line 208 writes `n, m ≥ 1` where `N, m ≥ 1` is meant; Lemma 3.3 line 222 declares
  `α ∈ ℝ` and line 223 uses `t₀`; Theorem 2.3 line 182 writes *"The same upper bound holds for
  $M_0(Q_n, [\alpha, \beta])$"* where the proof (line 391) proves the lower bound
  $M_0(Q_n, [\alpha, \beta]) \ge c\sqrt{N}$; and line 343 writes $2^{(n+1)/2}$ where
  Theorem 2.1 states $\sqrt{N} = 2^{n/2}$ (absorbed into the constant $c$).
