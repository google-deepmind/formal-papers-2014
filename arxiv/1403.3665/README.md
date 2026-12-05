# Lean 4 Formalization of `arXiv:1403.3665v1`

Formalization in Lean 4 of the system model, convex/concavity analysis, closed-form sum-throughput solution, max-min throughput analysis, fixed-point iteration, and nested bisection / golden-section search algorithm from Qian Sun, Gang Zhu, Chao Shen, Xuan Li, and Zhangdui Zhong, *A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered Communication Networks* (`arXiv:1403.3665v1`).

## Source & Attribution

- **Title**: *A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered Communication Networks*
- **Author(s)**: Qian Sun, Gang Zhu, Chao Shen, Xuan Li, Zhangdui Zhong
- **Copyright**: Copyright © 2014 Qian Sun, Gang Zhu, Chao Shen, Xuan Li, Zhangdui Zhong (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.3665 (`arXiv:1403.3665v1`); arXiv cs.IT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, and algorithmic invariants from Sections II and III of `arXiv:1403.3665v1` (`IGBSG_V7.tex`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section IV (`IGBSG_V7.tex:328-395`) reports empirical Monte Carlo runtime and fairness plots; its physical parameter setup is instantiated in `WpcnParams.benchmarkTwoUser`, while stochastic simulation figures are outside the deductive theorem scope.
- Lemma 2 (`IGBSG_V7.tex:277-286`) and Algorithm 1 (`IGBSG_V7.tex:304-323`) require the implicit target-rate bound $0 < \bar{R} < \frac{\gamma_i \tau_0}{\ln 2}$ (with $\tau_0 > 0, \gamma_i > 0$); see `## Formalization Notes` below.

## Formalization Notes

The note below records a domain-bound qualification identified while formalizing Qian Sun, Gang Zhu, Chao Shen, Xuan Li, and Zhangdui Zhong, *A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered Communication Networks* (`arXiv:1403.3665v1`, compiled source `IGBSG_V7.tex`).

### 1. Upper-Bound and Positivity Hypotheses in Lemma 2 and Algorithm 1 (`IGBSG_V7.tex:277-286`, `310-319`)

- **Source location**: Section III-B, Lemma 2 (`IGBSG_V7.tex:277-286`), referencing Eq. (15b) (`IGBSG_V7.tex:267`) and Eq. (16) (`IGBSG_V7.tex:280`), together with the inner bisection upper bracket in Algorithm 1 (`IGBSG_V7.tex:310-319`).
- **Note**: Lemma 2 is stated as: *"For any given $\tau_0$ and $\bar R$, [Eq. (15b)] gives rise to the unique solution for $\tau_i^*$, which can be obtained by the following fixed-point iteration with linear convergence rate: $\tau_i[n] = \bar{R} / \log_2(1 + \gamma_i \tau_0 / \tau_i[n])$."*
  1. For $\tau_0 > 0$ and $\gamma_i > 0$, the single-user throughput function $\tau_i \mapsto \tau_i \log_2(1 + \gamma_i \tau_0 / \tau_i)$ maps $(0, \infty)$ onto the bounded open interval $(0, \frac{\gamma_i \tau_0}{\ln 2})$, since $\ln(1 + u) < u$ for all $u > 0$. Consequently, when $\bar{R} \ge \frac{\gamma_i \tau_0}{\ln 2}$ (or $\bar{R} < 0$), Eq. (15b) admits no solution, and for $\bar{R} \ge \frac{\gamma_i \tau_0}{\ln 2}$ the fixed-point map $f_i(x) = \bar{R} / \log_2(1 + \gamma_i \tau_0 / x)$ satisfies $f_i(x) > x$ for all $x > 0$ and has no positive fixed point. Correspondingly, in Algorithm 1's inner bisection (`IGBSG_V7.tex:310-319`), the initial upper bracket must satisfy $R_{\max} < \min_{1 \le i \le K} \frac{\gamma_i \tau_0}{\ln 2}$ (`maxTargetRate`) so that every evaluated midpoint remains in the solvable domain of Eq. (15b) for all users (which always holds at the optimum since $0 < g(\tau_0) < \min_i \frac{\gamma_i \tau_0}{\ln 2}$).
  2. When $\tau_0 = 0$ and $\bar{R} = 0$, every $\tau_i \in [0, 1]$ satisfies $0 = 0$, so the solution is not unique; when $\tau_0 = 0$ and $\bar{R} > 0$, no solution exists.
  3. Eq. (16) prints $\tau_i[n]$ on both sides rather than $\tau_i[n+1]$ on the left-hand side; we formalize the intended recurrence $x_{n+1} = f_i(x_n)$. Even in the solvable regime $0 < \bar{R} < \frac{\gamma_i \tau_0}{\ln 2}$, $f_i'(x) \to +\infty$ as $x \to 0^+$, so $f_i$ is not globally Lipschitz with constant $L < 1$ on $(0, 1)$. Instead, $f_i$ is strictly increasing on $(0, \infty)$ with unique fixed point $\tau_i^* > 0$: on $[\tau_i^*, \infty)$ it is self-mapping and a contraction with Lipschitz constant $L_i = \frac{\gamma_i \tau_0}{(\tau_i^* + \gamma_i \tau_0)\ln(1 + \gamma_i \tau_0 / \tau_i^*)} < 1$ (giving linear/geometric convergence from every $x_0 \ge \tau_i^*$), while for $0 < x_0 < \tau_i^*$ the iterates stay strictly below $\tau_i^*$ and converge strictly monotonically upward to $\tau_i^*$.
- **Formalized counterexample**: `Papers/arxiv-1403.3665/ErrataCounterexamples.lean` instantiates `errataBenchmarkParams : WpcnParams 1` ($\xi_0 = 1/2$, $h_0 = g_0 = 1$, $\sigma_0^2 = 1/2$, $P_{\max} = 1$, $\Gamma = 1$, giving $\gamma_0 = 1$) with $\tau_0 = 1/2$ and $\bar{R} = 1 > \frac{1/2}{\ln 2}$, and proves:
  - `lemma2_unbounded_target_no_solution`: $\frac{\gamma_0 \tau_0}{\ln 2} < \bar{R}$ and $R(\gamma_0, \tau_0, \tau_1) \neq \bar{R}$ for every $\tau_1 \ge 0$;
  - `lemma2_unbounded_target_no_fixed_point`: $x < \bar{R} / \log_2(1 + \gamma_0 \tau_0 / x)$ for every $x > 0$;
  - `lemma2_zero_wpt_time_nonunique`: $R(\gamma_0, 0, \tau_1) = 0$ for every $\tau_1 \in \mathbb{R}$.
- **Amended formalization**: `Papers/arxiv-1403.3665/FixedPointAlgorithm.lean` proves the exact necessary and sufficient solvability characterization `existsUnique_throughput_inv_iff` ($\tau_0 > 0, \gamma_i > 0$, and $0 < \bar{R} < \frac{\gamma_i \tau_0}{\ln 2}$), contraction `fpStep_contractingWith` on $[\tau_i^*, \infty)$ with explicit Lipschitz constant $L_i < 1$, linear (geometric) convergence `fpStep_linear_convergence` for every initial iterate $x_0 \ge \tau_i^*$, global convergence `fpStep_tendsto` to $\tau_i^*$ from every positive initial iterate $x_0 > 0$, and guarded inner-bisection bracketing and convergence `bisection_bracket_invariant` / `bisection_search_maxMinThroughput` under $0 \le R_{\min} \le R_{\max} < \mathrm{maxTargetRate}(\gamma, \tau_0)$ and $0 < \tau_0 < 1$.

## Module Structure

All declarations live in `namespace Papers.arxiv_1403_3665` and are re-exported by [`Papers/arxiv-1403.3665.lean`](Papers/arxiv_1403_3665/):

| Module | Source Section (`IGBSG_V7.tex`) | Formalized Content |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_1403_3665/SystemModel.lean) | Section II (`lines 93–131`, Fig. 1, Eqs. (1)–(5)), uplink simplex (`lines 198–201`) | `WpcnParams`, `WpcnParams.ofChannelAmplitudes`, `WpcnParams.snrFactor`, `userThroughput`, `signalThroughput_le_userThroughput`, joint concavity `concaveOn_userThroughput`, directional strict concavity `strictConcaveOn_userThroughput_segment`, monotonicity, joint boundary continuity `continuousOn_userThroughput`, and simplices `TimeSimplex` / `ulSimplex`. |
| [`SumThroughput.lean`](Papers/arxiv_1403_3665/SumThroughput.lean) | Section III-A (`lines 133–186`, Problem (6), Lemma 1, Eqs. (6)–(11), Remark 1) | Joint concavity `concaveOn_sumThroughput`, Jensen inner reduction `sumThroughput_le_reduced` & `sumThroughput_eq_reduced_iff`, equal-SNR condition `equal_snr_at_inner_opt`, 1D strict concavity `strictConcaveOn_reducedSumThroughput`, unique Lambert-type root `lambertZParam`, and global optimality & uniqueness `sumThroughput_global_opt` / `sumThroughput_unique_opt`. |
| [`MinThroughput.lean`](Papers/arxiv_1403_3665/MinThroughput.lean) | Section III-B Part 1 (`lines 188–275`, Problem (12), Eqs. (12)–(15), Proposition 1, Appendix `lines 413–447`, Eqs. (17)–(20)) | Worst-case throughput `minThroughput`, value function `maxMinThroughput`, compactness attainment `exists_maxMinThroughput_maximizer`, active-constraint characterization `maxMinThroughput_active_constraints`, strict concavity `strictConcaveOn_maxMinThroughput` on $[0, 1]$, continuity `continuousOn_maxMinThroughput`, and unique global max-min DL time `existsUnique_maxMin_opt`. |
| [`FixedPointAlgorithm.lean`](Papers/arxiv_1403_3665/FixedPointAlgorithm.lean) | Section III-B Part 2 (`lines 277–323`, Lemma 2, Eq. (15b), Eq. (16), Algorithm 1) | Necessary and sufficient throughput inversion `existsUnique_throughput_inv_iff` and `throughputInv`, fixed-point operator `fpStep`, contraction `fpStep_contractingWith` on $[\tau_i^*, \infty)$ with Lipschitz constant $L_i < 1$, linear convergence `fpStep_linear_convergence` for $x_0 \ge \tau_i^*$, global convergence `fpStep_tendsto` for all $x_0 > 0$, guarded inner bisection invariants and convergence `bisection_bracket_invariant` / `bisection_search_maxMinThroughput`, and outer golden-section search invariants `golden_search_invariant` / `golden_search_maxMinThroughput`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1403_3665/ErrataCounterexamples.lean) | Section III-B (`lines 277–286`, Lemma 2, Eq. (15b), Eq. (16)) | Compiling counterexamples `lemma2_unbounded_target_no_solution`, `lemma2_unbounded_target_no_fixed_point`, and `lemma2_zero_wpt_time_nonunique` on `errataBenchmarkParams : WpcnParams 1`. |
