# Non-Reversible Metropolis–Hastings (`arXiv:1401.8087v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joris Bierkens**, *Non-reversible Metropolis–Hastings*, `arXiv:1401.8087v4` (*Statistics and Computing* 26, 1213–1228, 2016), inside `namespace Papers.arxiv_1401_8087`.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies encountered in compiled sections of Joris Bierkens, *Non-reversible Metropolis–Hastings*, `arXiv:1401.8087v4` (`nonreversible-MH.tex`), together with the machine-checked counterexamples and amended formulations proved under standard Lean axioms in `namespace Papers.arxiv_1401_8087`.

### 1. Section 2.4, Remark 2.9 — Support Restriction for Strict Vorticity Bound (`nonreversible-MH.tex`, lines 251–254)

- **Compiled source statement**: Remark 2.9 (Eq. (10), lines 251–254) states that irreducibility of $Q$ implies irreducibility of $P_\Gamma$ when we impose the strict vorticity bound $\Gamma(x, y) > -\pi(y)\,Q(y, x)$ "for all $x, y \in S$".
- **Clarification & repair**: Whenever $Q(x, y) = 0$, the symmetric structure condition Eq. (2) gives $Q(y, x) = 0$, and the compatibility bound Eq. (8) together with skew-symmetry of $\Gamma$ forces $\Gamma(x, y) = 0 = -\pi(y)\,Q(y, x)$ (as noted on line 176), so the strict inequality cannot hold on zero entries of $Q$. Restricting Eq. (10) to the support of $Q$ — namely $\Gamma(x, y) > -\pi(y)\,Q(y, x)$ whenever $Q(x, y) \neq 0$ — is both necessary when $Q$ has zero entries and sufficient for off-diagonal positivity $P_\Gamma(x, y) > 0 \iff Q(x, y) > 0$ and for irreducibility of $Q$ to imply irreducibility of $P_\Gamma$.
- **Lean declarations (`DiscreteNRMH.lean`)**:
  - Boundary vanishing: `Papers.arxiv_1401_8087.discreteNRMHMatrix_eq_zero_of_vorticity_eq_neg`
  - Support-restricted positivity & irreducibility preservation: `Papers.arxiv_1401_8087.discreteNRMHMatrix_pos_iff_of_lt`, `Papers.arxiv_1401_8087.isIrreducible_discreteNRMHMatrix_of_lt`

### 2. Section 3.2 — Convexity vs. Strict Convexity of the Rate Function $I_G$ (`nonreversible-MH.tex`, line 312)

- **Compiled source statement**: In Section 3.2 (line 312), property (ii) of the continuous-time empirical-measure Donsker–Varadhan rate function $I_G(\mu) = \sup_{u > 0} \left(-\sum_{x \in S} \mu(x) \frac{(Gu)(x)}{u(x)}\right)$ on the probability simplex $\mathcal{P}(S)$ states that "$I_G$ is strictly convex" (citing den Hollander, *Large Deviations*, 2000).
- **Discrepancy & counterexample**: As a pointwise supremum of linear functionals of $\mu$, $I_G$ is convex on $\mathcal{P}(S)$, and $I_G(\mu) = 0 \iff \mu = \pi$ holds for every irreducible continuous-time Markov generator $G$, but $I_G$ need not be strictly convex along boundary faces of $\mathcal{P}(S)$. For the irreducible three-state cyclic generator $G$ on `Fin 3` ($0 \to 1 \to 2 \to 0$ at unit rate, with uniform invariant distribution $\pi = (1/3, 1/3, 1/3)$), $I_G(\delta_0) = I_G(\delta_1) = I_G\bigl(\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1\bigr) = 1$, so $I_G$ is affine on the boundary segment $[\delta_0, \delta_1] \subset \mathcal{P}(\mathrm{Fin}\,3)$.
- **Lean declarations (`LargeDeviations.lean`)**:
  - Counterexample: `Papers.arxiv_1401_8087.not_strictConvexOn_isProbDist_finThreeCyclicGenerator`
  - Repaired convexity & unique-zero theorems: `Papers.arxiv_1401_8087.convexOn_isProbDist_dvRateFunction`, `Papers.arxiv_1401_8087.dvRateFunction_eq_zero_iff_eq`

### 3. Section 3.2, Proposition 3.2 — Boundary Support Condition for Strict Large-Deviation Improvement (`nonreversible-MH.tex`, lines 316–319 & 338)

- **Compiled source statement**: Proposition 3.2 (Section 3.2, lines 316–319) states that for $G(x, y) = K(x, y) + \frac{1}{2\pi(x)}\Gamma(x, y)$ with $\pi$-reversible $K$ and skew-symmetric $\Gamma$, $I_G(\mu) \ge I_K(\mu)$ for all $\mu \in \mathcal{P}(S)$, "and the inequality is strict if $\Gamma u^\star \neq 0$", where $u^\star(x) = \sqrt{\mu(x) / \pi(x)}$. Line 338 remarks that when $\mu(x) = 0$ for some $x$, the proof carries over by summing over indices where $\mu(x) > 0$.
- **Discrepancy & counterexample**: Summing over $\mathrm{supp}(\mu) = \{x \in S : \mu(x) > 0\}$ restricts the directional derivative of the trial functional at $u^\star$ to coordinates in $\mathrm{supp}(\mu)$. When $\mu$ lies on the boundary of $\mathcal{P}(S)$, the full vector $\Gamma u^\star$ can be nonzero on $S \setminus \mathrm{supp}(\mu)$ while vanishing identically on $\mathrm{supp}(\mu)$, yielding $I_G(\mu) = I_K(\mu)$. Concretely, on `Fin 3` with uniform $\pi = (1/3, 1/3, 1/3)$, symmetric irreducible generator $K$, nonzero cyclic vorticity $\Gamma$, and boundary probability distribution $\mu = \delta_0 = (1, 0, 0)$, one has $\Gamma u^\star \neq 0$ (since $(\Gamma u^\star)(1) \neq 0$), yet $(\Gamma u^\star)(0) = 0$ and $I_G(\delta_0) = I_K(\delta_0) = 2 / 3$.
- **Lean declarations (`LargeDeviations.lean`)**:
  - Counterexample: `Papers.arxiv_1401_8087.exists_boundary_counterexample_vorticity_strict`
  - Repaired strict-inequality theorems: `Papers.arxiv_1401_8087.dvRateFunction_gt_of_restricted_vorticity_ne_zero` (requiring $\exists x,\, \mu(x) > 0 \wedge (\Gamma u^\star)(x) \neq 0$, valid on all of $\mathcal{P}(S)$) and `Papers.arxiv_1401_8087.dvRateFunction_gt_of_pos_of_mulVec_uStar_ne_zero` (the verbatim $\Gamma u^\star \neq 0$ condition on interior measures $\mu > 0$).

### 4. Section 4.3, Remark 4.3 & Appendix B, Lemma B.4 — Commutativity vs. $C_1 < C_2$ and Large-$n$ Step-Size Asymptotics (`nonreversible-MH.tex`, lines 452–455, 471–473, & 889)

- **Compiled source statements**:
  1. Lemma B.4 (Appendix B, line 889) writes "Define constants $0 \le C_1 < C_2$ by (25)", while Remark 4.3 (Section 4.3, line 472) writes "as long as $C_1 < C_2$ (which is the case in which $S$ and $V$ do not commute)".
  2. Remark 4.3 (lines 472–473) states of the exact maximizer $h^\star$ in Eq. (28): "A first order Taylor approximation around $1/n$ yields the simplified expression $h \approx \frac{4}{C_2 (n+2)} < \frac{2}{C_2}$."
- **Discrepancies & counterexamples**:
  1. Non-reversibility ($S \neq 0$) does not force $C_1 < C_2$, nor does $C_1 < C_2$ force $[S, V] \neq 0$:
     - For $V = I_2 \succ 0$ and nonzero skew-symmetric $S = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, one has $C_1 = C_2 = 2$ even though $S \neq 0$ (counterexample to strict inequality $C_1 < C_2$ in Lemma B.4 for general non-reversible drifts).
     - Conversely, in three dimensions with $V = \mathrm{diag}(1, 1, 1/4) \succ 0$ and $S$ acting skew-symmetrically on the first two coordinates ($S_{01} = 1, S_{10} = -1$, zero elsewhere), $S$ and $V$ commute ($SV = VS = S$), yet $C_1 \le 4 < 16 \le C_2$ (counterexample to the parenthetical identification of $C_1 < C_2$ with $[S, V] \neq 0$ in Remark 4.3).
  2. For fixed $0 < C_1 < C_2$, rationalizing Eq. (28) gives $h_n^\star = \frac{8}{4 C_2 + (n - 2) C_1 + \sqrt{(n - 2)^2 C_1^2 + 8 n C_1 C_2}}$, whose leading behavior as $n \to \infty$ is $n h_n^\star \to \frac{4}{C_1}$ rather than $\frac{4}{C_2}$ (differing by the factor $C_2 / C_1 > 1$ whenever $C_1 < C_2$). Meanwhile, evaluating $\sigma^2(h)$ at the heuristic step size $h_n = \frac{4}{C_2 (n + 2)} \in (0, 2 / C_2)$ satisfies $(n + 2)(1 - \sigma^2(h_n)) \to \frac{2 C_1}{C_2}$ as stated on line 473.
- **Lean declarations (`LyapunovBounds.lean`, `GaussianTuning.lean`)**:
  - Counterexamples: `Papers.arxiv_1401_8087.exists_nonreversible_ouConstC1_eq_ouConstC2`, `Papers.arxiv_1401_8087.exists_commuting_nonreversible_ouConstC1_lt_ouConstC2`
  - Exact maximizer & asymptotic theorems: `Papers.arxiv_1401_8087.ouConstC1_le_ouConstC2`, `Papers.arxiv_1401_8087.ouStepsizeObjective_lt_ouOptimalStepsize`, `Papers.arxiv_1401_8087.tendsto_mul_ouOptimalStepsizeLt`, `Papers.arxiv_1401_8087.tendsto_ouMaxSigmaSq_ouHeuristicStepsize`

### 5. Appendix B, Proof of Lemma B.4(iii) — $V$-Weighted Norm Submultiplicativity with $B^\top$ (`nonreversible-MH.tex`, lines 915–920)

- **Compiled source proof step**: In the proof of Lemma B.4(iii) (Appendix B, lines 915–917), the continuous-time integral term $\|B e^{Bs} (B R B^\top) e^{B^\top s} B^\top\|_V$ is bounded via $\|B X B^\top\|_V \le \|B\|_V^2 \|X\|_V$, implicitly treating the Euclidean transpose $B^\top$ as having the same $V$-weighted operator norm as $B$ (whereas the $\langle \cdot, \cdot \rangle_V$-adjoint of $K$ is $V K^\top V^{-1}$, so $\|B^\top\|_V = \|V^{-1/2} B^\top V^{1/2}\|$ need not equal $\|B\|_V = \|V^{-1/2} B V^{1/2}\|$).
- **Counterexample & proof repair**: For $V = \mathrm{diag}(1, 4) \succ 0$, $S = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, and $X = \mathrm{diag}(1, 1/16) \succ 0$, one has $\|B\|_V \le 5 / 4$ and $\|X\|_V \le 1$, so $\|B\|_V^2 \|X\|_V \le 25 / 16 = 1.5625$, whereas $\|B X B^\top\|_V > 255 / 128 \approx 1.992$. Nevertheless, the conclusions of Lemma B.4(iii)–(iv) and Theorem 4.2 hold for all $0 < C_1 \le C_2$ and $0 < h < 2 / C_2$: using $B V B^\top \preceq C_1 I$ and positivity of the inverse Stein operator $(I - A(\cdot)A^\top)^{-1}$ yields the sharper bound $R \preceq \frac{2\sigma^2}{2 - h C_1} V \preceq \sigma^2 \frac{2 - h(C_2 - C_1)}{2 - h C_2} V$ and $\|B R B^\top\| \le \frac{2\sigma^2 C_1}{2 - h C_1} \le \frac{2\sigma^2 C_1}{2 - h C_2}$.
- **Lean declarations (`LyapunovBounds.lean`)**:
  - Counterexample: `Papers.arxiv_1401_8087.exists_posDef_vWeightedOpNorm_ouDrift_conj_gt`
  - Amended bounds: `Papers.arxiv_1401_8087.ouDiscLyapunovSol_le_tight_smul`, `Papers.arxiv_1401_8087.l2_opNorm_ouDrift_mul_ouDiscLyapunovSol_mul_transpose_le`, `Papers.arxiv_1401_8087.ouDiscLyapunovSol_le_upper_smul`

## Source & Attribution

- **Title**: *Non-reversible Metropolis-Hastings*
- **Author(s)**: Joris Bierkens
- **Copyright**: Copyright © 2014 Joris Bierkens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1401.8087 (`arXiv:1401.8087`, formalized against `arXiv:1401.8087v4`); DOI: https://doi.org/10.1007/s11222-015-9598-x; *Stat Comput* 26, 1213–1228 (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, propositions, theorems, and counterexamples compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses.

Every mathematical definition, lemma, proposition, theorem, analytical remark, and benchmark property in Sections 2–5 and Appendices A–B of `arXiv:1401.8087v4` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Boundary on empirical Monte Carlo simulations (Sections 4.4.1–4.4.2)**: Sections 4.4.1 and 4.4.2 include Monte Carlo trajectory plots (`10^6` and `10^7` steps, Figures 2–3) and batch-means / acceptance-ratio simulation tables (Tables 1–2) for 3D and randomly generated 9D diagonal covariances. The empirical mean and empirical autocorrelation estimator of Section 4.4, the 3D Hwang–Hwang-Ma–Sheu covariance and optimal skew-symmetric matrix of Section 4.4.1, its exact characteristic polynomial and optimal spectral abscissa $\mathfrak{s}(B) = -\mathrm{tr}(V^{-1}) / 3 = -2 < -1 = \mathfrak{s}(-V^{-1})$, and the resulting non-reversible Gaussian NRMH Markov kernel are formalized; stochastic simulation plots and floating-point sample-path tables are outside theorem scope.
- **Background prose in Section 4.2**: Section 4.2 briefly motivates MALA and non-reversible Langevin diffusions informally before specializing to multivariate Gaussian targets in Section 4.3, where the continuous-time Ornstein–Uhlenbeck covariance convergence, logarithmic convergence rate $2\mathfrak{s}(B)$, spectral abscissa comparison, and discretized NRMH theory are proved in full.

Statement and proof discrepancies encountered during formalization are documented with machine-checked counterexamples and amended statements in `## Formalization Notes`.

## Module Map

Exported via [`Papers/arxiv-1401.8087.lean`](Papers/arxiv_1401_8087/):

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| [`DiscreteNRMH.lean`](Papers/arxiv_1401_8087/DiscreteNRMH.lean) | Sec. 2.1–2.4 | Countable and finite Markov chains, time-reversed adjoint $\widehat{P}$, reversible part $K$, vorticity matrix $\Gamma$ (Lemma 2.1, Remark 2.2), classical and non-reversible Metropolis–Hastings ratios/kernels (Lemmas 2.3–2.4, Theorem 2.5), universal self-recovery (Proposition 2.8), strict vorticity bound and irreducibility (Remark 2.9), equivalence with direct vorticity addition (Proposition 2.10), and `Fin 3` witness. |
| [`AsymptoticVariance.lean`](Papers/arxiv_1401_8087/AsymptoticVariance.lean) | Sec. 3.1 | Irreducible finite Markov chain Poisson equation on $\ell^2_0(\mu)$, asymptotic variance $\sigma_{f, P}^2$, Central Limit Theorem (`TendstoInDistribution` to $\mathcal{N}(0, \sigma_{f, P}^2)$ without assuming aperiodicity), strict variance reduction under non-zero vorticity (Proposition 3.1), and explicit `Fin 3` benchmark ($22 / 39 < 2 / 3$). |
| [`LargeDeviations.lean`](Papers/arxiv_1401_8087/LargeDeviations.lean) | Sec. 3.2 | Holding-rate continuous-time generator $G = \lambda(P - I)$, Donsker–Varadhan rate function $I_G(\mu)$, nonnegativity, convexity on $\mathcal{P}(S)$, uniqueness of the zero $I_G(\mu) = 0 \iff \mu = \pi$, global inequality $I_G(\mu) \ge I_K(\mu)$ and strict improvement under vorticity (Proposition 3.2), plus `Fin 3` boundary counterexamples and interior witness. |
| [`GeneralStateSpace.lean`](Papers/arxiv_1401_8087/GeneralStateSpace.lean) | App. A | Forward and backward joint measures $F_P, B_P$ on $S \times S$, vorticity signed measures, Jordan decomposition coordinate-swap duality, signed-measure Radon–Nikodym derivatives (Definition A.1), swap asymmetry of the general Hastings ratio (Lemma A.2), vorticity realization (Lemma A.3), and general-state-space NRMH stationarity (Theorem A.4). |
| [`Euclidean.lean`](Papers/arxiv_1401_8087/Euclidean.lean) | Sec. 4.1, Sec. 5 | Lebesgue-density compatibility conditions on `EuclideanSpace ℝ (Fin n)`, joint integrability of $\gamma$, Euclidean NRMH Markov kernel and stationarity (Theorem 4.1), non-reversibility criterion when $\gamma$ is not a.e. zero, target-density lower-bound scaling ($\pi \ge k \pi_0$), and 1D continuous witness. |
| [`LyapunovBounds.lean`](Papers/arxiv_1401_8087/LyapunovBounds.lean) | Sec. 4.3, App. B | Non-reversible OU drift $B = -(I + S)V^{-1}$, Hurwitz stability, controllability Gramian convergence to $V$, spectral abscissa bounds $-\mathrm{tr}(V^{-1})/n \le \mathfrak{s}(B) \le \mathfrak{s}(-V^{-1})$, constants $0 < C_1 \le C_2$, Schur stability (Lemma B.1), discrete Lyapunov solution $R$ and block covariance $M$ with $\det M = (2h\sigma^2)^n \det R$ (Lemma B.2), lower bound $R \succeq \sigma^2 V$ (Lemma B.3), $V$-weighted semigroup contraction, and Loewner upper bounds (Lemma B.4). |
| [`GaussianNRMH.lean`](Papers/arxiv_1401_8087/GaussianNRMH.lean) | Sec. 4.3, Sec. 5, App. B | OU tail Gramian identity and logarithmic decay rate $2\mathfrak{s}(B)$, canonical Gaussian target/proposal/joint densities, stationarity of $\mathcal{N}(0, R)$ for the discretized OU proposal, Theorem 4.2 compatibility of $c\,\gamma$ with $\mathcal{N}(0, V)$, exact reversibility iff $S = 0$, and Gaussian lower-bound dominance. |
| [`GaussianTuning.lean`](Papers/arxiv_1401_8087/GaussianTuning.lean) | Sec. 4.3 (Rem. 4.3, Fig. 1), Sec. 4.4, Sec. 4.4.1 | Optimal diffusivity $\sigma(h)$, vorticity scaling $c(h) = \sigma(h)^n$, global maximization of $h\sigma(h)^n$ on $[0, 2/C_2]$ for both $C_1 < C_2$ and $C_1 = C_2$, large-$n$ asymptotics, empirical autocorrelation estimator, end-to-end tuned Gaussian NRMH kernel, and the 3D Hwang–Hwang-Ma–Sheu Gaussian benchmark. |
