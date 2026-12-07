# Qualitative Robustness for General Point Estimators (`arXiv:1406.7711v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A definition of qualitative robustness for general point estimators, and examples*
- **Author(s)**: Henryk Zähle
- **Copyright**: Copyright © 2014 Henryk Zähle (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.7711 (`arXiv:1406.7711v3`); arXiv math.ST (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a Lean 4 formalization of Henryk Zähle's paper *"A definition of qualitative robustness for general point estimators, and examples"* (`arXiv:1406.7711v3`, compiled source `main.tex` lines 1–1166). All definitions, lemmas, examples, theorems, and corollaries are formalized inside `namespace Papers.arxiv_1406_7711` and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Five statement and proof discrepancies witnessed by formal counterexamples in [`Errata.lean`](Papers/arxiv_1406_7711/Errata.lean) under standard Lean axioms, together with minor proof-step adjustments in Subsection 3.3, are documented in [Formalization Notes](#formalization-notes) and paired with the corresponding sound formulations in the main modules—including an unconditional scaling-free proof of Theorem 3.15 via Wijsman's exponential-family necessity theorem and monotone likelihood ratio stochastic dominance.

## Module Map

| File | Source Section | Headline Content |
|---|---|---|
| [`../arxiv-1406.7711.lean`](Papers/arxiv_1406_7711/) | Full paper | Top-level umbrella re-exporting all 13 modules below |
| [`Criteria.lean`](Papers/arxiv_1406_7711/Criteria.lean) | Sec. 1, 2, 4 | Qualitative/asymptotic/finite-sample robustness (`Def. 1.1`, `Rmk. 1.2–1.5`), Strassen's theorem (`Thm. 4.1`), generalized Hampel–Huber criteria (`Thm. 2.1, 2.4, 2.5`, `Rmk. 2.2–2.3`, `Ex. 2.6`), Gaussian and jump witnesses |
| [`Nonparametric.lean`](Papers/arxiv_1406_7711/Nonparametric.lean) | Sec. 3.1.1, 3.1.2 (i.i.d.) | Empirical measures, `ψ`-weak topology, (locally) uniformly `ψ`-integrating sets (`Def. 3.1`, `Lem. 3.2`, `Rmk. 3.3`, `Lem. 3.4`), local uniform Prohorov consistency on Polish spaces, `Thm. 3.5(i)–(iii)` |
| [`StrongMixing.lean`](Papers/arxiv_1406_7711/StrongMixing.lean) | Sec. 3.1.2 (mixing) | Coordinate `α`-mixing, `C_c(E)` vague metric, Rio–Davydov covariance/Chebyshev inequality, `Thm. 3.6(i)–(iii)` |
| [`PsiRobustness.lean`](Papers/arxiv_1406_7711/PsiRobustness.lean) | Sec. 3.1.3 | `IsPsiRobust` (`Def. 3.7`), gauge/subset monotonicity, `ψ`-weak plug-in criterion (`Thm. 3.8`) |
| [`PsiWeakWasserstein.lean`](Papers/arxiv_1406_7711/PsiWeakWasserstein.lean) | Sec. 3.1.3 | `AVaR` functional (`Ex. 3.9`), Choquet CDF integral representation, `L¹`-Wasserstein metrization of `ψ₁`-weak topology (`Lem. 3.10` setup) |
| [`AverageValueAtRisk.lean`](Papers/arxiv_1406_7711/AverageValueAtRisk.lean) | Sec. 3.1.3 (`Ex. 3.9`, `Lem. 3.10`) | Collective `AVaR` premium `ℛ_α(m̂_n^{*n})/n`: `ψ₁`-robustness on `ℳ_1^{ψ₁}(ℝ)` and non-`ψ_q`-robustness (`q ∈ [0, 1)`) via direct `L²` transport weak consistency |
| [`IndexOfRobustness.lean`](Papers/arxiv_1406_7711/IndexOfRobustness.lean) | Sec. 3.1.4 | Index of robustness `ior`, sample `p`-th absolute moment continuity (`Lem. 3.11`), `ior = 1/p` continuum (`Cor. 3.12`) |
| [`LinearProcess.lean`](Papers/arxiv_1406_7711/LinearProcess.lean) | Sec. 3.3 setup | Semiparametric linear/AR(1) model (`Eqs. (24)–(25)`, `Rmk. 3.18`), Yule–Walker estimator on `ℝ`, stationarity, AR(1) recursion & uniqueness, second-order autocovariance formulas |
| [`SampleAutocov.lean`](Papers/arxiv_1406_7711/SampleAutocov.lean) | Sec. 3.3 (`Lem. 3.20`) | Moment continuity on `ℳ_0` and locally/globally uniform sample autocovariance weak law of large numbers |
| [`YuleWalker.lean`](Papers/arxiv_1406_7711/YuleWalker.lean) | Sec. 3.3 (`Lem. 3.21`, `Thm. 3.19`) | Weak continuity of finite-dimensional linear-process marginals, qualitative robustness of the Yule–Walker estimator, Gaussian noise witness |
| [`Parametric.lean`](Papers/arxiv_1406_7711/Parametric.lean) | Sec. 3.2 | Dominated finite-sample robustness (`Thm. 3.13`), `L¹` i.i.d. telescoping, Fisher information, Cramér–Rao inequality, Wijsman exponential-family necessity (`Rmk. 3.16`), scaling-free `Thm. 3.15` |
| [`ParametricExamples.lean`](Papers/arxiv_1406_7711/ParametricExamples.lean) | Sec. 3.2 (`Ex. 3.14, 3.17`) | Finite-sample, Fisher information, exponential-family, Cramér–Rao efficiency, asymptotic, and qualitative robustness for Bernoulli, Poisson, Exponential (scale and rate), and Gaussian location MLEs |
| [`Errata.lean`](Papers/arxiv_1406_7711/Errata.lean) | Counterexample witnesses | Standard-Lean-axiom counterexamples and disproofs for the five compiled source discrepancies (see [Formalization Notes](#formalization-notes)) |

## Canonical Foundations Reused

The paper formalization builds on canonical types and theorems from `Mathlib`, `TauCeti`, and the supporting paper-independent `PaperLib` modules:
- `PaperLib.Topology.MetricSpace.Equivalence` (`Metric.IsMetricFun`, `Metric.AreEquivalentMetrics`, `Topology.MetrizesTopology`)
- `PaperLib.MeasureTheory.OptimalTransport.Strassen` (`MeasureTheory.strassen_cthickening_iff`, `MeasureTheory.levyProkhorovDist_le_iff_exists_isCoupling`)
- `PaperLib.MeasureTheory.Measure.PsiWeak` (`MeasureTheory.psiProbSet`, `MeasureTheory.psiWeakTopology`, `MeasureTheory.psiWeakDist`, `MeasureTheory.IsLocallyUniformlyPsiIntegrating`)
- `PaperLib.MeasureTheory.Measure.PsiWeakCompactness` (`MeasureTheory.tfae_psiWeak_compact`, `MeasureTheory.isLocallyUniformlyPsiIntegrating_iff_topology_eq`, `MeasureTheory.psiPow`, `MeasureTheory.compactSupportProbSet`, `MeasureTheory.tailSpikeProbSeq`)
- `PaperLib.Statistics.Robust.Qualitative` (`ProbabilityTheory.IsQualitativelyRobust`, `ProbabilityTheory.IsAsymptoticallyRobust`, `ProbabilityTheory.IsFiniteSampleRobust`, general metric Hampel–Huber criteria)
- `PaperLib.MeasureTheory.Measure.VagueCompactness`, `PaperLib.Probability.Ergodic.WeakDependence`, `PaperLib.Statistics.TimeSeries.Mixing`, and `PaperLib.Probability.Decision.RiskMeasure`

## Verification

All modules in `Papers.arxiv_1406_7711` and their supporting `PaperLib` leaves build cleanly with zero `sorry`s, pass `lake exe runLinter --no-build` and `lake exe module-system 'Papers.arxiv_1406_7711'`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) verified via `lake exe axioms --module 'Papers.arxiv_1406_7711'`.

## Formalization Notes

This section records the statement and proof discrepancies identified in Henryk Zähle, *"A definition of qualitative robustness for general point estimators, and examples"* (`arXiv:1406.7711v3`, `main.tex`, lines 1–1166), together with their formal standard-Lean-axiom counterexamples in [`Errata.lean`](Papers/arxiv_1406_7711/Errata.lean) and the corresponding repairs or strengthened proofs in the main formalization.

### 1. Mizera (2010) Lemma 4 global Prohorov supremum on non-compact spaces (`main.tex` L490)

- **Source location**: Proof of Theorem 3.5(i) (`main.tex` L489–491).
- **Discrepancy**: The proof invokes Lemma 4 of Mizera (2010) to assert
  $$\lim_{n\to\infty}\sup_{\mu\in\mathcal{M}_1(E)}\mathbb{P}^\mu\big[d_{\mathrm{P}}(\widehat m_n,\mu)\ge \eta\big]=0\quad\text{for all }\eta>0$$
  on a general complete separable metric space $E$. Whenever $E$ is non-compact (e.g., $E = \mathbb{R}$), the global supremum over $\mu \in \mathcal{M}_1(E)$—even over compactly supported empirical distributions—remains equal to $1$ for every $n \ge 1$ and $\eta \in (0, 1/2]$.
- **Formal counterexample**: [`Papers.arxiv_1406_7711.mizera_global_sup_prohorov_fails`](Papers/arxiv_1406_7711/Errata.lean) and [`Papers.arxiv_1406_7711.not_tendsto_iSup_prohorov_empProbMeasure`](Papers/arxiv_1406_7711/Errata.lean) prove that for every $n \ge 1$, taking $\mu$ uniform on $\{0, 2, \dots, 2(4n-1)\}$ yields $d_{\mathrm{P}}(\widehat m_n(x), \mu) \ge 1/2$ for *every* sample sequence $x \in \mathbb{R}^{\mathbb{N}}$, so the global supremum over $\mathcal{M}_1(\mathbb{R})$ is identically $1$.
- **Resolution**: Theorem 3.5(i) itself (`Papers.arxiv_1406_7711.plugIn_iid_asymptotic_robust` in [`Nonparametric.lean`](Papers/arxiv_1406_7711/Nonparametric.lean)) holds verbatim on every Polish space. Its formalized proof replaces the global supremum with *local* uniform Lévy–Prokhorov consistency on $d_{\mathrm{P}}$-neighborhoods of each $\mu_1$ (`Papers.arxiv_1406_7711.empirical_iid_locally_uniform_prohorov_consistent`), derived from single-measure tightness of $\mu_1$ and a finite open-ball cover of a compact core.

### 2. Symbol shadowing of $\Theta_0$ in Theorem 3.6(i) (`main.tex` L522–526)

- **Source location**: Theorem 3.6(i) (`main.tex` L522–526, Eq. (14)).
- **Discrepancy**: The opening sentence fixes a subset $\Theta_0 \subset \Theta$ satisfying local uniform strong mixing (`main.tex` L523–525, Eq. (14)), and the concluding sentence then states that $(\widehat T_n)$ is asymptotically robust *"on every locally uniformly $\psi$-integrating set $\Theta_0 \subset \Theta$"*, shadowing the symbol $\Theta_0$. If the first subset $\Theta_{\mathrm{mix}}$ (satisfying local uniform strong mixing) and the second subset $\Theta_0$ (locally uniformly $\psi$-integrating) are allowed to be distinct, the conclusion fails.
- **Formal counterexample**: [`Papers.arxiv_1406_7711.literal_strongMixing_shadowing_counterexample`](Papers/arxiv_1406_7711/Errata.lean) constructs $(P, T)$ on $E = \mathbb{R}$ with gauge $\psi \equiv 1$, $T(\mu) = \int \max(0, \min(x, 1))\,d\mu(x)$, $\Theta_{\mathrm{mix}} = \{\delta_0\}$ (i.i.d., hence mixing), and $\Theta_0 = \mathcal{M}_1(\mathbb{R})$ (uniformly $1$-integrating), taking $P^\mu$ i.i.d. on $\{\delta_0, \frac{1}{2}(\delta_0 + \delta_1)\}$ and constant path laws $\mu \circ (r \mapsto (r, r, \dots))^{-1}$ elsewhere; asymptotic robustness fails at $\frac{1}{2}(\delta_0 + \delta_1)$.
- **Resolution**: Applying both local uniform coordinate mixing (`IsLocallyUniformlyCoordMixing`) and local uniform $\psi$-integrability (`MeasureTheory.IsLocallyUniformlyPsiIntegrating`) to the *same* subset $\Theta_0 \subseteq \Theta$ yields the intended true statement [`Papers.arxiv_1406_7711.plugIn_strongMixing_asymptotic_robust`](Papers/arxiv_1406_7711/StrongMixing.lean).

### 3. Unstated $I_n = n I_1$ scaling in the proof of Theorem 3.15 (`main.tex` L784)

- **Source location**: Theorem 3.15 and proof (`main.tex` L755–785).
- **Discrepancy**: Conditions (i)–(viii) assume a general dominated statistical model without requiring i.i.d. observations or $I_n = n I_1$, yet L784 invokes *"the well known identity $I_n(\cdot) = n I_1(\cdot)$"*. For general non-i.i.d. regular models satisfying all of (i)–(viii) and Cramér–Rao efficiency (vii), $I_n(\theta)$ need not equal $n I_1(\theta)$.
- **Formal counterexample**: [`Papers.arxiv_1406_7711.nonIid_regular_model_fisherInfo_not_scaled`](Papers/arxiv_1406_7711/Errata.lean) exhibits the non-i.i.d. regular model $X_0 \sim \mathcal{N}(\theta, 1)$ and $X_k \sim \mathcal{N}(0, 1)$ independently for $k \ge 1$ with $\widehat T_n(x) = x_0$ and $T(\theta) = \theta$, satisfying conditions (i)–(viii) and Cramér–Rao efficiency for all $n \ge 1$, while $I_2(\theta) = 1 \ne 2 = 2 I_1(\theta)$.
- **Resolution**: [`Parametric.lean`](Papers/arxiv_1406_7711/Parametric.lean) formalizes both the i.i.d. variance-scaling proof (`fisherInfoParam_pi_eq_mul`, `parametric_iid_asymptotic_robust`) and an unconditional **scaling-free** proof of Theorem 3.15 verbatim under conditions (i)–(vii) alone (without $I_n = n I_1$ or condition (viii)), combining Wijsman's exponential-family necessity theorem (`exists_ae_exponentialModel_of_isCramerRaoEfficient`) with monotone likelihood ratio stochastic dominance to obtain the exact $W_1$-identity `wassersteinEDist_one_map_eq_of_isCramerRaoEfficient`, `parametric_cramerRao_qualitative_robust`, and `parametric_cramerRao_asymptotic_robust`.

### 4. Exponential parameterization and minor index typos in Examples 3.14 and 3.17 (`main.tex` L741, L743, L799)

- **Source location**: Example 3.14 (`main.tex` L738–745) and Example 3.17 (`main.tex` L798–801).
- **Discrepancy**:
  - Writing $\mathrm{Exp}_\theta$ alongside $I_1(\theta) = 1/\theta^2$ for estimating $\theta \in (0, \infty)$ corresponds to the **mean/scale** parameterization $\mathrm{Exp}(\mathrm{rate} = \theta^{-1})$ with density $\theta^{-1}e^{-x/\theta}$ and MLE $\overline{X}_n$ (unbiased for $T(\theta) = \theta$). Under the **rate** parameterization $\mathrm{Exp}(\mathrm{rate} = \theta)$ with density $\theta e^{-\theta x}$, $I_1(\theta) = 1/\theta^2$ still holds and $\overline{X}_n$ is Cramér–Rao efficient for $T(\theta) = \theta^{-1}$, whereas for $T(\theta) = \theta$ the $n=1$ MLE $1/X_1$ is not integrable, and in fact no measurable estimator on $(0, \infty)^n$ satisfies conditions (v)–(vii) for $T(\theta) = \theta$ at any sample size $n \ge 1$.
  - Minor subscript typos: L741 (Eq. (20)) prints $L_n(x^1;\theta_2)$ instead of $L_1(x^1;\theta_2)$, and L799 prints $I_n(\theta) = 1/(\theta(1-\theta))$ (Bernoulli) and $I_n \equiv 1/\sigma^2$ (Gaussian) where $I_1$ (or $n$ in the numerator for $I_n$) is intended.
- **Formal counterexamples**: [`Papers.arxiv_1406_7711.not_integrable_inv_expMeasure`](Papers/arxiv_1406_7711/Errata.lean) proves $\int_0^\infty x^{-1}\theta e^{-\theta x}\,dx = \infty$, and [`Papers.arxiv_1406_7711.expRate_no_cramerRao_efficient_for_id`](Papers/arxiv_1406_7711/Errata.lean) proves via Wijsman's theorem (`exists_ae_exponentialModel_of_isCramerRaoEfficient`) that no estimator satisfies (v)–(vii) for $T(\theta) = \theta$ under the rate parameterization at any $n \ge 1$.
- **Resolution**: [`ParametricExamples.lean`](Papers/arxiv_1406_7711/ParametricExamples.lean) formalizes both the scale parameterization (`expScalePathModel`, `fisherInfoParam_expScale`, `isCramerRaoEfficient_expScale`, `qualitativelyRobust_expScale_mle`) for $T(\theta) = \theta$ and the rate parameterization (`expRatePathModel`, `fisherInfoParam_expRate`, `isCramerRaoEfficient_expRate_inv`, `qualitativelyRobust_expRate_sampleMean`) for $T(r) = r^{-1}$.

### 5. Yule–Walker estimator codomain exceeding $(-1, 1)$ (`main.tex` L843)

- **Source location**: Subsection 3.3 (`main.tex` L823–843) and Theorem 3.19 (`main.tex` L851–853).
- **Discrepancy**: Line 843 sets the state space of the Yule–Walker estimator $\widehat T_n$ to $(\Sigma, d_\Sigma) = ((-1, 1), |\cdot|)$. However, with the sample factor $\frac{1}{n-1}$ in the numerator and $\frac{1}{n}$ in the denominator (Eq. (25), L824–830), finite-sample realizations can take values outside $(-1, 1)$, and this occurs with strictly positive probability under valid parameter pairs in $\Theta = (-1, 1) \times \mathcal{M}_1^{0,2}(\mathbb{R})$.
- **Formal counterexamples**: [`Papers.arxiv_1406_7711.yuleWalkerEstFin_sample_gt_one`](Papers/arxiv_1406_7711/Errata.lean) proves `yuleWalkerEstFin 3 ![1, 3 / 2, 1] = 18 / 17 > 1`, and [`Papers.arxiv_1406_7711.linearProcessLaw_yuleWalkerEst_notMem_Ioo_pos`](Papers/arxiv_1406_7711/Errata.lean) proves that for `(0, N(0, 1)) ∈ yuleWalkerParamSet`, `(linearProcessLaw 0 gaussianNoiseProba) {x | yuleWalkerEst 3 x ∉ (-1, 1)} > 0`.
- **Resolution**: [`LinearProcess.lean`](Papers/arxiv_1406_7711/LinearProcess.lean) and [`YuleWalker.lean`](Papers/arxiv_1406_7711/YuleWalker.lean) take codomain `ℝ` (with Euclidean metric `dist`) for `yuleWalkerEstFin` and `yuleWalkerEst`, preserving Lemma 3.20, Lemma 3.21, and Theorem 3.19 (`Papers.arxiv_1406_7711.yuleWalker_qualitatively_robust`) in full.

### 6. Minor proof-step adjustments in Subsection 3.3 (`main.tex` L875, L899, L903–910, L978)

- **Lemma 3.20 (`main.tex` L875–914)**: In [`SampleAutocov.lean`](Papers/arxiv_1406_7711/SampleAutocov.lean), the geometric union bound avoids dividing by `a₂` (handling `a₂ = 0` uniformly via `|a₂| ≤ q₀ * q₁`), uses `q₀ ^ (k + m) ≤ 1` for the `(k, m) = (0, 0)` term in `P₃`, and uses the sharp `36 * u₁ ^ 4` / `u₁ ^ 4` covariance bound (rather than `u₁ ^ 2`) for truncated products `Z^u Z^u` in `P₁`.
- **Theorem 3.19 (`main.tex` L978)**: For `a = 0`, `yuleWalkerEst` need not vanish almost surely when the sample lag-1 covariance is nonzero (`𝔼[X_0 X_1] = 0`); [`YuleWalker.lean`](Papers/arxiv_1406_7711/YuleWalker.lean) applies the exact same sample-autocovariance ratio estimate uniformly across both `a = 0` and `a ≠ 0` using `autocov_ratio_linearProcessLaw`.
