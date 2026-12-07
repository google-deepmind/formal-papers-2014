# Threshold Phenomenon for Generalized Friedrichs Models with Rank-One Perturbation (`arXiv:1412.0598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saidakhmat N. Lakaev, Maslina Darus, and Said T. Dustov,
*"Threshold phenomenon for a family of the Generalized Generalized Friedrichs models with the perturbation of rank one"* (`arXiv:1412.0598v1`, `LDD_JMAA.tex`).

## Source & Attribution

- **Title**: *Threshold phenomenon for a family of the Generalized Generalized Friedrichs models with the perturbation of rank one*
- **Author(s)**: Saidakhmat N. Lakaev, Maslina Darus, Said T. Dustov
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1412.0598 (`arXiv:1412.0598v1`); arXiv math-ph (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Every mathematical definition, hypothesis, lemma, proposition, remark, corollary, and theorem compiled up to `\end{document}` (`LDD_JMAA.tex`, line 1015) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_1412_0598`. Lines 1017–1040 of `LDD_JMAA.tex` sit after `\end{document}` and contain only unused bibliography entries; the source contains zero figures.
- **Repaired statement discrepancies**: Six local statement/proof discrepancies in `arXiv:1412.0598v1` are resolved cleanly with sharp repairs and explicit counterexamples under standard Lean axioms in [Formalization Notes](#formalization-notes) and `Papers/arxiv_1412_0598/ExamplesAndErrata.lean`.

## Module Map

All modules live under `Papers/arxiv_1412_0598/` (`namespace Papers.arxiv_1412_0598`):

| Module | Summary & Key Declarations |
| :--- | :--- |
| `Defs.lean` | Core carriers `Torus3`, `torusModel`, `TorusL2`, `TorusL1`, covering `torusCover`, operators `freeOperator` ($H_0(p)$), `rankOneFunctional` ($\Phi$), `rankOneAdjoint` ($\Phi^*$), `friedrichsOperator` ($H_\mu(p)$), `friedrichsActionL1`, standing `Hypothesis1`, spectral edges `spectralMin`/`spectralMax`, Cauchy integral `omegaComplex`/`omegaReal`, Fredholm determinant `fredholmDet`/`fredholmDetReal`, `thresholdOmega`, `couplingThreshold`, `IsRegularThreshold`, `IsL2RegularThreshold`, `IsEnergyResonance`, `eigenfunctionProfile`, `thresholdStateProfile`. |
| `SpectrumAndDeterminant.lean` | Self-adjointness of $H_\mu(p)$, compactness/positivity of $\Phi^*\Phi$, essential spectrum `[m(p), M(p)]` (`essentialSpectrum_friedrichsOperator_eq_Icc`), absence of eigenvalues below $m(p)$ (`no_eigenvalue_below_spectralMin`), `hasEigenvalue_iff_fredholmDet_eq_zero`, and joint real-analyticity of $\Omega(p; x)$ and $\Delta(\mu, p; x)$ on $x > M(p)$. |
| `TorusCover.lean` | Euclidean cover `torusCoverE : E3 → Torus3`, `contMDiffAt_comp_torusCoverE_iff`, Morse nondegeneracy and index transfer (`isManifoldNondegenerateCriticalPoint_prod_torusModel_iff`, `manifoldMorseIndex_torusModel_eq`), local injectivity, and local Haar measure preservation. |
| `CriticalPointAndMorse.lean` | `canonicalMaxPoint` ($\mathbf{q}_0(p)$) and `exists_nondegenerate_max_branch` (Lemma 2.1): existence and real-analyticity of the unique non-degenerate global maximum branch on $U_\delta(p_0)$. |
| `ParametricMorseChart.lean` | `analyticAt_hessianAverage_param` and `exists_parametric_analytic_morse_chart`: parametric real-analytic Morse chart $\psi_{\mathrm{Lift}}(u, y)$ with positive Jacobian determinant and normal form $M(p) - \|y\|^2$. |
| `ModelWitnesses.lean` | Concrete real-analytic trigonometric `Hypothesis1` witnesses: `(constFormFactor, trigDispersion)` ($\varphi(\mathbf{q}_0(0)) \neq 0$) and `(sinFormFactor, trigDispersion)` ($\varphi(\mathbf{q}_0(0)) = 0$). |
| `RadialIntegrals.lean` | `radialIntegral` ($I_n(\zeta)$), `radialRegularPart` ($\tilde{I}_n(\zeta)$), holomorphic continuation, disk bounds, and `proposition_radialIntegral_eq` (Proposition 2.3). |
| `RadialBlending.lean` | Cubic Hermite cutoff `hermiteUnit` and blended chart `blendMap` (`exists_blend_ball_bijection`) decoupling the moving Morse neighborhood from a fixed outer complement. |
| `OuterResolvents.lean` | Fixed-boundary outer resolvent `exists_analytic_outer_resolvent`, establishing joint real-analyticity of $\Omega_2(u, z)$ near $(u_*, M(p_*))$. |
| `SphereAverage.lean` | `sphereAvg`, `toSphere_real_univ_E3` ($\mathrm{Area}(S^2) = 4\pi$), `lintegral_ball_inv_norm_sq_lt_top`, and `exists_pizzetti_series_data` (analytic Pizzetti expansion Eq. (2.9) and regular sum $F_{\mathrm{reg}}$). |
| `ThresholdOmega.lean` | `exists_pizzetti_resolvent_data`, `integrable_thresholdOmega_of_max`, `thresholdOmega_pos_of_max`, `couplingThreshold_pos_of_max`, `tendsto_omegaReal_spectralMax_right_of_max`, and `lemma_integral` (Lemma 2.4). |
| `PuiseuxExpansion.lean` | `omegaInner_puiseux_of_max` (Eq. (2.20)), `puiseux_representation_of_max`, and `lemma_representation` (Lemma 2.8, Eq. (2.19)): convergent Puiseux expansion of $\Delta(\mu, p; z)$ near $M(p)$. |
| `ThresholdClassification.lean` | Morse Taylor asymptotics (Eq. (2.15)), polar $L^2$-norm integral (Eq. (2.14)), `thresholdStateProfile_memLp_one_of_max`, `thresholdStateProfile_memLp_two_iff_of_max`, `lemma_lresonance`, `lemma_leigenvalue`, `corollary_trivial`, `isL2RegularThreshold_iff_of_max`, and `regularThresholdSet_eq_Ioi_sdiff_of_max` (Remark 1.4). |
| `MainTheorem.lean` | `upperEigenvalue`, `eigenfunctionLp`, `existsUnique_eigenvalue_gt_spectralMax_iff_of_max`, `strictMonoOn_upperEigenvalue_coupling_of_max`, joint real-analyticity `contMDiffAt_upperEigenvalue_of_max`, vector-valued $L^2(\mathbb{T}^3)$ analyticity `contMDiffAt_eigenfunctionLp_of_max`, `no_eigenvalue_gt_spectralMax_iff_of_max`, `remark_regular_point` (Remark 1.5), and `main_theorem` (Theorem 1.6(i)–(v)). |
| `ExamplesAndErrata.lean` | Joint non-vacuity theorems `constFormFactor_trigDispersion_nonvacuity` and `sinFormFactor_trigDispersion_nonvacuity`, `coupledDispersion`, and formal counterexample theorems for all six statement discrepancies. |

## Paper-to-Lean Theorem Correspondence

| Source Item (`LDD_JMAA.tex`) | Formalized Declaration(s) in `Papers.arxiv_1412_0598` |
| :--- | :--- |
| Operator $H_\mu(p) = H_0(p) + \mu\Phi^*\Phi$, Eq. (1.1) (label: `h0`, lines 374–388) | `freeOperator`, `rankOneFunctional`, `rankOneAdjoint`, `friedrichsOperator`, `friedrichsActionL1`, `inner_rankOneFunctional_eq` |
| Hypothesis 1.1 (label: `Hyp1`, lines 390–399) | `Hypothesis1`, `hypothesis1_constFormFactor_trigDispersion`, `hypothesis1_sinFormFactor_trigDispersion` |
| Essential spectrum $\sigma_{\mathrm{ess}}(H_\mu(p)) = [m(p), M(p)]$ (lines 401–410) | `spectralMin`, `spectralMax`, `essentialSpectrum_friedrichsOperator_eq_Icc` |
| Threshold $\mu(p) > 0$ (lines 420–426) | `thresholdOmega`, `couplingThreshold` |
| Definition 1.2 (label: `defregular`, lines 428–432) | `IsRegularThreshold`, `IsL2RegularThreshold` |
| Definition 1.3 (label: `defvirtual`, lines 435–441) | `IsResonanceState`, `IsEnergyResonance` |
| Remark 1.4: $\mathbb{G} = (0, \infty) \setminus \{\mu(p)\}$ open (lines 442–447) | `regularThresholdSet_eq_Ioi_sdiff_of_max`, `isOpen_regularThresholdSet_of_max`, `corollary_trivial` |
| Remark 1.5 (label: `regular point`, lines 448–454) | `remark_regular_point_of_max`, `remark_regular_point` |
| Theorem 1.6(i)–(v) (label: `main theorem`, Eq. (1.2) label: `kkk`, lines 467–510) | `main_theorem_of_branch`, `main_theorem`, `contMDiffAt_upperEigenvalue_of_max`, `contMDiffAt_eigenfunctionLp_of_max`, `no_eigenvalue_gt_spectralMax_iff_of_max` |
| Remark 1.7 (label: `positivity`, lines 512–515) | `no_eigenvalue_below_spectralMin` |
| Lemma 2.1 (label: `non degenerate`, lines 520–550) | `canonicalMaxPoint`, `exists_nondegenerate_max_branch` |
| Eqs. (2.1)–(2.2) (label: `Det.H.lamb`, label: `eq3.1`), Lemma 2.2 (label: `eigenvalue`), Eq. (2.3) (label: `f`, lines 552–607) | `omegaComplex`, `fredholmDet`, `hasEigenvalue_iff_fredholmDet_eq_zero`, `eigenfunctionProfile_contMDiff` |
| Proposition 2.3 (label: `proposition`, lines 610–618) | `radialIntegral`, `radialRegularPart`, `proposition_radialIntegral_eq`, `analyticAt_radialRemainder_zero` |
| Lemma 2.4 (label: `integral`), Eqs. (2.6)–(2.11) (label: `Omega`, label: `iii`, label: `x`, label: `Omega_1`, lines 621–700) | `exists_analytic_outer_resolvent`, `exists_pizzetti_series_data`, `lemma_integral_of_branch`, `lemma_integral` |
| Lemma 2.5 (label: `lresonance`), Eq. (2.12) (label: `ressolution`), Eqs. (2.14)–(2.15) (label: `asymptotics1`, label: `asymptotics2`, lines 702–767) | `formFactor_morse_taylor_expansion`, `lintegral_morseBall_inv_norm_pow_four_eq_top`, `lemma_lresonance` |
| Lemma 2.6 (label: `leigenvalue`), Eq. (2.17) (label: `eigsolution`, lines 769–803) | `isThresholdEigenvector_iff_of_max`, `lemma_leigenvalue` |
| Corollary 2.7 (label: `trivial`, lines 804–807) | `corollary_trivial_of_max`, `corollary_trivial`, `isL2RegularThreshold_iff_of_max` |
| Lemma 2.8 (label: `representation`), Eqs. (2.19)–(2.20) (label: `30`, label: `22`, lines 809–849) | `omegaInner_puiseux_of_max`, `puiseux_representation_of_max`, `lemma_representation` |

## Formalization Notes

The items below record six minor local discrepancies in `LDD_JMAA.tex` (`arXiv:1412.0598v1`), together with their sharp repairs and formal counterexamples under standard Lean axioms in `Papers/arxiv_1412_0598/ExamplesAndErrata.lean`.

### 1. $L^2(\mathbb{T}^3)$ vs. $L^1(\mathbb{T}^3)$ regularity in Definition 1.2 and Corollary 2.7 (`LDD_JMAA.tex:428-432, 804-807`)

- **Compiled statement**: Definition 1.2 defines $z = M(p)$ to be a regular point of $H_\mu(p)$ when $H_\mu(p) f = M(p) f$ has only the trivial solution $f = 0$ in $L^2(\mathbb{T}^3)$, and Corollary 2.7 states that this holds if and only if $\mu \neq \mu(p)$.
- **Discrepancy**: When $\mu = \mu(p)$ and $\varphi(\mathbf{q}_0(p)) \neq 0$, the threshold solution $f(q) = C \mu(p) \varphi(q) / (M(p) - w_p(q))$ lies in $L^1(\mathbb{T}^3) \setminus L^2(\mathbb{T}^3)$ (it is an energy resonance by Lemma 2.5), so by Lemma 2.6 the equation $H_{\mu(p)}(p) f = M(p) f$ still has only the trivial solution $f = 0$ in $L^2(\mathbb{T}^3)$.
- **Formal refutation & repair**: `Papers.arxiv_1412_0598.erratum_defregular_corollary_trivial` shows on `(constFormFactor, trigDispersion)` at `p = 0`, `μ = couplingThreshold constFormFactor trigDispersion 0 > 0` that `IsL2RegularThreshold` holds (contradicting the literal forward implication `→ μ ≠ μ(p)`), while `IsRegularThreshold` (trivial kernel in $L^1(\mathbb{T}^3)$, matching Theorem 1.6(iii) and Remark 1.4) fails. The sharp equivalences appear in `Papers.arxiv_1412_0598.corollary_trivial_of_max` (for $L^1$) and `Papers.arxiv_1412_0598.isL2RegularThreshold_iff_of_max` (for $L^2$: $\mu \neq \mu(p) \lor \varphi(\mathbf{q}_0(p)) \neq 0$).

### 2. Omitted sphere surface area $4\pi$ and Jacobian argument in $\tau_0(p)$ in Eq. (2.10) and Lemma 2.8 (`LDD_JMAA.tex:684, 820`)

- **Compiled statement**: Eq. (2.10) (line 684) and Lemma 2.8 (line 820) state $\tau_0(p) = \varphi^2(\mathbf{q}_0(p)) J(\mathbf{q}_0(p))$, where Eq. (2.9) defines $\tau_0(p) = \int_{S^2} \varphi^2(\psi(0, p)) J(\psi(0, p)) \, d\nu$.
- **Discrepancy**: Integrating the constant integrand $\varphi^2(\mathbf{q}_0(p)) \det D_y\psi(0, p)$ over the unit sphere $S^2 \subset \mathbb{R}^3$ introduces its surface area $\mathrm{Area}(S^2) = 4\pi$, and the Jacobian factor is $\det D_y\psi(0, p)$ at $y = 0$ rather than $J(\mathbf{q}_0(p))$.
- **Formal witness & repair**: `Papers.arxiv_1412_0598.erratum_tau0_missing_four_pi` witnesses on `(constFormFactor, trigDispersion)` at `p = 0` that the leading Pizzetti coefficient $\tau_0$ equals `4 * Real.pi * (φ (canonicalMaxPoint w 0)) ^ 2 * det` (`sphereAvg` at $r = 0$, via `toSphere_real_univ_E3`) and differs strictly from `(φ (canonicalMaxPoint w 0)) ^ 2 * det`. Exact $4\pi$ factors are retained in `Papers.arxiv_1412_0598.puiseux_representation_of_max` and `Papers.arxiv_1412_0598.lemma_representation`.

### 3. Symbol overload for $\Omega_1(p)$ in Eq. (2.14) (`LDD_JMAA.tex:734-740`)

- **Compiled statement**: In the proof of Lemma 2.5 (Eq. (2.14), lines 734–740), the symbol $\Omega_1(p)$ is written for the integral $\int_{W_\gamma(0)} \varphi^2(\psi(y, p)) J(\psi(y, p)) \|y\|^{-4} \, dy = \int_0^\gamma \bigl(\int_{S^2} \varphi^2(\psi(r\nu, p)) J(\psi(r\nu, p)) \, d\nu\bigr) r^{-2} \, dr$.
- **Discrepancy**: In Lemma 2.4 (lines 662–699), $\Omega_1(p)$ denotes the convergent threshold resolvent inner integral with $\|y\|^{-2}$ (radial weight $r^0$ after spherical change of variables). The $\|y\|^{-4}$ integral in Eq. (2.14) is the local $L^2$-norm squared of $\varphi(s)/(M(p) - w_p(s))$ and diverges whenever $\varphi(\mathbf{q}_0(p)) \neq 0$.
- **Formal witness & repair**: `Papers.arxiv_1412_0598.erratum_asymptotics1_integral_overload` proves on `(constFormFactor, trigDispersion)` at `p = 0` that the Eq. (2.14) $L^2$-norm integral equals `⊤` both on the Morse ball and in polar coordinates (`lintegral_morseBall_inv_norm_pow_four_eq_top`), while the threshold resolvent inner integral $\int_U \varphi(s)^2 / (M(0) - w(0, s)) \, ds$ is finite (`< ⊤` as `ENNReal`).

### 4. Monotonicity direction of $\mu \mapsto E(\mu, p)$ in the proof of Theorem 1.6(i) (`LDD_JMAA.tex:876-879`)

- **Compiled statement**: Lines 876–879 of the proof state that $\Delta(\cdot, p; z)$ monotonously decreases on $(\mu(p), +\infty)$ and conclude that "hence the solution (eigenvalue) $E(\mu, p)$ also monotonously decreases in $(\mu(p), +\infty)$".
- **Discrepancy**: Theorem 1.6(i) (line 474) correctly states that $\mu \mapsto E(\mu, p)$ is strictly increasing on $(\mu(p), +\infty)$: since $\Delta(\mu, p; z) = 1 - \mu \Omega(p; z)$ decreases in $\mu$ and $\Omega(p; z)$ decreases in $z > M(p)$, solving $\Omega(p; E(\mu, p)) = \mu^{-1}$ makes $E(\cdot, p)$ strictly increasing.
- **Formal refutation & repair**: `Papers.arxiv_1412_0598.erratum_eigenvalue_not_antitone` disproves `AntitoneOn` on `(constFormFactor, trigDispersion)` at `p = 0` with `E(μ(0) + 1, 0) < E(μ(0) + 2, 0)`; strict monotonicity is proved in `Papers.arxiv_1412_0598.strictMonoOn_upperEigenvalue_coupling_of_max`.

### 5. Momentum analyticity domain in Theorem 1.6(i) (`LDD_JMAA.tex:475-486`)

- **Compiled statement**: Theorem 1.6(i) states that for fixed $\mu$ (implicitly $\mu > \mu(p_0)$), $E(\mu, \cdot)$ and $p \mapsto \Psi(\mu; p, \cdot, E(\mu, p)) \in L^2(\mathbb{T}^3)$ are real-analytic on all of the Lemma 2.1 neighborhood $U_\delta(p_0)$.
- **Discrepancy**: On $U_\delta(p_0)$, the threshold function $p \mapsto \mu(p)$ can vary and attain values $\mu(p) \ge \mu$ arbitrarily close to $p_0$. Wherever $\mu \le \mu(p)$, $H_\mu(p)$ has no eigenvalue above $M(p)$, so $E(\mu, \cdot)$ and its eigenfunction only exist and are real-analytic on the $\mu$-dependent open subset $\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$ (or on a shrunk subball $U_{\delta'}(p_0)$ depending on $\mu$ when $\mu(p_0) < \mu$).
- **Formal refutation & repair**: `Papers.arxiv_1412_0598.erratum_main_theorem_i_domain_restriction` constructs the real-analytic `coupledDispersion` model (`Hypothesis1 constFormFactor coupledDispersion 0 0`) and proves that for every $\delta > 0$ there exist $p_1 \in U_\delta(0)$ and $\mu > \mu(0)$ with $0 < \mu < \mu(p_1)$ such that $H_\mu(0)$ has a unique eigenvalue above $M(0)$ whereas $H_\mu(p_1)$ has no eigenvalue in $[M(p_1), +\infty)$. The sharp analyticity statements appear in `Papers.arxiv_1412_0598.contMDiffOn_upperEigenvalue_momentum_of_branch`, `Papers.arxiv_1412_0598.contMDiffOn_eigenfunctionLp_momentum_of_branch`, and `Papers.arxiv_1412_0598.main_theorem`.

### 6. Omitted threshold endpoint $\mu = \mu(p)$ in Theorem 1.6(ii) (`LDD_JMAA.tex:488-490`)

- **Compiled statement**: Theorem 1.6(ii) asserts that $H_\mu(p)$ has no eigenvalue in $(M(p), +\infty)$ if and only if $0 < \mu < \mu(p)$.
- **Discrepancy**: At $\mu = \mu(p)$, $H_{\mu(p)}(p)$ has no eigenvalue in the open interval $(M(p), +\infty)$ either (when $\varphi(\mathbf{q}_0(p)) \neq 0$, $M(p)$ is an $L^1 \setminus L^2$ resonance and there is no eigenvalue in $[M(p), +\infty)$; when $\varphi(\mathbf{q}_0(p)) = 0$, the threshold eigenvalue sits at the endpoint $M(p)$ itself, not in $(M(p), +\infty)$). Thus the sharp condition for having no eigenvalue in $(M(p), +\infty)$ is $0 < \mu \le \mu(p)$, whereas $0 < \mu < \mu(p)$ implies having no eigenvalue in $[M(p), +\infty)$ (and characterizes it when $\varphi(\mathbf{q}_0(p)) = 0$).
- **Formal refutation & repair**: `Papers.arxiv_1412_0598.erratum_main_theorem_ii_endpoint` witnesses at $\mu = \mu(0) > 0$ that both `(constFormFactor, trigDispersion)` and `(sinFormFactor, trigDispersion)` have no eigenvalue in $(M(0), +\infty)$. Sharp characterizations appear in `Papers.arxiv_1412_0598.no_eigenvalue_gt_spectralMax_iff_of_max` and `Papers.arxiv_1412_0598.no_eigenvalue_ge_spectralMax_of_lt_of_max`.
