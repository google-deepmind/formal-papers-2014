# Sufficient Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms (`arXiv:1404.0488v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anhui Gu and Yangrong Li, *"Sufficient Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms"* (`arXiv:1404.0488v1`), establishing existence, uniqueness, $\omega$-limit structure, and Kolmogorov $\varepsilon$-entropy upper bounds for pullback attractors of two-parametric continuous cocycles and non-autonomous first-order stochastic lattice differential equations in $\ell^2(\mathbb{Z}, \mathbb{R})$.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Anhui Gu and Yangrong Li, *"Sufficient Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms"* (`arXiv:1404.0488v1`, `Noncompact_DCDS_arXiv_.tex`).

### 1. Fiberwise vs. Almost-Everywhere Hypotheses in Theorems 3.2 and 4.1

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 3, Theorem 3.2 (lines 485–536) and Section 4, Theorem 4.1 (lines 713–759).
- **Note**: Definition 2.4 defines a $\mathcal{D}(X)$-pullback attractor $\mathcal{A}(\omega_1, \omega_2)$ to be compact and pullback attracting for *every* $(\omega_1, \omega_2) \in \Omega_1 \times \Omega_2$, and Proposition 2.5 requires pullback absorption and asymptotic compactness at every $(\omega_1, \omega_2)$ (on an inclusion-closed universe of nonempty families). However, Theorems 3.2 and 4.1 state hypotheses $(\mathbf{a})$ and $(\mathbf{b})$ `"for a.e. $\omega_1, \omega_2$"` ($\Omega_1$ is not equipped with a measure in Section 3) while concluding attractor existence `(i)` for *each* $(\omega_1, \omega_2)$.
- **Counterexample**: `Papers.arxiv_1404_0488.ae_absorbing_not_exists_pullbackAttractor` (`Papers/arxiv_1404_0488/AbstractAttractor.lean`) constructs a continuous cocycle on $\ell^2(\mathbb{Z}, \mathbb{R})$ over $\Omega_1 = \mathbb{R}$ (`detShift`) and $\Omega_2 = \mathbb{R}$ equipped with the standard Gaussian probability measure $\mathcal{N}(0, 1)$ and stationary shift $\theta_{2,t}\omega = \omega$, acting as $e^{-t}u$ for $\omega \neq 0$ and as the identity on the measure-zero fiber $\omega = 0$. Both $(\mathbf{a})$ and $(\mathbf{b})$ hold for $P$-almost every $\omega$ (all $\omega \neq 0$), yet no $\mathcal{D}(\ell^2)$-pullback attractor exists because the closed unit ball of $\ell^2(\mathbb{Z}, \mathbb{R})$ is non-compact.
- **Formalization**: `existsUnique_pullbackAttractor_lp_and_entropy` and `existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy` assume fiberwise pullback absorption and fiberwise asymptotic nullity. In Section 5, all pathwise estimates hold for every $(\tau, \omega) \in \mathbb{R} \times \Omega$, so Theorem 5.4 applies directly.

### 2. Tail Threshold $(\varepsilon / 2)^2$ vs. $\varepsilon^2$ in the Kolmogorov $\varepsilon$-Entropy Bound

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 3, Theorem 3.2 (lines 501–535) and Section 4, Theorem 4.1 (Eq. (4.2), lines 726–758).
- **Note**: Hypothesis $(\mathbf{b})$ of Theorem 3.2 and Equation `(4.2)` of Theorem 4.1 specify $(T_0, I_0)$ via the unhalved tail squared energy bound $\sum_{|i| > I_0} |(\Phi(t, \dots)u)_i|^2 \le \varepsilon^2$, whereas the proof of Theorem 3.2 chooses $I_0$ so that the tail $\ell^2$-norm is at most $\varepsilon / 2$ (tail squared energy $\le (\varepsilon / 2)^2$) before covering the finite box $[-I_0, I_0]$ with $(\varepsilon / 2)$-balls.
- **Counterexample**: `Papers.arxiv_1404_0488.entropy_formula_false_under_eps_sq_tail` (`Papers/arxiv_1404_0488/AbstractAttractor.lean`) constructs the continuous cocycle `fourDimCounterCocycle` on $\ell^2(\mathbb{Z}, \mathbb{R})$ whose unique tempered pullback attractor is the closed unit ball of the $4$-dimensional coordinate subspace $\mathrm{span}\{e_1, e_2, e_3, e_4\}$, with absorbing closed unit ball $K(\tau, \omega) = \overline{B_{\ell^2}(0, 1)}$. At $\varepsilon = 1$ and $I_0 = 0$, the unhalved bound $\sum_{|i| > 0} |(\Phi u)_i|^2 \le 1^2$ holds for all $t \ge 1$ and $u \in K$, where the formula evaluates to $\ln 3$, whereas the $4$-dimensional Euclidean unit ball cannot be covered by $3$ open balls of radius $1$, so its Kolmogorov $1$-entropy strictly exceeds $\ln 3$.
- **Formalization**: Clause `(ii)` in `existsUnique_pullbackAttractor_lp_and_entropy` and `existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy` states the upper bound for pairs $(T_0, I_0)$ witnessing tail squared energy $\le (\varepsilon / 2)^2$.

### 3. Scalar vs. $\ell^2$-Valued Wiener Space in Section 5.1

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 5.1, line 803 and Eqs. `(5.2)`, `(5.4)`, `(5.7)`–`(5.9)`.
- **Note**: Line 803 writes $\Omega = \{\omega \in C(\mathbb{R}, \ell^2) : \omega(0) = 0\}$, whereas Equations `(5.2)`, `(5.7)`–`(5.9)` and the ergodic constant $\lim_{t \to \pm\infty} \frac{1}{t} \int_0^t |z(\theta_s\omega)|\,ds = 1/\sqrt{\pi}$ treat $w(t)$ and $z(\theta_t\omega)$ as real-valued scalar processes ($\mathbb{R} \to \mathbb{R}$) acting by scalar multiplication across all lattice sites.
- **Formalization**: Section 5 is formalized on the canonical two-sided scalar Wiener space `ProbabilityTheory.ErgodicTemperedWienerPath` with stationary scalar Ornstein–Uhlenbeck process `ProbabilityTheory.ergodicOuVar`.

### 4. Spatial Uniformity of Diffusivity $\nu(t)$ in Section 5

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 5.1, Assumption $(\mathbf{A1})$ (lines 816–821) vs. Eqs. `(5.4)`, `(5.9)`, and `(4.4)`–`(4.5)` (lines 794, 881, 1293, 1304).
- **Note**: Assumption $(\mathbf{A1})$ allows site-dependent $\nu_i(t) \in [\nu_0, \nu^0]$, whereas Equations `(5.4)`, `(5.9)`, and `(4.4)` write $\nu(t) A u$ with a spatially uniform scalar $\nu(t)$ and use the discrete integration-by-parts identities $\langle A u, u \rangle = \|B u\|^2 \ge 0$ and $\langle A v, x \rangle \ge -(2c_0/N)\|v\|^2$.
- **Counterexample**: `Papers.arxiv_1404_0488.exists_sitewise_diffusivity_inner_discreteLaplacian_neg` (`Papers/arxiv_1404_0488/LatticeSettings.lean`) exhibits a site-dependent coefficient $\nu_i(t) \in [1, 15]$ (with $\nu_0(t) = 15$) and $v \in \ell^2(\mathbb{Z}, \mathbb{R})$ with $\sum_{i \in \mathbb{Z}} \nu_i(t)(Av)_i v_i < 0$.
- **Formalization**: `lemma_pullback_absorbing_set` and `lemma_asymptotically_null` assume spatially uniform $\nu_i(t) = \nu(t)$ under $\lambda_0 - \beta - 2/\sqrt{\pi} > 0$; `lemma_pullback_absorbing_set_sharp`, `lemma_asymptotically_null_sharp`, and `theorem_existence_pullback_attractor` assume spatially uniform $\nu_i(t) = \nu(t)$ for all $\lambda_0 > 0$ and $\beta \ge 0$; and `lemma_pullback_absorbing_set_sitewise` (`Papers/arxiv_1404_0488/PullbackAttractor.lean`) additionally proves pullback absorption for arbitrary site-dependent $\nu_i(t) \in [\nu_0, \nu^0]$ under $\lambda_0 - 8\nu^0 - \beta - 2/\sqrt{\pi} > 0$.

### 5. Boundary Case $\beta = 0$ and Integration Variable in Section 5.4

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 5.4, Eqs. `(5.32)`–`(5.33)` (lines 1384–1411).
- **Note**: Equation `(5.32)` divides by $\beta$ ($\frac{4\nu^0 c_0}{\beta N} R^2(\omega)$) even though Assumption $(\mathbf{A2})$ allows $\beta = 0$, and Equation `(5.33)` writes $\sum_{|i| \ge N} (\alpha_i^2(t) + g_i^2(t))$ outside the $s$-integral over $(-\infty, 0]$.
- **Formalization**: `lemma_asymptotically_null` (`Papers/arxiv_1404_0488/MainAttractor.lean`) splits the effective damping rate $\lambda_0 - \beta > 0$ at $\delta = (\lambda_0 - \beta)/2 > 0$ (valid for all $\beta \ge 0$, including $\beta = 0$), while `lemma_asymptotically_null_sharp` splits $\lambda_0 > 0$ at $\delta = \lambda_0/2 > 0$; both keep $\alpha_i^2(s + \tau) + g_i^2(s + \tau)$ inside the $(-\infty, 0]$ integral via Lebesgue's dominated convergence theorem.

### 6. Cocycle Conjugation Initial Condition in Proposition 5.1

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 5.2, Proposition 5.1 and Eq. `(5.8)`.
- **Note**: In defining the cocycle $\Phi(t, \tau, \omega, v_\tau, g) = v(t + \tau, \tau; \theta_{-\tau}\omega, v_\tau, g) = u(t + \tau, \tau; \theta_{-\tau}\omega, u_\tau, g)e^{-z(\theta_t\omega)}$, the text writes the initial condition relation as $v_\tau = u_\tau e^{-z(\theta_\tau \omega)}$. Along the shifted noise path $\theta_{-\tau}\omega$, evaluating $z(\theta_s(\theta_{-\tau}\omega))$ at $s = \tau$ yields $z(\omega)$ rather than $z(\theta_\tau \omega)$.
- **Formalization**: `exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle` and `proposition_mild_solution_and_cocycle` (`Papers/arxiv_1404_0488/LatticeCocycle.lean`) state the conjugation with initial condition $v_\tau = \exp(-z(\omega)) \cdot u_\tau$ (`Real.exp (-ProbabilityTheory.ergodicOuVar ω) • u_τ`).

### 7. Dissipativity Margin in Lemma 5.2 vs. Theorem 5.4

- **Source location**: `Noncompact_DCDS_arXiv_.tex`, Section 5.3, Lemma 5.2 (lines 1137–1148) and Section 5.5, Theorem 5.4 (lines 1444–1449).
- **Note**: Lemma 5.2 introduces $\tilde{\lambda} = \lambda_0 - \beta - \frac{2}{\sqrt{\pi}} > 0$ because its energy estimate uses $\partial_x f_i \ge -\beta$ and the $L^1$ ergodic limit $\lim_{t\to\pm\infty}\frac{1}{t}\int_0^t |z(\theta_s\omega)|\,ds = 1/\sqrt{\pi}$, whereas Theorem 5.4 assumes only $(\mathbf{A1})$–$(\mathbf{A4})$. Using $(\mathbf{A2})$'s coercivity bound $x f_i(x, t) \ge -\alpha_i^2(t)$ and the signed Cesàro limit $\lim_{t\to\pm\infty}\frac{1}{t}\int_0^t z(\theta_s\omega)\,ds = 0$ (Eq. `(5.7)`), the sharp quadratic dissipation rate $-\lambda_0$ holds without subtracting $\beta$ or $2/\sqrt{\pi}$.
- **Formalization**: `lemma_pullback_absorbing_set` and `lemma_asymptotically_null` retain Lemma 5.2's explicit absorbing set `absorbingSet lam₀ (lam₀ - β) α g` under $0 < \lambda_0 - \beta - 2/\sqrt{\pi}$, while `lemma_pullback_absorbing_set_sharp`, `lemma_asymptotically_null_sharp`, and `theorem_existence_pullback_attractor` (`Papers/arxiv_1404_0488/MainAttractor.lean`) use `absorbingSet lam₀ lam₀ α g` and hold for all $\lambda_0 > 0$ and $\beta \ge 0$ without any margin hypothesis on $\lambda_0 - \beta$ (witnessed in the regime $0 < \lambda_0 \le \beta + 2/\sqrt{\pi}$ by `theorem_existence_pullback_attractor_small_lam₀_example`).

## Source & Attribution

- **Title**: *Sufficient Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*
- **Author(s)**: Anhui Gu, Yangrong Li
- **Copyright**: Copyright © 2014 Anhui Gu, Yangrong Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.0488 (`arXiv:1404.0488v1`); arXiv math.DS (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Correspondence

| TeX Item | Source Location | Lean Declaration(s) | Notes |
| --- | --- | --- | --- |
| Definition 2.1 | `Noncompact_DCDS_arXiv_.tex:L283-309` | `PaperLib.Dynamics.IsParametricFlow`, `PaperLib.Dynamics.IsMeasurableParametricFlow`, `PaperLib.Dynamics.IsContinuousCocycle` | Two-parametric continuous cocycle (`PaperLib.Dynamics.Random.RandomAttractor.Basic`) |
| Definition 2.2 | `Noncompact_DCDS_arXiv_.tex:L322-341` | `PaperLib.Dynamics.IsPullbackAbsorbing`, `PaperLib.Dynamics.IsNullMeasurableRandomSet` | Closed measurable pullback absorbing set (`PaperLib.Dynamics.Random.RandomAttractor.Basic`) |
| Definition 2.3 | `Noncompact_DCDS_arXiv_.tex:L344-360` | `PaperLib.Dynamics.IsPullbackAsymptoticallyCompact` | Pullback asymptotic compactness (`PaperLib.Dynamics.Random.RandomAttractor.Basic`) |
| Definition 2.4 | `Noncompact_DCDS_arXiv_.tex:L363-394` | `PaperLib.Dynamics.IsPullbackAttractor` | Pullback attractor (`PaperLib.Dynamics.Random.RandomAttractor.Basic`) |
| Proposition 2.5 | `Noncompact_DCDS_arXiv_.tex:L402-420` | `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_prelim` | Unique existence and $\omega$-limit formula on Polish spaces |
| Equation (2.1) | `Noncompact_DCDS_arXiv_.tex:L435-437` | `PaperLib.Metric.epsilonCoverNumber`, `PaperLib.Metric.kolmogorovEpsilonEntropy` | Kolmogorov $\varepsilon$-entropy |
| Equation (3.1) | `Noncompact_DCDS_arXiv_.tex:L452-455` | `Papers.arxiv_1404_0488.mem_temperedUniverse_lp_iff` | Tempered universe $\mathcal{D}(\ell^2)$ |
| Definition 3.1 | `Noncompact_DCDS_arXiv_.tex:L466-483` | `Papers.arxiv_1404_0488.isAsymptoticallyNull_lp_iff_sq` | Asymptotic nullity characterization in $\ell^2(\mathbb{Z}, \mathbb{R})$ (Note 1) |
| Theorem 3.2 | `Noncompact_DCDS_arXiv_.tex:L485-536` | `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_lp_and_entropy` | Fiberwise hypotheses & $(\varepsilon / 2)^2$ tail cutoff (Notes 1–2) |
| Equation (4.1) | `Noncompact_DCDS_arXiv_.tex:L703-705` | `Papers.arxiv_1404_0488.detShift`, `Papers.arxiv_1404_0488.isParametricFlow_detShift` | Deterministic shift $\theta_{1,t}(\tau) = \tau + t$ |
| Theorem 4.1 | `Noncompact_DCDS_arXiv_.tex:L713-759` | `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy` | Non-autonomous specialization over $\Omega_1 = \mathbb{R}$ (Notes 1–2) |
| Proposition 5.1 | `Noncompact_DCDS_arXiv_.tex:L901-921` | `Papers.arxiv_1404_0488.proposition_mild_solution_and_cocycle`, `Papers.arxiv_1404_0488.mildSol`, `Papers.arxiv_1404_0488.sldsCocycle`, `Papers.arxiv_1404_0488.exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle` | Global mild solution, measurability, cocycle, OU conjugation (Note 6) |
| Lemma 5.2 | `Noncompact_DCDS_arXiv_.tex:L1137-1148` | `Papers.arxiv_1404_0488.lemma_pullback_absorbing_set`, `Papers.arxiv_1404_0488.lemma_pullback_absorbing_set_sharp`, `Papers.arxiv_1404_0488.absorbingSet` | Tempered pullback absorbing ball (Notes 4, 7) |
| Lemma 5.3 | `Noncompact_DCDS_arXiv_.tex:L1260-1275` | `Papers.arxiv_1404_0488.lemma_asymptotically_null`, `Papers.arxiv_1404_0488.lemma_asymptotically_null_sharp` | Asymptotic nullity of SLDS solutions (Notes 4, 5, 7) |
| Theorem 5.4 | `Noncompact_DCDS_arXiv_.tex:L1444-1449` | `Papers.arxiv_1404_0488.theorem_existence_pullback_attractor` | Unique pullback attractor and $\varepsilon$-entropy bound without $\lambda_0 - \beta$ margin (Notes 4, 7) |

## Mathematical Scope

All definitions, propositions, lemmas, theorems, and statement-discrepancy counterexamples from Sections 2–5 of `arXiv:1404.0488v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms:

- **Abstract Two-Parametric Pullback Attractors & Kolmogorov $\varepsilon$-Entropy (Sections 2–4)**:
  - Unique existence and pullback random $\omega$-limit intersection representation for $\mathcal{D}(X)$-pullback attractors on Polish spaces (`existsUnique_pullbackAttractor_prelim`).
  - Tempered attraction universe characterization, asymptotic nullity equivalence, unique existence, truncated $\omega$-limit formula, and Kolmogorov $\varepsilon$-entropy upper bound in $\ell^2(\mathbb{Z}, \mathbb{R})$ (`existsUnique_pullbackAttractor_lp_and_entropy`) and its specialization over deterministic shifts $\theta_{1,t}(\tau) = \tau + t$ (`existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy`).
  - Compiling counterexamples on genuine $\ell^2(\mathbb{Z}, \mathbb{R})$ cocycles (`ae_absorbing_not_exists_pullbackAttractor` and `entropy_formula_false_under_eps_sq_tail`) resolving the fiberwise vs. almost-everywhere hypothesis issue and the $(\varepsilon / 2)^2$ vs. $\varepsilon^2$ tail energy cutoff in the Kolmogorov $\varepsilon$-entropy estimate.
- **Non-autonomous Stochastic Lattice Dynamical Systems in $\ell^2(\mathbb{Z}, \mathbb{R})$ (Section 5)**:
  - Discrete lattice operators, standing hypotheses $(\mathbf{A1})$–$(\mathbf{A4})$, Nemytskii operator regularity, ergodic tempered two-sided Wiener shift flow bridge, and non-degenerate witnesses (`LatticeSettings.lean`).
  - Global existence, uniqueness, absolute continuity, continuous dependence on initial data and forcing, Borel measurability in $\omega$, two-parametric continuous cocycle generation, and Ornstein–Uhlenbeck conjugation (`MildSolution.lean`, `LatticeCocycle.lean`).
  - Integrating-factor Grönwall estimate and existence of a closed Borel-measurable tempered pullback absorbing ball (`lemma_pullback_absorbing_set`, sharp `lemma_pullback_absorbing_set_sharp`, plus `lemma_pullback_absorbing_set_sitewise` for site-dependent diffusivities).
  - Spatial cutoff energy differential inequality, asymptotic nullity of solutions (`lemma_asymptotically_null`, sharp `lemma_asymptotically_null_sharp`), unique existence and Kolmogorov $\varepsilon$-entropy upper bound for the pullback attractor (`theorem_existence_pullback_attractor`), and concrete non-degenerate instantiations (`theorem_existence_pullback_attractor_example`, `theorem_existence_pullback_attractor_small_lam₀_example`).

See `## Formalization Notes` for detailed notes on statement discrepancies in `arXiv:1404.0488v1`.

## Module Map

- `Papers/arxiv_1404_0488/AbstractAttractor.lean`: Sections 2, 3, and 4 (abstract pullback attractors, Kolmogorov $\varepsilon$-entropy bounds, deterministic shift specialization, and counterexamples).
- `Papers/arxiv_1404_0488/LatticeSettings.lean`: Section 5.1 (discrete lattice operators, $(\mathbf{A1})$–$(\mathbf{A4})$, Nemytskii operator, Wiener shift flow, and witnesses).
- `Papers/arxiv_1404_0488/MildSolution.lean`: Section 5.2, part 1 (global mild solutions, uniqueness, regularity, and continuous dependence).
- `Papers/arxiv_1404_0488/LatticeCocycle.lean`: Section 5.2, part 2 (Borel measurability, cocycle generation, and Ornstein–Uhlenbeck conjugation).
- `Papers/arxiv_1404_0488/PullbackAttractor.lean`: Section 5.3 (integrating-factor Grönwall inequality and pullback absorbing set).
- `Papers/arxiv_1404_0488/MainAttractor.lean`: Sections 5.4 and 5.5 (asymptotic nullity, pullback attractor existence and entropy bound, and concrete witnesses).

### Supporting `PaperLib` Modules

- `PaperLib.Dynamics.Random.RandomAttractor.Basic`: Two-parametric random dynamical systems, pullback random $\omega$-limit sets, asymptotic compactness, and pullback attractors on Polish spaces.
- `PaperLib.Dynamics.Random.RandomAttractor.TemperedLattice`: Tempered attraction universes, tail squared energy, asymptotic nullity, finite-box covering numbers, and Kolmogorov $\varepsilon$-entropy in $\ell^2(\mathbb{Z}, \mathbb{R})$.
- `PaperLib.Probability.BrownianMotion.TwoSidedWiener.Basic`: Two-sided Wiener space on $\mathbb{R}$, shift flow, and sublinear pathwise growth subspace.
- `PaperLib.Probability.BrownianMotion.TwoSidedWiener.OrnsteinUhlenbeck`: Stationary Ornstein–Uhlenbeck process and Langevin integral identity on tempered Wiener paths.
- `PaperLib.Probability.BrownianMotion.TwoSidedWiener.Ergodic`: Ergodicity, Birkhoff Cesàro convergence, exponential tail integrability, and temperedness of the Ornstein–Uhlenbeck shift flow.
