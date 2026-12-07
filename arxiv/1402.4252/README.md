# A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure (`arXiv:1402.4252v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of
José A. Carrillo, Alina Chertock, and Yanghong Huang, *A Finite-Volume Method for Nonlinear
Nonlocal Equations with a Gradient Flow Structure* (`arXiv:1402.4252v2`,
`arxiv_preprint.tex`). All formal counterexamples and amended statements live in
`Papers/arxiv_1402_4252/Errata.lean` (and `Papers/arxiv_1402_4252/Examples2D.lean`), verified under
standard Lean axioms.

---

### 1. Annular Rotating-Mill Steady-State Parameters (Example 10, lines 926–932)

#### Source Statement

In Subsection 3.4, Example 10 (lines 918–948 of `arxiv_preprint.tex`), the authors consider the
two-dimensional rotating-mill equation

$$\rho_t = \nabla \cdot \left(\rho \nabla\left(W * \rho - \frac{\alpha}{\beta} \log |\mathbf{x}|\right)\right), \quad \mathbf{x} \in \mathbb{R}^2,$$

with $W(\mathbf{x}) = \frac{1}{2}|\mathbf{x}|^2 - \log|\mathbf{x}|$, constants $\alpha, \beta > 0$,
and conserved total mass $M = \int_{\mathbb{R}^2} \rho\,d\mathbf{x}$. Lines 926–932 state that
the steady state is the constant $\rho_\infty = 2$ on the annulus $R_0 \le |\mathbf{x}| \le R_1$
with inner and outer radii

$$R_0 = \sqrt{\frac{\alpha}{\beta}}, \qquad R_1 = \sqrt{\frac{\alpha}{\beta} + \frac{M}{2\pi}}.$$

#### Note

Exact polar evaluation of the convolution (`annularMillPotential_eq` in `Examples2D.lean`,
specialized in `paperMillPotential_eq` in `Errata.lean`) shows that for any uniform annular density
$\rho(\mathbf{x}) = c\,\mathbf{1}_{R_0 \le |\mathbf{x}| \le R_1}(\mathbf{x})$ with $0 < R_0 < R_1$
and total mass $M = c\pi(R_1^2 - R_0^2)$, the chemical potential on the support annulus
$R_0 \le |\mathbf{x}| \le R_1$ is

$$\xi(\mathbf{x}) = \frac{M - c\pi}{2}|\mathbf{x}|^2 + \left(c\pi R_0^2 - \frac{\alpha}{\beta}\right)\log|\mathbf{x}| + C_{\mathrm{ann}},$$

where $C_{\mathrm{ann}}$ is independent of $\mathbf{x}$. For $\xi$ to be constant across
$R_0 \le |\mathbf{x}| \le R_1$, both radial coefficients must vanish simultaneously:
$c = M / \pi$ and $c\pi R_0^2 = \alpha/\beta$. With the stated parameters $c = 2$ and
$R_0 = \sqrt{\alpha/\beta}$, `paperMillDensity M α β` has total mass $M$
(`integral_paperMillDensity`), but its chemical potential retains

$$\frac{M - 2\pi}{2}|\mathbf{x}|^2 + (2\pi - 1)\frac{\alpha}{\beta}\log|\mathbf{x}| + C_{\mathrm{paper}},$$

which is nonconstant on the annulus for every $M > 0$, $\alpha > 0$, and $\beta > 0$.

#### Formal Counterexample and Amended Statement

- **Concrete counterexample (`erratum_ex311_mill_counterexample` in `Errata.lean`)**: At the
  Figure 3.15(a) parameters $\alpha = 1/4$, $\beta = 2\pi$ and unit mass $M = 1$,
  the points $\mathbf{x}_1 = (1/4, 0)$ and $\mathbf{x}_2 = (3/8, 0)$ satisfy
  $R_0 < |\mathbf{x}_1| < |\mathbf{x}_2| < R_1$, yet
  `paperMillPotential 1 (1 / 4) (2 * π) x₁ ≠ paperMillPotential 1 (1 / 4) (2 * π) x₂`, so no
  constant $C$ equals the chemical potential across the annulus.
- **General non-constancy (`not_const_paperMillPotential` in `Errata.lean`)**: For all $M > 0$,
  $\alpha > 0$, and $\beta > 0$, there is no constant $C \in \mathbb{R}$ matching
  `paperMillPotential M α β` on $R_0 \le \|\mathbf{x}\| \le R_1$.
- **Repaired steady state (`repairedMill_fixes_ex311` in `Errata.lean`, using
  `repairedMillDensity`, `integral_repairedMillDensity`, and `repairedMill_stationary` in
  `Examples2D.lean`)**: For every $M > 0$, $\alpha > 0$, and $\beta > 0$, the uniform annular
  density $\rho_\infty = M/\pi$ supported on $R_0 \le |\mathbf{x}| \le R_1$ with

  $$R_0 = \sqrt{\frac{\alpha}{M\beta}}, \qquad R_1 = \sqrt{\frac{\alpha}{M\beta} + 1}$$

  simultaneously has exact total mass $M$ and constant chemical potential across the entire annulus
  $R_0 \le |\mathbf{x}| \le R_1$.

---

### 2. Critical-Mass Value in Figure 3.7(c) Caption (lines 731–732)

#### Source Statement

In Subsection 3.2, Example 5 (lines 744–746) and Figure 3.7(a)–(b) (lines 728–731) study the 1D
balanced generalized Keller–Segel equation with $m = 3/2$, $\alpha = -1/2$, and $\nu = 1$,
reporting critical mass $M_c \approx 0.055$ and blow-up at $M = 0.057 > M_c$. In the caption of
Figure 3.7(c) (lines 731–732), the decaying Gaussian solution with initial data
$\rho_0(x) = M e^{-x^2}/\sqrt{\pi}$ is instead labeled with `M = 0.53 < M_c = 0.55`.

#### Note

The caption values `0.53` and `0.55` exhibit a factor-of-ten decimal shift relative to
`0.053 < 0.055`. At $M = 53/100 = 0.53$, the initial profile `critMassCaptionInit (53 / 100)` has
strictly negative free energy `critMassCaptionEnergy` (for $H(r) = \frac{2}{3}r^{3/2}$ and
$W(x) = -2|x|^{-1/2}$), placing it above the critical mass rather than in the decaying subcritical
regime.

#### Formal Verification

- **Negative initial free energy (`erratum_fig_critmass_neg_energy` in `Errata.lean`)**:
  `critMassCaptionEnergy (critMassCaptionInit (53 / 100)) < 0`.
- **Unboundedness below under mass-preserving dilation (`critMassCaptionEnergy_dilation` and
  `erratum_fig_critmass_tendsto_bot` in `Errata.lean`)**: Under mass-preserving dilations
  $x \mapsto \lambda\,\rho_0(\lambda x)$ ($\lambda > 0$), `critMassCaptionEnergy` scales by
  $\lambda^{1/2}$ and diverges to $-\infty$ as $\lambda \to \infty$.
- **Exclusion of uniform decay to zero (`critMassEnergy_ge_of_bound` and
  `erratum_fig_critmass_no_decay` in `Errata.lean`)**: Any nonnegative density $\rho$ of total
  mass $53/100$ bounded above by $K$ satisfies
  $-4\,(53/100)^{3/2} K^{1/2} \le \mathrm{critMassCaptionEnergy}(\rho)$; hence along any
  energy-nonincreasing evolution starting from `critMassCaptionInit (53 / 100)`, the supremum norm
  remains bounded below by a strictly positive constant $c_0 > 0$.

---

### 3. Regime Label in Figure 3.10 Caption (line 790)

#### Source Statement

In Subsection 3.2, lines 714–719 classify the 1D ($d = 1$) generalized Keller–Segel regimes
relative to $1 - \alpha$: diffusion-dominated when $m > 1 - \alpha$, balanced when
$m = 1 - \alpha$, and aggregation-dominated when $m < 1 - \alpha$. In Figure 3.10 (line 790), the
caption states "in the aggregation-dominated regime ($m = 1.6$, $\alpha = -0.5$) with $\nu = 1.0$."

#### Note

For $\alpha = -0.5 = -1/2$, the 1D threshold is `erratumKsThreshold (-1 / 2) = 1 - (-1 / 2) = 3 / 2`.
Therefore $m = 1.6 = 8/5$ satisfies $m > 1 - \alpha$, placing $(m, \alpha) = (1.6, -0.5)$ strictly in
the diffusion-dominated regime (repeating the parameters of Figure 3.9, line 779) rather than the
aggregation-dominated regime.

#### Formal Verification

- **`erratumKsThreshold`, `erratumKsThreshold_scaling_iff`, and `erratum_fig_kssubexp_regime`
  (`Errata.lean`)**: Proves `erratumKsThreshold (-1 / 2 : ℝ) < (8 / 5 : ℝ)` and
  `¬ ((8 / 5 : ℝ) < erratumKsThreshold (-1 / 2 : ℝ))`.

## Source & Attribution

- **Title**: *A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure*
- **Authors / Creators**: José A. Carrillo, Alina Chertock, and Yanghong Huang
- **Copyright**: Copyright © 2014 José A. Carrillo, Alina Chertock, and Yanghong Huang (retained
  under the source license; no separate verbatim copyright notice is embedded in the LaTeX source)
- **Source**: [arXiv:1402.4252v2](https://arxiv.org/abs/1402.4252), published in *Communications in
  Computational Physics* (`DOI: 10.4208/cicp.160214.010814a`, submitted `2014-08-01`; formalized
  from `arxiv_preprint.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  <https://creativecommons.org/licenses/by/3.0/> (legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is"
  basis without warranties or representations of any kind (see Sections 5–6 of the CC BY 3.0
  legal code at <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1402_4252.lean`
  and `Papers/arxiv_1402_4252/*.lean`), `Papers/arxiv_1402_4252/README.md`, and
  `## Formalization Notes` constitute an AI-generated mathematical formalization adapted
  from the source preprint above. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

---

## Scope and Axioms

All declarations in `Papers/arxiv_1402_4252.lean` and `Papers/arxiv_1402_4252/*.lean` compile with
zero `sorry`s in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_1402_4252`
and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered mathematical content**:
  - Continuous gradient-flow free energy, chemical potential, entropy dissipation, mass
    conservation, free-energy dissipation identity, and steady-state characterization (Section 1,
    Equations (1.1)–(1.5)).
  - 1D and 2D second-order positivity-preserving, entropy-dissipating finite-volume schemes,
    adaptive generalized minmod limiters, CFL positivity bounds, SSP-RK3 convexity preservation,
    discrete entropy dissipation, and explicit non-vacuity witnesses (Subsections 2.1 and 2.2:
    Remarks 2.1, 2.2, 2.4, 2.6; Theorems 2.3, 2.5, 2.7, 2.8).
  - 1D quadrature error estimates, global $O(\Delta x^2)$ convolution truncation bounds, and
    singular kernel bounds (Subsection 2.1, Equation (2.8)).
  - Analytical properties of all 1D and 2D benchmark kernels, initial densities, Hölder regularity,
    exact steady states, multi-bump decoupling, infinitely many asymmetric double-well steady
    states, generalized Keller–Segel local integrability and scaling regimes, repulsive–attractive
    turning points, exact vs. midpoint quadrature cancellation, and 2D Jensen-integral annular
    potential calculations (Section 3, Subsections 3.1–3.4, Examples 1–10).
- **Out of scope / not re-executed**:
  - Floating-point numerical simulations, empirical convergence tables, and figure plots from
    Section 3 are not executed numerically; instead, all underlying analytical kernels, initial
    masses, exact steady states, quadrature discrepancies, and regularity statements are proved
    formally.
  - External literature results cited only as PDE background (e.g., global well-posedness and
    Wasserstein theory cited in Section 1) are not formalized or assumed as axioms.
- **Formalization notes**: Three caption and parameter discrepancies in `arxiv_preprint.tex`
  (Example 10 / Figure 3.15(a), Figure 3.7(c), and Figure 3.10) are documented with verified
  counterexamples and amended statements in `## Formalization Notes` and
  `Papers/arxiv_1402_4252/Errata.lean`.

## Module Overview

| Module | Source section (`arxiv_preprint.tex`) | Summary of formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_1402_4252.lean` | Umbrella | Public re-export of all nine formalization modules. |
| [`Continuous.lean`](Papers/arxiv_1402_4252/Continuous.lean) | Section 1, Equations (1.1)–(1.5) | Nonlocal free energy, chemical potential, entropy dissipation, mass conservation, energy dissipation identity, steady-state equivalence, and explicit 1D witnesses. |
| [`FiniteVolume1D.lean`](Papers/arxiv_1402_4252/FiniteVolume1D.lean) | Subsection 2.1 (Remarks 2.1–2.2, 2.4; Theorems 2.3, 2.5) | 1D piecewise linear reconstruction, minmod limiters, semi-discrete upwind fluxes, forward Euler and SSP-RK3 positivity, discrete energy dissipation, and 1D witnesses. |
| [`Quadrature1D.lean`](Papers/arxiv_1402_4252/Quadrature1D.lean) | Subsection 2.1, Equation (2.8) | Midpoint/trapezoidal $O(\Delta x^3)$ bounds, $O(\Delta x^2)$ nonlocal convolution truncation estimate, and $O(\Delta x^{2-\alpha})$ singular kernel bounds. |
| [`FiniteVolume2D.lean`](Papers/arxiv_1402_4252/FiniteVolume2D.lean) | Subsection 2.2 (Remark 2.6; Theorems 2.7, 2.8) | 2D piecewise linear reconstruction, adaptive minmod limiters, CFL positivity, SSP-RK3 positivity, discrete entropy dissipation, and 2D witnesses. |
| [`Examples1D.lean`](Papers/arxiv_1402_4252/Examples1D.lean) | Subsection 3.1 (Examples 1–2) | Quadratic-logarithmic semicircular steady state (`W * ρ` and zero entropy dissipation), porous medium energy, negative Gaussian $W^{1,1}$ bounds, and Barenblatt Hölder regularity. |
| [`Multistable1D.lean`](Papers/arxiv_1402_4252/Multistable1D.lean) | Subsection 3.1 (Examples 3–4) | Compactly supported and exponential attraction kernels, multi-bump decoupling, and infinite families of asymmetric double-well steady states. |
| [`ScalingAndRepulsion.lean`](Papers/arxiv_1402_4252/ScalingAndRepulsion.lean) | Subsections 3.2–3.3 (Examples 5–7) | Generalized Keller–Segel local integrability threshold, dilation scaling regimes, Morse and power-law kernels, and exact vs. midpoint quadrature cancellation. |
| [`Examples2D.lean`](Papers/arxiv_1402_4252/Examples2D.lean) | Subsection 3.4 (Examples 8–10) | Jensen angular integral, 2D Gaussian and unit-disk examples, exact annular mill chemical potential formula, and repaired rotating-mill steady state. |
| [`Errata.lean`](Papers/arxiv_1402_4252/Errata.lean) | Example 10 / Figure 3.15(a), Figure 3.7(c), Figure 3.10 | Counterexamples and verified repairs for the rotating-mill parameters and two Keller–Segel figure captions (described in `## Formalization Notes`). |
