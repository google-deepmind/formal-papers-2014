# Fractional-order boundary value problem with Sturm-Liouville boundary conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Douglas R. Anderson and Richard I. Avery, *Fractional-order boundary value problem with Sturm-Liouville boundary conditions* (`arXiv:1411.5622v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formal counterexamples and amended theorems for items 1–3 below are verified in [`Errata.lean`](Papers/arxiv_1411_5622/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for `arXiv:1411.5622v1`.

### 1. Strict Lower Green's Function Bound on Boundary Points (Section 2, Theorem 2.2, Eq. (2.6))

- **Source location**: `main.tex`, Theorem 2.2, Eq. (2.6) (line 216), `arXiv:1411.5622v1`.
- **Note**: Eq. (2.6) states the strict lower inequality
  $$g_1(t) G(s, s) < G(t, s) \le G(s, s) \quad \text{for all } t, s \in [0, 1].$$
  At boundary points of $[0, 1]$, equality holds instead of strict inequality:
  - For the conjugate Green's function ($\alpha = 1, \gamma = 1, \delta = 0, \eta = 1, \zeta = 0$, where $d = 1 > 0$) at $t = s = 0$, both sides equal $0$.
  - For parameters with positive diagonal value at an endpoint, such as $\alpha = 1, \gamma = 0, \delta = 1, \eta = 1, \zeta = 0$ ($d = 1 > 0$) at $t = s = 0$, we have $g_1(0) = 1$ and $G(0, 0) = 1$, so $g_1(0) G(0, 0) = 1 = G(0, 0)$.
- **Formalization**:
  - Counterexamples: `erratum_theorem2_2_strict_bound_conjugate_counterexample` and `erratum_theorem2_2_strict_bound_positive_diag_counterexample`.
  - Amended statements: `greensKernel_bounds_Icc` (non-strict inequality $g_1(t) G(s, s) \le G(t, s) \le G(s, s)$ for all $t, s \in [0, 1]$) and `greensKernel_strict_lower_Ioo` (strict inequality $g_1(t) G(s, s) < G(t, s)$ on the open interior $(0, 1) \times (0, 1)$), combined in `erratum_theorem2_2_strict_bound_repair`.

### 2. Left-Endpoint Inclusion for the Split Point $r$ When $\eta = 0$ (Section 2, Theorem 2.2, Eq. (2.10))

- **Source location**: `main.tex`, Theorem 2.2, Eq. (2.10) (line 234), `arXiv:1411.5622v1`.
- **Note**: Eq. (2.10) states that the split point $r$ lies in the half-open interval $\left(\frac{1}{n}, 1 - \frac{1}{n}\right]$ for all integers $n \ge 3$ and all admissible parameters $\gamma, \delta, \eta, \zeta \ge 0$ with $d > 0$. When $\eta = 0$ (which occurs for the paper's right-focal boundary conditions $\gamma = 1, \delta = 0, \eta = 0, \zeta = 1$, where $d = 1 > 0$), the formula simplifies to
  $$r = \left(\frac{\alpha\gamma\zeta}{\alpha\gamma\zeta n^\alpha}\right)^{1/\alpha} = \frac{1}{n},$$
  which lies at the closed left endpoint of $\left[\frac{1}{n}, 1 - \frac{1}{n}\right]$ rather than in $\left(\frac{1}{n}, 1 - \frac{1}{n}\right]$. All subsequent bounds in Theorem 2.2 remain valid with $r = 1/n$.
- **Formalization**:
  - Counterexample: `erratum_theorem2_2_splitPoint_left_endpoint_counterexample` ($\alpha = 1, \gamma = 1, \delta = 0, \eta = 0, \zeta = 1, n = 3$, giving $r = 1/3$).
  - Amended statements: `greenSplitPoint_mem_Icc` ($r \in [1/n, 1 - 1/n]$ unconditionally for $n \ge 3$) and `greenSplitPoint_mem_Ioc_of_eta_pos` ($r \in (1/n, 1 - 1/n]$ whenever $\eta > 0$), combined in `erratum_theorem2_2_splitPoint_repair`.

### 3. Omitted $1/\alpha$ Factor in the Closed-Form Diagonal Integral Identity (Section 4, Theorem 4.1)

- **Source location**: `main.tex`, Theorem 4.1, displayed identity for $(1 - (3/4)^\alpha) \int_{1/4}^{3/4} G(s, s)\,d_\beta s$ (lines 491–494), `arXiv:1411.5622v1`.
- **Note**: Since $G(s, s) = \frac{1}{\alpha} s^\alpha (1 - s^\alpha)$ for the conjugate Green's function (Eq. (2.4)), integrating $G(s, s) s^{\beta - 1}$ over $[1/4, 3/4]$ carries a leading factor of $\frac{1}{\alpha}$:
  $$\int_{1/4}^{3/4} G(s, s)\,d_\beta s = \frac{1}{\alpha}\left\{\left(\frac{3}{4}\right)^{\alpha+\beta}\left[\frac{1}{\alpha+\beta} - \frac{(3/4)^\alpha}{2\alpha+\beta}\right] - \left(\frac{1}{4}\right)^{\alpha+\beta}\left[\frac{1}{\alpha+\beta} - \frac{(1/4)^\alpha}{2\alpha+\beta}\right]\right\}.$$
  The displayed identity on lines 491–494 omits the factor $\frac{1}{\alpha}$ in front of the braces. In Example 1 ($\alpha = 1, \beta = 1/2$), $\frac{1}{\alpha} = 1$, so the numerical value $N = \frac{960}{33\sqrt{3} - 17}$ is unaffected; for $\alpha \ne 1$, the two expressions differ by $\frac{1}{\alpha}$.
- **Formalization**:
  - Counterexample: `erratum_theorem4_1_integral_prefactor_counterexample` ($\alpha = 1/2, \beta = 1$).
  - Amended statement: `betaIntegral_conjugateGreensKernel_diag_quarter` and `erratum_theorem4_1_integral_prefactor_repair`.

### 4. Explicit Continuity and Nonnegativity Standing Hypotheses (Section 4, Theorem 4.1)

- **Source location**: `main.tex`, Theorem 4.1 (lines 478–500; proof lines 505–516), `arXiv:1411.5622v1`.
- **Note**: The theorem statement in `main.tex` does not list explicit continuity or sign conditions on the nonlinearity $f$, while its proof defines the completely continuous integral operator $Ax(t) = \int_0^1 G(t, s) f(s, x(s))\,d_\beta s$ and asserts $Ax(t) \ge 0$ and $A : P \to P$ for $x \in P$, implicitly relying on joint continuity and nonnegativity of $f$ on $[0, 1] \times [0, \infty)$.
- **Formalization**: `exists_positive_solution_conjugate_bvp` makes these standing hypotheses explicit as `hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))` and `hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y`. Both hypotheses are satisfied by $f(s, y) = 1 + \frac{1}{4}\sin s + y^2$ in Example 1 (`example_conjugate_bvp_three_halves`).

## Source & Attribution

- **Title**: *Fractional-order boundary value problem with Sturm-Liouville boundary conditions*
- **Author(s)**: Douglas R. Anderson, Richard I. Avery
- **Copyright**: Copyright © 2014 Douglas R. Anderson, Richard I. Avery (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1411.5622v1 (`arXiv:1411.5622v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

All definitions, lemmas, propositions, theorems, corollaries, and the worked example in Sections 1–4 of `arXiv:1411.5622v1` are formalized in namespace `Papers.arxiv_1411_5622` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor boundary/prefactor discrepancies and Theorem 4.1's implicit continuity and nonnegativity standing hypotheses are documented in `## Formalization Notes`, with formal counterexamples and amended statements in [`Errata.lean`](Papers/arxiv_1411_5622/Errata.lean).

## Module Overview

- **[`Papers/arxiv-1411.5622.lean`](Papers/arxiv_1411_5622/)**: Root export module re-exporting all submodules below.
- **[`ConformableCalculus.lean`](Papers/arxiv_1411_5622/ConformableCalculus.lean)** (Sections 1–2, Eqs. (1.1)–(1.2), Definition 2.1): Right-limit boundary extension `paperConformableDeriv` at $t = 0$, equivalence of the exponential conformable difference quotient with ordinary and linear conformable differentiation on $(0, \infty)$, the $\beta$-fractional integral `betaIntegral`, integrability of continuous functions against $s^{\beta-1}$, and the fundamental theorem of calculus for `betaIntegral`.
- **[`GreenBounds.lean`](Papers/arxiv_1411_5622/GreenBounds.lean)** (Section 2, Eqs. (2.3)–(2.13), Theorem 2.2, Remark 2.2, Corollary 2.2): Sturm–Liouville Green's kernel `greensKernel`, conjugate and right-focal specializations `conjugateGreensKernel` and `rightFocalGreensKernel`, global and strict interior bounds via `greenLowerProfile1`, subinterval bounds via `greenGeneralBound` and `greenSplitPoint`, constant positive lower bound `greenConstBound`, and the $[1/4, 3/4]$ comparison bound for the conjugate Green's function.
- **[`GreensFunction.lean`](Papers/arxiv_1411_5622/GreensFunction.lean)** (Section 2, Eqs. (2.1)–(2.5), Theorem 2.1, Corollary 2.1): Green's integral operator `greensIntegralOp` and its two-sided differentiable split representation `greensSplitAnsatz`, proving that $\int_0^1 G(t, s) h(s)\,d_\beta s$ satisfies $-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$ with genuine conformable differentiability on $(0, 1]$ and $0^+$ right-hand limits, together with the Sturm–Liouville, conjugate ($x(0) = x(1) = 0$), and right-focal ($x(0) = D^\alpha x(1) = 0$) boundary conditions.
- **[`FixedPointTheorem.lean`](Papers/arxiv_1411_5622/FixedPointTheorem.lean)** (Section 3, Definitions 3.1–3.5, Theorem 3.1): Cone-induced partial order `ConeLE`, completely continuous operators `IsCompletelyContinuousOn`, nonnegative concave/convex/sublinear functionals, properties $(A1)$ (`SatisfiesPropertyA1`) and $(A2)$ (`SatisfiesPropertyA2`), and the Avery–Henderson–O'Regan functional compression–expansion fixed-point theorem `exists_fixedPoint_averyHendersonORegan` (both cases $(K1)$ and $(K2)$).
- **[`PositiveSolution.lean`](Papers/arxiv_1411_5622/PositiveSolution.lean)** (Section 4, Eqs. (4.1)–(4.2), Theorem 4.1, Example 1): Positive cone `solutionCone` in $C([0, 1], \mathbb{R})$, functionals `minSliceFunctional` ($\psi$) and `maxNormFunctional` ($\phi$), complete continuity and cone invariance of `conjugateIntegralOp`, closed-form diagonal Green's integrals, existence of a positive solution `exists_positive_solution_conjugate_bvp` for the conjugate conformable boundary value problem, and verification of the order-$3/2$ example `example_conjugate_bvp_three_halves` ($-D^{1/2} x'(t) = 1 + \frac{1}{4}\sin t + x(t)^2$).
- **[`Errata.lean`](Papers/arxiv_1411_5622/Errata.lean)**: Lean counterexamples and amended statements for the three source-statement discrepancies recorded in `## Formalization Notes`.
