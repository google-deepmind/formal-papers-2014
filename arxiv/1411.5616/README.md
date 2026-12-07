# Positive Green's Functions for Some Fractional-Order Boundary Value Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Douglas R. Anderson**, *"Positive Green's functions for some fractional-order boundary value problems"* (`arXiv:1411.5616v1`).

## Formalization Notes

The notes below record one minor boundary-domain discrepancy encountered when formalizing Douglas R. Anderson, *"Positive Green's functions for some fractional-order boundary value problems"* (`arXiv:1411.5616v1`).

### 1. Theorem 2.2 (Eq. `(2.6)`, `main.tex` lines 184–193): Boundary Equality in the Lower Bound on $[0, 1]^2$

- **Source statement (`arXiv:1411.5616v1`, `main.tex` lines 184–193)**:
  For $\alpha, \beta \in (0, 1]$, $\gamma, \delta, \eta, \zeta \ge 0$, $d = \eta\delta + \gamma\zeta + \gamma\eta/\alpha > 0$, and $G(t, s)$ given by Eq. `(2.3)`, Theorem 2.2 states
  $$g(t) G(s, s) < G(t, s) \le G(s, s)$$
  for all $t, s \in [0, 1]$, where
  $$g(t) := \min\left\{\frac{\alpha\delta + \gamma t^\alpha}{\alpha\delta + \gamma}, \frac{\alpha\zeta + \eta(1 - t^\alpha)}{\alpha\zeta + \eta}\right\}.$$
- **Mathematical observation**:
  In the proof (`main.tex` lines 196–202), for $t \le s$ the ratio $G(t, s) / G(s, s) = (\delta + \frac{\gamma}{\alpha} t^\alpha) / (\delta + \frac{\gamma}{\alpha} s^\alpha)$ is bounded below by $(\alpha\delta + \gamma t^\alpha) / (\alpha\delta + \gamma)$ using $s^\alpha \le 1$. At the boundary $s = 1$ (and symmetrically at $s = 0$ for the $s \le t$ branch, or wherever $G(s, s) = 0$ when $\delta = 0$ or $\zeta = 0$), the inequality $s^\alpha \le 1$ is an equality, so $g(t) G(s, s) = G(t, s)$ holds rather than strict inequality—even when all four boundary coefficients $\gamma, \delta, \eta, \zeta$ are strictly positive and $\alpha \in (0, 1)$.
- **Counterexample on $[0, 1]^2$ (`Papers/arxiv_1411_5616/TwoIterated.lean`)**:
  Taking $\alpha = \beta = 1/2 \in (0, 1]$ and $\gamma = \delta = \eta = \zeta = 1 > 0$ (so $d = 4 > 0$, satisfying every standing and local hypothesis of Section 2), at $t = 1/16 \in [0, 1]$ and $s = 1 \in [0, 1]$ we have $g(1/16) = 1/2$, $G(1, 1) = 3/4$, and $G(1/16, 1) = 3/8$, hence
  $$g(1/16) G(1, 1) = \frac{3}{8} = G(1/16, 1).$$
  See `Papers.arxiv_1411_5616.twoPointGreen_strict_lower_counterexample_Icc` and `Papers.arxiv_1411_5616.not_forall_twoPointGreen_strict_lower_Icc`.
- **Sharp formalized statements (`Papers/arxiv_1411_5616/TwoIterated.lean`)**:
  1. **Closed square $[0, 1]^2$** (`Papers.arxiv_1411_5616.twoPointGreen_bounds_Icc` — analogous to Theorem 3.3's non-strict formulation on $[0, 1]^2$): for all $t, s \in [0, 1]$,
     $$g(t) G(s, s) \le G(t, s) \le G(s, s).$$
  2. **Open square $(0, 1)^2$** (`Papers.arxiv_1411_5616.twoPointGreen_strict_bounds_Ioo`): under the exact standing assumptions $\alpha \in (0, 1]$, $\gamma, \delta, \eta, \zeta \ge 0$, and $d > 0$, for all $t, s \in (0, 1)$,
     $$0 < g(t) G(s, s) < G(t, s) \le G(s, s).$$

## Source & Attribution

- **Title**: *Positive Green's functions for some fractional-order boundary value problems*
- **Author(s)**: Douglas R. Anderson
- **Copyright**: Copyright © 2014 Douglas R. Anderson (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1411.5616 (`arXiv:1411.5616v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

Every definition, theorem, corollary, and mathematical remark of `arXiv:1411.5616v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or unformalized sections.

One boundary-case statement refinement in Section 2 (Theorem 2.2, Eq. `(2.6)`), where the stated strict lower bound $g(t) G(s, s) < G(t, s)$ becomes an equality at boundary points of $[0, 1]^2$ while holding strictly on $(0, 1)^2$ and non-strictly on $[0, 1]^2$, is documented with a verified counterexample and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:1411.5616v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1: Introduction (Eqs. `(1.1)`–`(1.2)`) | [`ConformableCalculus.lean`](Papers/arxiv_1411_5616/ConformableCalculus.lean) | Katugampola exponential conformable fractional derivative (`katugampolaDiffQuot`, `HasKatugampolaDerivAt`, `katugampolaDeriv`), positive-ray equivalence with $t^{1 - \alpha} f'(t)$ and Khalil's conformable derivative (`hasKatugampolaDerivAt_iff_hasDerivAt`, `hasKatugampolaDerivAt_iff_hasConformableDerivAt`), closed-interval $[0, 1]$ conformable calculus with right-hand limit at $t = 0$ (`HasConformableDerivIccAt`, `conformableDerivIcc`), and weighted integral calculus and kernel-uniqueness theorems (`eqOn_of_integral_kernel_eq`). |
| Section 2: Two Iterated Fractional Derivatives (Theorems 2.1–2.2, Corollary 2.1, Remarks 2.1–2.2) | [`TwoIterated.lean`](Papers/arxiv_1411_5616/TwoIterated.lean) | Separated two-point conformable BVP Green's kernel (`twoPointGreen`), Theorem 2.1 solution representation and kernel uniqueness (`isTwoPointBVPSolution_twoPointGreenOp`, `isTwoPointGreensFunction_iff_eqOn`), Corollary 2.1 conjugate and right-focal specializations (`conjugateGreen`, `rightFocalTwoGreen`), Remark 2.1 separation from the Riemann–Liouville Dirichlet Green's kernel (`conjugateGreen_ne_profileGreenKernel_fractionalPowerProfile`), Theorem 2.2 closed-square and strict open-square bounds (`twoPointGreen_bounds_Icc`, `twoPointGreen_strict_bounds_Ioo`) alongside the boundary counterexample (`twoPointGreen_strict_lower_counterexample_Icc`), and Remark 2.2 three-point BVP formula (`threePointSolution`, `isThreePointBVPSolution_iff_eqOn_threePointSolution`). |
| Section 3: Three Iterated Fractional Derivatives (Theorems 3.1–3.3) | [`ThreeIterated.lean`](Papers/arxiv_1411_5616/ThreeIterated.lean) | Three-iterated right-focal Green's kernel (`threeFocalGreen`), auxiliary kernel (`threeFocalAuxU`), and Cauchy function (`threeFocalCauchy`); Theorem 3.1 BVP inversion and kernel uniqueness (`isThreeFocalBVPSolution_threeFocalGreenOp`, `isThreeFocalGreensFunction_iff_eqOn`); Theorem 3.2 positivity and upper bound $0 < G(t, s) \le G(\tau, s)$ on $(0, 1]^2$ under the sharp threshold $\tau > (\alpha / (\alpha + \beta))^{1/\beta}$ (`threeFocalAuxU_one_pos_iff`, `threeFocalGreen_pos_and_le`, `threeFocalGreen_one_one_nonpos_of_le`); and Theorem 3.3 two-sided bounds $g(t) G(\tau, s) \le G(t, s) \le G(\tau, s)$ on $[0, 1]^2$ (`threeFocalGreen_bounds_Icc`). |
| Section 4 (Part 1): Fractional Cantilever Beam (Theorems 4.1–4.2) | [`CantileverBeam.lean`](Papers/arxiv_1411_5616/CantileverBeam.lean) | Four-iterated cantilever beam Green's kernel (`cantileverGreen`), symmetry characterization $\gamma = \alpha$ (`cantileverGreen_symm_iff`), Theorem 4.1 BVP inversion and kernel uniqueness (`isCantileverBVPSolution_cantileverGreenOp`, `isCantileverGreensFunction_iff_eqOn`), and Theorem 4.2 monotonicity and bounds $0 \le G(t, s) \le G(1, s)$ on $[0, 1]^2$ (`cantileverGreen_bounds_Icc`, `cantileverGreen_pos_of_mem_Ioc`). |
| Section 4 (Part 2): Fractional Lidstone Problem (Theorems 4.3–4.4) | [`Lidstone.lean`](Papers/arxiv_1411_5616/Lidstone.lean) | Fourth-order Cauchy function (`fourthCauchy`, `fourthCauchy_eq`), auxiliary kernel (`lidstoneAuxU`), symmetric Lidstone Green's kernel (`lidstoneGreen`, `lidstoneGreen_symm`), Theorem 4.3 BVP inversion and kernel uniqueness (`isLidstoneBVPSolution_lidstoneGreenOp`, `isLidstoneGreensFunction_iff_eqOn`), and Theorem 4.4 strict positivity $G(t, s) > 0$ on $(0, 1)^2$ (`lidstoneGreen_pos_of_mem_Ioo`). |
| Umbrella Export | [`../arxiv-1411.5616.lean`](Papers/arxiv_1411_5616/) | Re-exports all five modules under `namespace Papers.arxiv_1411_5616`. |
