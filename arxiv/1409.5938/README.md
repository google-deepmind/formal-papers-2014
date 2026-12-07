# Stochastic Porous Media Equations on Infinite Lattices (`arXiv:1409.5938v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the existence and uniqueness of a
global random attractor for stochastic porous media equations on $\mathbb{Z}$ driven by linear
multiplicative Stratonovich noise.

## Formalization Notes

Reference source: `Porous_Media_lattice_v2-arxiv.tex`
(`arXiv:1409.5938v2`, Section/equation/line citations refer to the compiled LaTeX source).

### 1. Bound Quantifier in Definition 2.2(iv) (Tempered Random Variables)

- **Location**: Definition 2.2(iv) (`Porous_Media_lattice_v2-arxiv.tex`, lines 278–282).
- **Printed statement**: Temperedness of a scalar random variable $r(\omega)$ is written as
  $$\lim_{t\to+\infty}\sup_{t\in\mathbb{R}} e^{-\gamma t} r(\theta_{-t}\omega) = 0, \quad \forall \gamma > 0,$$
  which binds $t$ inside $\sup_{t\in\mathbb{R}}$ and makes the supremum independent of the outer
  limit variable.
- **Discrepancy and verification**: For the constant random variable $r \equiv 1$, the true
  temperedness condition $\lim_{t\to+\infty} e^{-\gamma t} |r(\theta_{-t}\omega)| = 0$ holds
  for every $\gamma > 0$, whereas $\sup_{s \in \mathbb{R}} e^{-\gamma s} = +\infty$ (unbounded
  above) and even restricting to $s \ge 0$ gives $\sup_{s \ge 0} e^{-\gamma s} = 1 \not\to 0$.
- **Lean repair and counterexample**: `Preliminaries.lean` formalizes temperedness via the
  standard limit $\lim_{t\to+\infty} e^{-\gamma t} |r(\theta_{-t}\omega)| = 0$
  (`Dynamics.Random.IsTemperedRVAt`), and proves the literal bound-$t$ formula fails for
  `r ≡ 1` in `Papers.arxiv_1409_5938.errata_def_tempered_rv_bound_t`.

### 2. Site-Varying $\alpha_i$ vs. Uniform Scalar $\alpha$ in Eq. (3.9)

- **Location**: Equations (1.1), (3.1), and (3.4)
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 140, 150, 386, 439) versus Eq. (3.7) and
  coercivity estimate Eq. (3.9) (lines 485–492, 559–574).
- **Printed statement**: Section 1 and Eqs. (3.1) and (3.4) allow site-dependent noise
  intensities $\alpha = (\alpha_i)_{i\in\mathbb{Z}}$ with $\alpha_i > 0$, while Eqs. (3.7)
  and (3.9) treat $\alpha$ as a single scalar so that $e^{-\alpha z}$ and
  $e^{\alpha z}$ cancel across nearest-neighbor differences
  $\Phi(e^{\alpha z} v_{i+1}) - \Phi(e^{\alpha z} v_i)$ and $v_{i+1} - v_i$.
- **Discrepancy and verification**: If $\alpha_i > 0$ varies with $i$, the diagonal rescaling
  $e^{\alpha_i z} v_i$ does not commute with the discrete Laplacian difference operator
  $(A u)_i = -u_{i-1} + 2u_i - u_{i+1}$, and the coercive lower bound Eq. (3.9) can fail
  even when $a \equiv 0$. Specifically, taking $\Phi(x) = |x| x$ ($p = 2$), $z = 1$,
  $\alpha_0 = \ln 2 > 0$, $\alpha_i = \ln 8 > 0$ ($i \ne 0$), and $v = 2 e_0 + e_1 \in \ell^2$,
  direct evaluation gives $(A(\Phi(e^{\alpha_i} v)))_0 = 2 \cdot 16 - 64 = -32$ and
  $(A(\Phi(e^{\alpha_i} v)))_1 = -16 + 2 \cdot 64 = 112$, so
  $$\langle e^{-\alpha_i} A(\Phi(e^{\alpha_i} v)), v \rangle_{\ell^2} = \tfrac{1}{2}(-32)(2) + \tfrac{1}{8}(112)(1) = -32 + 14 = -18 < 0.$$
- **Lean repair and counterexample**: Equations (3.4), (3.7), and all
  subsequent RDS and attractor theorems are formalized with a spatially uniform scalar
  `α : ℝ` matching Eq. (3.7) and Section 4; the failure of Eq. (3.9) for
  site-varying positive `α_i` is proved in
  `Papers.arxiv_1409_5938.errata_site_varying_alpha_est11` (`PorousWellPosedness.lean`).

### 3. Integrating-Factor Kernel and $\lambda / 2$ Coefficient in Eqs. (3.11), (4.1), and (4.9)

- **Location**: Equations (3.10)–(3.11) (`Porous_Media_lattice_v2-arxiv.tex`,
  lines 577–599), pullback bound Eq. (4.1) (lines 719–745), and cutoff bound Eq. (4.9)
  (lines 909–927).
- **Printed statement**: Multiplying the differential energy inequality
  $\frac{d}{dt}\|v\|^2 + (\lambda - 2\alpha z(\theta_t\omega))\|v\|^2 + \dots \le Q(t)$
  by the integrating factor $\exp(\lambda t - 2\alpha \int_0^t z(\theta_r\omega)\,dr)$ yields the
  backward kernel $e^{-\lambda(t-s) + 2\alpha \int_s^t z(\theta_r\omega)\,dr}$ on the positive
  integral dissipation terms. Moreover, applying Young's inequality to
  $2 e^{-\alpha z}(g, v) \le \frac{\lambda}{2}\|v\|^2 + \frac{2\|g\|^2}{\lambda}e^{-2\alpha z}$
  (or $\frac{8\|g\|^2}{\lambda}e^{-2\alpha z}$) leaves coefficient $\frac{\lambda}{2}$ rather than
  $\lambda$ on the $\|v\|^2$ integral (since the original equation carries $-2\lambda\|v\|^2$, giving
  $2\lambda - \frac{\lambda}{2} \ge \lambda$ only when $\frac{2\|g\|^2}{\lambda}$ or
  $\frac{\lambda}{2}\|v\|^2$ is tracked precisely; specifically, in Eq. (3.10) line 580
  $\lambda \|v\|^2$ is moved to the left leaving $(2\alpha z - \lambda)\|v\|^2$ on the right, so
  adding $\frac{\lambda}{2}\|v\|^2$ on the left leaves $\frac{\lambda}{2}\|v\|^2$ after absorbing
  the forcing inner product with Young's inequality using constant $\frac{2\|g\|^2}{\lambda}$,
  or with $\frac{8\|g\|^2}{\lambda}$ as written in line 582 via
  $2 e^{-\alpha z}\|g\|\|v\| \le \frac{\lambda}{2}\|v\|^2 + \frac{2\|g\|^2}{\lambda}e^{-2\alpha z}
  \le \frac{\lambda}{2}\|v\|^2 + \frac{8\|g\|^2}{\lambda}e^{-2\alpha z}$). Equations
  (3.11), (4.1), and (4.9) instead print an unshifted forward kernel
  $e^{-\lambda s + 2\alpha \int_0^s z(\theta_r\omega)\,dr}$ on the positive integral dissipation
  terms and write coefficient $\lambda$ in place of $\lambda/2$.
- **Discrepancy and verification**: With the unshifted weight $e^{-\lambda s}$ on the left-hand
  side, a decaying solution started at $\|v_0\| = 1$ with $g = 0$, $a = 0$, $z \equiv 0$,
  $\lambda = 1$, and $\Phi(x) = |x|x$ satisfies $\|v(s)\|^2 \ge e^{-36 s}$ for $s \in [0, 7]$, so
  $$\int_0^7 e^{-s} \|v(s)\|^2\,ds \ge \frac{1 - e^{-37\cdot 7}}{37} > e^{-7} = e^{-7}\|v_0\|^2,$$
  contradicting the printed inequality in Eq. (3.11) at $T = 7$.
- **Lean repair and counterexample**: `DeterministicFlow.lean`, `PorousWellPosedness.lean`, and
  `MainAttractor.lean` use the exact Grönwall integrating-factor kernel
  `exp (-lam * (t - s) + 2 * α * ∫ r in s..t, z r)` and dissipation coefficient `lam / 2`
  throughout; `Papers.arxiv_1409_5938.errata_literal_auxi_est_false` exhibits the explicit
  `T = 7` counterexample to the literal Eq. (3.11) display.

### 4. Minor Typographical Constants and Notation in Sections 3–4

- **Missing factors $2$ and $\lambda$ in the difference estimate of Theorem 3.1(2)**
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 644–646, unnumbered display): When computing
  $\frac{d}{dt}\|\Delta(t)\|^2$, the nonlinear damping term carries the factor
  $-2\lambda e^{\alpha(p-1)z(\theta_t\omega)} (|X|^{p-1}X - |Y|^{p-1}Y, \Delta(t))$, which remains
  $\le 0$ by monotonicity. `DeterministicFlow.norm_sub_sq_le_exp_mul` carries the exact coefficient
  `2 * (lam * Real.exp (α * (p - 1) * ζ s))`.
- **Missing $\alpha$ in absorbing exponent** (`Porous_Media_lattice_v2-arxiv.tex`, line 753):
  The unnumbered display following Eq. (4.1) omits $\alpha$ in the exponent
  $e^{-\lambda t + 2\int_{-t}^0 z(\theta_s\omega)\,ds}$ (present in Eq. (4.1), line 739, and
  Eq. (4.3), line 770); `MainAttractor.porousRDS_pullback_norm_sq_le` includes the exact factor
  `2 * α`.
- **Sample-dependent fiber notation in Proposition 2.6 and Section 4**
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 358–360, 808–813, 913–915, 957–959): Several
  displays write $v(\theta_{-t}\omega)$ or $v_0(\theta_{-t}\omega)$ under
  $\sup_{v \in \mathcal{K}(\omega)}$ (or omit $(\theta_{-t}\omega)$ in the time integrals on lines
  918, 922). Both `Dynamics.Random.IsRandomAsymptoticallyNullAt` and
  `MainAttractor.isRandomAsymptoticallyNullAt_porousRDS` quantify uniformly over all initial states
  `v₀ ∈ absorbingSet lam α g a (temperedWienerShift (-t) ω)`.
- **Constant in Lemma 4.3** (`Porous_Media_lattice_v2-arxiv.tex`,
  line 946): The second integral bound writes $\frac{2 c_0 c_1}{\lambda N} R^2(\omega)$ (since the
  $p+1$ dissipation integral in Eq. (4.1) has coefficient $2\lambda$), while the first integral
  bound on line 935 writes $\frac{4 c_0 c_1}{\lambda N} R^2(\omega)$ assuming coefficient $\lambda$;
  using the rigorous dissipation coefficient $\lambda / 2$ on the $L^2$ integral,
  `DeterministicFlow.tsum_cutoff_mul_sq_le_of_isPorousSolutionOn_bound` and
  `MainAttractor.isRandomAsymptoticallyNullAt_porousRDS` bound both cutoff commutator integrals
  jointly by the exact factor `8 * δ * c₁ / lam`, which still tends to $0$ as $N \to \infty$.

## Source & Attribution

- **Title**: *A random attractor for stochastic porous media equations on infinite lattices*
- **Author(s)**: Anhui Gu, Yangrong Li, Jia Li
- **Copyright**: Copyright © 2014 Anhui Gu, Yangrong Li, Jia Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1409.5938 (`arXiv:1409.5938v2`); arXiv math.DS (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

All results are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no imported literature axioms or conjectural assumptions.

- **Exact formalized version**: `arXiv:1409.5938v2` (`Porous_Media_lattice_v2-arxiv.tex`).
- **Scalar drift coupling**: Following Eq. (3.7) and Section 4 of the preprint,
  the noise amplitude is formalized as a spatially uniform scalar `α : ℝ` (see
  [Formalization Notes](#formalization-notes) for an explicit counterexample when `α` varies
  across sites).
- **Stochastic integral verification**: Eq. (3.4) is verified along every
  `γ`-Hölder sample path with `γ > 1/3` (which holds almost surely under
  `temperedWienerMeasure`) via convergence of uniform-partition midpoint Riemann–Stieltjes
  sums in `L2Z`.

## Module Inventory

### Reusable Library Modules (`PaperLib/`)

1. [`PaperLib/Dynamics/InfiniteDimensional/RandomDynamicalSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/InfiniteDimensional/RandomDynamicalSystem.lean):
   Measurable flows, metric dynamical systems (with invariant full-measure restrictions),
   continuous random dynamical systems (RDS), random sets, norm radii, temperedness, and
   Castaing measurable selection on separable metric spaces.
2. [`PaperLib/Dynamics/InfiniteDimensional/RandomAttractor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/InfiniteDimensional/RandomAttractor.lean):
   Pullback attraction and absorption, global random attractors, Crauel almost-everywhere
   uniqueness, pullback omega-limit sets, Bates–Lisei–Lu existence under pullback asymptotic
   compactness, and Han–Shen–Zhou existence in `ℓ²(ℤ, ℝ)` under random asymptotic nullity.
3. [`PaperLib/Probability/Diffusion/PathwiseStationaryOU.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Diffusion/PathwiseStationaryOU.lean):
   Bridges the canonical two-sided Wiener and Ornstein–Uhlenbeck library
   (`PaperLib/Probability/TwoSidedWiener/{Basic,OrnsteinUhlenbeck,Ergodic}.lean`) to
   `Dynamics.Random.IsMetricDynamicalSystem` (`isMetricDynamicalSystem_temperedWienerShift`),
   Langevin differentiability `hasDerivAt_ouVar_sub_eval`, `ouVar` temperedness, and pullback
   improper energy integrals `ouPullbackIntegral`.

### Paper Modules (`Papers/arxiv_1409_5938/`, `namespace Papers.arxiv_1409_5938`)

1. [`Papers/arxiv_1409_5938.lean`](Papers/arxiv_1409_5938/): Root export module importing all
   eight sub-modules of the formalization.
2. [`Papers/arxiv_1409_5938/LatticeOperators.lean`](Papers/arxiv_1409_5938/LatticeOperators.lean): Canonical
   `L2Z = lp (fun _ : ℤ ↦ ℝ) 2`, `L1Z`, and `LpZ` spaces, `ℓ² ↪ ℓ^q` embedding (`q ≥ 2`),
   discrete difference operators `opB`, `opBAdj`, `opA` (identified with
   `-Lattice.discreteLaplacian`), and bounded cutoff multipliers `cutoffMul`.
3. [`Papers/arxiv_1409_5938/Nonlinearity.lean`](Papers/arxiv_1409_5938/Nonlinearity.lean): Porous-medium nonlinearity
   assumptions `HasCond0` (Eq. (3.2)) and `HasCond1` (Eq. (3.3)), implication
   `HasCond0.hasCond1_zero`, canonical power nonlinearity `powSign`, lifted operators
   `phiMap` and `powSignMap`, coercivity bounds, and spatial cutoff commutator estimates.
4. [`Papers/arxiv_1409_5938/DeterministicFlow.lean`](Papers/arxiv_1409_5938/DeterministicFlow.lean): Vector field
   `porousDrift` and solution predicate `IsPorousSolutionOn` for Eq. (3.7), integral
   equivalence, local Lipschitz regularity, integrating-factor Grönwall energy dissipation,
   pathwise uniqueness, and weighted spatial cutoff tail estimates.
5. [`Papers/arxiv_1409_5938/Preliminaries.lean`](Papers/arxiv_1409_5938/Preliminaries.lean): Instantiation of Section 2
   definitions, Proposition 2.5 (`prop_2_5_attractor`,
   `prop_2_5_attractor_strict`), Proposition 2.6 (`prop_2_6_condition`,
   `prop_2_6_condition_strict`), and counterexample `errata_def_tempered_rv_bound_t`.
6. [`Papers/arxiv_1409_5938/PorousWellPosedness.lean`](Papers/arxiv_1409_5938/PorousWellPosedness.lean): Radial ball
   retraction `radialRetract`, global existence (`exists_isPorousSolutionOn`), unique solution
   map `porousSolutionMap` on `C([0, T], L2Z)` (`continuous_porousSolutionMap`), forward flow
   `porousFlow` with cocycle law `porousFlow_add`, and formalization notes counterexamples
   `errata_site_varying_alpha_est11` and `errata_literal_auxi_est_false`.
7. [`Papers/arxiv_1409_5938/StochasticRDS.lean`](Papers/arxiv_1409_5938/StochasticRDS.lean): Tempered Wiener MDS and
   OU temperedness Eq. (3.6), well-posedness and continuous dependence for
   Eq. (3.7) (Theorem 3.1), continuous RDS `porousRDS` (Theorem 3.2), and exponential
   conjugation `conjugatedPorousRDS` (Section 3 change-of-variables display
   $v(t) = e^{-\alpha z(\theta_t\omega)}u(t)$).
8. [`Papers/arxiv_1409_5938/StratonovichEq.lean`](Papers/arxiv_1409_5938/StratonovichEq.lean): Pathwise Hölder
   regularity under `temperedWienerMeasure`, vanishing quadratic variation, and uniform
   midpoint Riemann–Stieltjes convergence verifying the Stratonovich integral equation
   Eq. (3.4) (`conjugatedPorousRDS_stratonovich_integral_eq`,
   `ae_conjugatedPorousRDS_stratonovich_integral_eq`).
9. [`Papers/arxiv_1409_5938/MainAttractor.lean`](Papers/arxiv_1409_5938/MainAttractor.lean): Pullback dissipation
   Eq. (4.1), tempered absorbing ball `absorbingSet` (Eqs. (4.2) and (4.4)),
   pullback absorption (Lemma 4.2 and Eq. (4.3)), smooth cutoff asymptotic
   nullity (Lemma 4.3), existence and uniqueness of the global random
   attractor for `porousRDS` (Theorem 4.1), conjugated attractor for
   `conjugatedPorousRDS`, and non-vacuity witness `nonvacuity_powSign2_attractor`.
