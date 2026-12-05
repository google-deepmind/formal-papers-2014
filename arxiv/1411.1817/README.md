# The exit-time problem for a Markov jump process (`arXiv:1411.1817v1`)

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> **Nathanial Burch, Marta D'Elia, R. B. Lehoucq**,  
> *The exit-time problem for a Markov jump process*,  
> Eur. Phys. J. Spec. Top. **223**, 3257–3271 (2014),  
> `arXiv:1411.1817v1` (<https://arxiv.org/abs/1411.1817>),  
> DOI: `10.1140/epjst/e2014-02331-7`.

## Formalization Notes

The notes below record statement and display discrepancies noted in the compiled LaTeX source `rblehou-bcmg14-paper.tex` (*The exit-time problem for a Markov jump process*, Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *European Physical Journal Special Topics* **223**, 3257–3271, 2014; `arXiv:1411.1817v1`) during Lean 4 formalization under standard Lean axioms. For each item we record the exact compiled TeX location, the printed display, the amended formulation proved in `Papers.arxiv_1411_1817`, and the compiling Lean counterexample theorem (satisfying the paper's standing assumptions).

### 1. Confined Lévy master-equation display in Section 3 (line 164)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 3, unnumbered display immediately following Eq. (4) (lines 161–165; `arXiv:1411.1817v1`).
- **Source statement**: Substituting the indicator-confined Lévy kernel $\gamma(x, y) = \nu(x - y)\,\mathcal{I}_{\Omega \cup \Omega_{\mathcal{I}}}(x)\,\mathcal{I}_{\Omega \cup \Omega_{\mathcal{I}}}(y)$ (Eq. (3)) into the free-space master equation Eq. (1) is printed for $x \in \mathbb{R}^n$ as
  $$\frac{\partial}{\partial t} u(x, t) = \int_{\Omega \cup \Omega_{\mathcal{I}}} \bigl(u(y, t)\nu(y) - u(x, t)\nu(x)\bigr)\,dy, \qquad x \in \mathbb{R}^n.$$
- **Formalization note**: Substituting Eq. (3) into Eq. (1) retains the difference arguments $\nu(y - x)$ and $\nu(x - y)$ as well as the outer indicator factor $\mathcal{I}_{\Omega \cup \Omega_{\mathcal{I}}}(x)$:
  $$\int_{\mathbb{R}^n} \bigl(u(y)\gamma(y, x) - u(x)\gamma(x, y)\bigr)\,dy = \mathcal{I}_{\Omega \cup \Omega_{\mathcal{I}}}(x) \int_{\Omega \cup \Omega_{\mathcal{I}}} \bigl(u(y)\nu(y - x) - u(x)\nu(x - y)\bigr)\,dy.$$
- **Lean formalization & counterexamples** (`MasterEquation.lean`): `freeSpaceMasterOp_confinedLevyKernel_eq` and `freeSpaceMasterOp_confinedLevyKernel_eq_of_mem` establish the exact formula. On $\Omega = (0, 1)$ with horizon $\lambda = 1$ and the even nonnegative integrable finite-range kernel $\nu = \mathbf{1}_{(-1, 1)}$, `not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display` refutes the printed display outside $\Omega \cup \Omega_{\mathcal{I}}$ ($x = 3$), and `not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display_mem_domain` refutes the $\nu(y), \nu(x)$ substitution inside the domain ($x = 1/2 \in \Omega$).

### 2. One-sided kernel vanishing in the collar divergence identity Eq. (10b) in Section 5 (line 299)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 5, lines 298–300, Eq. (10b) (`arXiv:1411.1817v1`).
- **Source statement**: States that under the one-sided vanishing condition $\boldsymbol{\alpha}(x, y) = \mathbf{0}$ for $x \in \Omega$ and $y \notin \Omega \cup \Omega_{\mathcal{I}}$ (Eq. (5a)),
  $$\int_{\mathbb{R}^n \setminus \Omega} \mathcal{D}(\mathbf{f})(x)\,dx = \int_{\Omega_{\mathcal{I}}} \mathcal{D}(\mathbf{f})(x)\,dx.$$
- **Formalization note**: Because $\mathbb{R}^n \setminus \Omega = \Omega_{\mathcal{I}} \sqcup \bigl(\mathbb{R}^n \setminus (\Omega \cup \Omega_{\mathcal{I}})\bigr)$, equality holds if and only if $\int_{\mathbb{R}^n \setminus (\Omega \cup \Omega_{\mathcal{I}})} \mathcal{D}(\mathbf{f})(x)\,dx = 0$. Vanishing of $\boldsymbol{\alpha}(x, y)$ only for $x \in \Omega$ and $y \notin \Omega \cup \Omega_{\mathcal{I}}$ still permits interactions between $x \in \Omega_{\mathcal{I}}$ and $y \in \mathbb{R}^n \setminus (\Omega \cup \Omega_{\mathcal{I}})$; the identity holds either when $\boldsymbol{\alpha}$ is supported in $(\Omega \cup \Omega_{\mathcal{I}}) \times (\Omega \cup \Omega_{\mathcal{I}})$, when cross-boundary flux between $\Omega_{\mathcal{I}}$ and $(\Omega \cup \Omega_{\mathcal{I}})^c$ vanishes, or for the confined operator $\mathcal{D}_{\Omega \cup \Omega_{\mathcal{I}}}$.
- **Lean formalization & counterexample** (`ConvectionDiffusion.lean`): `setIntegral_compl_nonlocalDiv_eq_interactionDomain`, `setIntegral_compl_nonlocalDiv_eq_interactionDomain_of_noCrossing`, and `setIntegral_nonlocalDivOn_eq_neg_interactionDomain` prove the amended identities, while `not_setIntegral_compl_nonlocalDiv_eq_interactionDomain_of_oneSided` constructs a continuous antisymmetric finite-range kernel ($\lambda = 1$) and compactly supported field on $\Omega = (0, 1)$ where the one-sided hypothesis holds yet the two integrals differ.

### 3. Omitted factor of $2$ in the symmetric effective jump-rate kernel Eq. (14b) in Section 6 (line 352)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 6, line 352, Eq. (14b) (`arXiv:1411.1817v1`).
- **Source statement**: Identifies the nonlocal convection-diffusion equation $u_t = \mathcal{D}(\boldsymbol{\mu}u - \boldsymbol{\Theta}\mathcal{D}^\ast u)$ on $\Omega \cup \Omega_{\mathcal{I}}$ (Eq. (14a)) with the confined master equation Eq. (5b) using
  $$\gamma(x, y) := \boldsymbol{\alpha}(x, y) \cdot \boldsymbol{\Theta}(x, y)\boldsymbol{\alpha}(x, y) - \boldsymbol{\mu}(x, y) \cdot \boldsymbol{\alpha}(x, y).$$
- **Formalization note**: Because $(\mathcal{D}^\ast u)(x, y) = -(u(y) - u(x))\boldsymbol{\alpha}(x, y)$ is symmetric when $\boldsymbol{\alpha}$ is antisymmetric, the nonlocal divergence $\mathcal{D}(-\boldsymbol{\Theta}\mathcal{D}^\ast u)(x)$ sums both $(x, y)$ and $(y, x)$ contributions, producing $\boldsymbol{\alpha}(x, y) \cdot \bigl(\boldsymbol{\Theta}(x, y) + \boldsymbol{\Theta}(y, x)\bigr)\boldsymbol{\alpha}(x, y)$, which equals $2\,\boldsymbol{\alpha}(x, y) \cdot \boldsymbol{\Theta}(x, y)\boldsymbol{\alpha}(x, y)$ when $\boldsymbol{\Theta}(x, y) = \boldsymbol{\Theta}(y, x)$.
- **Lean formalization & counterexample** (`ConvectionDiffusion.lean`): `effectiveKernel`, `effectiveKernel_eq_of_symm`, `nonlocalConvDiffOp_eq_confinedMasterOp`, and `nonlocalConvDiffOp_eq_confinedMasterOp_of_symm` establish the exact bridge, and `not_nonlocalConvDiffOp_eq_confinedMasterOp_paper_display` refutes the factor-of-$1$ display ($15/2 \ne 15/4$) on $S = (-1, 2)$ using a finite-range antisymmetric kernel ($\lambda = 4$) and symmetric $\boldsymbol{\Theta} = I$.

### 4. Subdomain confinement in nonlocal balance-law items 2 and 4 in Section 6 (lines 371–375)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 6, lines 367–375 (`arXiv:1411.1817v1`), citing Du, Gunzburger, Lehoucq, and Zhou (SIAM Rev. **54**, 667–696, 2012 / Math. Models Methods Appl. Sci. **23**, 493–540, 2013, Theorem 2.1).
- **Source statement**: States the four-way nonlocal balance-law equivalence for $\psi(x, y) := u(y)\gamma(y, x) - u(x)\gamma(x, y)$ with item 2 written as $\int_\Omega \mathcal{D}(\boldsymbol{\mu}u - \boldsymbol{\Theta}\mathcal{D}^\ast u)\,dx = 0$ for any subdomain $\Omega \subset \mathbb{R}^n$ and item 4 written with single outer integrals over $\Omega_1 \cup \Omega_2$, $\Omega_1$, and $\Omega_2$ while keeping the inner $y$-integral over the ambient domain.
- **Formalization note**: In Theorem 2.1 of Du–Gunzburger–Lehoucq–Zhou, both outer and inner integrals in items 2 and 4 are restricted to the test subdomain(s): item 2 is $\int_\Omega \int_\Omega \psi(x, y)\,dy\,dx = 0$ (zero self-interaction) and item 4 is $\iint_{(\Omega_1 \cup \Omega_2)^2} \psi = \iint_{\Omega_1^2} \psi + \iint_{\Omega_2^2} \psi$. Leaving the inner integral unconfined gives nonzero boundary flux in item 2 for non-equilibrium profiles, while single-integral additivity in item 4 holds by linearity of integration even when $\psi$ is not antisymmetric.
- **Lean formalization & counterexamples** (`PaperLib/Analysis/PDE/NonlocalVectorCalculus.lean`, `ConvectionDiffusion.lean`): `PDE.balanceLaw_tfae`, `effectiveBalanceIntegrand_balanceLaw_tfae`, and `effectiveBalanceIntegrand_balanceLaw_tfae_restrict` prove the four-way equivalence with subdomain-restricted double integrals; `not_balance_item2_of_balance_law` and `balance_item4_holds_while_item1_fails` (along with `asymmetric_effectiveKernel_satisfies_balance_yet_oneSided_fails`) provide continuum counterexamples on $\mathbb{R}$ for the unconfined single-integral displays.

### 5. Symmetry of $\gamma(x, y)$ versus antisymmetry of $\boldsymbol{\mu}(x, y)$ in Section 7 (line 398)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 7, line 398 (`arXiv:1411.1817v1`).
- **Source statement**: States that $\gamma(x, y) = \gamma(y, x)$ is equivalent to $\boldsymbol{\mu}(x, y) = -\boldsymbol{\mu}(y, x)$ via Eq. (14b), which implies $\mathcal{A} = \mathcal{A}^\ast$.
- **Formalization note**: For antisymmetric $\boldsymbol{\alpha}$ and symmetric $\boldsymbol{\Theta}(x, y) = \boldsymbol{\Theta}(y, x)$, $\gamma(x, y) = \gamma(y, x)$ holds if and only if the scalar pairing satisfies $\langle \boldsymbol{\mu}(x, y) + \boldsymbol{\mu}(y, x),\, \boldsymbol{\alpha}(x, y) \rangle = 0$. Antisymmetry $\boldsymbol{\mu}(x, y) = -\boldsymbol{\mu}(y, x)$ is sufficient (and $\gamma$ symmetry implies $\mathcal{A} = \mathcal{A}^\ast$), but in dimension $n \ge 2$ a drift field orthogonal to $\boldsymbol{\alpha}(x, y)$ need not be antisymmetric.
- **Lean formalization & counterexample** (`Kolmogorov.lean`): `effectiveKernel_symm_iff_inner_add_eq_zero`, `effectiveKernel_symm_of_antisym_drift`, `forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm`, and `forwardKolmogorovOp_eq_backwardKolmogorovOp_of_antisym_drift` prove the exact characterization and operator equality, while `not_effectiveKernel_symm_iff_antisym_drift` constructs a smooth finite-range ($\lambda = 1$) counterexample on $\mathbb{R}^2$ with nonnegative symmetric `effectiveKernel` and $\boldsymbol{\mu}(x, y) \ne -\boldsymbol{\mu}(y, x)$ where $\boldsymbol{\alpha}(x, y) \ne \mathbf{0}$.

### 6. Strict mass-decay inequality at $\Omega_d = \emptyset$ in Section 8 (line 462)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 8 ("Exit-time problem"), line 462 (`arXiv:1411.1817v1`).
- **Source statement**: Writes
  $$\frac{d}{dt}\int_\Omega u(x, t)\,dx = -\int_\Omega \int_{\Omega_d} u(x, t)\gamma(x, y)\,dy\,dx < 0$$
  for the volume-constrained exit problem Eq. (17), whose scope explicitly includes the homogeneous Neumann (censored) case $\Omega_d = \emptyset$ (line 437).
- **Formalization note**: For nonnegative $u$ and $\gamma$, the time derivative satisfies $\frac{d}{dt}\int_\Omega u(x, t)\,dx \le 0$ in general and is strictly negative if and only if the outward flux $\int_\Omega \int_{\Omega_d} u(x, t)\gamma(x, y)\,dy\,dx$ is strictly positive; when $\Omega_d = \emptyset$, the integral over $\Omega_d$ vanishes identically so $\frac{d}{dt}\int_\Omega u(x, t)\,dx = 0$.
- **Lean formalization & counterexample** (`ExitTime.lean`): `hasDerivAt_integral_exitDensity_eq_neg_flux`, `deriv_integral_exitDensity_nonpos`, and `deriv_integral_exitDensity_neg` establish the exact flux derivative, nonpositivity, and strict negativity under positive outward flux, while `not_deriv_integral_exitDensity_lt_zero_empty` refutes strict negativity at $\Omega_d = \emptyset$ on $\Omega = (0, 1)$ with a nonnegative symmetric finite-range kernel ($\lambda = 1$).

### 7. Swapped differentials $dy\,dz$ in the exit-time CDF flux formula in Section 8 (line 473)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 8 ("Exit-time problem"), line 473 (`arXiv:1411.1817v1`).
- **Source statement**: Writes
  $$\mathrm{Prob}(T_x \le t) = 1 - \int_\Omega u(y, t)\,dy = \int_0^t \int_\Omega \int_{\Omega_d} u(y, s)\gamma(y, z)\,dy\,dz\,ds,$$
  pairing the inner differential $dy$ with $\Omega_d$ and the outer differential $dz$ with $\Omega$.
- **Formalization note**: Because $u(y, s) = 0$ for $y \in \Omega_d$, integrating $y$ over $\Omega_d$ makes $\int_\Omega \int_{\Omega_d} u(y, s)\gamma(y, z)\,dy\,dz$ identically zero. Integrating the outward flux identity from line 462 over $s \in [0, t]$ yields the differential order $dz\,dy\,ds$ ($y \in \Omega$, $z \in \Omega_d$):
  $$1 - \int_\Omega u(y, t)\,dy = \int_0^t \int_\Omega \int_{\Omega_d} u(y, s)\gamma(y, z)\,dz\,dy\,ds.$$
- **Lean formalization & counterexample** (`ExitTime.lean`): `one_sub_integral_exitDensity_eq_flux` proves the corrected identity, and `not_exitCDF_eq_paper_display_swapped` refutes the swapped-differential display ($1 - e^{-1} \ne 0$ at $t = 1$) on $\Omega = (0, 1)$, $\Omega_d = \Omega_{\mathcal{I}}$ using the exact continuum solution `benchExitDensity`.

### 8. Display typos in the steady-state variational formulation in Section 9 (lines 526, 530, 542, 548)

- **Source location**: `rblehou-bcmg14-paper.tex`, Section 9, lines 526 (Eq. (20)), 530, 542, and 548 (unnumbered `align*` display) (`arXiv:1411.1817v1`).
- **Source statements & formalization notes**:
  1. **Line 526 (Eq. (20))**: For the steady-state problem $\mathcal{A}^\ast u = b$ on $\Omega$ with $u = 0$ on $\Omega_{\mathcal{I}}$ (Eq. (19)), Eq. (20) prints $a(u, v) = \int_\Omega u\,b\,dx$. Multiplying $\mathcal{A}^\ast u = b$ by a test function $v \in V$ ($v = 0$ on $\Omega_{\mathcal{I}}$) and integrating by parts gives $\int_\Omega v\,(\mathcal{A}^\ast u)\,dx = -a(u, v)$, so the weak formulation is $a(u, v) = -\int_\Omega v\,b\,dx$ (with test function $v$ and minus sign; equivalently $-\mathcal{A}^\ast u = b$ corresponds to $a(u, v) = \int_\Omega v\,b\,dx$).
  2. **Line 530**: Expanding $\int_\Omega \mathcal{D}(\boldsymbol{\mu}u)\,v\,dx$ omits the inner-product factor $\cdot\,\boldsymbol{\alpha}(x, y)$, printing $\int_\Omega \int_{\Omega \cup \Omega_{\mathcal{I}}} (\boldsymbol{\mu}(x, y)u(x) + \boldsymbol{\mu}(y, x)u(y))\,v(x)\,dy\,dx$ instead of $\int_\Omega \int_{\Omega \cup \Omega_{\mathcal{I}}} \bigl((\boldsymbol{\mu}(x, y)u(x) + \boldsymbol{\mu}(y, x)u(y)) \cdot \boldsymbol{\alpha}(x, y)\bigr) v(x)\,dy\,dx$.
  3. **Line 542**: Prints the symmetric energy minimization functional as $\min_V \frac{1}{2}a(u, v) - \int_\Omega u\,b\,dx$ rather than the quadratic functional $\min_{v \in V} \bigl(\frac{1}{2}a(v, v) - \ell(v)\bigr)$.
  4. **Line 548 (unnumbered `align*` display)**: Prints the coercivity constant as $\sigma = \inf_{v \in V} \frac{a(v, v)}{(u, v)_V}$ with $(u, v)_V$ in the denominator instead of $(v, v)_V$ over $v \in V \setminus \{0\}$.
- **Lean formalization & counterexamples** (`VariationalAnalysis/BilinearForm.lean`, `VariationalAnalysis.lean`, `VariationalAnalysis/ContinuumWitness.lean`): `nonlocalBilinForm_eq_setIntegral_Omega`, `integral_mul_forwardKolmogorovOp_eq_neg_nonlocalBilinForm`, `existsUnique_variationalSolution_forwardOp_eq`, `isMinOn_nonlocalQuadraticEnergy_iff_variational`, and `isCoercive_iff_pos_coercivityConstant` establish the amended identities, and `not_section9_raw_displays_sound` refutes both the sign mismatch in Eq. (20) ($a(u, u) = 1 \ne -1 = \int_\Omega u(-1)\,dx$ for $u = w_1$ solving $\mathcal{A}^\ast u = -1$ on $\Omega = (0, 1)$) and the $(u, v)_V$ denominator typo in the unnumbered Rayleigh-quotient display at line 548 at the nonzero element $v = 2u \in V \setminus \{0\}$ ($4/10 \ne 1/5$).

## Source & Attribution

- **Title**: *The exit-time problem for a Markov jump process*
- **Author(s)**: Nathanial Burch, Marta D'Elia, R. B. Lehoucq
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: <https://arxiv.org/abs/1411.1817> (`arXiv:1411.1817v1`; `rblehou-bcmg14-paper.tex`); DOI: <https://doi.org/10.1140/epjst/e2014-02331-7>; *European Physical Journal Special Topics* **223**, 3257–3271 (2014).
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (<https://creativecommons.org/licenses/publicdomain/>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see <https://creativecommons.org/licenses/publicdomain/>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-1411.1817.lean` and `Papers/arxiv-1411.1817/**/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:1411.1817v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Sections | Content |
|:--- |:--- |:--- |
| [`Papers/arxiv-1411.1817.lean`](Papers/arxiv_1411_1817/) | §§2–9 | Top-level re-export of all formalized modules |
| [`MasterEquation.lean`](Papers/arxiv_1411_1817/MasterEquation.lean) | §§2–3 | Free-space master operator $\mathcal{L}$, flux form, symmetric reduction to `-TauCeti.PDE.nonlocalOperator`, finite-range kernels, interaction domain $\Omega_{\mathcal{I}}$, Lévy confinement, and confined master operator |
| [`Fluctuations.lean`](Papers/arxiv_1411_1817/Fluctuations.lean) | §§4, 9 | Infinite-activity jump-rate kernels, 1D truncated $\alpha$-stable radial Lévy kernels and Lévy measures, finite- vs. infinite-variation regimes ($\alpha < 1$ vs. $\alpha \ge 1$), compound-Poisson approximations $\nu_\varepsilon$, and $\lambda \to \infty$ convergence of the truncated fractional energy to `MeasureTheory.fractionalDirichletForm` |
| [`ConvectionDiffusion.lean`](Papers/arxiv_1411_1817/ConvectionDiffusion.lean) | §§5–6 | Euclidean nonlocal vector calculus specializations, mollified Dirac-delta local limits, divergence/adjoint/Green identities, nonlocal Fick's laws, convection-diffusion operator $\mathcal{L}_{\mathrm{CD}}$, effective jump-rate kernel $\gamma_{\mathrm{eff}}$, mass conservation, and the four-way nonlocal balance-law equivalence |
| [`Kolmogorov.lean`](Papers/arxiv_1411_1817/Kolmogorov.lean) | §7 | Forward and backward Kolmogorov operators $\mathcal{A}^\ast$ and $\mathcal{A}$, weak adjointness, equivalence with $\mathcal{L}_{\mathrm{CD}}$ and $\mathcal{L}_{\mathrm{CD}}^\ast$, and symmetry characterizations |
| [`ExitTime/Basic.lean`](Papers/arxiv_1411_1817/ExitTime/Basic.lean) | §8 | Generalized exit time $T$, domain monotonicity, boundary avoidance and interaction-domain exits for pure-jump paths (`cpJumpProcess`), backward master operator, and volume-constrained exit PDE predicates |
| [`ExitTime.lean`](Papers/arxiv_1411_1817/ExitTime.lean) | §8 | Mass dissipation, exit-time CDF flux formula, exit-time moments $w_k$, Dynkin/backward moment hierarchy, total mean exit time, and an exact continuum witness on $\Omega = (0, 1)$ |
| [`VariationalAnalysis/Basic.lean`](Papers/arxiv_1411_1817/VariationalAnalysis/Basic.lean) | §9 | Nonlocal energy Hilbert space $V$, completeness, $L^2(\Omega)$ restriction bound, and $V \cong L^2(\Omega)$ identification for square-integrable degree kernels |
| [`VariationalAnalysis/Sobolev.lean`](Papers/arxiv_1411_1817/VariationalAnalysis/Sobolev.lean) | §9 | Fractional Sobolev $W_0^{s,2}(\Omega)$ identification and norm equivalence for singular fractional kernels |
| [`VariationalAnalysis/BilinearForm.lean`](Papers/arxiv_1411_1817/VariationalAnalysis/BilinearForm.lean) | §9 | Nonlocal bilinear form $a(u, v)$, Dirichlet-form bridge for symmetric effective kernels, and weak PDE duality with $\mathcal{A}^\ast$ and $\mathcal{A}$ |
| [`VariationalAnalysis/ContinuumWitness.lean`](Papers/arxiv_1411_1817/VariationalAnalysis/ContinuumWitness.lean) | §9 | Concrete continuum coercive benchmark witness on $\Omega = (0, 1)$ with exact coercivity constant $\sigma = 1/5$ and Section 9 formalization counterexamples |
| [`VariationalAnalysis.lean`](Papers/arxiv_1411_1817/VariationalAnalysis.lean) | §9 | Right-hand side functional $\ell_b$, Lax–Milgram well-posedness and continuous-dependence energy bounds, quadratic energy minimization, Rayleigh-quotient coercivity $\sigma$, exponential survival decay, and finite exit-time moments |

### Shared Library Extraction (`PaperLib/`)

- [`PaperLib/Analysis/PDE/NonlocalVectorCalculus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/NonlocalVectorCalculus.lean): general, universe-polymorphic nonlocal gradient `PDE.nonlocalGrad`, nonlocal divergence `PDE.nonlocalDiv`, restricted nonlocal divergence `PDE.nonlocalDivOn`, and the four-way nonlocal balance-law equivalence `PDE.balanceLaw_tfae` on arbitrary measure spaces and real inner product spaces.
