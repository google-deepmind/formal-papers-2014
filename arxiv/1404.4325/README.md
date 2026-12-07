# Spectrum of the Discrete 1D Schrödinger Operator with an Even Potential (`arXiv:1404.4325v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergei B. Rutkevich, *"On the spectrum of the discrete $1d$ Schr\"odinger
operator with an arbitrary even potential"* (`arXiv:1404.4325v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of Sergei B. Rutkevich, *"On the spectrum of the discrete $1d$ Schr\"odinger operator with an
arbitrary even potential"* (`arXiv:1404.4325v1`).

1. **Exponent misprint in the fourth-power trace constraint (Eq. (2.10), line 186)**:
   - *Source statement*: Eq. (2.10) prints the fourth-power trace identity as
     $$\sum_{m=1}^M \mu_m^4 = \mathrm{Tr}(H^{(ev)})^4 = \mathrm{Tr}(-2P + H^{(od)})^4 = -8 b_{M-1} - 24 b_M - 8 b_M^2 + \sum_{m=1}^M \nu_m^4.$$
   - *Discrepancy & counterexample*: Expanding $\mathrm{Tr}((C - P)^4 - (C + P)^4) = -2\,\mathrm{Tr}(4 C^3 P + 4 C P)$ with $C_{M,M} = b_M$ and $(C^3)_{M,M} = b_M^3 + 2 b_M + b_{M-1}$ yields $-8 b_{M-1} - 24 b_M - 8 b_M^3$, so the final potential term is cubic ($-8 b_M^3$) rather than quadratic ($-8 b_M^2$). For every $M \ge 2$ and constant potential $b_j = 2$, the true trace difference is $-128$, whereas the printed formula evaluates to $-96$ (`trace_pow_four_source_typo_counterexample` in [`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean)).
   - *Adjusted formulation*: Proved with $-8 b_{M-1} - 24 b_M - 8 b_M^3$ for all $M \ge 2$ in `trace_evenHalfMatrix_pow_four_eq` ([`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean)).

2. **Omitted chain-length lower bounds in higher-power trace constraints (Eq. (2.10), lines 184–189)**:
   - *Source statement*: Eq. (2.10) lists the trace identities for powers $k = 1, \dots, 5$ uniformly over $M$.
   - *Discrepancy & counterexample*: For $k = 3, 4$, the matrix entry $(C^3)_{M,M} = b_M^3 + 2 b_M + b_{M-1}$ requires $M \ge 2$ (at $M = 1$, $b_{M-1}$ is out of range and $(C^3)_{1,1} = b_1^3$). At $M = 1$ with $b = (0)$, $\mathrm{Tr}((H^{(ev)})^3) - \mathrm{Tr}((H^{(od)})^3) = -2 \ne -8$ (`trace_cube_counterexample_M1` in [`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean)). Similarly, for $k = 5$, $(C^4)_{M,M}$ involves the $M - 2$ site and requires $M \ge 3$; at $M = 2$ with $b = (0, 0)$, $\mathrm{Tr}((H^{(ev)})^5) - \mathrm{Tr}((H^{(od)})^5) = -22 \ne -32$ (`trace_pow_five_counterexample_M2` in [`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean)).
   - *Adjusted formulation*: Proved with exact sharp hypotheses $M \ge 1$ for $k = 1, 2$, $M \ge 2$ for $k = 3, 4$, and $M \ge 3$ for $k = 5$ in `trace_evenHalfMatrix_eq` through `trace_evenHalfMatrix_pow_five_eq` ([`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean)).

3. **Root-index upper bound for the Jost polynomial (Eq. (3.15), line 393)**:
   - *Source statement*: Immediately after writing $\hat{F}(z) = 1 + \sum_{j=1}^{2J-1} c_j(V) z^j = \prod_{n=1}^{2J-1} [1 - z / a_n(V)]$ (Eq. (3.14)), Eq. (3.15) states $|a_n(V)| > 1$ for all $n = 1, \dots, J$.
   - *Discrepancy & counterexample*: When $v_J \ne 0$, the Jost polynomial $\hat{F}(z)$ has degree $2J - 1$ rather than $J$, so there are $2J - 1$ roots $a_n(V)$ outside $|z| \le 1$. For $J = 2$ and $v = (0, 1/4, 0, \dots)$, the potential is admissible and $\hat{F}(z) = 1 + \frac{1}{4} z(z^2 + 1)$ has degree $2J - 1 = 3 > J$ with $3$ complex roots strictly outside the closed unit disk (`isAdmissiblePotential_degreeThreeCounterexample` in [`FiniteQuantization.lean`](Papers/arxiv_1404_4325/FiniteQuantization.lean)).
   - *Adjusted formulation*: Proved for every root in the full complex root multiset of `jostPoly v J` (of cardinality $\deg \hat{F} \le 2J - 1$) in `one_lt_norm_of_mem_roots_jostPoly` ([`ScatteringPhase.lean`](Papers/arxiv_1404_4325/ScatteringPhase.lean)).

4. **Denominator index misprint in the $k$-integral of Eq. (4.26) (line 588)**:
   - *Source statement*: Eq. (4.26) prints
     $$\sum_{m=1}^M S_m^{(0)} = -\frac{1}{2\pi}\int_0^\pi \mathrm{d}k\,\frac{\omega'(k)\,\eta(k)}{4 - \omega(k_{2m})} - \frac{1}{\pi}\sum_{m=1}^M I[\omega(k_{2m})] + O(M^{-1}),$$
     and states that the first term on the right-hand side equals $I(4)/(2\pi)$.
   - *Discrepancy & counterexample*: In the $k$-integral, the denominator is printed as $4 - \omega(k_{2m})$ (carrying the unquantified summation index $k_{2m}$) instead of $4 - \omega(k)$. Evaluated at $m = M$ on the admissible potential `singleSitePotential (3 / 10)` ($J = 1$), the misprinted expression $-\frac{1}{2\pi}\int_0^\pi \frac{\omega'(k)\eta(k)}{4 - \omega(k_{2M})}\,\mathrm{d}k$ diverges to $+\infty$ as $M \to \infty$ (and therefore differs from $I(4)/(2\pi)$ for sufficiently large $M$, hence for some $M \ge 1$), whereas replacing $4 - \omega(k_{2m})$ by $4 - \omega(k)$ gives $I(4)/(2\pi)$ (`sma_misprinted_denominator_counterexample` in [`JostConstraintAndCoulomb.lean`](Papers/arxiv_1404_4325/JostConstraintAndCoulomb.lean)).
   - *Adjusted formulation*: Proved with the exact integrand $\frac{\omega'(k)\eta(k)}{4 - \omega(k)}$ (and its equivalent value $I(4)/(2\pi)$) in `abs_sum_leadQuotient_endpoints_sub_le` ([`LargeMAsymptotics.lean`](Papers/arxiv_1404_4325/LargeMAsymptotics.lean)).

5. **Continuum charge support interval misprint after Eq. (4.30) (line 630)**:
   - *Source statement*: The prose following Eq. (4.30) describes $\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$ as a continuous charge distribution located on $(0, \lambda)$.
   - *Discrepancy & counterexample*: The integration interval in Eq. (4.30) is $(0, 4)$, not $(0, \lambda)$ (which reuses the dummy integration variable $\lambda$ as the upper endpoint). On `singleSitePotential (3 / 10)` ($J = 1$), integrating $\rho(\lambda')$ over $(0, 2)$ ($\lambda = 2 \in (0, 4)$) gives $\frac{2}{\pi}\eta(\pi/2) < 0$, violating total charge neutrality, whereas on $(0, 4)$ the total charge vanishes (`coulomb_continuum_energy_support_interval_counterexample` in [`JostConstraintAndCoulomb.lean`](Papers/arxiv_1404_4325/JostConstraintAndCoulomb.lean)).
   - *Adjusted formulation*: Charge neutrality and the continuum Coulomb energy identity Eq. (4.30) are proved on $(0, 4)$ in `coulomb_continuum_charge_neutrality` ([`CoulombLogKernel.lean`](Papers/arxiv_1404_4325/CoulombLogKernel.lean)) and `coulomb_continuum_energy_eq` ([`JostConstraintAndCoulomb.lean`](Papers/arxiv_1404_4325/JostConstraintAndCoulomb.lean)).

## Source & Attribution

- **Title**: *On the spectrum of the discrete $1d$ Schr\"odinger operator with an arbitrary even potential*
- **Author(s)**: Sergei B. Rutkevich
- **Copyright**: Copyright © 2014 Sergei B. Rutkevich (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.4325 (`arXiv:1404.4325v1`); arXiv math-ph (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algebraic identities, spectral interlacing properties,
trace-power constraints, inverse uniqueness, scattering-theory representations, finite-volume
quantization asymptotics, Cauchy principal-value Hilbert transforms, Jost contour constraints, and
continuum Coulomb energy identities in Sections 1–4 and Appendix A of `arXiv:1404.4325v1`:

1. **Finite-chain parity decomposition, interlacing, and eigenvalue product (Sections 1–2 & Appendix A)**:
   - Even/odd half-chain tridiagonal matrices $H^{(ev)}(b)$ and $H^{(od)}(b)$ (Eqs. (2.7)–(2.9)),
     complex spectral disjointness (Lemma 2.1), real Hermitian interlacing
     $\mu_m < \nu_m < \mu_{m+1}$, and full-chain eigenvalue ordering $\lambda_1 < \dots < \lambda_{2M}$.
   - Trace-power identities for $k = 1, \dots, 5$ (Eq. (2.10)) with sharp chain-length bounds
     ($M \ge 2$ for $k = 3, 4$; $M \ge 3$ for $k = 5$), the eliminated degree-4 eigenvalue power-sum
     relation (unnumbered Remark in Section 2, item (2)), and inverse uniqueness of the potential
     from the half-chain spectra (unnumbered Remark in Section 2, item (1)).
   - Universal resultant polynomial $Q_M(b)$ (Eq. (2.12)), Gradshteyn–Ryzhik sine and cosine
     product evaluations (Lemma A.1 / Eq. (A.1) through Eq. (A.9), Eq. (2.15)), Theorem 2.2
     $\prod_{m,n=1}^M (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$ (Eq. (2.11) and Eq. (1.4)), and the
     discrete 2D logarithmic Coulomb energy $-M \ln 2$ (Eq. (2.16)).
2. **Half-line discrete scattering theory (Section 3)**:
   - Half-line discrete Schrödinger operator on $\mathbb{N}$ (Eqs. (3.1)–(3.3)), Wronskian
     invariance (Eq. (3.5)), regular solution $\varphi(j, z)$ (Eq. (3.6)), backward Jost solution
     $f(j, z)$ (Eq. (3.7)), Green's identity $f(0, z) = \hat{F}(z)$ (Eq. (3.11)), and decomposition
     of $\varphi(j, p)$ in terms of $F(p)$ and $f(j, \pm p)$ (Eq. (3.8)).
   - Equivalence between open-unit-disk zeros of $\hat{F}(z)$ and $\ell^2(\mathbb{N})$ bound states
     (Eq. (3.12)), root factorization of $\hat{F}(z)$ of degree $2J - 1$ with $|a_n| > 1$ for
     admissible potentials (Section 3 conditions (1)–(3), Eqs. (3.13)–(3.15)), smooth odd
     $2\pi$-periodic scattering phase $\eta(p)$ and log-amplitude $\sigma(p)$, and spectral phase
     $\delta(\lambda)$ with $\delta(0) = \delta(4) = 0$ (Eq. (3.16)).
3. **Large-$M$ asymptotics, spectral constraints, and continuum Coulomb energy (Section 4)**:
   - Standing-wave quantization $(2M + 1)p_l + 2\eta(p_l) = (2M + 1)k_l$ (Eq. (4.5)) for
     truncated even potentials ($M \ge J$), exact matrix spectra (Eq. (4.4)), and uniform
     $O(M^{-3})$ quantization flow expansion (Eq. (4.6)).
   - Logarithmic dispersion-difference sums $S_m = S_m^{(0)} + S_m^{(1)} + O(M^{-2})$ with
     $\sum_{m=1}^M S_m = 0$ (Eqs. (4.7)–(4.11), Eq. (4.22)), complex-shift Cauchy principal-value
     vanishing (Eq. (4.20)), periodic Euler–Maclaurin quadrature, contour Hilbert-transform
     identities for $I(\Lambda) = \mathcal{P}\!\int_0^4 \frac{\delta(\lambda)}{\lambda - \Lambda}\,\mathrm{d}\lambda$
     and $\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2$
     (Eqs. (4.19), (4.28), (4.12)–(4.29)), and the main spectral integral constraint Eq. (4.1).
   - Equivalence of Eq. (4.1) with the unit-circle Jost contour constraint Eq. (4.2),
     continuum charge neutrality $\int_0^4 \rho(\lambda)\,\mathrm{d}\lambda = 0$ for
     $\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$, the continuum Coulomb energy identity
     Eq. (4.30) ($-\frac{\ln 2}{2}$ for $q_1 = q_2 = -1/2$), and joint non-vacuity and
     bound-state failure witnesses.

## Module Map

- [`Papers/arxiv-1404.4325.lean`](Papers/arxiv_1404_4325/): Root umbrella importing all 21 leaf modules.
- [`Defs.lean`](Papers/arxiv_1404_4325/Defs.lean): Dispersion relations, chain and half-chain matrices, half-line operator, regular/Jost solutions, admissibility, and Cauchy principal value.
- [`FreeProduct.lean`](Papers/arxiv_1404_4325/FreeProduct.lean): Free-chain spectrum, trigonometric product identities (Lemma A.1 / Eqs. (A.1)–(A.9)), and free eigenvalue double product (Eq. (2.15)).
- [`HalfChainParity.lean`](Papers/arxiv_1404_4325/HalfChainParity.lean): Parity block decomposition, rank-one corner projector, and complex spectral disjointness (Lemma 2.1).
- [`HalfChainInterlacing.lean`](Papers/arxiv_1404_4325/HalfChainInterlacing.lean): Real Hermitian spectral interlacing, full-chain eigenvalue ordering, and eigenstate reflection parity.
- [`TraceConstraints.lean`](Papers/arxiv_1404_4325/TraceConstraints.lean): Trace-power identities ($k = 1, \dots, 5$, Eq. (2.10)), eliminated degree-4 eigenvalue constraint (Section 2 Remark (2)), and trace-identity counterexamples.
- [`FiniteIntervalProduct.lean`](Papers/arxiv_1404_4325/FiniteIntervalProduct.lean): Inverse spectral uniqueness (Section 2 Remark (1)), universal resultant polynomial (Eq. (2.12)), Theorem 2.2 (Eq. (2.11) / Eq. (1.4)), and discrete Coulomb energy (Eq. (2.16)).
- [`JostSolution.lean`](Papers/arxiv_1404_4325/JostSolution.lean): Half-line Wronskian, regular and backward Jost solutions, Green's identity, and $\ell^2$ bound states.
- [`ScatteringPhase.lean`](Papers/arxiv_1404_4325/ScatteringPhase.lean): Holomorphic Jost logarithm, outer-disk root bounds (Eq. (3.15)), smooth scattering phase $\eta(p)$ and spectral phase $\delta(\lambda)$ (Eq. (3.16)).
- [`FiniteQuantization.lean`](Papers/arxiv_1404_4325/FiniteQuantization.lean): Standing-wave quantization (Eq. (4.5)), truncated-potential spectrum, domain witnesses, and $J = 2$ root-count counterexample (Eq. (3.15)).
- [`PrincipalValueCauchy.lean`](Papers/arxiv_1404_4325/PrincipalValueCauchy.lean): Dispersion calculus, complex-shift principal-value cancellation (Eq. (4.20)), and symmetric real principal-value bounds.
- [`PhaseFactorization.lean`](Papers/arxiv_1404_4325/PhaseFactorization.lean): Smooth $\omega$-factorization $\eta(q) = \sin q\,\psi(\omega(q))$, dispersion-weighted phase products, and endpoint integrability.
- [`QuantizationFlow.lean`](Papers/arxiv_1404_4325/QuantizationFlow.lean): Jordan difference-quotient bounds, smooth inverse quantization flow, and $O(M^{-3})$ expansion (Eq. (4.6)).
- [`DispersionFlowBounds.lean`](Papers/arxiv_1404_4325/DispersionFlowBounds.lean): Uniform $O(\varepsilon)$ dispersion-shift and $O(\varepsilon^3)$ Taylor remainder bounds.
- [`MomentumExpansion.lean`](Papers/arxiv_1404_4325/MomentumExpansion.lean): Logarithmic sum $S_m$, finite-volume cancellation (Eq. (4.7)), uniform $O(M^{-2})$ expansion, and zero-limit law (Eq. (4.22)).
- [`SpectralCauchyIdentity.lean`](Papers/arxiv_1404_4325/SpectralCauchyIdentity.lean): Principal value $I(\Lambda)$ (Eq. (4.19)), $C^\infty$ periodicity of $I(\omega(k))$, Cauchy identity $I(\omega(k)) = -\pi\sigma(k)$, and mean-zero law (Eq. (4.28)).
- [`SpectralDerivHilbert.lean`](Papers/arxiv_1404_4325/SpectralDerivHilbert.lean): Principal value of $\delta'(\lambda)$, contour Hilbert transform, and reduction to $\int_0^\pi \eta\sigma'$.
- [`DoubleIntegralReduction.lean`](Papers/arxiv_1404_4325/DoubleIntegralReduction.lean): Vanishing of the $\Phi_2$ double integral in Eq. (4.23) and equivalence Eqs. (4.24)–(4.25).
- [`LargeMAsymptotics.lean`](Papers/arxiv_1404_4325/LargeMAsymptotics.lean): Periodic Euler–Maclaurin quadrature, large-$M$ limits Eqs. (4.25) and (4.29), and main spectral constraint Eq. (4.1).
- [`JostConstraint.lean`](Papers/arxiv_1404_4325/JostConstraint.lean): Complex unit-circle Jost contour integral and equivalence between Eq. (4.1) and Eq. (4.2).
- [`CoulombLogKernel.lean`](Papers/arxiv_1404_4325/CoulombLogKernel.lean): Continuum Coulomb charge density $\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$, charge neutrality, and logarithmic potential $2\sigma(k)$.
- [`JostConstraintAndCoulomb.lean`](Papers/arxiv_1404_4325/JostConstraintAndCoulomb.lean): Continuum Coulomb energy identity Eq. (4.30), joint domain witnesses, bound-state failure witness, and Section 4 formalization-note counterexamples.
- `## Formalization Notes`: Statement discrepancies and typographical formalization notes in `arXiv:1404.4325v1` with compiling counterexamples and adjusted formulations.
