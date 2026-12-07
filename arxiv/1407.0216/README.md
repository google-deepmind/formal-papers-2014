# On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alp Arslan Kıraç, *"On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems"*, `arXiv:1407.0216v1` ([https://arxiv.org/abs/1407.0216](https://arxiv.org/abs/1407.0216)).

## Formalization Notes

All counterexamples and adjusted formulations below reside in `namespace Papers.arxiv_1407_0216.SturmLiouville` and are verified under standard Lean axioms.

1. **Printed coefficient $q_{2m}$ instead of $q_{-2m}$ in Eq. (25) (`arXiv:1407.0216v1`, Section 2, `main.tex:296`)**:
   - *Printed statement*: Eq. (25) prints $[\Lambda_{m,j} - a'_1(\lambda_{m,j}) - a'_2(\lambda_{m,j})] v_{m,j} = [q_{2m} + b'_1(\lambda_{m,j}) + b'_2(\lambda_{m,j})] u_{m,j} + R'_2(m)$ with $q_{2m}$ rather than $q_{-2m}$ on the right-hand side (compare Eq. (24) on `main.tex:293` and Eq. (50) on `main.tex:502`).
   - *Counterexample*: [`erratum_m414_counterexample`](Papers/arxiv_1407_0216/Errata.lean) exhibits the mean-zero potential `erratumM414Potential` ($q(x) = x - 1/2 \in L^1([0, 1]; \mathbb{C})$), for which $q_{2m} = i/(4\pi m) \ne -i/(4\pi m) = q_{-2m}$ for every $m \ge 1$, and proves that for all sufficiently large $m$ the printed Eq. (25) identity fails on every normalized periodic eigenpair $(z, \Psi)$ of `periodicHillOperator` near $(2m\pi)^2$.
   - *Adjusted formulation*: [`fourier_iteration_second_neg`](Papers/arxiv_1407_0216/FourierIteration.lean) proves the exact second-order negative-mode relation with $q_{-(2m + \nu)}$ on the right-hand side.

2. **Sign discrepancy in the inner-product exponent of $R'_1(m)$ (`main.tex:308`) and Eq. (27) (`main.tex:311`) (`arXiv:1407.0216v1`, Section 2)**:
   - *Printed statement*: Both $R'_1(m)$ (`main.tex:308`) and Eq. (27) (`main.tex:311`) print $(q\,\Psi_{m,j}, e^{i 2(m + m_1 + m_2)\pi x})$ and $(q\,\Psi_{m,j}, e^{i 2(m + m_1 + m_2 + m_3)\pi x})$ with $+i 2(m + \cdots)\pi x$ instead of $-i 2(m + \cdots)\pi x$ (compare the negative-index Fourier expansion Eq. (13) on `main.tex:233`).
   - *Counterexample*: [`erratum_r1Prime_r2Prime_counterexample`](Papers/arxiv_1407_0216/Errata.lean) constructs, for $q(x) = e^{i 2\pi x}$ (`erratumUpperExpPotential`) and every $m \ge 1$, an explicit normalized periodic eigenpair $(z, \Psi)$ of `periodicHillOperator` with $z = (2m\pi)^2$ and $v = \langle e_{-m,0}, \Psi \rangle = 0$ for which $q_{-2m} = a'_1 = a'_2 = b'_1 = b'_2 = 0$ and the true remainders `r1PrimeRem` and `r2PrimeRem` vanish, whereas the printed remainders `printedR1PrimeRem` and `printedR2PrimeRem` are nonzero, giving a counterexample to printed Eqs. (24) and (25).
   - *Adjusted formulation*: [`r1PrimeRem`](Papers/arxiv_1407_0216/FourierModes.lean), [`r2PrimeRem`](Papers/arxiv_1407_0216/FourierModes.lean), [`fourier_iteration_first_neg`](Papers/arxiv_1407_0216/FourierIteration.lean), and [`fourier_iteration_second_neg`](Papers/arxiv_1407_0216/FourierIteration.lean) use the mode $-(m + \nu) - \sum_r m_r$ and establish the exact recursive identities and $O(\rho(2m + \nu) m^{-1})$ remainder bounds.

3. **Sign discrepancy and omitted $m_1 = -2m$ term in Eq. (33) (`arXiv:1407.0216v1`, Section 3, `main.tex:362, 365`)**:
   - *Printed statement*: Eq. (33) (`main.tex:362, 365`) rewrites the unperturbed sum $\frac{1}{4\pi^2} \sum_{m_1 \ne 0, 2m} \frac{q_{m_1} q_{-m_1}}{m_1(2m - m_1)}$ as $\frac{1}{2\pi^2} \sum_{m_1 > 0,\, m_1 \ne 2m} \frac{q_{m_1} q_{-m_1}}{(2m + m_1)(2m - m_1)} = \int_0^1 (G(x,m) - G_0(m))^2 e^{i 2(4m)\pi x}\,dx$ (up to $O(\Lambda_{m,j}/m^2)$), omitting the $m_1 = -2m$ summand $\frac{q_{-2m} q_{2m}}{-32\pi^2 m^2}$ when pairing $m_1$ with $-m_1$ and printing a `+` sign instead of a `-` sign in front of the integral.
   - *Counterexample*: [`erratum_d3_counterexample`](Papers/arxiv_1407_0216/Errata.lean) proves for $q(x) = 2\cos(2\pi x)$ (`erratumTwoCosPotential`) and every $m \ge 2$ that the true model sum `a1ModelSum q (2 * m)` equals $+1/(2\pi^2(4m^2 - 1))$ while the printed integral `printedD3Integral q m` equals $-1/(2\pi^2(4m^2 - 1))$, and additionally verifies on $q(x) = x - 1/2$ that the omitted $m_1 = -2m$ term equals $-1/(512\pi^4 m^4) \ne 0$.
   - *Adjusted formulation*: [`a1ModelSum_eq_integral_add_negK`](Papers/arxiv_1407_0216/ConvolutionSums.lean) proves the exact algebraic and integral identity `a1ModelSum q K = -(∫ x in Set.Icc 0 1, oscPrimMeanZero q K x ^ 2 * exp (I * 2 * (2 * K) * π * x)) + q_{-K} q_K / (4π^2 (-K)(2K))` for every mean-zero $q \in L^1([0, 1]; \mathbb{C})$ and $K \ge 1$.

## Source & Attribution

- **Title**: *On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems*
- **Author(s)**: Alp Arslan Kirac
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1407.0216 (`arXiv:1407.0216v1`); arXiv math.SP (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

All definitions, intermediate lemmas, spectral localization estimates, completeness and Riesz-basis criteria, and main theorems of `arXiv:1407.0216v1` are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- The Sturm–Liouville (Hill) differential operator $L y = -y'' + q(x) y$ on $L^2([0, 1]; \mathbb{C})$ with periodic ($y(1) = y(0), y'(1) = y'(0)$) and antiperiodic ($y(1) = -y(0), y'(1) = -y'(0)$) boundary conditions is modeled as a genuine unbounded Carathéodory operator `hillOperator q ((-1) ^ ν)` (`ν ∈ {0, 1}`) on $W^{2,1}([0, 1])$-type domains.
- Riesz-basisness is stated directly via `IsRieszBasis ℂ Φ A B` on $L^2([0, 1]; \mathbb{C})$.
- Both the Shkalikov–Veliev Riesz-basis criterion (Theorem 2) and the main periodic and antiperiodic Riesz-basis theorems (Theorem 1, Theorem 3, and Remark 1) are proved under standard Lean axioms.

## Module Map

- [`Papers/arxiv-1407.0216.lean`](Papers/arxiv_1407_0216/): root module re-exporting all 18 paper modules.
- [`Defs.lean`](Papers/arxiv_1407_0216/Defs.lean): ambient Hilbert space `HillSpace` ($L^2([0, 1]; \mathbb{C})$), exponential modes `hillMode`, Hilbert basis `hillModeBasis`, symmetric bilinear pairing `hillBilinear`, oscillatory moduli `oscillatoryModulus` / `periodicRho` / `antiperiodicRho`, two-sided asymptotic equivalence `AsympSim` / `AsympSimOn`, and unbounded Carathéodory operators `hillOperator`.
- [`Oscillatory.lean`](Papers/arxiv_1407_0216/Oscillatory.lean): uniform Riemann–Lebesgue lemma (Lemma 1), decay and $C m^{-1}$ lower bounds for $\rho(m)$ (Eq. (43)), `HasOscillatoryDecayRatio`, and discrete harmonic convolution estimates (Eq. (22)).
- [`ConvolutionSums.lean`](Papers/arxiv_1407_0216/ConvolutionSums.lean): model Fourier convolution series $a_1^{\mathrm{model}}, b_1^{\mathrm{model}}, b_2^{\mathrm{model}}$ and integration-by-parts bounds in terms of $\rho(2m + \nu)$ (Eqs. (33)–(48)).
- [`Resolvent.lean`](Papers/arxiv_1407_0216/Resolvent.lean): Birman–Schwinger operator `birmanSchwingerOp` and Neumann-series resolvent characterization for `hillOperator q ((-1) ^ ν)`.
- [`RieszBasis.lean`](Papers/arxiv_1407_0216/RieszBasis.lean): self-contained Hilbert-space Riesz sequence and Riesz basis predicate `IsRieszBasis` and its continuous linear equivalence characterization.
- [`RieszCalculus.lean`](Papers/arxiv_1407_0216/RieszCalculus.lean): self-contained Dunford–Riesz contour integrals `rieszIntegral`, spectral projections `rieszProjection`, and spectral cycles `IsSpectralCycle` for closed unbounded operators.
- [`RieszDecomposition.lean`](Papers/arxiv_1407_0216/RieszDecomposition.lean): range inclusion `range_rieszProjection_le_domain` and bounded spectral restriction `spectralPartOnRange` on the range of a Riesz projection.
- [`FourierModes.lean`](Papers/arxiv_1407_0216/FourierModes.lean): Fourier Sturm–Liouville eigenvalue identities (Eq. (12)), Veliev–Duman convolution expansion (Eq. (13)), and high-frequency eigenfunction mode decomposition (Eqs. (28)–(29)).
- [`FourierIteration.lean`](Papers/arxiv_1407_0216/FourierIteration.lean): first- and second-order recursive Fourier iterations (Eqs. (16), (17), (24), (25)) and remainder bounds (Eq. (23)).
- [`FourierAsymptotics.lean`](Papers/arxiv_1407_0216/FourierAsymptotics.lean): sharp eigenvalue asymptotics (Lemma 2), second-order iteration bounds (Lemma 3), and the quadratic resonant-mode relation (Eq. (51)).
- [`SpectralCore.lean`](Papers/arxiv_1407_0216/SpectralCore.lean): close idempotent range equivalences, pair and cumulative spectral cycles, and the uniform exterior Birman–Schwinger localization threshold `spectralThreshold`.
- [`SpectralProjections.lean`](Papers/arxiv_1407_0216/SpectralProjections.lean): pair and cumulative Riesz projections and high-frequency $O(m^{-1})$ projection approximation.
- [`Spectral.lean`](Papers/arxiv_1407_0216/Spectral.lean): strong completeness of cumulative Riesz projections `tendsto_cumulativeProjection_apply` and two-dimensional pair spectral operators `pairOperator`.
- [`NormalSystems.lean`](Papers/arxiv_1407_0216/NormalSystems.lean): Bari's theorem for Hilbert bases `exists_isRieszBasis_of_summable_norm_sub_sq`, root functions `IsRootFunction`, Jordan chains `HasJordanChainAt`, normal systems of root functions `IsNormalRootSystem`, and unconditional existence `exists_isNormalRootSystem`.
- [`VelievCore.lean`](Papers/arxiv_1407_0216/VelievCore.lean): high-frequency pair extraction `normalPairVec`, completeness of normal root systems `dense_span_range_of_isNormalRootSystem`, uniform bounds and Riemann–Lebesgue decay for Jordan-chain associated functions, and $2 \times 2$ pair-exchange operators `exists_pair_exchange_cle`.
- [`VelievCriterion.lean`](Papers/arxiv_1407_0216/VelievCriterion.lean): Shkalikov–Veliev Riesz-basis equivalence criterion (Theorem 2).
- [`MainResults.lean`](Papers/arxiv_1407_0216/MainResults.lean): main Riesz-basis theorems for periodic (Theorem 1) and antiperiodic (Theorem 3) boundary value problems and asymptotic simplicity of large eigenvalues (Remark 1).
- [`Errata.lean`](Papers/arxiv_1407_0216/Errata.lean): compiling counterexamples on genuine $L^1([0, 1]; \mathbb{C})$ potentials and Carathéodory Sturm–Liouville domains documenting the three printed algebraic/sign discrepancies in `arXiv:1407.0216v1` (see `## Formalization Notes`).

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_1407_0216.SturmLiouville`.

| Source Item (`main.tex`) | Reference / Lines | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sturm–Liouville operators $L_{q, 1}$, $L_{q, -1}$ | Eqs. (1), (2), (3) (lines 101–113) | `HillSpace`, `IsHillCaratheodoryPair`, `hillOperator`, `periodicHillOperator`, `antiperiodicHillOperator` | `Defs.lean` | Proved | Standard Lean axioms | Carathéodory $W^{2,1}$ graph definition on $L^2([0, 1]; \mathbb{C})$ |
| Normal system of root functions | Lines 159–162 | `IsRootFunction`, `IsPairNormalBasis`, `IsNormalRootSystem`, `exists_isNormalRootSystem` | `NormalSystems.lean` | Proved | Standard Lean axioms | Unconditional existence proved for all $q \in L^1([0, 1])$ |
| Main Theorem (periodic) | Theorem 1 (lines 165–176, 491–533) | `periodic_rieszBasis_iff`, `rieszBasis_iff_asympSim_fourierCoeff` | `MainResults.lean` | Proved | Standard Lean axioms | Exact equivalence with $q_{2m} \sim q_{-2m}$ under $\rho(m)/(m q_{\pm 2m}) \to 0$ |
| Shkalikov–Veliev Criterion | Theorem 2 (lines 207–219) | `veliev_rieszBasis_tfae`, `veliev_rieszBasis_iff` | `VelievCriterion.lean` | Proved | Standard Lean axioms | Three-way equivalence `(i) ↔ (ii) ↔ (iii)` proved via Bari's theorem |
| Fourier Sturm–Liouville & convolution identities | Eqs. (12), (13), (14) (lines 225–241) | `eigenvalueShift_mul_inner_hillMode`, `hasSum_potentialModeInner`, `exists_norm_potentialModeInner_le` | `FourierModes.lean` | Proved | Standard Lean axioms | Includes uniform $3M$ bound for $q \in L^1([0, 1])$ |
| Eigenfunction mode expansion | Eqs. (28), (29) (lines 322–331) | `exists_eigenfunction_mode_decomposition` | `FourierModes.lean` | Proved | Standard Lean axioms | Remainder $O(m^{-1})$ in $L^2$ and $|u|^2 + |v|^2 = 1 + O(m^{-2})$ |
| Uniform oscillatory modulus $\rho(m)$ & Riemann–Lebesgue | Eq. (30), Lemma 1 (lines 333–340) | `oscillatoryModulus`, `periodicRho`, `antiperiodicRho`, `tendstoUniformlyOn_oscillatoryIntegral`, `riemannLebesgue_uniform_unit` | `Defs.lean`, `Oscillatory.lean`, `MainResults.lean` | Proved | Standard Lean axioms | Uniform convergence in $x \in [0, 1]$ as $|n| \to \infty$ |
| Eigenvalue asymptotics $\lambda_{m,j} = (2m\pi)^2 + O(\rho(m))$ | Lemma 2 (lines 343–439) | `exists_norm_eigenvalue_sub_le_oscillatoryModulus`, `eigenvalue_asymptotics_oscillatoryModulus` | `FourierAsymptotics.lean`, `MainResults.lean` | Proved | Standard Lean axioms | Proved for arbitrary $q \in L^1([0, 1])$ (including $q_0 \ne 0$) |
| Second-order Fourier iteration bounds | Lemma 3 (lines 440–489) | `exists_norm_second_order_iteration_le`, `second_order_iteration_oscillatoryModulus` | `FourierAsymptotics.lean`, `MainResults.lean` | Proved | Standard Lean axioms | Bounds $b_2, b'_2 = O(\rho(2m+\nu) m^{-2})$ and $R_2, R'_2 = O(\rho(2m+\nu) m^{-1})$ |
| Quadratic resonant-mode relation | Eqs. (49)–(51) (lines 494–510) | `exists_norm_fourier_quadratic_rel_le` | `FourierAsymptotics.lean` | Proved | Standard Lean axioms | $\|q_{2m+\nu} v^2 - q_{-(2m+\nu)} u^2\| \le C \rho(2m+\nu) / m$ (uses Lemma 3's $O(\rho(m) m^{-1})$ remainder bound on lines 496, 499, 502) |
| Main Theorem (antiperiodic) | Theorem 3 (lines 536–544) | `antiperiodic_rieszBasis_iff` | `MainResults.lean` | Proved | Standard Lean axioms | Exact equivalence with $q_{2m+1} \sim q_{-2m-1}$ under $\rho(m)/(m q_{\pm(2m+1)}) \to 0$ |
| Sufficient conditions & asymptotic simplicity | Remark 1 (lines 545–553) | `periodic_rieszBasis_iff_of_asympSim_rho`, `antiperiodic_rieszBasis_iff_of_asympSim_rho`, `eventually_isSimplePairAt_of_asympSim`, `periodic_eventually_isSimplePairAt`, `antiperiodic_eventually_isSimplePairAt` | `MainResults.lean` | Proved | Standard Lean axioms | Both parts of the concluding remark formalized for $\nu = 0, 1$ |
| Formalization notes counterexamples | Eq. (25), $R'_1$, Eq. (27), Eq. (33) (lines 296, 308, 311, 362, 365) | `erratum_m414_counterexample`, `erratum_r1Prime_r2Prime_counterexample`, `erratum_d3_counterexample` | `Errata.lean` | Proved | Standard Lean axioms | Genuine $L^1([0, 1]; \mathbb{C})$ counterexamples and adjusted formulations (`## Formalization Notes`) |
