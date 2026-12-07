# Formalization of `arXiv:1402.5868` (Handy, Vrinceanu, & Gupta, 2014)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials*
- **Author(s)**: Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta
- **Copyright**: Copyright © 2014 Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.5868 (`arXiv:1402.5868`, formalizing `arXiv:1402.5868v1`, 17 Feb 2014); DOI: https://doi.org/10.1088/1751-8113/47/29/295203; Published in *Journal of Physics A: Mathematical and Theoretical* **47** (2014) 295203
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a formalization in **Lean 4 (`v4.36.0`)** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Carlos R. Handy, Daniel Vrinceanu, and Rahul Gupta's paper *"A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials"* (`arXiv:1402.5868v1`).

### Scope of Formalization

- **Complete symbolic and analytic coverage**: Every formalizable mathematical definition, differential equation equivalence, power-moment recurrence, closed-form Bessel seed moment (`sexticAsymp_moment_zero_besselK`, `sexticAsymp_moment_one_besselI`), Orthogonal Polynomial Projection Quantization (OPPQ-$\Psi$ and OPPQ-$\Phi$) theorem, Bender–Dunne energy-polynomial recurrence, Sturm-interlacing simple-real-root theorem, exact $2 \times 2$ OPPQ determinant polynomial factorization, and configuration-space continuant duality across **Sections 1–8 (`Eqs. (1)–(84)`)** of `arXiv:1402.5868v1` is formalized with zero `sorry`s and no additional axioms.
- **Concrete intended-domain witnesses**: Explicit closed-form quasi-exactly solvable (QES) excited eigenstates and eigenvalues—including states with nodes and nonzero quartic coupling—are proved for both the even and odd parity sectors of the sextic anharmonic oscillator and for the Bender–Dunne radial sextic potential on $(0, \infty)$ in [`Witnesses.lean`](Papers/arxiv_1402_5868/Witnesses.lean).
- **Numerical convergence and structural tables**: Floating-point decimal convergence tables (`Tables 1–6` and `Tables 9–13`) are not re-evaluated as numerical decimal tables; instead, the exact algebraic and analytic theorems underlying them (exponential/Bessel square-summability and decay of OPPQ projections, exact QES root annihilation, and polynomial divisibility $P^{(n_*+1)}(E) \mid D_N(E)$ for all $N \ge n_* + 1$) are proved in full generality, while the structural moment-regime classification tables (`Tables 7–8`, Section 4.2–Section 5) are explicitly formalized in [`SexticFactorization.lean`](Papers/arxiv_1402_5868/SexticFactorization.lean).
- **Statement discrepancies & clarified hypotheses**: Clarified analytic hypotheses for **Section 2.2 `Eq. (13)`** and **Section 2.3 `Eq. (19)`**, the parity discrepancy in the **Section 4.2** odd-parity antiderivative representation (`main.tex` lines 610–615), the higher-moment nonvanishing statements in **Table 7** (`main.tex` line 691) and **Section 7 `Eq. (79)`** (`main.tex` line 1113)—each backed by compiling Lean 4 counterexamples—and minor typographical slips in `arXiv:1402.5868v1` are recorded under [Formalization Notes](#formalization-notes).

---

## Key Formalized Results

1. **General OPPQ Theory (`Sections 2.2–3.1`, `Eqs. (7)–(23)`)**:
   - Orthonormality, three-term recurrences (monic and normalized), Hankel–Hadamard positivity, Heine's determinantal representations for orthogonal polynomials and projections, Bessel's inequality / Parseval identity, and determinantal quantization for general moment-equation systems.
   - Exact vanishing of OPPQ projections $\Omega_j = 0$ and OPPQ determinants $D_N(E) = 0$ for all orders $N \ge d + 1$ on QES states $\Psi(x) = x^\gamma P_d(x) \mathcal{A}(x)$, together with recursive moment reconstruction and parity reduction on $\mathbb{R}$.
2. **Sextic Anharmonic Oscillator in $\Psi$-Representation (`Sections 1.1, 2.1, 3.2`, `Eqs. (1)–(6), (24)–(32)` + Bessel seed moments)**:
   - Full-line and parity-reduced $\Psi$-moment recursions ($m_s = 2$ missing-moment structure), asymptotic reference function $\mathcal{A}(x) = \exp\!\big(-\frac{\sqrt{g}}{4}(x^4 + \frac{b}{g}x^2)\big)$, exact closed-form modified Bessel seed moments $m(0) = (e/2)^{1/4} K_{1/4}(1/4)$ and $m(1) = -\frac{\pi}{2}(e/2)^{1/4}(I_{-1/4}(1/4) - 3I_{1/4}(1/4) + I_{3/4}(1/4) - I_{5/4}(1/4))$ for $(g, b, s) = (1, \sqrt{8}, 4)$, half-line parity weights on $(0, \infty)$, `Eq. (31)` projection coefficient expansion, and exact $3 \times 3$ OPPQ-$\Psi$ determinantal quantization for QES states.
3. **Bessis $\Phi$-Representation & Bender–Dunne Polynomials (`Sections 4.1–4.3`, `Eqs. (33)–(47)`)**:
   - Equivalence of the Schrödinger equation for $\Psi$ and the Bessis ODE for $\Phi(x) = \mathcal{A}(x)\Psi(x)$, derivation of the three-term $\nu$-moment equation, and spontaneous decoupling of $v_{\sigma_*}(n_*+1)$ under the QES parameter constraint $m - \frac{b^2}{4g} + \sqrt{g}(4n_* + 3 + 2\sigma_*) = 0$ (`m_s = 0` on $0 \le \rho \le n_*$, `m_s = 1` for $\rho \ge n_* + 2$).
   - Construction of the non-monic energy polynomials $\Lambda_{\sigma}^{(\rho)}(E)$ and $P_{\sigma}^{(n+1)}(E)$ as well as the monic Bender–Dunne orthogonal polynomials $\tilde{P}_{\sigma}^{(\rho)}(E)$, three-term recurrences, and breakdown $\tilde{\gamma}_{n_*+1} = 0$.
   - Both proofs (nodal-count / Stieltjes positivity via EMM and OPPQ polynomial projection) that $v_{\sigma_*}(0) \neq 0$ for every QES state, placing all $n_* + 1$ QES eigenvalues among the roots of $P_{\sigma_*}^{(n_*+1)}(E) = 0$.
   - Repaired Section 4.2 antiderivative theorem showing that for any non-QES parity-$\sigma_*$ state, $\int_{-\infty}^\infty x^p \Phi_{\sigma_*}(x)\,dx = 0$ for all $0 \le p \le 2n_* + 1 + \sigma_*$ and $\Phi_{\sigma_*} = \partial_x^{2n_*+2+\sigma_*}\Upsilon$ for an **even** exponentially decaying $C^{2n_*+2+\sigma_*}$ function $\Upsilon$.
4. **OPPQ-$\Phi$ Quantization & $2 \times 2$ Determinant Factorization (`Sections 5–5.1`, `Tables 7–8`, `Eqs. (48)–(63)`)**:
   - Reduction of non-QES and opposite-parity states to $m_s = 0$ ($1 \times 1$ OPPQ conditions), Approach-I QES projection vanishing, and construction of the two-column tail-moment polynomial matrix for $\rho \ge n_* + 1$.
   - Sturm-interlacing proof that $P_{\sigma_*}^{(n_*+1)}(E)$ has degree $n_* + 1$ and $n_* + 1$ strictly increasing simple real roots, together with the exact polynomial-ring divisibility and factorization $D_N(E) = P_{\sigma_*}^{(n_*+1)}(E) \cdot Q_N(E)$ for all $N \ge n_* + 1$.
5. **Configuration-Space QES Analysis & Continuant Duality (`Section 6`, `Eqs. (64)–(66)`)**:
   - Configuration-space differential operator for $P(x) = \Psi(x)/\mathcal{A}(x)$, three-term series recurrence $c_i(E)$, divisibility $c_{n_*+1}(E) \mid c_i(E)$ for all $i \ge n_* + 1$, eigenstate construction from roots of $c_{n_*+1}(E) = 0$, and reverse-recurrence continuant duality $P_{\sigma_*}^{(n_*+1)}(E) \propto c_{n_*+1}(E)$.
6. **Bender–Dunne Sextic Potential on $(0, \infty)$ (`Section 7`, `Eqs. (67)–(84)`)**:
   - Coupling parameters $b = \frac{1}{4}(4s-1)(4s-3)$, $m = -(4s+4J-2)$, indicial exponent $\gamma = 2s - \frac{1}{2} > -\frac{1}{2}$, Hill power-series recurrence and Sturm simplicity of roots, indicial-stripped ($m_s = 3$) and exponentially-enhanced ($m_s = 1$) moment recursions, Bessis representation with rigorous $\varepsilon \to 0^+$ boundary vanishing, reduced $\xi = x^2$ Gamma-moment weight, QES dichotomy, and exact divisibility of the $2 \times 2$ OPPQ determinant by `bdEnergyPoly γ n₀`.

---

## Module Organization

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`OppqGeneral`](Papers/arxiv_1402_5868/OppqGeneral.lean) | Sections 2.2, 2.3, 3, 3.1 (`Eqs. (7)–(23)`) | `oppqPoly`, `oppq_hankelDet_pos`, `oppq_moment_projection`, `oppq_det_quantization`, `qes_projection_vanishes`, `qes_det_vanishes_for_all_ge` |
| [`SexticPsi`](Papers/arxiv_1402_5868/SexticPsi.lean) | Sections 1.1, 2.1, 3.2 (`Eqs. (1)–(6), (24)–(32)` + Bessel moments) | `sexticPotential`, `IsSexticQesParams`, `IsSexticEigenstate`, `sextic_psi_moment_equation`, `sextic_parity_moment_equation`, `sexticAsymp_moment_zero_besselK`, `sexticAsymp_moment_one_besselI`, `sextic_psi_orthoProjCoeff_eq`, `sextic_psi_qes_oppq_quantization`, `sextic_psi_qes_ground_state_witness` |
| [`SexticBessis`](Papers/arxiv_1402_5868/SexticBessis.lean) | Sections 4.1, 4.2, 4.3 (`Eqs. (33)–(47)`) | `bessisPhi`, `bessisPhi_ode`, `bessis_nu_moment_equation`, `bessisEnergyPoly`, `bessisMonicPoly`, `emm_nonvanishing_seed_of_nodes`, `oppq_nonvanishing_seed_of_qes_form`, `non_qes_bessisPhi_even_antiderivative` |
| [`SexticConfig`](Papers/arxiv_1402_5868/SexticConfig.lean) | Section 6 (`Eqs. (64)–(66)`) | `configFactor`, `configDiffOp`, `sextic_config_ode`, `configSeriesPoly`, `configSeriesPoly_dvd_of_ge`, `isSexticEigenstate_of_configSeriesPoly_root`, `bessis_config_continuant_duality`, `bessis_config_root_iff` |
| [`SexticFactorization`](Papers/arxiv_1402_5868/SexticFactorization.lean) | Sections 5, 5.1 (`Tables 7–8`, `Eqs. (48)–(63)`) | `bessisPhiWeight`, `bessisMomentPolyMatrix`, `bessisEnergyPoly_distinct_roots`, `sextic_two_by_two_factorization`, `sextic_two_by_two_factorization_eq_mul` |
| [`BenderDunneHill`](Papers/arxiv_1402_5868/BenderDunneHill.lean) | Section 7 (`Eqs. (67)–(74)`) | `bdPotential`, `bd_qes_param_iff`, `bdHillCoeff`, `bdHillPoly`, `bdHillCoeff_truncate`, `bd_stripped_moment_eq`, `bd_enhanced_moment_eq`, `bdHillPoly_distinct_roots` |
| [`BenderDunneBessis`](Papers/arxiv_1402_5868/BenderDunneBessis.lean) | Section 7 (`Eqs. (75)–(78)`) | `bd_bessis_ode`, `bd_bessis_boundary_tendsto_zero`, `bd_bessis_moment_eq`, `bdWeight`, `bdWeight_moment_eq_gamma`, `bdWeight_orthogonal`, `bdHillPoly_qes_bessis_ode` |
| [`BenderDunne`](Papers/arxiv_1402_5868/BenderDunne.lean) | Section 7 (`Eqs. (79)–(84)`) | `bdLambda`, `bdEnergyPoly`, `bd_qes_dichotomy`, `bd_qes_root_of_nodal_count`, `bd_qes_root_of_qes_form`, `bdEnergyPoly_eval_eq_zero_iff`, `bd_two_by_two_factorization`, `bd_two_by_two_factorization_eq_mul` |
| [`Witnesses`](Papers/arxiv_1402_5868/Witnesses.lean) | Sections 1.1, 3.2, 4.1, 4.2, 5.1, 6, 7 | `sextic_even_excited_qes_witness`, `sextic_odd_excited_qes_witness`, `bender_dunne_excited_qes_witness`, `section_four_two_odd_parity_counterexample`, `table7_sextic_qes_moment_vanishes_counterexample`, `eq79_bd_qes_moment_vanishes_counterexample` |
| [`MomentProjection.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/MomentProjection/Basic.lean) | Reusable orthonormal projection theory | Orthonormal systems, three-term recurrences, Bessel's inequality, Parseval's identity, QES projection vanishing |
| [`MomentProjection.Hankel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/MomentProjection/Hankel.lean) | Reusable Hankel moment theory | Shifted Hankel matrices, Hankel--Hadamard positivity, Heine determinantal formulas, determinantal projections |
| [`MomentProjection.Quantization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/MomentProjection/Quantization.lean) | Reusable OPPQ matrix theory | $(m_s + 1) \times (m_s + 1)$ OPPQ matrices, QES determinant vanishing, $2 \times 2$ polynomial-ring OPPQ divisibility and factorization |
| [`Calculus.IteratedAntiderivative`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/IteratedAntiderivative.lean) | Reusable antiderivative & parity theory | Iterated improper antiderivatives, exponential decay preservation, parity obstruction law for odd-order derivatives |

## Formalization Notes

This section records clarified analytic hypotheses, mathematical statement discrepancies, and minor typographical slips identified in Carlos R. Handy, Daniel Vrinceanu, and Rahul Gupta, *"A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials"*, `arXiv:1402.5868v1` (`17 Feb 2014`, DOI `10.1088/1751-8113/47/29/295203`), together with compiling Lean 4 counterexamples and repaired theorems.

---

### 1. Section 4.2 (`main.tex` lines 610–615) — Parity of the High-Order Antiderivative $\Upsilon$ in the Odd-Parity Sector ($\sigma_* = 1$)

#### Source Location & Statement

In Section 4.2 (*"The non-QES states of the Same Parity as the QES-State, must have $v_{\sigma_*}(\rho) = 0$, for $0 \leq \rho \leq n_*$: $\Phi_{\sigma_*}^{(\mathrm{Non-QES})}(x) = \partial_x^{2n_*+2+\sigma_*}\Upsilon(x)$"*, `main.tex` lines 610–615 of `arXiv:1402.5868v1`), the text states:

> *"Therefore, the non-QES states of the same parity as the QES states must have $v_{\sigma_*}(0) = 0$, which means all the first $n_*+1$ moments are zero. From a simple Fourier analysis, one concludes that since $\nu(p) = \int dx\, x^p \Phi_{\sigma_*}^{(non-QES)}(x) = 0$, for $0 \leq p \leq 2n_*+\sigma_*$ then $\Phi_{\sigma_*}^{(non-QES)}(x) = \partial_x^{2n_*+2+\sigma_*}\Upsilon(x)$, where $\Upsilon$ has the same parity as $\Phi_{\sigma_*}^{(non-QES)}$."*

#### Statement Discrepancy

1. **Parity of $\Upsilon$ when $\sigma_* = 1$**: Each differentiation $\partial_x$ reverses parity ($\partial_x f(-x) = -(f')(-x)$). Consequently, the $(2n_* + 2 + \sigma_*)$-fold derivative $\partial_x^{2n_*+2+\sigma_*}$ preserves parity when $\sigma_* = 0$ (even derivative order $2n_* + 2$) and **reverses parity** when $\sigma_* = 1$ (odd derivative order $2n_* + 3$). Therefore, for non-QES eigenstates in the odd-parity QES sector ($\sigma_* = 1$), any decaying antiderivative $\Upsilon$ satisfying $\partial_x^{2n_*+3}\Upsilon = \Phi_1^{(\mathrm{non-QES})}$ is necessarily **even** ($\Upsilon(-x) = \Upsilon(x)$)—i.e., of **opposite** parity to $\Phi_1^{(\mathrm{non-QES})}$—and no **odd** $C^{2n_*+3}$ function $\Upsilon$ can satisfy $\partial_x^{2n_*+3}\Upsilon = \Phi_1^{(\mathrm{non-QES})}$ whenever $\Phi_1^{(\mathrm{non-QES})}$ is not identically zero.
2. **Sharp upper moment-order bound**: Because $\Phi_{\sigma_*}$ has definite parity $(-1)^{\sigma_*}$, all opposite-parity power moments $\int_{-\infty}^\infty x^{2\rho + (1 - \sigma_*)} \Phi_{\sigma_*}(x)\,dx$ vanish automatically for all $\rho \ge 0$. Combining these with the vanishing same-parity moments $v_{\sigma_*}(\rho) = \int_{-\infty}^\infty x^{2\rho+\sigma_*} \Phi_{\sigma_*}(x)\,dx = 0$ ($0 \le \rho \le n_*$) implies that $\nu(p) = \int_{-\infty}^\infty x^p \Phi_{\sigma_*}(x)\,dx = 0$ holds for all $0 \le p \le 2n_* + 1 + \sigma_*$ (one degree higher than $2n_* + \sigma_*$), which is precisely the $2n_* + 2 + \sigma_*$ vanishing moments needed for the $(2n_* + 2 + \sigma_*)$-fold integrated tail $\Upsilon$ to decay exponentially at both $\pm\infty$.

#### Compiling Lean 4 Counterexample

In [`Witnesses.lean`](Papers/arxiv_1402_5868/Witnesses.lean) (`Papers.arxiv_1402_5868.section_four_two_odd_parity_counterexample`, building on `not_exists_odd_antiderivative_of_non_qes_odd_state` and `non_qes_bessisPhi_even_antiderivative` in [`SexticBessis.lean`](Papers/arxiv_1402_5868/SexticBessis.lean)), we verify two explicit counterexamples for $n_* = 0$, $\sigma_* = 1$ (differentiation order $2n_* + 2 + \sigma_* = 3$) under standard Lean axioms:

1. **Explicit closed-form Gaussian–Hermite counterexample**:
   For the smooth, exponentially decaying odd function
   $$\Phi(x) = (-8x^3 + 12x) e^{-x^2},$$
   every power moment $\int_{-\infty}^\infty x^p \Phi(x)\,dx = 0$ vanishes for $0 \le p \le 2$, the explicit $C^3$ function $\Upsilon(x) = e^{-x^2}$ satisfies $\partial_x^3 \Upsilon = \Phi$ and is **even** ($\Upsilon(-x) = \Upsilon(x)$), and there exists **no odd** $C^3$ function $\Upsilon_1 : \mathbb{R} \to \mathbb{R}$ satisfying $\partial_x^3 \Upsilon_1 = \Phi$.
2. **Concrete sextic potential counterexample**:
   For the odd-parity QES sextic potential $V(x) = x^6 - 5x^2$ with $(g, b, m) = (1, 0, -5)$ and $(n_*, \sigma_*) = (0, 1)$, the QES parameter constraint `IsSexticQesParams 1 0 (-5) 0 1` holds and the QES energy polynomial is $P_1^{(1)}(E) = E$ (`bessisEnergyPoly 1 0 (-5) 1 1 = Polynomial.X`). For any nontrivial odd eigenstate $\Psi$ of $V$ at energy $E \neq 0$ (all odd excited eigenstates above $E_1^* = 0$), its Bessis transform $\Phi(x) = e^{-x^4/4}\Psi(x)$ satisfies $\int_{-\infty}^\infty x^p \Phi(x)\,dx = 0$ for all $p < 3$, admits a $C^3$ exponentially decaying **even** antiderivative $\Upsilon_2$ with $\partial_x^3 \Upsilon_2 = \Phi$, and admits **no odd** $C^3$ antiderivative $\Upsilon_2$.

#### Repaired Statement

In [`SexticBessis.lean`](Papers/arxiv_1402_5868/SexticBessis.lean) (`Papers.arxiv_1402_5868.non_qes_bessisPhi_even_antiderivative`), for any QES parameters $(g, b, m, n_*, \sigma_*)$ with $g > 0$ (`IsSexticQesParams g b m n_star σ_star`), any parity-$\sigma_*$ eigenstate $\Psi$ (`IsSexticEigenstate g b m E Ψ`) whose energy $E$ is not a root of $P_{\sigma_*}^{(n_*+1)}(E)$ satisfies:
- $\int_{-\infty}^\infty x^p \Phi(x)\,dx = 0$ for all $0 \le p \le 2n_* + 1 + \sigma_*$, and
- there exists a $C^{2n_*+2+\sigma_*}$ exponentially decaying **even** function $\Upsilon : \mathbb{R} \to \mathbb{R}$ ($\Upsilon(-x) = \Upsilon(x)$ for both $\sigma_* = 0$ and $\sigma_* = 1$) such that $\partial_x^{2n_*+2+\sigma_*}\Upsilon = \Phi$.

---

### 2. Table 7 (`main.tex` line 691) and Section 7, `Eq. (79)` (`main.tex` line 1113) — Vanishing Higher QES Moments at $1 \le \rho \le n_*$

#### Source Location & Statement

1. In Section 4.2, `Table 7` (`main.tex` line 691), the last row summarizes the QES-sector moments of a QES eigenstate as $\{v_{\sigma_*}(\rho) \neq 0 \mid \rho \le n_*\}$.
2. In Section 7, `Eq. (79)` (`main.tex` line 1113), the text states $\nu_{\mathrm{QES}}(\rho) \neq 0$, $0 \le \rho \le n_*$, for QES eigenstates of the Bender–Dunne sextic potential.

#### Statement Discrepancy & Compiling Lean 4 Counterexamples

Only the **zeroth** Bessis moment is guaranteed to be nonzero for every QES eigenstate ($v_{\sigma_*}(0) \neq 0$, proved in `emm_nonvanishing_seed_of_nodes` and `oppq_nonvanishing_seed_of_qes_form`, and $\nu_{\mathrm{QES}}(0) \neq 0$, proved in `bd_qes_root_of_nodal_count` and `bd_qes_root_of_qes_form`). Higher moments $1 \le \rho \le n_*$ can vanish—specifically, $\rho = 1$ vanishes whenever $E = 0$ is a QES eigenvalue with $b = 0$ (sextic oscillator) or $b = \frac{3}{4}$ (Bender–Dunne). Two explicit counterexamples are verified under standard Lean axioms in [`Witnesses.lean`](Papers/arxiv_1402_5868/Witnesses.lean):

1. **Sextic oscillator (`table7_sextic_qes_moment_vanishes_counterexample`)**: For $(g, b, m) = (1, 0, -11)$ and $(n_*, \sigma_*) = (2, 0)$ at QES eigenvalue $E = 0$, the even eigenstate $\Psi(x) = (1 - \frac{2}{3}x^4)e^{-x^4/4}$ satisfies $v_0(0) \neq 0$ yet $v_0(1) = 0$.
2. **Bender–Dunne potential (`eq79_bd_qes_moment_vanishes_counterexample`)**: For $s = 1$, $\gamma = \frac{3}{2}$, $b = \frac{3}{4}$, $n_0 = 2$, $J = 3$, $m = -14$ at QES eigenvalue $E = 0$, $\Phi(x) = x^3 e^{-x^4/2}(1 - \frac{1}{3}x^4)$ solves the Bender–Dunne Bessis ODE on $(0, \infty)$ with $\nu(0) = \frac{1}{6} \neq 0$ yet $\nu(1) = 0$.

---

### 3. Clarified Analytic Hypotheses in General OPPQ Theory (`Sections 2.2–2.3`)

1. **Section 2.2, `Eq. (13)` (`main.tex` lines 179–183) — Completeness Hypothesis for Parseval's Equality**:
   The general OPPQ discussion writes the Parseval equality $\int dx\,\frac{\Psi^2(x)}{\mathcal{A}(x)} = \sum_{j=0}^\infty \Omega_j^2 < \infty$ for an arbitrary positive reference weight $\mathcal{A}(x)$ whenever $\int \Psi^2 / \mathcal{A} < \infty$. While square-summability, Bessel's inequality $\sum_{j=0}^\infty \Omega_j^2 \le \int_s \Psi(x)^2 / w(x)\,dx$, and projection decay $\lim_{j\to\infty} \Omega_j = 0$ (`Eq. (14)`) hold unconditionally for any positive weight admitting orthonormal polynomials, equality requires completeness (density) of polynomials in $L^2(s, w)$ (which can fail for Hamburger-indeterminate weights). In [`OppqGeneral.lean`](Papers/arxiv_1402_5868/OppqGeneral.lean), `oppq_bessel_and_decay` proves square-summability, Bessel's inequality, and $\Omega_j \to 0$ unconditionally, and establishes Parseval's equality under the standard sufficient exponential-integrability hypothesis $\exists a > 0,\, e^{a|x|} w(x) \in L^1(s)$ (which holds for all sextic and Bender–Dunne weights in the paper, e.g., `exists_integrable_exp_mul_sexticAsymp`).
2. **Section 2.3, `Eq. (19)` (`main.tex` lines 236–241) — Half-Line Support Hypothesis for Shifted Hankel–Hadamard Positivity ($i = 1$)**:
   `Eq. (19)` states $\Delta_{i, j-1}(m) > 0$ for both $i = 0$ and $i = 1$ without restricting the support of the positive weight $\mathcal{A}$. On the full real line $\mathbb{R}$, any even positive weight (including the paper's symmetric sextic reference weight $\mathcal{A}(x) = e^{-x^4/4}$ at $g = 1, b = 0$) has vanishing odd moments $m(1) = 0$, so the shifted $1 \times 1$ Hankel–Hadamard determinant $\Delta_{1,0}(m) = m(1) = 0$ is not strictly positive. In [`OppqGeneral.lean`](Papers/arxiv_1402_5868/OppqGeneral.lean), `oppq_hankelDet_pos` proves $\Delta_{0, j-1}(m) > 0$ unconditionally for every positive weight admitting monic orthogonal polynomials on $s$, and proves the shifted Stieltjes positivity $\Delta_{1, j-1}(m) > 0$ under the half-line support condition $s \subseteq (0, \infty)$ (which holds for all reduced half-line weights in $\xi = x^2$ used in Sections 3.2, 5, and 7).

---

### 4. Minor Typographical Slips in Intermediate Displayed Equations and Tables (`arXiv:1402.5868v1`)

1. **Section 4.1, `Eq. (37)` (`main.tex` line 538)**:
   In the coefficient of $v_o(\rho)$ for odd-parity moments, the displayed equation prints $(2p + \frac{3}{2})$ instead of $(2\rho + \frac{3}{2})$; [`SexticBessis.lean`](Papers/arxiv_1402_5868/SexticBessis.lean) (`bessis_odd_moment_equation`) uses the exact summation index $\rho$.
2. **Section 4.1, `Eq. (39)` (`main.tex` line 553)**:
   The half-line change-of-variables formula writes $\phi_\sigma(\xi) \equiv \Phi_\sigma(\xi) / (\sqrt{\xi})^{1-\sigma}$ instead of $\Phi_\sigma(\sqrt{\xi}) / (\sqrt{\xi})^{1-\sigma}$ (with $\xi = x^2$); `bessisHalfLinePhi` evaluates $\Phi_\sigma(\sqrt{\xi})$.
3. **Section 5, `Eq. (52)` (`main.tex` line 817)**:
   The displayed non-QES OPPQ condition prints $\Xi_{N;i}^{(N)}$ in place of the parity-indexed basis coefficient $\Xi_{\sigma;i}^{(N)}$; [`SexticFactorization.lean`](Papers/arxiv_1402_5868/SexticFactorization.lean) uses the parity-indexed orthonormal coefficients `bessisOrthonormalCoeff`.
4. **Section 5.1, `Eq. (54)` (`main.tex` line 848)**:
   In the abbreviated definition of $C_1(\rho + 1)$, the displayed equation prints
   $$C_1(\rho+1) = m - \frac{b^2}{4g} + \sqrt{g}(4\rho + 3 + \sigma_*),$$
   omitting the factor of $2$ before $\sigma_*$ (whereas Section 4.1 `Eq. (38)` and Section 4.3 `Eq. (44)` at `main.tex` line 710 print the exact expression $C_{\sigma;1}(m,b,g;\rho+1) = m - \frac{b^2}{4g} + \sqrt{g}(4\rho + 3 + 2\sigma)$ used throughout the three-term recurrence in `Eq. (55)`).
5. **Section 7, `Eq. (69)` (`main.tex` line 1016)**:
   In the configuration-space Hill series recurrence for the Bender–Dunne potential, the numerator of $c_{i+1}(E)$ prints lowercase $-e\,c_i(E)$ instead of the energy variable $-E\,c_i(E)$.
6. **Section 7, `Eq. (74)` prose (`main.tex` lines 1074 and 1081) and derivative asymptotic (`main.tex` line 1100)**:
   Line 1081 writes the basis expansion of $\tilde{\Phi}$ in variable $x$ ($\sum_j \Omega_j \mathcal{O}^{(j)}(x)\mathcal{A}^2(x)$) rather than $\xi = x^2$, and line 1100 writes $\Phi'(\epsilon) = 2\gamma\epsilon^{2\gamma-1} + 2(\gamma+1)O(\epsilon^{2\gamma+1})$ (where the remainder from $\epsilon^{2\gamma} F_t'(\epsilon)$ has leading order $O(\epsilon^{2\gamma+1})$ when $F_t(\epsilon) = 1 + O(\epsilon^2)$); [`BenderDunneBessis.lean`](Papers/arxiv_1402_5868/BenderDunneBessis.lean) formalizes the $\varepsilon \to 0^+$ limit rigorously from $C^2$ regularity of $F_t$ on $[0, \infty)$ with right-derivative $0$ at $0$.
7. **Section 7, `Eqs. (76)–(78)` prose (`main.tex` line 1100)**:
   The inline definition before `Eq. (77)` prints $\nu(p) \equiv \int_0^\infty dx\, x^p \Phi$, whereas `Eqs. (76)–(78)` integrate $x^{2\rho}$, $x^{2\rho+2}$, and $x^{2\rho+4}$ against $\Phi(x)$ (matching the even-power moments $\nu(\rho) = \int_0^\infty x^{2\rho}\Phi(x)\,dx$ in the squared variable $\xi = x^2$); [`BenderDunneBessis.lean`](Papers/arxiv_1402_5868/BenderDunneBessis.lean) (`bd_bessis_moment_eq`) and [`BenderDunne.lean`](Papers/arxiv_1402_5868/BenderDunne.lean) use $\nu(\rho) = \int_0^\infty x^{2\rho}\Phi(x)\,dx$ consistently.
8. **Section 7, `Eq. (84)` (`main.tex` line 1166)**:
   The matrix-vector OPPQ equation writes $u(\ell_c)$ instead of the Bessis moment $\nu(\ell_c)$ (while Eqs. (78)–(83) and line 1165 use $\nu$); [`BenderDunne.lean`](Papers/arxiv_1402_5868/BenderDunne.lean) uses the Bessis moments consistently.
9. **Section 7, `Tables 11–13` headers (`main.tex` lines 1052, 1188, and 1214)**:
   The table subheaders print $b = 3/2$ for parameters $s = 1$, $J = 4$, $n_* = 3$, whereas `Eq. (67)` (`main.tex` line 1003) defines $b = \frac{1}{4}(4s - 1)(4s - 3) = \frac{3}{4}$ at $s = 1$ (and $\gamma = 2s - \frac{1}{2} = \frac{3}{2}$, which satisfies the indicial equation $\gamma^2 - \gamma - b = 0$ with $b = 3/4$); [`BenderDunneHill.lean`](Papers/arxiv_1402_5868/BenderDunneHill.lean) (`bdCouplingB`) and [`Witnesses.lean`](Papers/arxiv_1402_5868/Witnesses.lean) (`bender_dunne_excited_qes_witness`) use the exact `Eq. (67)` value $b = \frac{3}{4}$ at $s = 1$.
