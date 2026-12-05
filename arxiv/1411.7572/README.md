# A Posteriori Error Estimates for Leap-Frog and Cosine Methods for Second Order Evolution Problems

Lean 4 formalization of **Emmanuil H. Georgoulis, Omar Lakkis, Charalambos G. Makridakis, and Juha M. Virtanen**, *"A posteriori error estimates for leap-frog and cosine methods for second order evolution problems"*, [`arXiv:1411.7572v1`](https://arxiv.org/abs/1411.7572) (published in *SIAM Journal on Numerical Analysis*, 54(1), 2016, pp. 120–136, DOI [`10.1137/140996318`](https://doi.org/10.1137/140996318)).

All declarations live in `namespace Papers.arxiv_1411_7572` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- [`Papers/arxiv-1411.7572.lean`](Papers/arxiv_1411_7572/) — Umbrella module re-exporting all submodules.
- [`Papers/arxiv-1411.7572/OperatorAndGrid.lean`](Papers/arxiv_1411_7572/OperatorAndGrid.lean) — Densely defined symmetric positive-definite operators `A : D(A) → H` and `A^{1/2} : D(A^{1/2}) → H` (`SelfAdjointPosDefOperator`), energy inner product `⟪⟪·, ·⟫⟫` and norm `|||·|||` (`energyInner`, `energyNorm`), Cauchy–Schwarz and triangle inequalities, uniform and staggered time meshes (`gridNode`), discrete differences (`fwdDiff`, `secondDiff`), piecewise linear and piecewise constant midpoint interpolants (`pwLinear`, `pwConstLeft`, `pwConstMid`), and exact midpoint quadrature (`intervalIntegral_affine_midpoint`).
- [`Papers/arxiv-1411.7572/Reformulation.lean`](Papers/arxiv_1411_7572/Reformulation.lean) — Continuous wave problem `u'' + A u = f` (`IsWaveSolution`, Section 1, Eq. (1.1)), staggered interpolants `I₀`, `I₀Tilde`, `U₁`, `V₁`, two-step leap-frog scheme (`IsLeapFrogSeq`, Eqs. (1.2)–(1.4)) and its staggered two-grid, staggered midpoint, and continuous perturbation reformulations (Section 2.1, Eqs. (2.3)–(2.8)), rational cosine approximations (`cosineRational`, `cosineRational_approx`, Eq. (1.6)), and staggered reformulations for Cosine Formulations 1 and 2 (Sections 2.2–2.3, Eqs. (2.12)–(2.15) and (2.18)–(2.20)).
- [`Papers/arxiv-1411.7572/Reconstructions.lean`](Papers/arxiv_1411_7572/Reconstructions.lean) — Unified staggered midpoint system (`IsStaggeredMidpointScheme`, Section 3, Eq. (3.1)), piecewise linear source interpolant `\tilde{I}_1 f` (`tildeI1`, `exists_midpointSourceNodes`), and globally continuous piecewise quadratic reconstructions `\hat{V}` (`vHat`) and `\hat{U}` (`uHatDom`, `uHat`) with nodal interpolation, derivative, and integral representations (Section 3.1).
- [`Papers/arxiv-1411.7572/APosterioriBound.lean`](Papers/arxiv_1411_7572/APosterioriBound.lean) — Reconstruction errors `\hat{e}_U = u - \hat{U}` (`uHatErr`) and `\hat{e}_V = u' - \hat{V}` (`vHatErr`), residuals `\mathcal{R}_1`, `\mathcal{R}_2`, `\mathcal{R}_f` (`residualR1`, `residualR2Sqrt`, `residualRf`, Eq. (3.3)), error differential system (Eq. (3.2)), energy differentiation identity, **Theorem 3.1 (`main_a_posteriori_estimate`)**, triangle-inequality corollary for `(u - U, u' - V)` (`direct_approximation_error_bound`), and non-vacuous scalar wave instantiations (`nonVacuous_scalar_wave_example` and companion `IsWaveSolution` witness, Section 3.2).
- [`Papers/arxiv-1411.7572/NumericsAndExamples.lean`](Papers/arxiv_1411_7572/NumericsAndExamples.lean) — Fully discrete leap-frog updates (`IsLeapFrogSeq.fully_discrete_step`, `IsLeapFrogSeq.corrected_initial_step`, `IsLeapFrogSeq.velocity_step`, Eqs. (4.5)–(4.7)), error fields `e_R` and `e_L` (`reconErrorField`, `linearErrorField`), estimator `\eta_1` (`estimatorEta1`, `sup_reconError_le_estimatorEta1`, Eq. (4.8)), 2D wave eigenmode solutions on `(0, 1)^2` for Examples 1–3 (`waveMode2D`, `waveMode2D_solves_pde`, `example1Sol`–`example3Sol`, Eqs. (4.9)–(4.12)), CFL condition (`SatisfiesCFL`, Eq. (4.13)), reconstructed energy (`reconstructedEnergy`, Eq. (4.14)), `EOC` (`expOrderOfConv`, `expOrderOfConv_power_law`, Eq. (4.15)), `IEI` (`invEffectivityIndex`, `invEffectivityIndex_recon_le_one`, Eq. (4.16)), and counterexamples for `## Formalization Notes` (Section 4).

## Scope

- All theoretical definitions, reformulations, reconstructions, error identities, and a posteriori energy bounds in Sections 1–3 of `arXiv:1411.7572v1` are formalized and proved under standard Lean axioms.
- In Section 4, the formalization covers the fully discrete time-stepping equations, the analytical 2D wave eigenmode solutions for Examples 1–3, the CFL condition, and the definitions and reliability/scaling properties of `\eta_1`, `EOC`, and `IEI`; external C++/FEniCS/PETSc floating-point simulation runs and plots are outside the formal scope.

## Formalization Notes

During formalization of `arXiv:1411.7572v1` (`Georgoulis_Lakkis_Makridakis-leapfrog-arXiv-v1-141127.tex`), the following typographical discrepancies and explicit unbounded-operator regularity hypotheses were clarified:

### 1. Double-counted filtered-source difference in Cosine Formulations 1 and 2

- **Location**: Section 2.2, Eq. (2.15) (line 644), and Section 2.3, Eq. (2.20) (line 697 of `Georgoulis_Lakkis_Makridakis-leapfrog-arXiv-v1-141127.tex`).
- **Original text**: Both continuous perturbation equations print
  $$V' + \mathcal{A} \tilde{I}_0 U_1 = \tilde{I}_0 \tilde{f} + R_U^{\cos} \quad \text{(Eq. (2.15))}, \qquad V' + \mathcal{A} \tilde{I}_0 U_1 = \tilde{I}_0 \tilde{f} + R_U^{\cos,2} \quad \text{(Eq. (2.20))},$$
  where $\tilde{f}^n = q_1 f^{n+1} - 2 p_1 f^n + q_1 f^{n-1} = f^n + q_1(f^{n+1} - 2 f^n + f^{n-1})$ (using $p_1 = q_1 - \frac{1}{2}$), while $R_U^{\cos, n}$ (line 632) and $R_U^{\cos, 2, n}$ (line 686) already include the term $+ q_1(f^{n+1} - 2 f^n + f^{n-1})$.
- **Clarification**: Keeping $\tilde{I}_0 \tilde{f}$ together with $R_U^{\cos}$ (or $R_U^{\cos, 2}$) double-counts $q_1(f^{n+1} - 2 f^n + f^{n-1})$ whenever $q_1 \neq 0$ and $f^{n+1} - 2 f^n + f^{n-1} \neq 0$ (for example, with $f(t) = t^2$, $k = 1$, $q_1 = \frac{1}{2}$, $p_1 = 0$, $U \equiv 0$, $n = 0$, $\tilde{f}^0 + R_U^{\cos, 0} = 2 \neq 1 = f^0 + R_U^{\cos, 0}$). In Section 3, Eq. (3.1) uses $\tilde{I}_0 (f + \rho_U)$ with the unfiltered source $f$, matching the single-counted identity.
- **Formalization**: `IsCosineSeq.formulation1_continuous_perturbation` and `IsCosineSeq.formulation2_continuous_perturbation` in [`Reformulation.lean`](Papers/arxiv_1411_7572/Reformulation.lean) (and the bridges `formulation1_toStaggeredMidpointScheme` / `formulation2_toStaggeredMidpointScheme` in [`Reconstructions.lean`](Papers/arxiv_1411_7572/Reconstructions.lean)) use `I₀Tilde k f + R_U`, matching Eq. (3.1). In addition, `IsCosineSeq.step` indexes $0 \le n \le N$ so that both the initial step ($n = 0$) and Remark 3.2's extra step ($n = N$, needed for $U^{N+1}$) are covered uniformly.

### 2. Explicit unbounded-operator domain and regularity hypotheses

- **Location**: Section 1 (Eqs. (1.1)–(1.4)), Section 2.3 (Eqs. (2.16)–(2.20)), and Section 3.2 (Theorem 3.1 and its corollary, lines 768–816).
- **Clarification**: The paper treats $\mathcal{A}$ as a densely defined self-adjoint positive-definite operator on $D(\mathcal{A}) \subset H$ and performs formal operator-domain manipulations and energy differentiation in $D(\mathcal{A}^{1/2}) \times H$ without listing separate domain-closure conditions for each intermediate expression. In the unbounded-operator Lean formalization, these regularity conditions are stated explicitly (all hold automatically for any bounded or finite-dimensional discrete operator $\mathcal{A}_h^p$):
  - `IsLeapFrogSeq` requires $v_0 \in D(\mathcal{A})$ so that the ghost displacement $U^{-1} = U^0 - k(2 v_0 - \partial U^1)$ and staggered velocity $V^{-1/2}$ lie in $D(\mathcal{A})$ (matching Section 2.1, line 508).
  - Cosine Formulation 2 (`cos2Vel` and `formulation2_*`) requires `hDom : ∀ m, (A.op (fwdDiff k U m) : H) ∈ A.op.domain` ($\partial U^{m+1} \in D(\mathcal{A}^2)$) so that $V^{n+1/2} = (I + k^2 q_1 \mathcal{A}) \partial U^{n+1} \in D(\mathcal{A})$.
  - Theorem 3.1 (`main_a_posteriori_estimate`) and its corollaries (`direct_approximation_error_bound`, `sup_reconError_le_estimatorEta1`, `invEffectivityIndex_recon_le_one`) include `HasSqrtRegularData A U g ruCell` ($\mathcal{A} U^m, g^m, \rho_U^m \in D(\mathcal{A}^{1/2})$ so $\mathcal{R}_2(t) \in D(\mathcal{A}^{1/2})$), `hSolSqrt` ($v(t) \in D(\mathcal{A}^{1/2})$ and $\frac{d}{dt}(\mathcal{A}^{1/2} u(t)) = \mathcal{A}^{1/2} v(t)$ on $[0, t^N]$ so $\frac{1}{2}\frac{d}{dt}\|\mathcal{A}^{1/2} \hat{e}_U\|^2$ exists), and `hfCont` (continuity of $f$ on $[0, t^N]$ for Bochner integrability).

### 3. Reversed sign in the fully discrete leap-frog initial step

- **Location**: Section 4.1, Eq. (4.6) (line 850 of `Georgoulis_Lakkis_Makridakis-leapfrog-arXiv-v1-141127.tex`).
- **Original text**:
  $$U^1 = U^0 + k V^0 + \frac{k^2}{2}\left(\mathcal{A}_h^p U^0 - \bar{f}^0\right).$$
- **Clarification**: Because the evolution equation is $u_{tt} + \mathcal{A} u = f$, we have $u_{tt}(0) = f(0) - \mathcal{A} u(0)$, so the second-order Taylor expansion $u(k) \approx u(0) + k u_t(0) + \frac{k^2}{2} u_{tt}(0)$ requires $\bar{f}^0 - \mathcal{A}_h^p U^0$ rather than $\mathcal{A}_h^p U^0 - \bar{f}^0$ (matching the semi-discrete initial step Eq. (1.4) in Section 1).
- **Counterexample**: Taking $H = \mathbb{R}$, $\mathcal{A}_h^p = I$, $k = 1$, $U^0 = 1$, $V^0 = 0$, and $\bar{f}^0 = 0$ (where the exact solution is $u(t) = \cos t$ with $u''(0) = -1$), the printed formula gives $U^1 = 1 + 0 + \frac{1}{2}(1 - 0) = \frac{3}{2}$, which violates Eq. (1.4) $(\partial U^1 - V^0)/k + \frac{1}{2}\mathcal{A}_h^p U^0 = \frac{1}{2}\bar{f}^0$ (yielding $1 \neq 0$, and equivalently $\partial^2 U^1 + \mathcal{A}_h^p U^0 = 2 \neq 0$ with the ghost node $U^{-1} = U^1 - 2k V^0 = \frac{3}{2}$). Formalized in [`erratum_initial_step_sign_counterexample`](Papers/arxiv_1411_7572/NumericsAndExamples.lean).
- **Formalization**:
  $$U^1 = U^0 + k V^0 + \frac{k^2}{2}\left(\bar{f}^0 - \mathcal{A}_h^p U^0\right),$$
  which gives $U^1 = \frac{1}{2}$ in the test case and satisfies Eq. (1.4) (`IsLeapFrogSeq.corrected_initial_step` in [`NumericsAndExamples.lean`](Papers/arxiv_1411_7572/NumericsAndExamples.lean)).

### 4. Reversed sign in the piecewise linear error field $e_L$

- **Location**: Section 4.1, line 866 of `Georgoulis_Lakkis_Makridakis-leapfrog-arXiv-v1-141127.tex`.
- **Original text**:
  $$e_R := (\hat{e}_U, \hat{e}_V) \quad \text{and} \quad e_L := e_R + (U - \hat{U}, V - \hat{V}) = (u - U, u_t - V).$$
- **Clarification**: Since $\hat{e}_U = u - \hat{U}$ and $\hat{e}_V = u_t - \hat{V}$, adding $(U - \hat{U}, V - \hat{V})$ produces $(u + U - 2\hat{U}, u_t + V - 2\hat{V})$ rather than $(u - U, u_t - V)$ whenever $\hat{U} \neq U$ or $\hat{V} \neq V$; the intended difference term is $(\hat{U} - U, \hat{V} - V)$.
- **Formalization**: `linearErrorField` in [`NumericsAndExamples.lean`](Papers/arxiv_1411_7572/NumericsAndExamples.lean) defines $e_L(t) := e_R(t) + (\hat{U}(t) - U(t), \hat{V}(t) - V(t))$ and proves `linearErrorField_eq`: $e_L(t) = (u(t) - U(t), v(t) - V(t))$.

### 5. Repeated spatial variable in the 2D exact solution series and reconstructed energy norm

- **Location**: Section 4.2, Eq. (4.9) (line 977) and Eq. (4.14) (line 1026 of `Georgoulis_Lakkis_Makridakis-leapfrog-arXiv-v1-141127.tex`).
- **Original text**: For $\Omega := (0, 1)^2$, Eq. (4.9) prints
  $$u(t, x) := \sum_{j, k = 1}^{\infty} \sin(k \pi x) \sin(j \pi x) \left(\alpha_{k,j} \cos(\xi_{k,j} \pi t) + \beta_{k,j} \sin(\xi_{k,j} \pi t)\right),$$
  and Eq. (4.14) prints $E_{\text{reconstruction}} := (\hat{U}, \hat{V})$.
- **Clarification**: In Eq. (4.9), both sine factors repeat the single scalar coordinate $x$ instead of the two spatial coordinates $(x_1, x_2) \in (0, 1)^2$. Interpreting $x \in \mathbb{R}$ literally with $k = j = 1$ gives $w(x) = \sin(\pi x)\sin(\pi x) = \sin^2(\pi x)$, which satisfies $-w''(1/4) = 0 \neq \pi^2 = (1^2 + 1^2)\pi^2 w(1/4)$ and is therefore not an eigenfunction of $-\Delta$ with eigenvalue $(k^2 + j^2)\pi^2$ (formalized in [`erratum_repeated_coord_counterexample`](Papers/arxiv_1411_7572/NumericsAndExamples.lean)). In Eq. (4.14), the squared energy norm symbol around $(\hat{U}, \hat{V})$ is omitted in print.
- **Formalization**: `waveMode2D` and `waveMode2D_solves_pde` in [`NumericsAndExamples.lean`](Papers/arxiv_1411_7572/NumericsAndExamples.lean) use the 2D Dirichlet Laplace eigenfunction $\sin(k \pi x_1)\sin(j \pi x_2)$ on $(0, 1)^2$, which satisfies $\partial_{tt} u - c^2 \Delta u = 0$ with homogeneous Dirichlet boundary conditions on $\partial(0, 1)^2$; `reconstructedEnergy` defines $E_{\text{reconstruction}}(t) := |||(\hat{U}(t), \hat{V}(t))|||^2$.

## Source & Attribution

- **Title**: *A posteriori error estimates for leap-frog and cosine methods for second order evolution problems*
- **Authors / Creators**: Emmanuil H. Georgoulis, Omar Lakkis, Charalambos G. Makridakis, Juha M. Virtanen
- **Copyright**: Copyright © 2014 Emmanuil H. Georgoulis, Omar Lakkis, Charalambos G. Makridakis, Juha M. Virtanen
- **Source & Identifiers**: [`arXiv:1411.7572v1`](https://arxiv.org/abs/1411.7572); published in *SIAM Journal on Numerical Analysis*, 54(1), 2016, pp. 120–136, DOI [`10.1137/140996318`](https://doi.org/10.1137/140996318)
- **License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), <https://creativecommons.org/licenses/by/3.0/> (legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, as set forth in Sections 5–6 of the `CC BY 3.0` legal code (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`arXiv:1411.7572v1`), translating the paper's definitions, lemmas, and theorems into machine-checked Lean 4 proofs.
- **Non-Endorsement Notice**: No endorsement by the original authors or licensors of this adapted formalization is implied.
