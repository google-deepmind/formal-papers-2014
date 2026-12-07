# Stable Coupling of Nonconforming, High-Order Finite Difference Methods (`arXiv:1410.5746v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the summation-by-parts (SBP) projection-operator framework, curvilinear semi-discrete acoustic energy stability theory, nonconforming multiblock interface couplings, and hybrid SBP–discontinuous Galerkin (DG) couplings developed by Jeremy E. Kozdon and Lucas C. Wilcox.

## Formalization Notes

**Paper**: Jeremy E. Kozdon and Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order Finite Difference Methods*, `arXiv:1410.5746v3` (2015-09-28 revision staged in `sbp_projection.tex`; published in *SIAM Journal on Scientific Computing* 38(2), pp. A923–A952, 2016, DOI `10.1137/15M1022823`).

Below we record four typographical discrepancies encountered while formalizing the compiled TeX source `sbp_projection.tex` (`arXiv:1410.5746v3`), together with Lean 4 counterexamples on non-degenerate domain carriers and the corresponding amended statements.

---

### 1. Transposed Physical Coordinate Subscripts in the Outward Unit Normal Formulas

- **Source location (`arXiv:1410.5746v3`)**: `sbp_projection.tex`, Section 3, Eq. (3.8) (lines 633–634), and Appendix A, Eq. (A.3) (lines 2457–2460; note also line 2463 writing `"east" (\xi_1 = -1)` for the west boundary $\xi_1 = -1$).
- **Note**: On a reference block edge $\xi_i = \pm 1$, the source writes
  $$n_1 = \pm \frac{J}{S_J} \frac{\partial \xi_i}{\partial x_2}, \qquad n_2 = \pm \frac{J}{S_J} \frac{\partial \xi_i}{\partial x_1}$$
  (and correspondingly $J \frac{\partial \xi_i}{\partial x_2} = \pm n_1 S_J$, $J \frac{\partial \xi_i}{\partial x_1} = \pm n_2 S_J$ in Appendix A, Eq. (A.3)). Because the outward normal to the level curve $\xi_i(x_1, x_2) = \pm 1$ is parallel to $\nabla \xi_i = (\partial \xi_i / \partial x_1, \partial \xi_i / \partial x_2)$, the physical coordinate subscripts $x_1$ and $x_2$ are transposed. On the identity map $(x_1, x_2) = (\xi_1, \xi_2)$ on $[-1, 1]^2$, the printed formula assigns $(n_1, n_2) = (0, \pm 1)$ instead of $(\pm 1, 0)$ on the west/east faces $\xi_1 = \pm 1$, so the volume boundary terms from $\partial p / \partial x_1$ fail to combine into the normal-velocity edge dissipation of Lemma 3.2.
- **Lean counterexample**: `Papers.arxiv_1410_5746.erratum1_transposedNormal_dissipation_ne` in `Papers/arxiv_1410_5746/AcousticSingleBlock.lean` evaluates the $2 \times 2$ reference trapezoidal SBP block (`refTrapWeights`, `refTrapDiff`, satisfying `isDiagSBPOperator_refTrap`) on $[-1, 1]^2$ with the identity coordinate map ($J = 1 > 0$, $S_J = 1 > 0$), $\rho = \lambda = 1 > 0$, and zero target fluxes, proving that the ODE energy rate under the literal transposed normal formula does not equal $\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$.
- **Formalized statement**: `Papers.arxiv_1410_5746.outwardNormal1` and `Papers.arxiv_1410_5746.outwardNormal2` (`Papers/arxiv_1410_5746/CurvilinearSBPDiscretization.lean`) define $n_1 = \pm \frac{J}{S_J} \frac{\partial \xi_i}{\partial x_1}$ and $n_2 = \pm \frac{J}{S_J} \frac{\partial \xi_i}{\partial x_2}$, satisfying unit-length normalization (`outwardNormal_sq_add_sq`), the boundary metric relations $J \frac{\partial \xi_i}{\partial x_1} = \pm n_1 S_J$ and $J \frac{\partial \xi_i}{\partial x_2} = \pm n_2 S_J$ (`mul_xi_eq_outwardNormal1_mul`, `mul_xi_eq_outwardNormal2_mul`), and Lemma 3.2 (`sbpBlockEnergyRate_eq_sum_edgeDissipation`, `hasDerivAt_sbpBlockEnergy`).

---

### 2. Duplicate Factor of $\lambda$ in the Pressure Edge Penalty Vector

- **Source location (`arXiv:1410.5746v3`)**: `sbp_projection.tex`, Section 3, Eq. (3.19) (lines 787–789), compared with Eq. (3.13) (line 694) and Appendix A (lines 2420 and 2480).
- **Note**: The semi-discrete pressure equation Eq. (3.13) (line 694) already multiplies the lifted pressure penalty by $\lambda$:
  $$\mathbf{J} \frac{\partial \mathbf{p}}{\partial t} + \lambda (\dots) = -\lambda \mathbf{H}^{-1} \boldsymbol{\mathcal{F}}_p.$$
  When Eq. (3.19) (lines 787–789) additionally includes $\lambda$ inside $\boldsymbol{\mathcal{F}}_p^W = \mathbf{H}_2 \mathbf{S}_{JW} \lambda (\mathbf{v}_W^* - \mathbf{v}_W)$, dividing the pressure equation by $\lambda$ in the energy rate $\frac{1}{\lambda} \mathbf{p}^T \mathbf{J} \mathbf{H} \frac{d\mathbf{p}}{dt}$ leaves an uncancelled factor of $\lambda$ on the $(\mathbf{v}_K^* - \mathbf{v}_K)$ term whenever $\lambda \neq 1$. Appendix A (lines 2420 and 2480) confirms the intended scaling by expanding $\mathbf{p}^T \boldsymbol{\mathcal{F}}_p = \sum_K \mathbf{p}_K^T \mathbf{H}_K \mathbf{S}_{JK} (\mathbf{v}_K^* - \mathbf{v}_K)$ without an inner $\lambda$.
- **Lean counterexample**: `Papers.arxiv_1410_5746.erratum2_duplicateLambda_dissipation_ne` in `Papers/arxiv_1410_5746/AcousticSingleBlock.lean` evaluates the $2 \times 2$ reference trapezoidal SBP block on $[-1, 1]^2$ with the identity coordinate map ($J = 1 > 0$, $S_J = 1 > 0$), true outward normals, $\rho = 1 > 0$, $\lambda = 2 > 0$, and upwind exterior fluxes, proving that retaining the extra $\lambda$ factor inside $\boldsymbol{\mathcal{F}}_p^K$ makes the ODE energy rate unequal to $\mathcal{D}_W + \mathcal{D}_E + \mathcal{D}_S + \mathcal{D}_N$.
- **Formalized statement**: `Papers.arxiv_1410_5746.edgePresPenalty` (`Papers/arxiv_1410_5746/CurvilinearSBPDiscretization.lean`) defines $\boldsymbol{\mathcal{F}}_p^K = \mathbf{H}_K \mathbf{S}_{JK} (\mathbf{v}_K^* - \mathbf{v}_K)$, matching Appendix A line 2480 and establishing Lemma 3.2 (`sbpBlockEnergyRate_eq_sum_edgeDissipation`, `hasDerivAt_sbpBlockEnergy`) for all $\rho, \lambda > 0$.

---

### 3. First-Argument vs. Second-Argument Coordinate Halving in the Two-to-One Block Transforms

- **Source location (`arXiv:1410.5746v3`)**: `sbp_projection.tex`, Section 5.2, Eqs. (5.10)–(5.11) (lines 2027–2036), compared with Figure 1 (`sbp_3block.tex`) and Section 4.1, Eq. (4.11) (line 1273).
- **Note**: For the three-block T-intersection benchmark (one block on the left of the curved vertical interface and top/bottom blocks on the right), lines 2028–2035 print
  $$x_i^{(RT)}(\xi_1, \xi_2) = x_i^{(R)}\!\left(\frac{\xi_1 + 1}{2}, \xi_2\right), \qquad x_i^{(RB)}(\xi_1, \xi_2) = x_i^{(R)}\!\left(\frac{\xi_1 - 1}{2}, \xi_2\right).$$
  Halving the first argument $\xi_1$ splits the right domain horizontally in $\xi_1$ rather than vertically in $\xi_2$: at $(\xi_1, \xi_2) = (-1, 0)$, the printed $x_1^{(RT)}(-1, 0) = x_1^{(R)}(0, 0) = 1/2$ does not meet the left block's east face $x_1^{(L)}(1, 0) = 0$, whereas $x_2^{(RT)}(\xi_1, \xi_2) = \xi_2$ spans $[-1, 1]$ on both right blocks instead of $[0, 1]$ and $[-1, 0]$. Applying $(\xi_2 \pm 1)/2$ to the second coordinate $\xi_2$ places the right-top block on $\eta \in [0, 1]$ and the right-bottom block on $\eta \in [-1, 0]$ along the curved east-west interface, matching Figure 1 (`sbp_3block.tex`) and Section 4.1, Eq. (4.11).
- **Lean counterexample**: `Papers.arxiv_1410_5746.rightBlockX1_firstArg_halving_ne_leftBlockX1` in `Papers/arxiv_1410_5746/BenchmarkSpectrum.lean` proves `rightBlockX1 (((-1 : ℝ) + 1) / 2) 0 ≠ leftBlockX1 1 0`.
- **Formalized statement**: `Papers.arxiv_1410_5746.rightTopBlockCoord` and `Papers.arxiv_1410_5746.rightBottomBlockCoord` (`Papers/arxiv_1410_5746/BenchmarkSpectrum.lean`) halve the second coordinate $\xi_2 \mapsto (\xi_2 \pm 1)/2$, establishing exact west-face conformity with the upper and lower halves of `leftBlockCoord 1` (`rightTopBlockCoord_west`, `rightBottomBlockCoord_west`), conforming north-south continuity at $x_2 = 0$ (`rightBottomBlockCoord_north_eq_rightTopBlockCoord_south`), positive Jacobians (`rightTopBlockJacobian_pos`, `rightBottomBlockJacobian_pos`), and $\Delta = 1/2$ scaled surface Jacobians (`xi1SurfaceJacobian_rightTopBlock_west`, `xi1SurfaceJacobian_rightBottomBlock_west`).

---

### 4. Boundary-Interval Factor in the Displayed Appendix B Constraint-Count Formula

- **Source location (`arXiv:1410.5746v3`)**: `sbp_projection.tex`, Appendix B (line 2604 vs. line 2600 and Table 4, lines 2619–2623).
- **Note**: Line 2600 derives $(s + 1) p_b + r p_b (n + 1)$ boundary accuracy constraints (one set for each of the $s + 1$ boundary grid points and each of the $r$ boundary glue intervals), and line 2602 adds $l (n + 1)$ interior symmetry constraints to the $p_i + p_i (n + 1)$ interior accuracy constraints. Line 2604 then prints the sum as
  $$n_c = l (n + 1) + p_i + p_i (n + 1) + (s + 1) p_b + (s + 1) p_b (n + 1),$$
  writing $(s + 1)$ in place of $r$ in the final term. All five rows of Table 4 (`p_i = 2, 4, 6, 8, 10`) evaluate $n_c$ using $r p_b (n + 1)$ (`11, 76, 222, 524, 1020`), whereas the printed $(s + 1) p_b (n + 1)$ term differs whenever $r \neq s + 1$ (every row with $p_i \ge 4$).
- **Lean counterexample**: `Papers.arxiv_1410_5746.appBConstraintCount_lit_ne_table4` in `Papers/arxiv_1410_5746/ProjectionOperators.lean` proves that for the $p_i = 4$ row $(p_i, p_b, l, r, s, n) = (4, 2, 2, 5, 3, 3)$, replacing $r$ by $s + 1$ gives $68 \neq 76$.
- **Formalized statement**: `Papers.arxiv_1410_5746.appBConstraintCount` (`Papers/arxiv_1410_5746/ProjectionOperators.lean`) uses $r p_b (n + 1)$, and `appBCounts_table4` verifies exact agreement with all five rows of Table 4.

## Source & Attribution

- **Title**: *Stable Coupling of Nonconforming, High-Order Finite Difference Methods*
- **Authors**: Jeremy E. Kozdon and Lucas C. Wilcox (Department of Applied Mathematics, Naval Postgraduate School)
- **Source**: https://arxiv.org/abs/1410.5746 (`arXiv:1410.5746v3`, 2015-09-28 revision, staged in `sbp_projection.tex`; published in *SIAM Journal on Scientific Computing*, 38(2), pp. A923–A952, 2016, DOI: `10.1137/15M1022823`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the Creative Commons CC0 1.0 Universal Public Domain Dedication (see `formalization.yaml`; no separate copyright reservation notice appears in `sbp_projection.tex`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal (`CC0 1.0`) — https://creativecommons.org/publicdomain/zero/1.0/ (full legal text: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv_1410_5746.lean`, `Papers/arxiv_1410_5746/*.lean`, and `Papers/arxiv_1410_5746/README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:1410.5746v3`, translating the paper's mathematical definitions, lemmas, theorems, corollaries, analytical benchmarks, and proofs into machine-checked Lean 4 declarations. No endorsement by or affiliation with the original authors or institutions is implied.

## Scope & Foundations

- **Axiomatic foundation**: Proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero megatheorems** and **zero open-conjecture hypotheses**.
- **Reusable upstream foundations**: Built on `Mathlib` and reusable SBP and $L^2$ Gram-matrix infrastructure in `PaperLib/NumericalAnalysis/SummationByParts/Operator.lean` and `PaperLib/NumericalAnalysis/Approximation/LeastSquares.lean`.
- **Formalized vs. empirical content**: Every mathematical definition, lemma, theorem, corollary, analytical standing-wave benchmark solution, curvilinear coordinate transformation, discrete $L^2$ energy-error and convergence-rate formula, semi-discrete complex eigenvalue bound, and Appendix A–B analytical derivation and Table 4 parameter count in the compiled TeX is formalized. In Section 5 and Appendix B, the floating-point fourth-order Runge–Kutta time-stepping error tables and log-log plots (Tables 1–3, Figures 4–7) and the external MATLAB numerical eigenvalue-spacing optimization outputs for $p_i \ge 4$ are empirical computational experiments rather than analytical theorems and lie outside the formal scope.
- **Formalization notes**: Four minor typographical discrepancies in `sbp_projection.tex` (`arXiv:1410.5746v3`) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Overview & Section Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_1410_5746` and are re-exported by [`Papers/arxiv_1410_5746.lean`](Papers/arxiv_1410_5746/):

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| [`ProjectionOperators.lean`](Papers/arxiv_1410_5746/ProjectionOperators.lean) | Section 2 (Definitions 2.1–2.2, Lemma 2.3), Section 4 (Mattsson–Carpenter remark), Section 4.1 (affine glue map), Appendix B (Eqs. (B.1)–(B.3), Table 4) | General SBP operators (`IsSBPOperator`) and continuous/discrete integration by parts; glue Gram matrices (`posDef_glueMassMatrix`); $H$-compatible and $\Delta$-scaled $H$-compatible projection pairs (`IsHCompatibleProjection`, `IsScaledHCompatibleProjection`, `gramMatrix_comp_refFromGlue`); hierarchical glue-space stacking (`isHCompatibleProjection_comp`, `HasProjectionAccuracy.comp`); Mattsson–Carpenter compound consistency (`mattssonCarpenter_consistency`); Appendix B stencils, exact Table 4 counts (`appBCounts_table4`), and a concrete non-idempotent 3-node trapezoidal witness (`isHCompatibleProjection_trap3`, `hasProjectionAccuracy_trap3`, `trap3Pg2f_mul_trap3Pf2g_ne_one`). |
| [`CurvilinearSBPDiscretization.lean`](Papers/arxiv_1410_5746/CurvilinearSBPDiscretization.lean) | Section 3 (curvilinear metrics, tensor-product SBP-SAT semi-discretization) | 2D curvilinear Jacobian and inverse metric relations (`jacobianDet2D`, `invJacobianMatrix2D`, `mul_xi1x1`, `mul_xi1x2`, `mul_xi2x2`, `mul_xi2x1`); surface Jacobian and unit outward normals (`surfaceJacobian_pos`, `outwardNormal_sq_add_sq`); 2D Kronecker SBP norm, derivative, and stiffness operators (`sbpNorm2D`, `sbpDiff1`, `sbpDiff2`, `sbpStiff1`, `sbpStiff2`); Kronecker SAT boundary lifts (`liftedPenalty2D_eq_vecKronecker`) and semi-discrete acoustic ODE right-hand sides (`sbpAcousticVelRHS`, `sbpAcousticPresRHS`). |
| [`AcousticSingleBlock.lean`](Papers/arxiv_1410_5746/AcousticSingleBlock.lean) | Section 3 (Lemma 3.2), Section 3.1 (Lemma 3.3), Section 3.2 (Lemma 3.4), Appendix A | Single-block discrete energy (`sbpBlockEnergy_pos`), multiblock energy (`totalBlockEnergy`, `IsEnergyStable`), single-block energy-rate decomposition (`sbpBlockEnergyRate_eq_sum_edgeDissipation`, `hasDerivAt_sbpBlockEnergy`), exterior zero-pressure boundary dissipation and ODE stability (`sbpEdgeDissipation_exterior_nonpos`, `hasDerivAt_sbpBlockEnergy_exterior_nonpos`), and conforming interface dissipation (`weightedEdgeDissipation_conforming_add`, `sbpEdgeDissipation_conforming_add_nonpos`). |
| [`NonconformingCoupling.lean`](Papers/arxiv_1410_5746/NonconformingCoupling.lean) | Section 4 (Theorem 4.1) & Section 4.1 (Theorem 4.2) | Square-root surface-Jacobian glue projections (`glueProjState`, `scaledGlueProjState`), 1-to-1 and many-to-many nonconforming SAT target states with the $\frac{1}{2}$ projection-error correction (`nonconTargetState`, `nonconFluxP`, `nonconFluxV`, `manyNonconFluxP`, `manyNonconFluxV`), Theorem 4.1 (`sbpEdgeDissipation_nonconforming_add`, `sbpEdgeDissipation_nonconforming_add_nonpos`), coupled two-block 2D curvilinear SBP-SAT ODE stability (`hasDerivAt_twoBlockEnergy_nonconforming_nonpos`), and Theorem 4.2 for arbitrary $N^-$-to-$N^+$ multiblock glue interfaces (`sbpEdgeDissipation_manyToMany_add`, `sbpEdgeDissipation_manyToMany_add_nonpos`). |
| [`DiscontinuousGalerkinCoupling.lean`](Papers/arxiv_1410_5746/DiscontinuousGalerkinCoupling.lean) | Section 4.2 (Lemma 4.3), Section 4.2.1 (Lemmas 4.4–4.5), Section 4.2.2 (Corollary 4.6) | Curvilinear triangular DG cubature mass and metric matrices (`dgMassMatrix`, `dgMetricMatrix`, `posDef_dgMassMatrix`), skew-symmetric DG semi-discretization and Lemma 4.3 (`hasDerivAt_dgElementEnergy`), DG exterior and interior flux Lemmas 4.4–4.5 (`dgEdgeDissipation_exterior_nonpos`, `dgEdgeDissipation_interior_add_nonpos`), SBP-to-DG fluxes and Corollary 4.6 (`sbpDgCoupling_dissipation_add`, `sbpDgCoupling_dissipation_add_nonpos`), hybrid SBP–DG coupled ODE energy stability (`hasDerivAt_hybridSbpDgEnergy_nonpos`), and concrete witnesses on the curved sinusoidal 1-to-1, 2-to-1 T-intersection, and SBP-to-DG interfaces (`sinusoidal_nonconforming_stability_witness`, `sinusoidal_twoToOne_stability_witness`, `sinusoidal_sbpDg_stability_witness`). |
| [`BenchmarkSpectrum.lean`](Papers/arxiv_1410_5746/BenchmarkSpectrum.lean) | Section 5 (analytical IBVP, Sections 5.1–5.3 geometry, error norm, spectrum) | Exact 2D standing-wave solution of the acoustic IBVP on $[-1, 1]^2$ (`benchmarkWave_satisfies_ibvp`); sinusoidal curvilinear 2-block and 3-block T-intersection coordinate maps, Jacobians $\ge 2/5$ (resp. $\ge 1/5$), and non-constant interface surface Jacobians (`leftBlockCoord_east_eq_rightBlockCoord_west`, `interfaceCurveSpeed_nonconst`, `xi1SurfaceJacobian_rightTopBlock_west`, `xi1SurfaceJacobian_rightBottomBlock_west`); discrete acoustic energy error and order-recovery rate (`blockAcousticEnergyErrorSq`, `convergenceRate_rpow`); and complex eigenvalue bounds $\mathrm{Re}(\mu) \le 0$ (`eigenvalue_re_nonpos_of_dissipative`) and $\mathrm{Re}(\mu) = 0$ at $\alpha = 0$ (`eigenvalue_re_eq_zero_of_conservative`). |

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1410_5746'
```
