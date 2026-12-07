# A Higher-Order Finite-Volume Discretization Method for Poisson's Equation in Cut Cell Geometries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Devendran, D. T. Graves, and H. Johansen, *A higher-order finite-volume
discretization method for Poisson's equation in cut cell geometries* (`arXiv:1411.4283v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all analytical definitions, algebraic identities, variational properties,
conservation laws, truncation-error estimates, convergence-rate norms, and manufactured-solution
identities in Sections 1–3 of `arXiv:1411.4283v1` (`introduction.tex`, `method.tex`, and the
analytical definitions in `tests.tex`), together with concrete non-degenerate 1D, 2D, and curved
embedded-boundary cut-cell instances. Outside scope are the empirical floating-point solver runs
using PETSc/GAMG and SLEPc eigenvalue tables in `tests.tex`, as well as two unproved remarks in
Subsection 2.3 of `method.tex`: the interior regular-cell $O(h^{P-1})$ truncation-error remark
based on stencil symmetry (`method.tex` line 316) and the potential-theory solution-error bounds
cited without proof from Johansen and Colella [9] (`method.tex` lines 326–328).

## Module Map

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2.1 (`method.tex` lines 6–110) | `Papers/arxiv_1411_4283/Defs.lean` | Gradient, divergence, Laplacian, $\nabla \cdot \nabla \phi = \Delta \phi$, regular Cartesian cells and faces, `BoundaryFace`, `CutCellVolume`, Gauss–Green flux-divergence identities, arbitrary-dimension `regularCutCellVolume`, volume/face averages, $\kappa_v, \alpha_f$, and exact moments $m^{\boldsymbol{p}}_v, m^{\boldsymbol{p}}_f, m^{\boldsymbol{p}}_{d,f}$. |
| Section 2.1 & 3.5.1 (`method.tex`, `tests.tex`) | `Papers/arxiv_1411_4283/CurvedCutCell.lean` | Two-dimensional curved embedded-boundary cut-cell family `curvedGraphCutCell2D` bounded below a $C^1$ graph $y = \gamma(x)$, with proved Gauss–Green divergence identity and exact 1D integral volume formula. |
| Section 2 (`method.tex` lines 46–47, 124–128, 160–162, 238) | `Papers/arxiv_1411_4283/Errata.lean` | Counterexamples and sharp amended identities for four Section 2 statement discrepancies (see `## Formalization Notes`). |
| Sections 1, 2.2, 2.4 (`introduction.tex`, `method.tex` lines 112–282, 330–368) | `Papers/arxiv_1411_4283/FluxStencil.lean` | Moment linear system $A c = \Phi$, weighted least-squares coefficients $c = (WA)^\dagger W\Phi$, distance-weighted flux stencil $s = W(A^T W)^\dagger F$, adjoint duality $s \cdot \Phi = F \cdot c$, exact polynomial flux reproduction, $\|W^{-1} s\|_2$ minimization, path radii $R_n \in \{2, 3\}$, decaying weights $W_{ii}$, and discrete flux-divergence conservation. |
| Sections 2.3, 3.3, 3.6 (`method.tex` lines 284–329, `tests.tex` lines 23–53, 530–535) | `Papers/arxiv_1411_4283/Truncation.lean` | Approximate-moment flux truncation bound $O(h^{P+D-2}) + O(h^R)$, $\kappa_v$-weighted Laplacian truncation bound $O(h^{P-2})$ for $R = P + D - 2$, 2D $L_1$ vs. $L_\infty$ norm scaling, discrete error norms, 2D/3D manufactured sine-product solutions, and concrete 1D, 2D, and parabolic cut-cell witnesses. |
| Umbrella re-export | `Papers/arxiv-1411.4283.lean` | Top-level entry point re-exporting all submodules under `Papers.arxiv_1411_4283`. |

## Formalization Notes

The following minor typographical or indexing discrepancies appear in the compiled LaTeX source of
D. Devendran, D. T. Graves, and H. Johansen, *A higher-order finite-volume discretization method
for Poisson's equation in cut cell geometries* (`arXiv:1411.4283v1`). Counterexamples and repaired
statements for the four Section 2 items are formalized in `Papers/arxiv_1411_4283/Errata.lean`.

1. **Upper vs. lower grid-aligned face interval (`method.tex`, lines 46–47)**:
   - *Source text*: $\mathcal{A}_{\boldsymbol{i} + \frac{1}{2}\boldsymbol{e}^d} \equiv [\boldsymbol{i}h, (\boldsymbol{i} + \boldsymbol{u} - \boldsymbol{e}^d)h]$.
   - *Discrepancy & repair*: That interval fixes $x_d = i_d h$, which is the lower $-\frac{1}{2}\boldsymbol{e}^d$ face (`gridLowerFace`), disjoint from $\mathcal{V}_{\boldsymbol{i} + \boldsymbol{e}^d}$ for $h > 0$. The shared $+\frac{1}{2}\boldsymbol{e}^d$ face at $x_d = (i_d + 1)h$ is $[(\boldsymbol{i} + \boldsymbol{e}^d)h, (\boldsymbol{i} + \boldsymbol{u})h]$ (`gridUpperFace`). Formalized in `gridLowerFace_disjoint_add_single_cell` and `gridAlignedFace_discrepancy_and_repair_2D`.

2. **Polynomial center argument and face-flux truncation exponent (`method.tex`, lines 124–128)**:
   - *Source text*: Line 124 writes $\phi(\boldsymbol{x}) = \psi(\boldsymbol{x}_0) + O(|\boldsymbol{x} - \boldsymbol{x}_0|^P)$, and line 127 writes $\int_{\mathcal{A}_f} \nabla \phi \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A} = \sum_{|\boldsymbol{p}| < P} c_{\boldsymbol{p}} \int_{\mathcal{A}_f} \nabla(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}} \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A} + O(h^{P+D-1})$.
   - *Discrepancy & repair*: On line 124 the interpolant is evaluated at $\boldsymbol{x}$ ($\psi(\boldsymbol{x})$, as written on line 297). On line 127 differentiating reduces the Taylor remainder by one power of $h$ before integrating over a $(D-1)$-dimensional face, giving $O(h^{P+D-2})$ (as correctly stated in Subsection 2.3, line 304). Formalized for $D = 2, P = 3$ in `not_exists_const_order_two_approx_coord0`, `not_flux_residual_bigO_pow_four_errataHarmonicCubic2D`, and `abs_flux_residual_le_pow_three_errataHarmonicCubic2D`.

3. **Neumann moment zeroing condition (Section 2.2, Eq. (2.8), `method.tex`, lines 158–162)**:
   - *Source text*: "Here, we set $m^{\boldsymbol{p}-\boldsymbol{e}^d}_{d, f_b} = 0$ if $\boldsymbol{p} \le \boldsymbol{e}^d$ to simplify the notation."
   - *Discrepancy & repair*: When $\boldsymbol{p} = \boldsymbol{e}^d$, $\boldsymbol{p} \le \boldsymbol{e}^d$ holds componentwise, yet $p_d = 1$ and $m^{\boldsymbol{0}}_{d, f_b} = \int_{\mathcal{A}_{f_b}} n_d\,\mathrm{d}\mathcal{A}$ is generally nonzero; conversely, for $\boldsymbol{p} = (2, 0)$ and the second coordinate ($d = 2$ in the 1-based indexing of `method.tex`, corresponding to `d = 1 : Fin 2` in 0-based Lean indexing), $\boldsymbol{p} \not\le \boldsymbol{e}^2$ even though $p_2 = 0$. The exact vanishing condition is coordinatewise $p_d = 0$. Formalized in `printedNeuMomentSum_ne_inv_area_mul_normalFlux` and `repaired_neuMomentSum_eq_inv_area_mul_normalFlux`.

4. **Missing normal-derivative integrand in matrix-vector flux identity (`method.tex`, line 238)**:
   - *Source text*: $\sum_{|\boldsymbol{p}| < P} c_{\boldsymbol{p}} \int_{\mathcal{A}_f} (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}\,\mathrm{d}\mathcal{A} = F^T c$, where $F_{\boldsymbol{p}} = \int_{\mathcal{A}_f} \nabla(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}} \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A}$ (line 233).
   - *Discrepancy & repair*: The left-hand side omits $\nabla(\dots) \cdot \boldsymbol{n}$ inside the face integral; the intended identity is $\sum_{|\boldsymbol{p}| < P} c_{\boldsymbol{p}} \int_{\mathcal{A}_f} \nabla(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}} \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A} = F^T c$. Formalized in `sum_faceMoment_ne_sum_fluxMomentVec_errataConstOneCoeff` and `repaired_sum_gradFlux_eq_sum_fluxMomentVec`.

5. **Additional minor typographical notes (`method.tex` line 313 and `tests.tex` line 51)**:
   - In `method.tex` line 313, dividing line 307 by $h^D$ leaves the remainder printed as $+ O(h^R) + O(h^{P+D-2})$ rather than $+ O(h^{R-D}) + O(h^{P-2})$, whereas line 300 states the intended $O(h^{P-2})$ truncation order for $R = P + D - 2$ (`abs_kappaAvgLaplacian_sub_approxKappaLaplacian_le`).
   - In `tests.tex` line 51, the 2D manufactured solution is printed as $\sin(2\pi(x - \sqrt{2}/2))\sin(2\pi(x - \sqrt{3}/2))$ with $x$ in both factors rather than $x$ and $y$ (`manufacturedSol2D`, matching the 3D formula on `tests.tex` line 533).

## Source & Attribution

- **Title**: *A higher-order finite-volume discretization method for Poisson's equation in cut cell geometries*
- **Author(s)**: D. Devendran, D. T. Graves, H. Johansen
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1411.4283 (`arXiv:1411.4283v1`); arXiv math.NA (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
