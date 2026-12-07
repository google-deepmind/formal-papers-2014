# Cusp Solitons to the Long-Short Waves Equation and the $\bar\partial$-Dressing Method (`arXiv:1406.6749`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation and the $\bar\partial$-dressing method* (`arXiv:1406.6749`, DOI `10.1016/S0034-4877(15)30003-3`), built strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with all declarations in `namespace Papers.arxiv_1406_6749`.

## Source & Attribution

- **Title**: *Cusp solitons to the long-short waves equation and the $\bar\partial$-dressing method*
- **Author(s)**: Junyi Zhu, Yonghui Kuang
- **Copyright**: Copyright © 2014 Junyi Zhu, Yonghui Kuang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.6749 (`arXiv:1406.6749v1`); DOI: https://doi.org/10.1016/S0034-4877(15)30003-3; arXiv math-ph
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **PDEs and Lax structure (Sections 1–3)**: Classical long-short waves (LSW) PDE predicates (`IsLongShortWaveSolutionOn`, `IsLongShortWaveSolution`), three-field coupled system (`IsCoupledLSWSolutionOn`, `IsCoupledLSWSolution`), Hermitian reduction equivalence for $\sigma = \pm 1$, plane-wave dispersion characterization, $3 \times 3$ direct-sum grading (`diagPart`, `semiOffPart`, `cornerPart`), $\mathcal{A}$-symmetry, zero-curvature compatibility (`zeroCurvature_iff_coupledLSW`), and hierarchy identities (`hierarchyU1`, `hierarchyU2`).
- **$\bar\partial$-Dressing & Asymptotic Hierarchy (Sections 2–3)**: Entrywise Wirtinger operator (`matConjWirtinger`), area moment bracket (`matMomentBracket`), Cauchy–Green operator (`matCauchyTransform`), Pompeiu–Vekua inversion, Liouville uniqueness (`liouville_matrix_eq_zero`), spatial and temporal Lax derivations (`dbar_spatial_lax_of_isUnit`, `dbar_temporal_lax_eq_laxTemporalOp`), zero-curvature proof from commuting Lax operators (`laxPair_xt_eq_tx_implies_zeroCurvature`), dressed potential evolution (`dbar_Qt_eq_comm_matMomentBracket_conjWirtinger`), and hierarchy coefficient extraction.
- **Cauchy–Binet Minors & Bordered Determinants (Section 4)**: Principal-minor expansion via `charpolyRev`, Cauchy–Binet submatrix formula, Sherman–Morrison rank-one trace-determinant reduction, bordered Cauchy matrix determinant (`det_borderedCauchySubMatrix`), and exact closed-form soliton minor products (`det_one_add_solitonHtilde_mul_solitonH_eq`, `det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub`, `det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub`).
- **General $N$-Soliton Construction, PDE Verification & Symmetries (Section 4)**: Discrete phase evolution (`solitonPhaseG`, `solitonPhaseH`), algebraic linear systems (`solitonPhiHat_vec_eq_iff`, `solitonPsi12_vec_eq_iff`, `solitonPsi22_vec_eq_iff`), explicit rational wave matrix `solitonPsi` and soliton fields `(solitonU, solitonV, solitonW)`, $\mathcal{A}$- and $\mathcal{B}$-symmetries (`flipMatrix_mul_solitonPsi_mul_flipMatrix`, `solitonPsi_conjTranspose_mul_metricMatrix_mul`), openness and $C^\infty$ smoothness on `solitonRegularLocus` and `lswSolitonRegularLocus`, spatial and temporal Lax verification (`solitonWave_derivX`, `solitonWave_derivT`), coupled PDE verification (`isCoupledLSWSolutionOn_solitonField`), and Hermitian-reduced LSW PDE verification (`isLongShortWaveSolutionOn_soliton`).
- **One- and Two-Soliton Specializations & Discrepancy Repairs (Section 4)**: Closed-form $N = 1$ formulas, global nonvanishing (`oneSoliton_det_ne_zero`), hyperbolic representation (`oneSoliton_hyperbolic_eq`), global $C^\infty$ smoothness (`contDiff_oneSoliton_u`, `contDiff_oneSoliton_v`) and global PDE verification (`oneSoliton_isLongShortWaveSolution`); closed-form $N = 2$ formulas (`twoSolitonT`, `twoSolitonD`, `twoSolitonOmega`, `twoSolitonOmega1`), PDE verification on the nonvanishing locus (`twoSoliton_isLongShortWaveSolutionOn`), and concrete counterexample theorems for all six verified source discrepancies (see [Formalization Notes](#formalization-notes)). Figures 1–4 in `cusp_LSW.tex` are numerical surface plots illustrating the closed-form $N = 1$ and $N = 2$ formulas; Figure 2 parameters are analyzed formally in `erratum_line495_figure2_oneSoliton_smooth_no_singularity`, while no formal assertions are claimed about the numerical mesh plots in Figures 1, 3, or 4.

## Shared Mathematical Libraries

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and results:

- `TauCeti.Analysis.Complex.Wirtinger.{Basic,Holomorphic}`: complex Wirtinger derivative `TauCeti.conjWirtingerDeriv` and holomorphicity characterization.
- `TauCeti.Analysis.Complex.Pompeiu.Basic`: Cauchy–Green operator `TauCeti.cauchyTransform`, Pompeiu inversion, and asymptotic decay.
- `PaperLib.LinearAlgebra.Matrix.{Woodbury,Adjugate}`: `Matrix.det_add_vecMulVec`, `Matrix.det_one_add_mul_comm`, and Cauchy–Binet `Matrix.det_mul_eq_sum_fin_orderEmb`.
- `PaperLib.LinearAlgebra.Charpoly.PrincipalMinor`: `Matrix.principalMinorSum` and `Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum`.
- `PaperLib.LinearAlgebra.Determinant.Cauchy`: `Matrix.cauchySubMatrix` and `Matrix.det_cauchySubMatrix`.

## Module Map

| Module | Summary |
| --- | --- |
| [MatrixSplitting.lean](Papers/arxiv_1406_6749/MatrixSplitting.lean) | LSW and coupled LSW PDE predicates, $3 \times 3$ matrix grading, zero-curvature equivalence, hierarchy algebra, and $\mathcal{B}$-reduction. |
| [CauchyBinetMinors.lean](Papers/arxiv_1406_6749/CauchyBinetMinors.lean) | Principal-minor expansion, Cauchy–Binet splitting, bordered Cauchy determinants, and soliton minor products. |
| [DbarDressing.lean](Papers/arxiv_1406_6749/DbarDressing.lean) | Entrywise $\bar\partial$-dressing, Cauchy–Green moment brackets, Liouville uniqueness, Lax derivation, and hierarchy asymptotics. |
| [NSolitonLinearSystem.lean](Papers/arxiv_1406_6749/NSolitonLinearSystem.lean) | Discrete spectral phases, $N$-soliton algebraic linear system equivalences, determinant ratios, and Hermitian reduction. |
| [OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean) | Explicit $N = 1$ and $N = 2$ closed forms, global $N = 1$ smoothness, and verified counterexamples for source discrepancies. |
| [NSolitonLaxPair.lean](Papers/arxiv_1406_6749/NSolitonLaxPair.lean) | Regularity loci, $C^\infty$ smoothness of `solitonWave` and soliton fields, homogeneous systems, and spatial/temporal Lax equations. |
| [NSolitonPDESolution.lean](Papers/arxiv_1406_6749/NSolitonPDESolution.lean) | End-to-end $N$-soliton coupled and LSW PDE solutions, $N = 1, 2$ PDE specializations, and second $\mathcal{B}$-symmetry. |

## Formalization Notes

The following discrepancies in `cusp_LSW.tex` (`arXiv:1406.6749`) were identified, concretely refuted by counterexamples under standard Lean axioms in [OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean), and repaired in the formalization:

1. **Equation (4.7) (`cusp_LSW.tex:270`, `arXiv:1406.6749`) — Sign error in the scalar equation for $\phi(k_j)$**
   - **Source statement**: Prints $\phi(k_j) = 1 + \sum_{n=1}^N\sum_{m=1}^N \phi(k_n)\left(\frac{g_n}{k_n+l_m}-\frac{g_n}{k_n-l_m}\right)\frac{h_m}{l_m-k_j}$ with a `+` sign.
   - **Repair**: Substituting the discrete rational representation Eq. (4.6) (`cusp_LSW.tex:260-266`) yields a `-` sign instead of `+`, matching the matrix equation $\hat\phi = E - \hat\phi(\tilde{G} - G)H$ in Eq. (4.8) (`cusp_LSW.tex:287`).
   - **Lean verification**: Refuted at $N = 1$ ($k_1 = 1 + \mathrm{i}, \sigma = 1, g_1 = 1$) in `Papers.arxiv_1406_6749.erratum_d7_plus_sign_counterexample` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)); repaired in `solitonPhiHat_vec_eq_iff` ([NSolitonLinearSystem.lean](Papers/arxiv_1406_6749/NSolitonLinearSystem.lean)).

2. **Notation after Eq. (4.16) (`cusp_LSW.tex:376`, `arXiv:1406.6749`) — Misprinted definition of $\tilde{H}$**
   - **Source statement**: Writes $\tilde{H} = (\tilde{G} - G)H$ when introducing the Cauchy–Binet formula Eq. (4.16) (`cusp_LSW.tex:372-375`).
   - **Repair**: Eq. (4.8) (`cusp_LSW.tex:287`) and Eq. (4.16) (`cusp_LSW.tex:373`) require $\tilde{H} = \tilde{G} - G$, whereas $\tilde{M} = (\tilde{G} - G)H$ (`cusp_LSW.tex:301`).
   - **Lean verification**: Refuted at $N = 1$ ($k_1 = 1 + \mathrm{i}, \sigma = 1, g_1 = 1$) in `Papers.arxiv_1406_6749.erratum_line376_Htilde_notation_counterexample` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)); formalized with `solitonHtilde` ($\tilde{H} = \tilde{G} - G$) in [CauchyBinetMinors.lean](Papers/arxiv_1406_6749/CauchyBinetMinors.lean).

3. **Equations (4.17) (`cusp_LSW.tex:384`) and (4.21) (`cusp_LSW.tex:413`, `arXiv:1406.6749`) — Sign errors in Cauchy–Binet prefactors**
   - **Source statement**: Prints prefactors $(-2)^\nu$ in Eq. (4.17) ($\tilde{\mathcal{D}}$) and $(-2)^{\nu-1}$ in Eq. (4.21) ($\tilde{\Omega}$).
   - **Repair**: Evaluating the Cauchy–Binet minor products directly gives $+2^\nu$ and $+2^{\nu-1}$, consistent with the source's own $N = 1$ and $N = 2$ closed forms (Eq. (4.13) at `cusp_LSW.tex:335-341` and `cusp_LSW.tex:449-455`).
   - **Lean verification**: Refuted at $N = 1$ and $N = 2$ in `Papers.arxiv_1406_6749.erratum_d21_d25_prefactor_sign_counterexample` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)); repaired in `det_one_add_solitonHtilde_mul_solitonH_eq` and `det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub` ([CauchyBinetMinors.lean](Papers/arxiv_1406_6749/CauchyBinetMinors.lean)).

4. **Equation (4.23) (`cusp_LSW.tex:427-431`, `arXiv:1406.6749`) — Misprinted Cauchy–Binet expansion for $\tilde{\Omega}_1$**
   - **Source statement**: Prints $\tilde{\Omega}_1 = \det(I + M + h^T(\mathcal{G} - \tilde{\mathcal{G}})) - \det(I + M)$ using prefactor $(-1)^{\nu-1}2^\nu$ and repeating the $\nu \times \nu$ minor product structure of Eq. (4.21).
   - **Repair**: The bordered rank-one expansion combines the $\nu \times (\nu - 1)$ bordered `H`-minor (`prependCol` with column of ones) with the $\nu \times \nu$ Cauchy minor of $\tilde{H}$ on row indices $(n_0, r_2, \dots, r_\nu)$ and column indices $(j_1, \dots, j_\nu)$, carrying prefactor $+2^\nu$.
   - **Lean verification**: Refuted at $N = 2$ ($k = (1 + \mathrm{i}, 2 + \mathrm{i}), \sigma = 1, g = (1, 1)$) in `Papers.arxiv_1406_6749.erratum_d27_printed_formula_counterexample` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)); repaired in `det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row` and `det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub` ([CauchyBinetMinors.lean](Papers/arxiv_1406_6749/CauchyBinetMinors.lean)).

5. **Two-soliton formula for $\Omega_1$ (`cusp_LSW.tex:470`, `arXiv:1406.6749`) — Sign error in linear spectral factor**
   - **Source statement**: Prints $(\bar{k}_1 + \bar{k}_2 - k_1 - k_2)$ in the degree-4 numerator term of $\Omega_1$ for $N = 2$.
   - **Repair**: The exact bordered determinant expansion yields the opposite sign $(k_1 + k_2 - \bar{k}_1 - \bar{k}_2)$.
   - **Lean verification**: Refuted at $N = 2$ ($k_1 = 1 + \mathrm{i}, k_2 = 2 + \mathrm{i}, \sigma = 1, g_1 = g_2 = 1$) in `Papers.arxiv_1406_6749.erratum_line470_twoSoliton_Omega1_sign_counterexample` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)); repaired in `twoSolitonOmega1` and `twoSoliton_det_bordered_M_sub_eq` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)).

6. **Peak-singularity remark citing Figure 2 (`cusp_LSW.tex:495`, abstract line 25, intro line 49, `arXiv:1406.6749`) — One-soliton global smoothness for $\sigma = 1$**
   - **Source statement**: Remarks that for $\sigma = 1$ (citing Figures 2 and 4), the one-soliton and two-soliton solutions have singularities at their peaks ("cusp solitons").
   - **Repair**: For the one-soliton solution (`N = 1`) with $\mathrm{Re}\,k_1 > 0$, $\mathrm{Im}\,k_1 \neq 0$, and $\sigma = \pm 1$, the denominator satisfies $D(x, t) \ge 2 - 2\,\mathrm{Re}\,k_1 / |k_1| > 0$ globally; in particular, at the Figure 2 parameters ($k_1 = 1.04 + 0.6\mathrm{i}, \sigma = 1, z_0 = 0, \varphi_0 = 0$), $D(x, t) \ge 1/4 > 0$ everywhere and $(u, v)$ is globally smooth ($C^\infty$) on $\mathbb{R} \times \mathbb{R}$, solving the LSW PDE everywhere on $\mathbb{R} \times \mathbb{R}$ without a singularity. (For $N = 2$, the formal PDE theorem `twoSoliton_isLongShortWaveSolutionOn` is proved on the open nonvanishing locus `twoSolitonD ≠ 0`.)
   - **Lean verification**: `Papers.arxiv_1406_6749.erratum_line495_figure2_oneSoliton_smooth_no_singularity`, `oneSoliton_denom_pos`, `contDiff_oneSoliton_u`, `contDiff_oneSoliton_v` ([OneAndTwoSolitons.lean](Papers/arxiv_1406_6749/OneAndTwoSolitons.lean)), and `oneSoliton_isLongShortWaveSolution` ([NSolitonPDESolution.lean](Papers/arxiv_1406_6749/NSolitonPDESolution.lean)).

7. **Analytic and algebraic rigorizations across Sections 2–4 (`cusp_LSW.tex:52-495`, `arXiv:1406.6749`)**
   - **Sections 2–3**: The $\bar\partial$-dressing derivation (`DbarDressing.lean`) assumes compactly supported $C^2$ spectral kernels $R$ (so that `TauCeti`'s Pompeiu–Vekua inversion and moment asymptotics apply rigorously) and pointwise invertibility of $\psi(k)$.
   - **Section 4**: Rather than passing distributional $\delta$-kernels through the smooth $\bar\partial$-operator of Section 2, the discrete $N$-soliton wave matrix `solitonWave` and fields `(solitonFieldU, solitonFieldV, solitonFieldW)` are verified directly via their algebraic linear system and spatial/temporal Lax pair (`NSolitonLaxPair.lean`, `NSolitonPDESolution.lean`) on the open regular loci `solitonRegularLocus` and `lswSolitonRegularLocus` under explicit non-resonance guards $k_n - l_m \neq 0$ and $k_n + l_m \neq 0$.
   - **Hyperbolic $N = 1$ representation**: Eq. (4.14) (`cusp_LSW.tex:343-350`) defines $\vartheta \in \mathbb{R}$ via $e^{-2\vartheta} = -2|g_1|^2|k_1| / ((\bar k_1 - k_1)^2(\bar k_1 + k_1))$, which requires $\mathrm{Re}\,k_1 > 0$ and $\mathrm{Im}\,k_1 \neq 0$ for positivity (`oneSoliton_hyperbolic_eq`), whereas the rational form Eq. (4.13) (`cusp_LSW.tex:335-341`) requires only $\mathrm{Re}\,k_1 \neq 0$ and $\mathrm{Im}\,k_1 \neq 0$.
