# Over-Constrained Weierstrass Iteration and the Nearest Consistent System (`arXiv:1401.5086v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olivier Ruatta, Mark Sciabica, and Agnes Szanto, *"Over-constrained Weierstrass iteration and the nearest consistent system"* (`arXiv:1401.5086v1`).

## Formalization Notes

This section documents mathematical statement discrepancies observed while formalizing Olivier Ruatta, Mark Sciabica, and Agnes Szanto, *"Over-constrained Weierstrass iteration and the nearest consistent system"* (`arXiv:1401.5086v1`, `Submitted.tex`), together with the formal counterexamples and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Local Convergence Derivative Bound in Proposition 4.5 (`Submitted.tex:1107–1128`, `1163–1169`)

- **Statement in source (`GaussNewtonIteration`, `ineq`)**: Under $\xi \in \mathcal{R}_{\vec{B}}$ with full column rank $J(\xi)$ and $J^*(\xi) W(\xi) = 0$, the condition
  $$\|J^{\dagger}(\xi)\|^2 \cdot \left\|\begin{bmatrix} \nabla J(\xi) & \nabla J^*(\xi) \end{bmatrix}\right\| \cdot \|W(\xi)\| < 1$$
  is claimed to imply that $\xi$ is an attractive fixed point of $N_W$.
- **Note**: In the first-order expansion along a perturbation $v = \xi - \mathbf{z}$, the stacked block operator acts on $(v, \bar{v})$, whose Euclidean norm is $\|(v, \bar{v})\|_2 = \sqrt{2}\,\|v\|_2$ rather than $\|v\|_2$. Consequently, the unscaled block-norm bound omits a factor of $\sqrt{2}$ (which turns into $\sqrt{2}\,\|[\partial J(\xi) \mid \bar{\partial} J(\xi)]\|$, or alternatively $\|\partial J(\xi)\| + \|\bar{\partial} J(\xi)\|$), and therefore does not bound $\|D N_W(\xi)\| < 1$.
- **Counterexample (`Papers.arxiv_1401_5086.gaussNewtonMap_prop45_counterexample`)**: For $N = 2 > n = 1$, $k = 1$, entire linearly independent bases $B_0 = \{1, x_0\}$, $B_1 = \{1\}$ and entire system $f_0(x) = 1 - \tfrac{1}{2} x_0^2$, $f_1(x) = \tfrac{5}{4} x_0$, at $\xi = 0$ all hypotheses hold ($J^*(0) W(0) = 0$, full column rank $1$, $\|J^\dagger(0)\|^2 = 16/25$, $\|W(0)\| = 1$, $\|[\partial J(0) \mid \bar{\partial} J(0)]\| \le \sqrt{2}$, so the unscaled left-hand side is at most $16\sqrt{2}/25 < 1$), yet $D N_W(0)(e_0) = \tfrac{32}{25} e_0$, $\|D N_W(0)\| > 1$, and $\xi = 0$ is unstable (iterates initialized arbitrarily close to $0$ escape past a fixed $\varepsilon > 0$).
- **Formalized statement**: Proved under the sharp $\sqrt{2}$-scaled block-norm bound (`Papers.arxiv_1401_5086.gaussNewtonMap_attractive_of_sqrt_two_block_lt_one`) and under the exact real Fréchet derivative bound $\|D N_W(\xi)\| < 1$ (`Papers.arxiv_1401_5086.gaussNewtonMap_attractive_of_fderiv_lt_one`).

### 2. Domain of Definition in Definition 2.6 and Theorem 2.7 (`Submitted.tex:532`, `549–558`)

- **Statement in source (`Weierstrassmap`, `Wmap`, `WmapProp` (i)–(ii))**: Although Definition 2.6 introduces a fixed $\mathbf{z} \in \mathcal{R}_{I,J}$, display `Wmap` writes $\mathcal{W}_{I,J} : \mathbb{C}^k \to \mathbb{C}[x]_I \oplus \mathbb{C}[x]_J$, and Theorem 2.7 (`WmapProp`) states items (i) and (ii) for $\mathbf{z} \in \mathbb{C}^k$ without restricting $\mathbf{z}$ to $\mathcal{R}_{I,J}$.
- **Note**: When $\mathbf{z} \notin \mathcal{R}_{I,J}$—even with pairwise distinct nodes and $|I|, |J| \ge k$—the Vandermonde matrix $V_I(\mathbf{z})$ does not have full row rank $k$, $M_I(\mathbf{z})$ is singular, interpolation at $\mathbf{z}$ can fail, and $\mathcal{W}_{I,J}(\mathbf{z})$ can vanish without $\mathbf{z}$ being common roots of $f$ and $g$.
- **Counterexample (`Papers.arxiv_1401_5086.univWeierstrassMap_off_locus_counterexample`)**: For $k = 2$, $I = J = \{0, 2\}$, distinct nodes $\mathbf{z} = (1, -1)$, and $f = g = x$, we have $\mathbf{z} \notin \mathcal{R}_{I,J}$, $M_I(\mathbf{z})$ is not a unit, and $\mathcal{W}_{I,J}(\mathbf{z}) = (0, 0)$ even though $f(1) = 1 \ne 0$.
- **Formalized statement**: Statements are proved on `z ∈ univJointRegLocus I J k` (`univWeierstrassMap_eq_zero_iff`, `univWeierstrassMap_normSq_eq`, `univWeierstrassMap_sInf_eq`, `univWeierstrassMap_isLeast_iff`).

### 3. Regular-Locus and Full-Rank Preconditions in Proposition 2.9 (`Submitted.tex:611–628`)

- **Statement in source (`fzgz`, `Weierit2`)**: States only that $\mathbf{z} = (z_1, \dots, z_k) \in \mathbb{C}^k$ consists of distinct complex numbers, omitting both $\mathbf{z} \in \mathcal{R}_{I,J}$ and full column rank of $\mathcal{J}(\mathbf{z})$.
- **Note**: Distinctness alone does not prevent $V_I(\mathbf{z})$ from dropping rank for lacunary supports $I$ (making $M_I(\mathbf{z})$ non-invertible), nor does it guarantee invertibility of $D_{f_{\mathbf{z}}}^* M_I^{-1} D_{f_{\mathbf{z}}} + D_{g_{\mathbf{z}}}^* M_J^{-1} D_{g_{\mathbf{z}}} = \mathcal{J}(\mathbf{z})^* \mathcal{J}(\mathbf{z})$.
- **Counterexample (`Papers.arxiv_1401_5086.univGaussNewtonStep_prop29_off_locus_counterexample`)**: For $I = J = \{0, 2\}$ and distinct nodes $\mathbf{z} = (1, -1)$, `univGram I z` is singular even though $|I|, |J| \ge 2$ and $\mathbf{z}$ is injective.
- **Formalized statement**: Proved under `z ∈ univJointRegLocus I J k` and full column rank `(univWeierstrassJacobian I J f g z).rank = k` (`Papers.arxiv_1401_5086.univGaussNewtonStep_eq_weierit2`), with joint non-vacuity witness `exists_univGaussNewtonStep_nonvacuous`.

### 4. Symmetry Requirement in Conjugate Gradient Decoupling (§4.4, `Submitted.tex:1358–1369`)

- **Statement in source**: Defines conjugacy by the one-sided condition $g_i^T M g_j = 0$ for all $j < i$, assuming only $\mathbf{z}^T M \mathbf{z} \ge 0$, and concludes $Q\left(\sum_{j=1}^n a_j g_j\right) = \sum_{j=1}^n Q(a_j g_j)$ where $Q(\mathbf{z}) = \mathbf{z}^T L + \mathbf{z}^T M \mathbf{z}$.
- **Note**: Cancelling the upper-triangular cross terms $g_j^T M g_i$ ($j < i$) alongside the lower-triangular terms $g_i^T M g_j$ ($j < i$) requires $M$ to be symmetric ($M^T = M$).
- **Counterexample (`Papers.arxiv_1401_5086.quadObj_nonsym_counterexample`)**: For $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $L = 0$, $g_0 = e_1$, $g_1 = e_2$, and $a = (1, 1)$, $M$ is strictly positive-definite ($\mathbf{z}^T M \mathbf{z} > 0$ for $\mathbf{z} \ne 0$) and satisfies $g_i^T M g_j = 0$ for all $j < i$, yet $Q(g_0 + g_1) = 3 \ne 2 = Q(g_0) + Q(g_1)$.
- **Formalized statement**: Proved with explicit `M.IsSymm` in `Papers.arxiv_1401_5086.quadObj_sum_smul_eq_sum_of_conjugate`, and with `M.PosDef` (which includes symmetry) in `quadObj_min_of_isConjugateDirections`, `quadObj_cdIterate_fin_min`, and `quadFun_cdIterate_fin_min`.

### 5. Hessian Eigenvalue Sign in Quadratic Iteration (§4.3, `Submitted.tex:1339`)

- **Statement in source**: Writes that for solving `QuadraticInterpolationFormula` towards a minimum, *"usage of $H$ is adjusted by removing positive eigenvalues to ensure movement towards a desired minimum."*
- **Note**: For minimizing a real quadratic Taylor model, negative (or nonpositive) eigenvalues of the Hessian permit unbounded decrease (`Papers.arxiv_1401_5086.quadTaylorModel_decreasing_along_neg_direction`), whereas a positive semidefinite Hessian ensures every critical point is a global minimum (`Papers.arxiv_1401_5086.quadTaylorModel_isMin_of_critical_of_hessian_nonneg`). Thus negative/nonpositive eigenvalues must be removed or modified rather than positive ones.

### 6. Matrix Transpose Order in Univariate Gram Matrix (Definitions 2.1, `Submitted.tex:378`)

- **Statement in source**: Following display `MI` ($k \times k$), the note writes $M_I(\mathbf{z}) = V_I(\mathbf{z})^* V_I(\mathbf{z})$.
- **Note**: Since $V_I(\mathbf{z})$ has size $k \times |I|$, the product $V_I(\mathbf{z})^* V_I(\mathbf{z})$ has size $|I| \times |I|$; the $k \times k$ Gram matrix defined in `MI` is $V_I(\mathbf{z}) V_I(\mathbf{z})^*$ (matching the multivariate definition `ME` at `Submitted.tex:883`).
- **Formalization**: Proved as `univGram I z = univVandermonde I z * (univVandermonde I z)ᴴ` (`Papers.arxiv_1401_5086.univGram_eq_mul_conjTranspose`).

### Typographical and Inherited-Scope Notes

- `Submitted.tex:440` (Proposition 2.4, `F(x)`): The sum index begins at $i = 0$ rather than $i = 1$ for $(f_1, \dots, f_k)$ (`Fin k` indexing is used in `univInterpPoly`).
- `Submitted.tex:1297, 1299, 1310` (Theorem 4.9, `MultSimpTheorem`): Printed displays repeat the subscript $1$ (`|p_1|^2 + \cdots + |p_1|^2` and `p_1 = \cdots = p_1 = 0`) for the intended sum over $t = 1, \dots, N$ (`Submitted.tex:1314`).
- `Submitted.tex:734–744` (Theorem 2.12, `UniSimpTheorem`) and `Submitted.tex:1088–1101` (Corollary 4.4): Retain, respectively, the standing assumptions $|I| = |J| = k$, $\mathbf{z} \in \mathcal{R}_{I,J}$, and nonvanishing residual derivatives from Definition 2.11 (`DefWeieriteration`, `L704–725`), and full column rank of $J(\xi)$ for $(J^* J)^{-1}$ (explicitly stated in the immediately following Proposition 4.5 at `L1112`).

## Source & Attribution

- **Title**: *Over-constrained Weierstrass iteration and the nearest consistent system*
- **Author(s)**: Olivier Ruatta, Mark Sciabica, Agnes Szanto
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1401.5086 (`arXiv:1401.5086v1`); arXiv cs.SC (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axiom footprint**: Verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `megatheorem`s or custom axioms are used.
- **Mathematical coverage**: Formalizes all mathematical definitions, propositions, lemmas, theorems, and corollaries across Sections 1–4 of `Submitted.tex`, reusing shared canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.pinv`, `Matrix.IsLeastSquaresSol`, Wirtinger derivatives, matrix calculus, and conjugate-direction minimization).
- **Statement discrepancies and repairs (`## Formalization Notes`)**: Several compiled statements in `Submitted.tex` omit regularity/symmetry hypotheses or contain constant/sign slips, each documented with a formal Lean counterexample and amended theorem in `## Formalization Notes`:
  - **Proposition 4.5 (`Submitted.tex:1119`)**: The literal unscaled derivative inequality fails to guarantee local attractivity or Lyapunov stability (`Papers.arxiv_1401_5086.gaussNewtonMap_prop45_counterexample`), missing a `√2` Euclidean norm factor between real directions `v` and `(v, \bar v)`; the sharp `√2`-corrected theorem is proved in `Papers.arxiv_1401_5086.gaussNewtonMap_attractive_of_sqrt_two_block_lt_one` alongside the exact operator-norm theorem `gaussNewtonMap_attractive_of_fderiv_lt_one`.
  - **Theorem 2.7 (`WmapProp`) and Proposition 2.9 (`Weierit2`)**: Domain statements written on `ℂ^k` or distinct nodes require restriction to the regular locus `univJointRegLocus` (and full column rank of `univWeierstrassJacobian` for Proposition 2.9); counterexamples off the regular locus are proved in `univWeierstrassMap_off_locus_counterexample` and `univGaussNewtonStep_prop29_off_locus_counterexample`.
  - **Sections 4.3–4.4**: Hessian eigenvalue removal sign in §4.3 (`quadTaylorModel_decreasing_along_neg_direction`, `quadTaylorModel_isMin_of_critical_of_hessian_nonneg`) and symmetry `M.IsSymm` for one-sided conjugacy in §4.4 (`quadObj_nonsym_counterexample`, `quadObj_sum_smul_eq_sum_of_conjugate`).
- **Out-of-scope sections**: Section 5 (`Algorithmic Complexity`, `Submitted.tex:1379–1438`) consists of asymptotic big-O operation-count tables and prose, and Section 6 (`Comparison Tests`, `Submitted.tex:1439–1489` and `tables1.tex`) presents randomized numerical convergence benchmarks; neither section contains formal mathematical theorems.

## Module Structure

- `Papers/arxiv-1401.5086.lean`: Root module exporting all formalization submodules.
- `Papers/arxiv-1401.5086/Defs.lean`: Support subspaces, coefficient norms, generalized Vandermonde/Gram matrices, regular loci, Lagrange functions, perturbation spaces, and Weierstrass maps.
- `Papers/arxiv-1401.5086/MatrixCalculus.lean`: Full-rank pseudoinverse formulas, block-diagonal matrix identities, openness of full-rank loci, and Wirtinger / Fréchet matrix calculus helpers.
- `Papers/arxiv-1401.5086/Univariate.lean`: Section 2.1, 2.2, and 2.4 univariate Lagrange interpolation, Karmarkar–Lakshman duality, generalized Weierstrass map, off-locus counterexample, and simplified iteration.
- `Papers/arxiv-1401.5086/UnivariateGN.lean`: Section 2.3 univariate Gauss–Newton carriers, specialization from multivariate Gauss–Newton, Proposition 2.9 (`Weierit2`), reduction to `univSimpStep`, and joint non-vacuity witness.
- `Papers/arxiv-1401.5086/Multivariate.lean`: Section 3 multivariate regular loci, generalized Lagrange interpolation (Proposition 3.6 `MKLProp`), Karmarkar–Lakshman theorem (Theorem 3.7 `MLagTheorem`), multivariate Weierstrass map (Definition 3.8 `multWeiermap`, Proposition 3.9), and joint non-vacuity witnesses.
- `Papers/arxiv-1401.5086/GaussNewton.lean`: Section 4.1 block-Vandermonde and Gauss–Newton carriers, smoothness, Lemma 4.1 (`JacobianOfC`), Lemma 4.2, Corollary 4.3, and Corollary 4.4.
- `Papers/arxiv-1401.5086/GaussNewtonIteration.lean`: Section 4.1 Proposition 4.6 (`G-Nformula` / `MultIt2`), Proposition 4.5 literal counterexample, and sharp `√2`-corrected local convergence theorem.
- `Papers/arxiv-1401.5086/SimplifiedGN.lean`: Section 4.2 multivariate simplified Gauss–Newton iteration (`SimpGNFormula`, Lemma 4.7 `PartialFormula`, Definition 4.8 `simpGN`, Theorem 4.9 `MultSimpTheorem`) and inconsistent non-vacuous fixed-point witness.
- `Papers/arxiv-1401.5086/QuadraticAndCG.lean`: Sections 4.3–4.4 real gradient/criticality of `‖W(z)‖^2`, second-order Taylor quadratic model, Wirtinger `(2 × 2)`-block system, and conjugate-gradient quadratic decoupling and finite-step minimization.

## Source Correspondence

| Source section / compiled item (`Submitted.tex`) | Lean declaration(s) (`Papers.arxiv_1401_5086`) |
|:--- |:--- |
| §1.1–1.2 Problems 1–2 & notations (`L206–329`) | `polySupportSubmodule`, `polyNormSq`, `omegaUniv`, `omegaMult`, `Matrix.pinv` (`Defs.lean`) |
| §2.1 Definitions 2.1 (`Vandermonde`, `MI`), Definition 2.2 (`defLIj`) (`L361–410`) | `univVandermonde`, `univGram`, `univRegLocus`, `univJointRegLocus`, `omegaUniv`, `univLagrangePoly` (`Defs.lean`) |
| §2.1 Proposition 2.3 (`prop1`, `L425–435`) | `univLagrangePoly_eval_node` (`Univariate.lean`) |
| §2.1 Proposition 2.4 (`prop2`, `L437–467`) | `univInterpPoly_mem`, `univInterpPoly_eval_node`, `univInterpPoly_polyNormSq`, `univInterpPoly_isMinNorm_eq_iff` (`Univariate.lean`) |
| §2.1 Theorem 2.5 (`GenKaLa`, `L472–496`) | `univWeierstrassMap_mem_omegaUniv`, `genKaLa_min` (`Univariate.lean`) |
| §2.2 Definition 2.6 (`Weierstrassmap`) & Theorem 2.7 (`WmapProp`) (`L524–581`) | `univWeierstrassMap`, `univWeierstrassMap_eq_zero_iff`, `univWeierstrassMap_normSq_eq`, `univWeierstrassMap_sInf_eq`, `univWeierstrassMap_isLeast_iff`, `univWeierstrassMap_off_locus_counterexample` (`Univariate.lean`) |
| §2.3 Display `GaussNewton` & Proposition 2.9 (`fzgz`, `Weierit2`, `L593–632`) | `univWeierstrassCoeffVec`, `univWeierstrassJacobian`, `univGaussNewtonStep`, `univResidualDiag`, `univGaussNewtonStep_eq_mult`, `univGaussNewtonStep_eq_weierit2`, `univGaussNewtonStep_prop29_off_locus_counterexample`, `exists_univGaussNewtonStep_nonvacuous` (`UnivariateGN.lean`) |
| §2.4 Lemma 2.10 (`derivative`, `L657–682`) | `univInterpPoly_deriv_eq`, `univInterpPoly_hasFDerivAt_complex` (`Univariate.lean`) |
| §2.4 Definition 2.11 (`DefWeieriteration`), remark (`L728–729`), Theorem 2.12 (`UniSimpTheorem`, `L704–772`) | `univSimpStep`, `univWeierit2_with_one_eq_univSimpStep`, `univSimpStep_isFixedPt_of_localPointwiseMin`, `univSimpStep_isFixedPt_of_common_roots`, `exists_univSimpStep_nonvacuous_fixedPt` (`Univariate.lean`, `UnivariateGN.lean`) |
| §3 Definitions 3.1 (`firstanal`), 3.2 (`VB`), 3.4 (`MLagrange`) & Remarks 3.3, 3.5 (`L790–860`) | `IsEntireOn`, `multVandermonde`, `multGram`, `multRegLocus`, `multJointRegLocus`, `multLagrange`, `isOpen_multRegLocus`, `isOpen_multJointRegLocus` (`Defs.lean`, `Multivariate.lean`) |
| §3 Proposition 3.6 (`MKLProp`, `L863–887`) | `multLagrange_eval_node`, `multInterp_eval_node`, `multInterp_coeffNormSq`, `multInterp_pythagorean`, `multInterp_isMinNorm_eq_iff` (`Multivariate.lean`) |
| §3 Theorem 3.7 (`MLagTheorem`, `L894–942`) | `multWeierstrassMap_sub_mem_omegaMult`, `multWeierstrassMap_min_eq` (`Multivariate.lean`) |
| §3 Definition 3.8 (`multWeiermap`) & Proposition 3.9 (`L945–981`) | `multWeierstrassMap`, `multWeierstrassMap_eq_zero_iff`, `multWeierstrassMap_normSq_eq`, `multWeierstrassMap_isLeast_iff`, `multWeierstrassMap_sInf_eq`, `multivariate_min_nonvacuity_fin_three` (`Multivariate.lean`) |
| §4.1 Lemma 4.1 (`JacobianOfC`, `L1001–1041`) | `weierstrassJacobian_eq_pinv_mul` (`GaussNewton.lean`) |
| §4.1 Lemma 4.2 (`L1044–1077`) | `conjWirtingerDeriv_weierstrassCoeffVec_orth_pinv`, `wirtingerDeriv_weierstrassCoeffRow_mul_pinv` (`GaussNewton.lean`) |
| §4.1 Corollaries 4.3–4.4 (`L1079–1101`) | `conjWirtingerDeriv_weierstrassCoeffVec_inner_eq_zero`, `conjWirtingerDeriv_weierstrassCoeffVec_orth_jacobian`, `wirtingerDeriv_normSq_weierstrassCoeffVec`, `conjWirtingerDeriv_pinv_jacobian_mulVec` (`GaussNewton.lean`) |
| §4.1 Proposition 4.5 (`GaussNewtonIteration` / `ineq`, `L1107–1170`) | `gaussNewtonMap_prop45_counterexample`, `gaussNewtonMap_attractive_of_fderiv_lt_one`, `gaussNewtonMap_attractive_of_sqrt_two_block_lt_one` (`GaussNewtonIteration.lean`) |
| §4.1 Proposition 4.6 (`G-Nformula` / `MultIt2`, `L1174–1229`) | `weierstrassJacobian_conjTranspose_mul_self`, `weierstrassJacobian_conjTranspose_mulVec_coeffVec`, `gaussNewtonMap_eq_sum_gramInv` (`GaussNewtonIteration.lean`) |
| §4.2 Display `SimpGNFormula` & Definition 4.8 (`simpGN`, `L1237–1289`) | `nodeResidualJac`, `multSimpStep`, `simpGNFormula_eq_multSimpStep` (`SimplifiedGN.lean`) |
| §4.2 Lemma 4.7 (`PartialFormula`, `L1256–1269`) | `multInterp_differentiableAt_complex`, `multInterp_partial_eq`, `multInterp_hasFDerivAt_complex` (`SimplifiedGN.lean`) |
| §4.2 Theorem 4.9 (`MultSimpTheorem`, `L1294–1321`) | `nodeResidualJac_conjTranspose_mulVec_eq_zero_of_localPointwiseMin`, `multSimpStep_isFixedPt_of_localPointwiseMin`, `multSimpStep_isFixedPt_of_common_roots`, `exists_multSimpStep_nonvacuous_fixedPt` (`SimplifiedGN.lean`) |
| §4.3 Display `QuadraticInterpolationFormula` (`L1323–1340`) | `quadTaylorModel`, `wirtingerGradVec`, `wirtingerHessMat`, `wirtingerCritEq_iff_fderiv_quadTaylorModel_eq_zero`, `normSq_weierstrassCoeffVec_wirtingerCritEq_iff`, `quadTaylorModel_isMin_of_critical_of_hessian_nonneg`, `quadTaylorModel_decreasing_along_neg_direction` (`QuadraticAndCG.lean`) |
| §4.4 Conjugate Gradient method (`L1341–1377`) | `quadFun`, `quadObj`, `translated_quadFun_eq`, `quadObj_sum_smul_eq_sum_of_conjugate`, `quadObj_nonsym_counterexample`, `quadObj_min_of_isConjugateDirections`, `quadObj_cdIterate_fin_min`, `quadFun_cdIterate_fin_min` (`QuadraticAndCG.lean`) |
