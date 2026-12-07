# Fast Implementation of Null Linear Discriminant Analysis (`arXiv:1409.2579v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ting-ting Feng and Gang Wu, *"A theoretical contribution to the fast implementation of null linear discriminant analysis method using random matrix multiplication with scatter matrices"*, [`arXiv:1409.2579v1`](https://arxiv.org/abs/1409.2579).

## Formalization Notes

All discrepancies listed below refer strictly to the compiled text of `arXiv:1409.2579v1` in `main.tex` (prior to `\end{document}` at line 450). Routine standing conventions made explicit during formalization (such as `Function.Surjective cls` for nonempty classes, `1 ≤ c`, and `2 ≤ c` for $S_B W \ne 0$ from `1 ≤ h ≤ c - 1`) are not listed here.

### 1. Remark 1 literal centroids force column linear dependence

- **Source location**: `arXiv:1409.2579v1`, Section 1, Remark 1 (`main.tex`, lines 169–193), under the standing assumption on line 137 that the $n$ training vectors are linearly independent.
- **Note**: Remark 1 illustrates the failure of Theorem 1 on $n = 4$ samples $X = [x_1, x_2, x_3, x_4] \in \mathbb{R}^{d \times 4}$ ($d \gg 4$) in $c = 2$ classes ($\{x_1, x_2\} \in \omega_1$, $\{x_3, x_4\} \in \omega_2$) by choosing $\mu_1 = (x_1 + x_2)/2 = \hat{e}$ and $\mu_2 = (x_3 + x_4)/2 = 2\hat{e}$ with $\hat{e} = [1, 0, 1, \dots, 1]^T$. However, these two centroid equations force
  $$2(x_1 + x_2) - (x_3 + x_4) = 4\hat{e} - 4\hat{e} = 0,$$
  so any such four-sample matrix $X$ has linearly dependent columns, departing from the standing linear independence hypothesis of Section 1 (line 137).
- **Lean verification and repair (`Papers/arxiv_1409_2579/Scatter.lean`)**:
  - `Papers.arxiv_1409_2579.remark1_not_linearIndependent` proves that any $X \in \mathbb{R}^{d \times 4}$ satisfying `ldaClassCentroid X remark1Class 0 = remark1HatE d` and `ldaClassCentroid X remark1Class 1 = (2 : ℝ) • remark1HatE d` satisfies `¬ LinearIndependent ℝ X.col`.
  - `Papers.arxiv_1409_2579.remark1_literal_calculation` and `Papers.arxiv_1409_2579.remark1_exists_literal_sample` verify all algebraic identities stated in Remark 1 without linear independence.
  - `Papers.arxiv_1409_2579.remark1_repaired_counterexample` exhibits, for every $d \ge 4$ and $0 < \alpha < 1$, a sample matrix $X \in \mathbb{R}^{d \times 4}$ satisfying every standing assumption of the paper (`LinearIndependent ℝ X.col`, nonempty classes, $\mu_0 = \hat{e}$, and exact scatter ranks $\mathrm{rank}(S_T) = 3$, $\mathrm{rank}(S_B) = 1$, $\mathrm{rank}(S_W) = 2$) together with the same rank-$1$ probe $Y = [0, \alpha, 0, \dots, 0]^T$, yielding $S_B Y = 0$, $W = S_T^\dagger S_B Y = 0$, and `¬ IsNullLDAOrientation X remark1Class W`.

### 2. Subscript index swap in Equation (2.11)

- **Source location**: `arXiv:1409.2579v1`, Section 2, Equation (2.11) and preceding paragraph (`main.tex`, lines 334, 339, 347 vs. lines 220 and 331).
- **Note**: Line 220 defines $U_2 \in \mathbb{R}^{d \times (d - n + 1)}$, and line 331 writes the $(d - n + 1) \times (d - n + 1)$ identity block $I_{d - n + 1}$ in the upper-triangular factor of $\mathcal{U}$. On lines 334, 339, and 347, the subscript indices $d$ and $n$ are transposed as $I_{n - d + 1}$ (describing "$I_{n-d+1}$ is the $(n-d+1)\times(n-d+1)$ identity matrix" and printing $I_{n-d+1}$ in $\mathcal{U}^{-1} Y$). In the small-sample-size regime $n < d$, $n - d + 1 \le 0$ whereas the conformable lower-right block dimension is $d - n + 1 > 0$.
- **Lean verification and repair (`Papers/arxiv_1409_2579/MainResult.lean`, `Papers/arxiv_1409_2579/GeneratorDecomposition.lean`)**:
  - `Papers.arxiv_1409_2579.eq2_11_index_dimension_mismatch` verifies $(4 - 1) + (5 - 4 + 1) = 5$ versus $(4 - 1) + (4 - 5 + 1) \neq 5$, and $(n : \mathbb{Z}) - d + 1 \le 0 < (d : \mathbb{Z}) - n + 1$ for all $n < d$.
  - `Papers.arxiv_1409_2579.qr_testMatrix_identities_of_factors` proves the block-QR decomposition of $\mathcal{U}$ and Equation (2.11) using the conformable `(d - (n - 1)) × (d - (n - 1))` identity block (`diagBlocks hrs Rhat 1`).

## Source & Attribution

- **Title**: A theoretical contribution to the fast implementation of null linear discriminant analysis method using random matrix multiplication with scatter matrices
- **Authors**: Ting-ting Feng and Gang Wu
- **Copyright**: Copyright © 2014 the author(s) (retained under the source license; no separate copyright line was included in the preprint source body)
- **Source**: [https://arxiv.org/abs/1409.2579](https://arxiv.org/abs/1409.2579) (`arXiv:1409.2579v1`, math.NA, 2014-09-09)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/), legal code at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is and without warranties of any kind (see Sections 5–6 of [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv-1409.2579.lean`](Papers/arxiv_1409_2579/) and the modules under [`Papers/arxiv-1409.2579/`](.)) together with `README.md` are an AI-generated adaptation derived from the `arXiv:1409.2579v1` preprint. All formal definitions, statements, and proofs have been translated and verified in Lean 4, with source discrepancies recorded in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors (Ting-ting Feng and Gang Wu) or copyright holders is implied.

## Scope & Axiom Status

This formalization covers all mathematical definitions, matrix decompositions, rank theorems, algebraic and geometric full-rank characterizations, and counterexamples in Sections 1 and 2 of `arXiv:1409.2579v1` (`main.tex`, strictly before `\end{document}`), proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Exact formalized version**: `arXiv:1409.2579v1` (formalized from the original CC BY 3.0 LaTeX source `main.tex`).
- **Qualitative remark outside formal scope**: The closing observation in Remark 3 regarding numerical near-singularity of $\hat{Z}_1$ in finite-precision arithmetic is a practical algorithmic recommendation rather than a formal mathematical theorem, and is not formalized as a floating-point conditioning theorem.
- **Discrepancies documented in `## Formalization Notes`**: Remark 1's literal centroid prescription forcing column dependence (repaired with an explicit full-column-rank counterexample) and the `I_{n - d + 1}` index swap in Equation (2.11).

## Mathematical Summary & Module Map

Given $n$ linearly independent training samples $X = [x_1, \dots, x_n] \in \mathbb{R}^{d \times n}$ partitioned into $c$ nonempty classes ($2 \le c \le n \le d$ in the null-LDA setting), the fast null LDA method computes $W = S_T^\dagger S_B Y \in \mathbb{R}^{d \times (c - 1)}$ from a rank-$(c - 1)$ probe matrix $Y \in \mathbb{R}^{d \times (c - 1)}$, aiming to satisfy $S_W W = 0$, $S_B W \ne 0$, and $\mathrm{rank}(W) = c - 1$.

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`Scatter.lean`](Papers/arxiv_1409_2579/Scatter.lean) | Section 1 (Eqs. (1.1)–(1.4), Theorem 1, Remark 1) | `withinScatter`, `betweenFactor`, `betweenScatter`, `totalScatter`, ANOVA decomposition `S_T = S_W + S_B`, exact ranks `n - 1`, `c - 1`, `n - c`, `IsNullLDAOrientation`, `nullLDAGenerator`, `fastNullLDAOrientation`, literal and repaired Remark 1 counterexamples (`remark1_not_linearIndependent`, `remark1_repaired_counterexample`) |
| [`MatrixBlocks.lean`](Papers/arxiv_1409_2579/MatrixBlocks.lean) | Section 2 matrix foundations | `Fin`-indexed `hCatCols`, `vCatRows`, `diagBlocks`, `unitProjDiag`, range-kernel PSD spectral split (`exists_posSemidef_spectral_split`) and Moore–Penrose pseudoinverse formula (`covariancePseudoInverse_eq_of_hCatCols_orthogonal`), Cochran projector theorem (`idempotent_and_mul_eq_zero_of_add_eq_one_of_rank_add_eq`, `exists_orth_conj_unitProjDiag_of_isSymm_idempotent`), invertible square QR (`exists_qr_orthogonal_upperTriangular_isUnit`), and Euclidean subspace non-orthogonality criteria |
| [`GeneratorDecomposition.lean`](Papers/arxiv_1409_2579/GeneratorDecomposition.lean) | Section 2 derivations (Eqs. (2.5)–(2.12)) | Factor-parametric generator block form, eigenblock identities `G U₂ = 0`, `G Û₁ = Û₁`, `G Û₂ = 0`, `S_W Û₁ = 0`, basis invertibility of `𝒰 = [Û₁, Û₂, U₂]`, `rank([Û₂, U₂]) = d - c + 1`, coordinate expansion `W = Û₁ Ẑ₁`, QR formula `Ẑ₁ = (U₁ Q̂ R̂₁)ᵀ Y`, `(span{U₁ Q̂ R̂₁})ᗮ = ker(G)`, and existence `exists_nullLDADecomposition` |
| [`MainResult.lean`](Papers/arxiv_1409_2579/MainResult.lean) | Section 2 main results (Eq. (13), Remarks 2–3, Theorems 2–3) | Canonical Section 2 factors and `nullLDADecomp_spec`, `isUnit_nullLDABasisU`, `rank_hCatCols_nullLDAHatU₂_nullLDASpectralU₂`, Theorem 2 (`fastNullLDAOrientation_fullRank_and_criteria`), Theorem 3 & Remark 3 (`isUnit_nullLDACoordZ₁_iff_forall_not_ortho`, `fastNullLDAOrientation_rank_iff_forall_not_ortho`), Remark 2 (`fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan`, `exists_rank_eq_fastNullLDAOrientation_eq_zero`), Eq. (2.11) index check (`eq2_11_index_dimension_mismatch`), and concrete `5 × 4` three-class witness (`intendedDomain_nonvacuity_example`) |
| [`Papers/arxiv-1409.2579.lean`](Papers/arxiv_1409_2579/) | Complete paper umbrella | Re-exports all four modules cleanly |

## Main Theorems

1. **Theorem 2 (`Papers.arxiv_1409_2579.fastNullLDAOrientation_fullRank_and_criteria`)**: Let $U_1 \hat{Q} \hat{R}_1 \in \mathbb{R}^{d \times (c - 1)}$ be the canonical QR-derived test matrix and $\hat{Z}_1 = (U_1 \hat{Q} \hat{R}_1)^T Y$. Then $\mathrm{rank}(W) = c - 1$ if and only if $\hat{Z}_1$ is nonsingular (`IsUnit`), and when $\hat{Z}_1$ is nonsingular (for $2 \le c$), $W = S_T^\dagger S_B Y$ satisfies both null LDA criteria $S_W W = 0$ and $S_B W \ne 0$.
2. **Theorem 3 & Remark 3 (`Papers.arxiv_1409_2579.isUnit_nullLDACoordZ₁_iff_forall_not_ortho`, `Papers.arxiv_1409_2579.fastNullLDAOrientation_rank_iff_forall_not_ortho`)**: When $Y \in \mathbb{R}^{d \times (c - 1)}$ has full column rank $c - 1$, $\mathrm{rank}(W) = c - 1$ (equivalently $\hat{Z}_1$ is nonsingular) if and only if no nonzero vector in $\mathrm{span}\{Y\}$ is orthogonal to $\mathrm{span}\{U_1 \hat{Q} \hat{R}_1\}$, and equivalently if and only if no nonzero vector in $\mathrm{span}\{U_1 \hat{Q} \hat{R}_1\}$ is orthogonal to $\mathrm{span}\{Y\}$. Moreover, $(\mathrm{span}\{U_1 \hat{Q} \hat{R}_1\})^\perp = \ker(S_T^\dagger S_B)$ independently of the decomposition choice (`Papers.arxiv_1409_2579.mem_orthogonal_colSubspace_nullLDATestMatrix_iff`).
3. **Remark 2 (`Papers.arxiv_1409_2579.fastNullLDAOrientation_eq_zero_of_colSubspace_le_nullSpan`, `Papers.arxiv_1409_2579.exists_rank_eq_fastNullLDAOrientation_eq_zero`)**: Whenever $\mathrm{span}\{Y\} \subseteq \mathrm{span}\{\hat{U}_2, U_2\}$ (which has dimension $d - c + 1$), $W = 0$, $S_B W = 0$, and the null LDA criteria fail; in particular, whenever $2c \le d + 2$ ($2 \le c$), full-column-rank counterexamples $Y$ exist inside $\mathrm{span}\{\hat{U}_2, U_2\}$.
