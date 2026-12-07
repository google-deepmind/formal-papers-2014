# Formalization of arXiv:1412.0027v3 — *Une note sur l'article de S. Takahashi*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Tran Duc-Anh, *Une note sur l'article de S. Takahashi* (`arXiv:1412.0027v3`, submitted `2014-11-28`, revised `2015-09-03`, staged LaTeX source `main.tex`).

Three literal statement discrepancies in `main.tex` are documented below, each backed by a compiling Lean 4 counterexample on genuine `Complex`, `Matrix`, and `TauCeti.modelSpace` carriers satisfying every standing assumption of the paper, together with the corresponding repaired declarations.

---

### 1. Omitted coefficients $c_{ij}$ in Eq. (1) (Section 1, line 121)

1. **Source location**: `main.tex`, Section 1 (*Problème*), Eq. (1) (lines 119–122; compare the problem setup on lines 116–117).
2. **Explanation and counterexample**: Lines 116–117 introduce the prescribed complex Taylor coefficients $c_{i0}, c_{i1}, \dots, c_{i, n_i - 1}$ at each node $\alpha_i$, and Section 2 builds the matrix $C$ out of $c_{ij}$. However, Eq. (1) on line 121 omits $c_{ij}$ inside the polynomial, printing
   $$\phi(z) = \sum_{j=0}^{n_i-1} (z - \alpha_i)^j + O((z - \alpha_i)^{n_i}) \qquad (i = 1 \dots N).$$
   Taken literally, Eq. (1) requires $\phi^{(j)}(\alpha_i) / j! = 1$ for every $i$ and $0 \le j < n_i$, breaking both directions of the equivalence with $A = \Gamma - C \Gamma C^* \ge 0$ in Eq. (2) and Théorème 3:
   - With $N = 1$, $\alpha_1 = 0 \in \mathbb{D}$, $n_1 = 1$, and $c_{1,0} = 0$, the Takahashi matrix equals $A = (1) \ge 0$, yet no holomorphic $\phi \colon \mathbb{D} \to \mathbb{D}$ satisfies the literal display because the display forces $\phi(0) = 1 \notin \mathbb{D}$.
   - Conversely, with $N = 1$, $\alpha_1 = 0$, $n_1 = 1$, and $c_{1,0} = 2$, the Takahashi matrix equals $A = (-3)$ (not positive semidefinite), yet $\phi \equiv 1$ maps $\mathbb{D}$ holomorphically into $\overline{\mathbb{D}}$ and satisfies the literal display with zero remainder.
3. **Compiling Lean counterexample** (`Papers/arxiv_1412_0027/Errata.lean`):
   - `Papers.arxiv_1412_0027.erratum_probleme_literal_counterexample`
4. **Amended definitions** (`Papers/arxiv_1412_0027/Defs.lean`):
   - `Papers.arxiv_1412_0027.HasClosedDiskInterpolation` and `Papers.arxiv_1412_0027.HasDiskInterpolation`, restoring `c i j * (z - α i) ^ (j : ℕ)`.

---

### 2. Open-disk codomain $\mathbb{D}$ vs. closed-disk codomain $\overline{\mathbb{D}}$ in Eq. (1), Théorème 3, and Section 3 / Eq. (4) (lines 120, 146–149, 237–264)

1. **Source location**: `main.tex`, Section 1 (Eq. (1), line 120), Section 2 (Théorème 3, *Condition de S. Takahashi*, lines 146–149), and Section 3 (*Condition d'interpolation* and Eq. (4), lines 237–264).
2. **Explanation and counterexample**: Line 120 requires $\phi$ to map $\mathbb{D}$ into the open unit disk $\mathbb{D}$, and the main theorems in Section 2 (Théorème 3, *Condition de S. Takahashi*) and Section 3 (*Condition d'interpolation* and Eq. (4)) assert that positive semidefiniteness of $A = \Gamma - C \Gamma C^*$ (equivalently, contractivity $1 - T^* T \ge 0$ of $T$ on $K$, or $G - D^T G \bar{D} \ge 0$ in Eq. (4)) is both necessary and sufficient for a solution $\phi$ to exist. However, Sarason's interpolation theorem yields a Schur-class multiplier $a \in H^\infty(\mathbb{T})$ with $\|a\|_\infty \le 1$, whose holomorphic extension $\phi(z) = F_{T_a e_0}(z)$ maps $\mathbb{D}$ into the closed unit disk $\overline{\mathbb{D}}$ rather than $\mathbb{D}$.
   - Concretely, for $N = 1$, $\alpha_1 = 0 \in \mathbb{D}$, $n_1 = 1$, and $c_{1,0} = 1$, the Takahashi matrix is $A = (0) \ge 0$ and the model-space operator $T = I$ on $K = \mathrm{span}\{k_{0,0}\}$ commutes with $S^*|_K$, satisfies $\|T\| \le 1$ and $1 - T^* T = 0 \ge 0$, and satisfies $T k_{0,0} = \bar{1} k_{0,0}$. Yet no holomorphic map $\phi \colon \mathbb{D} \to \mathbb{D}$ can satisfy $\phi(0) = 1 \notin \mathbb{D}$, whereas the constant map $\phi \equiv 1$ satisfies the closed-disk interpolation problem $\phi \colon \mathbb{D} \to \overline{\mathbb{D}}$. (By the maximum modulus principle, for any data with $A \ge 0$, an open-disk interpolant exists if and only if $|c_{i0}| < 1$ for every $i$ with $n_i > 0$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_1412_0027/Errata.lean`, `Papers/arxiv_1412_0027/TakahashiComparison.lean`):
   - `Papers.arxiv_1412_0027.erratum_open_disk_target_counterexample`
   - `Papers.arxiv_1412_0027.takahashi_witness_boundary_obstruction`
4. **Amended theorems** (`Papers/arxiv_1412_0027/Defs.lean`, `Papers/arxiv_1412_0027/SarasonModel.lean`, `Papers/arxiv_1412_0027/TakahashiComparison.lean`):
   - Closed-disk target $\overline{\mathbb{D}}$: `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_contraction`, `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_one_sub_adjoint_comp_nonneg`, `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff`, and `Papers.arxiv_1412_0027.takahashi_closedDisk_interpolation_iff`.
   - Open-disk target $\mathbb{D}$: `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation`, `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_contraction_and_norm_lt_one`, `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff`, and `Papers.arxiv_1412_0027.takahashi_disk_interpolation_iff` (adding the necessary and sufficient interiority condition `∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1`).

---

### 3. Index typo $\bar{c}_{ik}$ vs. $\bar{c}_{i, m - k}$ in the operator definition (Section 3, lines 229–231)

1. **Source location**: `main.tex`, Section 3, lines 229–231 (compare line 214 and the upper-triangular block matrices $D_i$ on lines 217–225).
2. **Explanation and counterexample**: Line 214 computes the adjoint Toeplitz action $M_\phi^* k_{\alpha, m} = \sum_{i=0}^m \overline{\phi^{(m-i)}(\alpha)/(m-i)!}\, k_{\alpha, i}$, and lines 217–225 assemble the upper-triangular Toeplitz matrix $D$ with $(k, m)$ entry $\bar{c}_{i, m - k}$ for $k \le m$. However, lines 229–231 write
   $$T k_{\alpha_i, m} = \sum_{k=0}^m \bar{c}_{ik} \cdot k_{\alpha_i, k},$$
   replacing $\bar{c}_{i, m - k}$ by $\bar{c}_{ik}$ while immediately stating *"autrement dit que $T$ a pour matrice représentante $D$ dans la base $\{k_{\alpha_i, m}\}$"* and claiming that $T$ commutes with $S^*|_K$.
   - Concretely, for $N = 1$, $\alpha_1 = 0 \in \mathbb{D}$, $n_1 = 2$, and $(c_{1,0}, c_{1,1}) = (0, 1)$, the literal formula defines an operator $T_{\mathrm{lit}}$ satisfying $T_{\mathrm{lit}} k_{0,0} = 0$ and $T_{\mathrm{lit}} k_{0,1} = k_{0,1}$, which neither commutes with the compressed backward shift $S^*|_K$ (since $T_{\mathrm{lit}} S^* k_{0,1} = T_{\mathrm{lit}} k_{0,0} = 0 \neq k_{0,0} = S^* k_{0,1} = S^* T_{\mathrm{lit}} k_{0,1}$) nor has matrix $D$ in the basis $\{k_{0,0}, k_{0,1}\}$. Using the intended index $\bar{c}_{i, m - k}$ defines $T_{\mathrm{rep}} k_{0,0} = 0$, $T_{\mathrm{rep}} k_{0,1} = k_{0,0}$, which commutes with $S^*|_K$ and has representing matrix $D$ (with Takahashi matrix $\mathrm{diag}(1, 0) \ge 0$).
3. **Compiling Lean counterexample** (`Papers/arxiv_1412_0027/Errata.lean`):
   - `Papers.arxiv_1412_0027.erratum_operator_index_counterexample`
4. **Amended definition and theorems** (`Papers/arxiv_1412_0027/SarasonModel.lean`):
   - `Papers.arxiv_1412_0027.sarasonModelOp`, `Papers.arxiv_1412_0027.sarasonModelOp_basis`, `Papers.arxiv_1412_0027.toMatrix_sarasonModelOp`, and `Papers.arxiv_1412_0027.sarasonModelOp_commute_modelBackwardShift`.

## Source & Attribution

- **Title**: *Une note sur l'article de S. Takahashi*
- **Author**: Tran Duc-Anh (Department of Mathematics, Hanoi National University of Education)
- **Source**: [arXiv:1412.0027v3](https://arxiv.org/abs/1412.0027v3) (math.CV, submitted `2014-11-28`, revised `2015-09-03`; staged LaTeX source in `main.tex`)
- **Copyright Status**: Public domain dedication under CC0 1.0 (no explicit copyright notice appears in `main.tex`).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1412_0027/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, and proofs into Lean 4 while supplying formal counterexamples and repaired statements for three literal statement discrepancies. No endorsement by or affiliation with the original author is implied.

## Overview & Mathematical Scope

- **Paper modules**: `Papers.arxiv_1412_0027.{Defs,SarasonModel,TakahashiComparison,Errata}`
- **Canonical Hardy-space carriers**: Built directly on `TauCeti.HardySpace`, `TauCeti.hardyMultiplierAlgebra`, `TauCeti.modelSpace`, and `TauCeti.HardySpace.genSzegoKernel`, together with the multi-pole Jordan basis theory in [`ModelSpaceBasis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/ModelSpaceBasis.lean) and Sarason's generalized interpolation theorem in [`Sarason.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/Sarason.lean).
- **Statement discrepancies**: Three literal discrepancies in `main.tex` are shown not to hold as stated via counterexample in [`Errata.lean`](Papers/arxiv_1412_0027/Errata.lean) and resolved cleanly in the formalized definitions and main theorems; see `## Formalization Notes`. In particular, both closed-disk interpolation (`Metric.closedBall (0 : ℂ) 1`) and open-disk interpolation (`Metric.ball (0 : ℂ) 1`, with the sharp condition `‖c i ⟨0, hi⟩‖ < 1` whenever `0 < n i`) are formalized.

## Module Breakdown

| File | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_1412_0027/Defs.lean) | 978 | Closed-disk and open-disk interpolation predicates (`HasClosedDiskInterpolation`, `HasDiskInterpolation`), asymptotic-to-derivative equivalence, maximum modulus dichotomy, bivariate Taylor coefficients `takahashiGammaEntry` of `(1 - z \bar{\zeta})⁻¹`, and Hermitian Takahashi matrix `A = \Gamma - C \Gamma Cᴴ` |
| [`SarasonModel.lean`](Papers/arxiv_1412_0027/SarasonModel.lean) | 951 | Upper-triangular Toeplitz matrix `D = Cᴴ` (`sarasonCoeffMatrix`), model-space operator `sarasonModelOp` on `TauCeti.modelSpace`, backward-shift commutation, Sarason contractivity / Loewner positivity criterion, Gram matrix `G`, and quadratic-form equivalence for `G - Dᵀ G \bar{D} ≥ 0` |
| [`TakahashiComparison.lean`](Papers/arxiv_1412_0027/TakahashiComparison.lean) | 442 | Conjugate differentiation commutation, entrywise identity `a_{mn} = \overline{⟪k_{β, n}, k_{α, m}⟫_ℂ}`, matrix comparison `G - Dᵀ G \bar{D} = \overline{\Gamma - C \Gamma C^*}`, closed-disk and open-disk Takahashi main theorems, and non-degenerate multi-point & obstruction witnesses |
| [`Errata.lean`](Papers/arxiv_1412_0027/Errata.lean) | 395 | Compiling counterexamples on `Complex`, `Matrix`, and `TauCeti.modelSpace` carriers for the three statement discrepancies in `main.tex` |
| [`PaperLib/Analysis/Complex/HardySpace/ModelSpaceBasis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/ModelSpaceBasis.lean) | 730 | Supporting variable-multiplicity pole tuples, `TauCeti.modelSpacePoleBasis`, generalized Szegő kernel pairings, adjoint Toeplitz actions, and Cauchy integral representations |
| [`PaperLib/Analysis/Complex/HardySpace/Sarason.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/Sarason.lean) | 1,291 | Supporting general inner model spaces `K_θ`, Sarason–Parrott one-step contractive lifting, `TauCeti.sarason_interpolation`, and `TauCeti.sarason_disk_interpolation` |

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, *Problème* (Eq. (1), `main.tex:114-122`) | `Defs.lean`, `Errata.lean` | `Papers.arxiv_1412_0027.HasClosedDiskInterpolation`, `Papers.arxiv_1412_0027.HasDiskInterpolation`, `Papers.arxiv_1412_0027.hasClosedDiskInterpolation_iff_iteratedDeriv`, `Papers.arxiv_1412_0027.hasDiskInterpolation_iff_iteratedDeriv`, `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation`, `Papers.arxiv_1412_0027.erratum_probleme_literal_counterexample` |
| Sec. 2, Bivariate expansion & $\Gamma, C, A$ (Eq. (2), `main.tex:124-144`) | `Defs.lean` | `Papers.arxiv_1412_0027.takahashiGammaEntry`, `Papers.arxiv_1412_0027.takahashiGammaEntry_eq_sum`, `Papers.arxiv_1412_0027.hasSum_takahashiGammaEntry_one_sub_mul_conj`, `Papers.arxiv_1412_0027.starRingEnd_takahashiGammaEntry`, `Papers.arxiv_1412_0027.takahashiGamma`, `Papers.arxiv_1412_0027.takahashiCoeffBlock`, `Papers.arxiv_1412_0027.takahashiCoeffMatrix`, `Papers.arxiv_1412_0027.takahashiMatrix`, `Papers.arxiv_1412_0027.takahashiMatrix_isHermitian`, `Papers.arxiv_1412_0027.takahashiIndex_card` |
| Sec. 2, Théorème 3 (*Condition de S. Takahashi*, `main.tex:146-150`) | `TakahashiComparison.lean`, `Errata.lean` | `Papers.arxiv_1412_0027.takahashi_closedDisk_interpolation_iff`, `Papers.arxiv_1412_0027.takahashi_disk_interpolation_iff`, `Papers.arxiv_1412_0027.takahashi_witness_multiPoint`, `Papers.arxiv_1412_0027.takahashi_witness_infeasible`, `Papers.arxiv_1412_0027.takahashi_witness_boundary_obstruction`, `Papers.arxiv_1412_0027.erratum_open_disk_target_counterexample` |
| Sec. 3, Model space $K$, reproducing kernels & Cauchy integral (`main.tex:158-199`) | `ModelSpaceBasis.lean` | `TauCeti.poleTuple`, `TauCeti.modelSpace_poleTuple_eq_span`, `TauCeti.modelSpacePoleBasis`, `TauCeti.finrank_modelSpace_poleTuple`, `TauCeti.HardySpace.iteratedDeriv_diskFunction_eq_circleIntegral`, `TauCeti.HardySpace.inner_genSzegoKernel_eq_intervalIntegral_of_continuousOn` |
| Sec. 3, Action of $M_\phi^*$, matrix $D$, operator $T$ (`main.tex:200-235`) | `ModelSpaceBasis.lean`, `SarasonModel.lean`, `Errata.lean` | `TauCeti.HardySpace.adjoint_toeplitz_genSzegoKernel`, `Papers.arxiv_1412_0027.sarasonCoeffBlock`, `Papers.arxiv_1412_0027.sarasonCoeffMatrix`, `Papers.arxiv_1412_0027.toMatrix_adjoint_toeplitz_modelSpace_eq_sarasonCoeffMatrix`, `Papers.arxiv_1412_0027.sarasonModelOp`, `Papers.arxiv_1412_0027.sarasonModelOp_basis`, `Papers.arxiv_1412_0027.toMatrix_sarasonModelOp`, `Papers.arxiv_1412_0027.sarasonModelOp_commute_modelBackwardShift`, `Papers.arxiv_1412_0027.erratum_operator_index_counterexample` |
| Sec. 3, *Condition d'interpolation* & $G - D^T G \bar{D} \ge 0$ (Eq. (4), `main.tex:237-264`) | `Sarason.lean`, `SarasonModel.lean` | `TauCeti.sarason_disk_interpolation`, `TauCeti.exists_hardyMultiplier_of_differentiableOn_ball`, `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_contraction`, `Papers.arxiv_1412_0027.norm_le_one_iff_zero_le_one_sub_adjoint_comp`, `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_one_sub_adjoint_comp_nonneg`, `Papers.arxiv_1412_0027.sarasonGram`, `Papers.arxiv_1412_0027.sarasonGramDiff`, `Papers.arxiv_1412_0027.sarasonGramDiff_quadratic_form`, `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_contraction`, `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff`, `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff` |
| Sec. 4, Conjugate comparison $G = \bar{\Gamma}$ & $A = \overline{G - D^T G \bar{D}}$ (`main.tex:267-296`) | `TakahashiComparison.lean` | `Papers.arxiv_1412_0027.conj_iteratedDeriv_conj_comp_conj`, `Papers.arxiv_1412_0027.takahashiGammaEntry_eq_conj_inner_genSzegoKernel`, `Papers.arxiv_1412_0027.takahashiGamma_eq_map_conj_sarasonGram`, `Papers.arxiv_1412_0027.sarasonGram_eq_map_conj_takahashiGamma`, `Papers.arxiv_1412_0027.sarasonGramDiff_eq_map_conj_takahashiMatrix`, `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix` |

## Verification Commands

```bash
lake build --no-ansi -q Papers.arxiv_1412_0027.Defs Papers.arxiv_1412_0027.SarasonModel Papers.arxiv_1412_0027.TakahashiComparison Papers.arxiv_1412_0027.Errata
lake exe runLinter --no-build Papers.arxiv_1412_0027.Defs Papers.arxiv_1412_0027.SarasonModel Papers.arxiv_1412_0027.TakahashiComparison Papers.arxiv_1412_0027.Errata
lake exe module-system Papers/arxiv_1412_0027/Defs.lean Papers/arxiv_1412_0027/SarasonModel.lean Papers/arxiv_1412_0027/TakahashiComparison.lean Papers/arxiv_1412_0027/Errata.lean
lake exe axioms --module Papers.arxiv_1412_0027.Defs --module Papers.arxiv_1412_0027.SarasonModel --module Papers.arxiv_1412_0027.TakahashiComparison --module Papers.arxiv_1412_0027.Errata
```
