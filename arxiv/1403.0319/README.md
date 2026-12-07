# A New Approach to Steiner Symmetrization of Coercive Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Youjiang Lin, Gangsong Leng, Lujun Guo
- **Title**: *A new approach to Steiner symmetrization of coercive convex functions*
- **Identifier**: `arXiv:1403.0319v1` (`math.DG`)

## Formalization Notes

All numbered definitions, claims, lemmas, propositions, and theorems in Youjiang Lin, Gangsong Leng,
and Lujun Guo, *A new approach to Steiner symmetrization of coercive convex functions*
(`arXiv:1403.0319v1`) hold as stated under their hypotheses. One prose comparison following
Example 1 requires a boundary-point refinement:

### 1. Nonzero Equality Points in Example 1 (`new3.tex:1216`, `arXiv:1403.0319v1`)

- **Location**: Section 3.1, prose immediately following Example 1 (`new3.tex:1184–1216`,
  accompanying equations (3.1)–(3.4) and Figure 1).
- **Source statement**: For the one-dimensional coercive convex function
  $$f(x) = \begin{cases} x^3 & \text{if } x \ge 0, \\ x^2 & \text{if } x \le 0, \end{cases}$$
  line 1216 remarks: *"In the figure, we can find that the level sets of $Sf$ and $f$ have the same
  size and $Sf > \widetilde{S}f$."*
- **Refinement**: Weak inequality $\widetilde{S}f(x) \le Sf(x)$ holds for every $x \in \mathbb{R}$,
  and at the origin $Sf(0) = \widetilde{S}f(0) = 0$. In addition, equality holds at the two nonzero
  points $x = \pm \frac{10}{27}$, where the optimal convex weight in Definition 3 equals
  $\lambda_0 = \frac{1}{2}$ (specifically, $3y^{2/3} = 2y^{1/2}$ at $y = \left(\frac{2}{3}\right)^6
  = \frac{64}{729}$, which corresponds to $|x| = g(y) = \frac{1}{2}(y^{1/3} + y^{1/2}) =
  \frac{1}{2}\left(\frac{4}{9} + \frac{8}{27}\right) = \frac{10}{27}$). At $x = \pm \frac{10}{27}$,
  both $Sf(x)$ and $\widetilde{S}f(x)$ take the exact value $\frac{64}{729}$. Because the difference
  $Sf(x) - \widetilde{S}f(x)$ vanishes to second order at $|x| = \frac{10}{27}$, the tangency is
  visually indistinguishable at plot resolution in Figure 1.
- **Formalization** (`Papers/arxiv_1403_0319/SymmetryProps.lean`, under standard Lean axioms):
  - Standing-hypothesis witness: `Papers.arxiv_1403_0319.example1Fun_isCoerciveConvexReal` proves
    that `example1Fun` satisfies `IsCoerciveConvexReal`.
  - Nonzero equality witness: `Papers.arxiv_1403_0319.example1_equality_at_ten_div_twentyseven`
    proves that both `steinerSymm1D` and `tildeSteinerSymm1D` of `example1Fun` at $x = \frac{10}{27}$
    equal $\frac{64}{729}$.
  - Adjusted formulation: `Papers.arxiv_1403_0319.example1_tildeSteiner_lt_steiner_iff` proves for all
    $x \in \mathbb{R}$ that $\widetilde{S}f(x) < Sf(x) \iff x \neq 0 \land |x| \neq \frac{10}{27}$.
  - No downstream results depend on this illustrative prose comparison.

## Source & Attribution

- **Title**: *A new approach to Steiner symmetrization of coercive convex functions*
- **Author(s)**: Youjiang Lin, Gangsong Leng, Lujun Guo
- **Copyright**: Copyright © 2014 Youjiang Lin, Gangsong Leng, Lujun Guo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.0319 (`arXiv:1403.0319v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

Every compiled definition, lemma, claim, proposition, theorem, remark, and explicit calculation in
`arXiv:1403.0319v1` (`new3.tex`) is formalized in `namespace Papers.arxiv_1403_0319` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), working directly on finite-
dimensional real inner product spaces (`EuclideanSpace ℝ (Fin n)` and general `[InnerProductSpace ℝ E]`),
Lebesgue measure (`MeasureTheory.volume`), extended-real convex potentials (`E → EReal`), and
Fenchel–Legendre conjugates.

Notes on expository elements and prose comparisons:
- **Example 1 (`new3.tex:1184–1216`)**: All closed-form formulas in equations (3.1)–(3.4) are proved
  in `SymmetryProps.lean`. For the prose remark `$Sf > \widetilde{S}f$` accompanying the MATLAB plot
  in Figure 1 (`new3.tex:1214–1220`), equality holds both at $x = 0$ and at the two nonzero chord
  points $x = \pm 10/27$ (where $Sf(\pm 10/27) = \widetilde{S}f(\pm 10/27) = 64/729$); both the
  counterexample to strict inequality at $x = 10/27$ and the exact biconditional
  $\widetilde{S}f(x) < Sf(x) \iff x \neq 0 \land |x| \neq 10/27$ are proved in `SymmetryProps.lean`
  and documented in `## Formalization Notes`.
- **Table 1 (`new3.tex:189–218, 1262–1265`)**: Properties 1–5 and Property 7 (existence of an
  iterated Steiner symmetrization sequence converging to a radial convex profile) are proved in
  `HigherDimProps.lean`, `SymmetryProps.lean`, and `RadialRearrangement.lean`. Row 6 ($L^1$
  non-expansiveness of level-set Steiner symmetrization, cited in `new3.tex:1262–1265` from
  Brascamp–Lieb–Luttinger, Burchard, and Fortier and inherited via Theorem 3.2) is background
  literature context not re-proved as a separate standalone theorem in the preprint.

## Module & Result Map

| Module | Contents & Paper Correspondence (`new3.tex`) |
|:--- |:--- |
| `Papers/arxiv_1403_0319/Defs.lean` | Coercive convex functions (`IsCoerciveConvex`, `IsCoerciveConvexReal`, `isBounded_sublevel_iff_tendsto_cobounded`), effective domain (`effectiveDomain`), epigraph (`epigraph`), Definition 1 (`barSteinerSymm`, eq. (1.1)), Definition 2 (`tildeSteinerSymm`, `tildeSteinerSymm1D`, eq. (1.2)), Definition 3 (`steinerSymm`, `steinerSymm1D`, eqs. (1.3), (2.1)), Legendre transform (`legendreTransform`, `legendreTransformAbout`), and log-concave polarity (`polarFuncAbout`, eq. (4.1)). |
| `Papers/arxiv_1403_0319/OneDimReal.lean` | Lemma 1 (`lemma_b14`, parts (i)–(v): `coerciveConvexReal_inf_attained`, `coerciveConvexReal_strictAntiOn_and_strictMonoOn`, `coerciveConvexReal_bounds_of_eq`, `coerciveConvexReal_rightDeriv_signs`, `coerciveConvexReal_same_length_interval_ge`), Claim 1 (eq. (2.9), `exists_weight_rightDeriv_eq_zero`), and Theorem 1 in the real-valued case $\mathrm{dom}\,f = \mathbb{R}$ (`steinerSymm1D_real_isCoerciveConvex`, `steinerSymm1D_real_volume_sublevel`, `steinerSymm1D_real_volume_strictSublevel`). |
| `Papers/arxiv_1403_0319/OneDimExtended.lean` | Minimax reformulation (`steinerSymm1D_eq_iInf_max`), Claim 2 (eqs. (2.29)–(2.31), `claim_d38`, and Case (2) Step 1 eq. (2.25), `steinerSymm1D_eq_shift_of_asymmetric_Ioo`), Theorem 1 (eq. (2.2), `theorem_b10`: coercive convexity, evenness, and $\mathrm{Vol}_1([f \le s]) = \mathrm{Vol}_1([Sf \le s])$ for extended-real coercive convex $f$), Section 2 Remark item 1 (`steinerSymm1D_remark1_cases`), item 2 (eq. (2.36), `effectiveDomain_steinerSymm1D`, `effectiveDomain_steinerSymm`), and 1D item 3 (`closure_epigraph_steinerSymm1D`). |
| `Papers/arxiv_1403_0319/SymmetryProps.lean` | Lemma 2 (`convex_epigraph_of_symm_mono_halfspace`), Lemma 3 (`steinerSymm_preserves_orth_symmetry`), Proposition 2.3 unconditionality (`stdBasisSteinerSymm_isUnconditional`, `exists_iterated_steinerSymm_unconditional`), Proposition 2.4 (`steinerSymm_mono`), Proposition 2.5 (`steinerSymm_isEvenAbout_orthProj`), Section 3.1 (i)–(iii) (`tildeSteinerSymm_le_steinerSymm`, `steinerSymm1D_eq_tildeSteinerSymm1D_of_symm`, `steinerSymm_eq_tildeSteinerSymm_of_slice_symm`), and Example 1 (eqs. (3.1)–(3.4), `example1Fun_isCoerciveConvexReal`, `example1_tildeSteinerSymm1D_eq`, `example1_steinerSymm1D_char`, `example1_equality_at_ten_div_twentyseven`, `example1_tildeSteiner_lt_steiner_iff`). |
| `Papers/arxiv_1403_0319/HigherDimProps.lean` | Claim 3 (`claim_d48`, `claim_d48_euclidean`), Proposition 2.1 (`steinerSymm_isCoerciveConvex`, `proposition_b16`, `proposition_b16_euclidean`), Proposition 2.2 (`lintegral_ennrealExpNegEReal_steinerSymm`, `integral_expNegEReal_steinerSymm`, `proposition_36_euclidean`), Proposition 2.3 coercive convexity (`proposition_40_euclidean`), and $n$-D Section 2 Remark item 3 (eq. (2.37), `closure_epigraph_steinerSymm`). |
| `Papers/arxiv_1403_0319/LevelSetEquiv.lean` | Section 3.2 Lemma 3.1 (`superlevel_barSteinerSymm_exp_neg`, `lemma_c74_euclidean`) and Theorem 3.2 (eqs. (3.5)–(3.6), `expNegEReal_steinerSymm_eq_barSteinerSymm`, `theorem_c72_euclidean`: $e^{-S_u f} = \bar{S}_u(e^{-f})$). |
| `Papers/arxiv_1403_0319/BlaschkeSantaloLemmas.lean` | Section 4 Lemma 4.2 (eq. (4.3), `integral_expNegEReal_legendreTransform_le_steinerSymm`, `integral_expNegEReal_legendreTransform_le_steinerSymm_euclidean`: $\int e^{-\mathcal{L}f} \le \int e^{-\mathcal{L}(S_u f)}$ via Prékopa–Leindler) and Lemma 4.3 (eq. (4.7), `radial_blaschke_santalo`, `radial_blaschke_santalo_euclidean`: radial Blaschke–Santaló inequality). |
| `Papers/arxiv_1403_0319/RadialRearrangement.lean` | Iterated functional Steiner symmetrization `seqSteinerSymmReal` and convergence theorem `exists_steinerSymm_tendsto_radial` (Table 1 Property 7 and radial rearrangement limit for Theorem 4.1). |
| `Papers/arxiv_1403_0319/BlaschkeSantalo.lean` | Legendre–Fenchel and log-concave polarity involutions (`legendreTransformAbout_involutive`, `polarFuncAboutENNReal_involutive`), automatic coercivity from finite Gaussian-type integral (`isCoerciveConvexReal_of_convex_integrable_exp_neg`), Theorem 4.1 (eq. (4.2), `functional_blaschke_santalo`, `theorem_c91_euclidean`, `functional_blaschke_santalo_polar_euclidean`), and the 2D Gaussian equality witness (`gaussian_blaschke_santalo_equality_fin2`). |
| `Papers/arxiv-1403.0319.lean` | Umbrella module re-exporting all submodules above. |
