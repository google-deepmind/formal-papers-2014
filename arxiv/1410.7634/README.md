# Formalization of `arXiv:1410.7634v1`: A Note on the Strong Convergence of Two-Dimensional Walsh-Fourier Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Documented discrepancies against `main.tex` (`arXiv:1410.7634v1`), George Tephnadze, *A note on the strong convergence of two-dimensional Walsh-Fourier series*, Proc. A. Razmadze Math. Inst. 162 (2013), 93--97.

### 1. Constant in Fine's Binary-Variation Cesàro Asymptotic (`main.tex` L295--296)

- **Source statement**: In the proof of Theorem 1 (`main.tex` L295--296), the paper cites Fine (1949) and writes:
  $$\frac{1}{n \log n} \sum_{k=1}^{n} V(k) = \frac{1}{4 \log 2} + o(1),$$
  using natural logarithms (`\log` as in $\log^2(n+1)$ and Theorem 1's denominator).
- **Note**: The constant on the right-hand side is off by a factor of $2$. By N. J. Fine, *On the Walsh functions*, Trans. Amer. Math. Soc. 65 (1949), Theorem IV (stated there with base-$2$ logarithm, $\frac{1}{n \log_2 n} \sum_{k=1}^n V(k) = \frac{1}{2} + o(1)$), rewriting in terms of the natural logarithm $\log n = \log 2 \cdot \log_2 n$ gives $\frac{1}{2 \log 2}$ rather than $\frac{1}{4 \log 2}$. Indeed, at dyadic powers $n = 2^m$, the exact block sum is $\sum_{k=1}^{2^m} V(k) = (m + 1) 2^{m-1} + 2$, so dividing by $2^m \log(2^m) = m 2^m \log 2$ yields $\frac{1}{2 \log 2} + o(1)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_1410_7634.cesaro_binaryVariation_erratum_counterexample` (`Papers/arxiv_1410_7634/StrongDivergence.lean`) proves `¬ Filter.Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n)) Filter.atTop (nhds (1 / (4 * Real.log 2)))`.
  - `Papers.arxiv_1410_7634.cesaro_binaryVariation_sharp` (`Papers/arxiv_1410_7634/StrongDivergence.lean`, proved from `Vilenkin.tendsto_cesaro_binaryVariation`) establishes the sharp limit `1 / (2 * Real.log 2)`.
- **Impact on Theorem 1**: Since $\frac{1}{2 \log 2} > \frac{1}{4 \log 2}$, Theorem 1 remains unconditionally true as stated. (We also note for clarity the minor typographic dummy-index misprint `n = 2^n + 1` for `k = 2^n + 1` in the summation lower limits at `main.tex` L303 and L306.)

## Source & Attribution

- **Title**: *A note on the strong convergence of two-dimensional Walsh-Fourier series*
- **Author(s)**: George Tephnadze
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1410.7634v1 (`arXiv:1410.7634v1`); Proceedings of A. Razmadze Mathematical Institute, 162, (2013), 93-97
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

All definitions, cited preliminary identities, and theorems in `main.tex` (with respect to `arXiv:1410.7634v1`) are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_1410_7634`:

- **Definitions and cited identities** (`Defs.lean`): the Walsh group `WalshGroup = Vilenkin.Group (fun _ ↦ 2)`, normalized Haar and product Haar measures `walshHaar` and `walshHaar2`, dyadic neighborhoods `dyadicInterval` and `dyadicOriginInterval`, binary length `binaryLength`, binary variation `binaryVariation`, Rademacher functions `rademacher`, real-valued Walsh--Paley functions `walsh`, Walsh--Dirichlet kernels `walshDirichlet`, Lebesgue constants `lebesgueConst`, the dyadic Dirichlet kernel identities (`walshDirichlet_two_pow`, `walshDirichlet_add_two_pow`), two-sided Schipp--Wade--Simon--Pál Lebesgue-constant bounds (`lebesgueConst_two_sided`), two-dimensional Walsh--Fourier coefficients `walshCoeff2D` and rectangular partial sums `partialSum2D`, dyadic maximal operator `dyadicMaximal2D`, dyadic Hardy spaces `MemHardy2D` / `hardyNorm2D`, and Weisz's maximal characterization `hardyNorm2D_one_eq_integral_sup_partialSum2D`.
- **Theorem G** (`AtomWeights.lean`, `AtomBounds.lean`, `GoginavaGogoladze.lean`): full proof of the Goginava--Gogoladze strong-convergence inequality `goginava_gogoladze` on `H_1(G^2)` via two-dimensional atomic decomposition, four-region kernel/Bessel estimates, and a gliding-hump completeness argument for the uniform constant, plus non-vacuity check `goginava_gogoladze_constOne_nonvacuous`.
- **Theorem 1** (`StrongDivergence.lean`): explicit test polynomials `testPoly n`, Fourier coefficient support `walshCoeff2D_testPoly`, Hardy norm identity `hardyNorm2D_testPoly`, shifted quadratic partial sums `partialSum2D_testPoly_eq`, lower bound `integral_norm_partialSum2D_testPoly_ge`, and strong divergence on the unit ball of `H_1(G^2)` proved both in finitary unboundedness form (`strongDivergence_partialSum_unbounded`) and extended-real `ℝ≥0∞` supremum-series form (`strongDivergence_ennreal_iSup_eq_top`), together with the Fine binary-variation Cesàro counterexample and sharp asymptotic repair (`## Formalization Notes`).

## Module Map

- [Papers/arxiv_1410_7634.lean](Papers/arxiv_1410_7634/) — root re-export module for `Papers.arxiv_1410_7634`.
- [Defs.lean](Papers/arxiv_1410_7634/Defs.lean) — paper definitions, notation bridges, and cited identities.
- [AtomWeights.lean](Papers/arxiv_1410_7634/AtomWeights.lean) — logarithmic weights, dyadic block Cauchy--Schwarz bounds, four-region splitting, coordinate symmetry, and fiber projections.
- [AtomBounds.lean](Papers/arxiv_1410_7634/AtomBounds.lean) — uniform strong-convergence bound across 2D dyadic `1`-atoms.
- [GoginavaGogoladze.lean](Papers/arxiv_1410_7634/GoginavaGogoladze.lean) — proof of Theorem G and non-vacuity verification.
- [StrongDivergence.lean](Papers/arxiv_1410_7634/StrongDivergence.lean) — test polynomials, proof of Theorem 1, and Fine Cesàro formalization note lemmas.
- [Formalization Notes](#formalization-notes) — documented source statement discrepancy and formal repair.
