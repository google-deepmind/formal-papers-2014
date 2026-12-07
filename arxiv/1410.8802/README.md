# Low Rank Matrix Approximation in Linear Time (`arXiv:1410.8802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Sariel Har-Peled, *"Low Rank Matrix Approximation
in Linear Time"* (`arXiv:1410.8802`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

Every compiled definition, lemma, theorem, algorithm, and remark of the paper—including the cited
adaptive sampling theorem of Deshpande–Rademacher–Vempala–Wang (2006), John's asymmetric ellipsoid
theorem, and the quadratic VC-dimension / $\varepsilon$-net sampling lemma—is formalized and proved
in full under `namespace Papers.arxiv_1410_8802`.

## Source & Attribution

- **Title**: *Low Rank Matrix Approximation in Linear Time*
- **Author(s)**: Sariel Har-Peled
- **Copyright**: Copyright © 2014 Sariel Har-Peled (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1410.8802 (`arXiv:1410.8802v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_1410_8802.lean`: Root export module re-exporting all six submodules.
- `Papers/arxiv_1410_8802/Defs.lean`: Core definitions (linear $k$-flats, distances, fitting price
  $\mu_{\mathcal{F}}(P)$, optimal price $\mu_{\mathrm{opt}}(P, k)$ via Eckart–Young–Mirsky),
  Lemma 2.2 (`bestKFlatIn`), Lemma 2.7 (convexity and line extrapolation of squared flat
  distances), Lemma 2.8 ($5c$-approximation extraction), Remark 2.6 geometric bridge, and
  Remark 4.3 Frobenius-norm bridge.
- `Papers/arxiv_1410_8802/JohnEllipsoid.lean`: Unconditional proof of John's asymmetric ellipsoid
  theorem (`exists_john_ellipsoid`), affine-hull orthogonal thickening
  (`exists_thickened_john_ellipsoid`), and the $O(k^2)$ VC-dimension bound for ellipsoid
  complements (`vcDim_quadClass_le`) via Radon's theorem.
- `Papers/arxiv_1410_8802/WeightedSample.lean`: Lemma 2.1 (`bernoulliWeightedSample`,
  `weightedSample_prob_card_mem_Icc`, `batchWeightedSample_prob_valid`) and an unconditional proof
  of Theorem 2.3 (DRVW 2006 adaptive sampling for both exact-size i.i.d. squared-distance samples
  and independent Bernoulli $(s, \mathcal{F})$-samples).
- `Papers/arxiv_1410_8802/AdditiveApprox.lean`: Lemma 2.4 (`guaranteedFlatWithCost`,
  `guaranteedFlat_prob_le`, `guaranteedCost_le`), Lemma 2.5 (`refineFlatWithCost`,
  `refineFlat_prob_le`, `refineCost_le`), and Remark 2.6 (`slowButEasy_prob_le`).
- `Papers/arxiv_1410_8802/SamplingLemma.lean`: Uniform without-replacement subset sampling
  (`uniformSubsetPMF`), hypergeometric / without-replacement concentration, and Lemma 3.1
  (`sampling_lemma`).
- `Papers/arxiv_1410_8802/ApproxFlat.lean`: The recursive algorithm `ApproxFlat` (Figure 1),
  Theorem 4.1 (`approxFlat_main`), Remark 4.2 (`approxFlat_svd_fallback`,
  `approxFlat_fixed_params`, `exists_small_sample_span_approx`), Remark 4.3 (`approxMatrix_main`),
  and a joint non-degenerate non-vacuity witness on a rank-3 dataset of 24 points in $\mathbb{R}^3$.

## Statement Mapping

All declarations live in `namespace Papers.arxiv_1410_8802`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1 (Notations, lines 366–390) | `distToFlat`, `distSqToFlat`, `price`, `priceOn`, `matrixOfPoints`, `pointsOfMatrix`, `projMatrix`, `rowSpace`, `optPrice`, `optFlat`, `isLeast_optPrice_le`, `isLeast_optPrice_eq`, `isLeast_frobenius_sq_optPrice` |
| Lemma 2.1 (`\lemlab{weighted:sample}`, lines 421–434) | `bernoulliWeightedSample`, `weightedSample_prob_card_mem_Icc`, `batchWeightedSampleCost`, `batchWeightedSample_prob_valid` |
| Lemma 2.2 (`\lemlab{flat:extract}`, lines 450–457) | `bestKFlatIn`, `isLeast_price_bestKFlatIn`, `price_eq_add_price_proj`, `extractCost`, `extractCost_le_of_le_dim` |
| Theorem 2.3 (`\thmlab{sample:a}`, lines 483–497) | `iidDistSqSample`, `expect_price_iidSample_le`, `expect_price_bernoulliSample_le`, `sampleACost`, `sampleACost_le` |
| Lemma 2.4 (`\lemlab{guaranteed}`, lines 515–530) | `guaranteedFlatWithCost`, `guaranteedFlat_finrank_eq`, `guaranteedFlat_prob_le`, `guaranteedCost`, `guaranteedCost_le` |
| Lemma 2.5 (`\lemlab{easy}`, lines 568–581) | `refineFlatWithCost`, `refineFlat_finrank_eq`, `refineFlat_cost_le_bound`, `refineFlat_prob_le`, `refineCost`, `refineCost_le` |
| Remark 2.6 (`\remlab{slow:but:easy}`, lines 628–653) | `lInftyApprox_to_l2Price_le`, `slowButEasy_prob_le` |
| Lemma 2.7 (`\lemlab{distance:2}`, lines 658–678) | `distSqToFlat_convex`, `convexOn_distSqToFlat`, `distSqToFlat_line_le` |
| Lemma 2.8 (`\lemlab{extract:k:flat}`, lines 760–768) | `exists_kFlat_subset_price_le`, `exists_kFlat_eq_dim_subset_price_le`, `price_bestKFlatIn_le_five_mul` |
| Section 3 foundations (John's ellipsoid & quadratic VC-dim) | `exists_john_ellipsoid`, `exists_thickened_john_ellipsoid`, `quadClass`, `ellipsoidCompl_mem_quadClass`, `vcDim_quadClass_le` |
| Lemma 3.1 (`\lemlab{r:sample}`, lines 814–824) | `uniformSubsetPMF`, `closestPoints`, `samplingSize`, `samplingSize_le`, `sampling_lemma` |
| Figure 1 (`\figlab{algorithm}`, lines 932–982) | `approxFlatWithCost`, `approxFlat`, `approxMatrix` |
| Theorem 4.1 (`\thmlab{main}`, lines 985–996) | `approxFlat_finrank_eq`, `approxFlat_prob_le`, `approxFlat_cost_le`, `approxFlat_main` |
| Remark 4.2 (lines 1035–1050) | `approxFlat_svd_fallback`, `approxFlat_fixed_params`, `exists_small_sample_span_approx` |
| Remark 4.3 (lines 1052–1074) | `frobenius_norm_approx_of_sq_approx`, `approxMatrix_main` |

## Upstream Libraries Used

- **Mathlib**: `EuclideanSpace`, `Submodule.starProjection`, `Matrix.frobenius_norm_def`,
  `Convex.radon_partition`, `AffineIndependent.card_le_finrank_succ`, `PMF`.
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart` (`truncSVD`,
  `exists_svd_factorization_truncSVD`, `eckart_young_frobenius`, `eckart_young_frobenius_norm`,
  `frobenius_norm_sub_truncSVD_sq`, `tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le`,
  `rank_truncSVD_le`, `singVal_unitary_mul`, `sum_sq_singVal_eq_frobenius_norm_sq`).
- **Cslib**: `Cslib.Probability.PMF` (`uniformOfFintype`, `uniformOfFinset`),
  `Cslib.MachineLearning.PACLearning.VCDimension` (`ConceptClass`, `SetShatters`).
- **CslibFrontier**: `CslibFrontier.Probability.PMF.{Event,Expect,EventBind,Uniform}`,
  `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Chernoff`,
  `CslibFrontier.Probability.StochasticDomination.Adapted`, `CslibFrontier.Probability.Azuma`
  (`seqProcess`, `seqCount`, `seqCount_le_le`), and
  `CslibFrontier.MachineLearning.PACLearning.EpsilonNet` (`IsEpsNet`, `vcSampleSize`,
  `measure_pi_not_isEpsNet_le_of_vcSampleSize_le`).

## Implementation Notes

- **Real-RAM operation counts**: Each randomized algorithm is instrumented as a `PMF` over
  `(output, cost)` pairs counting arithmetic operations along each execution path (projections,
  orthogonalization, low-dimensional SVD, distance evaluations, and weighted sampling), yielding
  explicit finite-sample upper bounds matching all asymptotic running times in the paper.
- **Lemma 2.4 (`guaranteedFlatWithCost`)**: Applying Markov's inequality directly to the
  nonnegative excess `price P H - optPrice P k` yields probability at least `1 / 2` per trial
  using `O(log (1 / δ))` independent samples of size `O(k / ε)`, matching the claimed
  `O(N (k / ε) log (1 / δ))` running time cleanly.
- **Theorem 4.1 (`approxFlat_main`)**: Because every flat in $\mathbb{R}^d$ has dimension at most
  $\min(u + r, d) \le d$, the formalized Real-RAM bound holds for all $1 \le k \le d$,
  $0 < \varepsilon \le 1$, and $0 < \delta \le 1/2$ without needing the side condition
  $k^2 \log(k / \delta) \le d$, and hence directly implies Theorem 4.1 under that condition as well.
