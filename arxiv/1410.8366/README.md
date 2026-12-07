# Lean 4 Formalization of *On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA* (arXiv:1410.8366)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA*
- **Author(s)**: Mohammad Ali Sedaghat, Ralf Müller, and Farokh Marvasti
- **Source**: https://arxiv.org/abs/1410.8366
- **Source Paper License**: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Copyright**: Copyright © 2014 Mohammad Ali Sedaghat, Ralf Müller, and Farokh Marvasti (retained under CC-BY-4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Attribution

- **Title**: On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA
- **Author(s)**: Mohammad Ali Sedaghat, Ralf Müller, Farokh Marvasti
- **Source**: arXiv:1410.8366v1 — https://arxiv.org/abs/1410.8366
- **Copyright**: Copyright (c) 2014 Mohammad Ali Sedaghat, Ralf Müller, Farokh Marvasti
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer**: The original paper is provided without warranties under CC BY 4.0.
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from arXiv:1410.8366v1; mathematical definitions, lemmas, theorems, corollaries, and appendices were translated and proved in Lean 4 on top of Mathlib and TauCeti. No endorsement by the original authors is implied. Machine-readable metadata is recorded in `Papers/arxiv-1410.8366/formalization.yaml`.

## Overview

This directory contains a complete, zero-`sorry`, zero-megatheorem Lean 4 formalization of Sedaghat, Müller, and Marvasti, *"On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA"* (`arXiv:1410.8366v1`). Every numbered lemma and theorem in `ITpaper2.tex` (Lemmas 1–4 and Theorems 1–4), together with Appendices A–D, the binary efficiency lower-bound corollary Eq. (45), the detecting-matrix characterizations Eqs. (62)–(67), the Lindström / Erdős–Rényi converse Eq. (68), Alishahi et al. (`[12, Lemma 3]`, Eq. (74)), and the complex QPSK example, is proved unconditionally under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-1410.8366.lean` | Umbrella module re-exporting all leaf modules |
| `Papers/arxiv_1410_8366/Defs.lean` | Synchronous CDMA channel model Eq. (1), correlation matrix `R = Hᵀ H`, ternary error vectors, Hamming weight, optimum asymptotic multiuser efficiency `η(H)` Eq. (3), logarithmic loading factor `ζ = K / (N log_3 K)`, random spreading ensembles, `IsDetectingMatrix` Eq. (62), and `rationalRank` |
| `Papers/arxiv_1410_8366/AnalyticBounds.lean` | Binary entropy Eq. (17) and bounds (Eqs. (16), (22), (29), Appendix C Eqs. (88)–(89)), central binomial probability `p(j)` Eq. (14), Appendix B monotonicity and mode bounds Eqs. (85)–(87), Appendix D Robbins–Stirling bounds Eqs. (30), (90)–(91), Cramér–Chernoff Binomial lower-tail inequality (used in Eqs. (18) and (37)), and unified two-range union-bound summability (`summable_two_range_union_bound`) |
| `Papers/arxiv_1410_8366/BinarySpreading.lean` | Equal-weight product-law invariance (Appendix A Eq. (84), Lemma 3), odd/even weight energy bounds (Lemmas 1, 2, and 4; Eqs. (6)–(10)), exact Binomial zero-count law Eqs. (13)–(14), and almost-sure efficiency theorems for binary antipodal spreading (Theorems 1 and 2, lower-bound corollary Eq. (45)) |
| `Papers/arxiv_1410_8366/GaussianSpreading.lean` | Gaussian row-sum law Eq. (49), `χ²_N` quadratic-form law Eq. (50), Cramér–Chernoff `χ²_N` lower and upper tail bounds, and almost-sure convergence `η(H_K) → 1` under Gaussian spreading for `ζ < 1 / 2` (Theorem 3) |
| `Papers/arxiv_1410_8366/DetectingMatrices.lean` | Null-space and difference-set characterizations Eqs. (62)–(67), efficiency bridges (`¬IsDetectingMatrix` implies `η = 0`, `η > 0` implies `IsDetectingMatrix`), Erdős–Rényi random binary corollary, vanishing-efficiency detecting sequence, and Lindström / Erdős–Rényi converse Eq. (68) |
| `Papers/arxiv_1410_8366/FiniteAlphabetDetecting.lean` | Unconditional combinatorial proof of Alishahi et al. (`[12, Lemma 3]`, Eq. (74)), Theorem 4 over any characteristic-zero field `F` (`ℝ`, `ℂ`), scaled version, and complex QPSK example (`rationalRank = 2`, threshold `ζ < 1`) |

## Paper-to-Lean Mapping

All equation numbers below follow the compiled numbering of `ITpaper2.tex` (`arXiv:1410.8366v1`).

| Paper Item (`ITpaper2.tex`) | Compiled Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| System model `y = H b + n`, `R = Hᵀ H`, `η` | Section II, Eqs. (1)–(3) | `cdmaReceivedVector`, `correlationMatrix`, `errorEnergy`, `optAsymptoticMultiuserEfficiency` | `Defs.lean` |
| Union bound on `P(E_K)` | Section II, Eqs. (4)–(5) | `efficiency_lt_event_eq_biUnion`, `measure_efficiency_lt_le_sum` | `BinarySpreading.lean` |
| Loading factor `ζ = K / (N log_3 K)` | Sections II–III, Eqs. (33), (60), (83) | `loadingFactorLog3` | `Defs.lean` |
| **Lemma 1** | Section II-A, Eqs. (6)–(7) | `lemma_1`, `one_le_errorEnergy_of_odd_weight` | `BinarySpreading.lean` |
| **Lemma 2** | Section II-A, Eqs. (8)–(10) | `lemma_2`, `four_mul_errorWeight_div_le_errorEnergy_of_even_weight` | `BinarySpreading.lean` |
| **Lemma 3** | Section II-A & Appendix A, Eq. (84) | `lemma_3`, `lemma_3_symmetric_pdf`, `prob_errorEnergy_lt_eq_of_same_weight` | `BinarySpreading.lean` |
| **Theorem 1** | Section II-A, Eqs. (11)–(36) | `theorem_1` | `BinarySpreading.lean` |
| **Theorem 2** | Section II-A, Eqs. (37)–(44) | `theorem_2` | `BinarySpreading.lean` |
| **Lemma 4** | Section II-A (proof of Theorem 2) | `lemma_4` | `BinarySpreading.lean` |
| Binary efficiency lower bound | Section II-A, Eq. (45) | `binary_efficiency_lower_bound_cor` | `BinarySpreading.lean` |
| Binary entropy & Binomial tail bounds | Section II-A, Eqs. (17)–(18), (22), (24), (29), (37), (42) | `binEntropyBits`, `binEntropyBits_add_self_le_small`, `binEntropyBits_add_self_le_log_three`, `rpow_four_sub_mul_one_sub_rpow_le`, `binomial_lower_tail_le` | `AnalyticBounds.lean` |
| **Theorem 3** | Section II-B, Eqs. (46)–(61) | `theorem_3`, `hasLaw_mulVec_gaussianSpreading`, `hasLaw_scaled_errorEnergy_chiSquared` | `GaussianSpreading.lean` |
| Detecting characterizations | Section III, Eqs. (62)–(67) | `IsDetectingMatrix`, `isDetectingMatrix_iff_null_inter_vecDiffSet`, `vecDiffSet_pair`, `isDetectingMatrix_pair_iff_ternary`, `isDetectingMatrix_pair_real_iff` | `Defs.lean`, `DetectingMatrices.lean` |
| Efficiency & detecting bridges | Section III | `optAsymptoticMultiuserEfficiency_eq_zero_of_not_isDetectingMatrix`, `isDetectingMatrix_of_optAsymptoticMultiuserEfficiency_pos`, `ae_eventually_isDetectingMatrix_binary`, `exists_detecting_seq_efficiency_tendsto_zero` | `DetectingMatrices.lean` |
| Lindström converse | Section III, Eq. (68) | `detecting_ternary_scaled_log_bound`, `converse_not_detecting_and_efficiency_zero_of_loadingFactor_gt` | `DetectingMatrices.lean` |
| Alishahi et al. `[12, Lemma 3]` | Section III, Eq. (74) | `alishahi_lemma_3` | `FiniteAlphabetDetecting.lean` |
| **Theorem 4** | Section III, Eqs. (69)–(83) | `theorem_4`, `theorem_4_scaled` | `FiniteAlphabetDetecting.lean` |
| Complex QPSK example (`ζ < 1`) | Section III (after Theorem 4) | `qpskAlphabet`, `rationalRank_qpskAlphabet`, `ae_eventually_isDetectingMatrix_qpsk` | `FiniteAlphabetDetecting.lean` |
| Appendix A | Equal-weight law, Eq. (84) | `hasLaw_mulVec_eq_pi_rowSum`, `map_mulVec_eq_of_isIIDSymmetricSpreading` | `BinarySpreading.lean` |
| Appendix B | Central binomial bounds, Eqs. (85)–(87) | `centralBinomProb_succ_div`, `centralBinomProb_le_half`, `floor_half_le_floor_mul_one_sub_centralBinomProb` | `AnalyticBounds.lean` |
| Appendix C | Entropy binomial bound, Eqs. (16), (88)–(89) | `choose_le_two_rpow_binEntropyBits` | `AnalyticBounds.lean` |
| Appendix D | Robbins–Stirling bounds, Eqs. (30), (90)–(91) | `robbins_stirling_bounds`, `centralBinomProb_le_exp_div_pi_sqrt` | `AnalyticBounds.lean` |

## Formalization Notes

- **Theorem 4 (full-support convention for `Σ`, Section III):** Theorem 4 states that `ψ` is a zero-mean symmetric non-degenerate probability distribution on a symmetric finite set `Σ` and expresses the loading threshold in terms of `rank(Σ)`. Following the standard support convention `Σ = supp(ψ)` (so unattained zero-mass elements are not adjoined to `Σ`), `IsSymmetricNonDegenerateDistOn` records `atom_ne_zero : ∀ x ∈ S, ψ {x} ≠ 0` alongside `zero_lt_one : ψ {0} < 1`. Adjoining zero-mass rationally independent elements to `Σ` (for instance `Σ = {1, -1, √2, -√2}` of rational rank `2` with Rademacher `ψ` supported on `{±1}`) leaves `P(∑_{r=1}^j X_r = 0)` decaying only as `Θ(j^{-1/2})` rather than `O(j^{-rank(Σ)/2})` in Eq. (74).
- **Theorems 1–4 and Section III converse (uniform loading-factor separation):** Where the paper states that `ζ = K / (N log_3 K)` is "kept less than `c`" (Theorems 1–4 and Eq. (45)) or "kept greater than `(log_2 3) / 2`" (Section III converse after Eq. (68)), the Lean theorems formalize this condition as eventual uniform separation from the threshold: `∃ ζ₀ < c, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀` (and `∃ ζ₁ > (Real.log 3 / Real.log 2) / 2, ∀ᶠ K in atTop, ζ₁ ≤ loadingFactorLog3 K (N K)` in `converse_not_detecting_and_efficiency_zero_of_loadingFactor_gt`).
- **Theorem 3 (Gaussian spreading proof via two-sided `1 ± ε` Chernoff bounds, Section II-B):** While unit-norm binary antipodal columns satisfy `η(H) ≤ 1` deterministically, i.i.d. `𝒩(0, 1 / N)` Gaussian columns have random squared norms distributed as `χ²_N / N`, so `η(H)` can exceed `1` with positive probability and the weight-`1` event `P(x_1ᵀ R x_1 < 1) = P(χ²_N < N)` does not decay exponentially in `N` (contrast Eqs. (47)–(48), which refer to the `1 - ε` tail bound from `[tse2000optimum]`). In `GaussianSpreading.lean`, `theorem_3` proves the exact conclusion `η(H_K) → 1` almost surely for `ζ < 1 / 2` directly via two-sided `1 ± ε` Cramér–Chernoff bounds for `χ²_N` (`chiSquared_lower_tail_le` and `chiSquared_upper_tail_le`) combined with Borel–Cantelli over `ε = 1 / (n + 2)`.
