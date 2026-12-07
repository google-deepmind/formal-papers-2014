# A Regularity Lemma and Low-Weight Approximators for Low-Degree Polynomial Threshold Functions

> This formalization is of the published version of the paper (DOI `10.4086/toc.2014.v010a002`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *A Regularity Lemma and Low-Weight Approximators for Low-Degree Polynomial Threshold Functions* by Ilias Diakonikolas, Rocco A. Servedio, Li-Yang Tan, and Andrew Wan (*Theory of Computing*, Vol. 10 (2014), Article 2, pp. 27–53).

All definitions, facts, claims, lemmas, and theorems of the paper — including Carbery–Wright Gaussian polynomial anti-concentration (Theorem 2.4), the Mossel–O'Donnell–Oleszkiewicz invariance principle in Kolmogorov distance (Theorem 2.5), the regularity lemma for degree-$d$ PTFs (Theorem 1.1), low-weight integer-coefficient approximators (Theorem 1.2), and matching $\widetilde{\Omega}(n^d)$ / $\Omega(n^{d-1})$ weight lower bounds (Theorems 4.3–4.5) — are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Regularity Lemma and Low-Weight Approximators for Low-Degree Polynomial Threshold Functions*
- **Author(s)**: Ilias Diakonikolas, Rocco A. Servedio, Li-Yang Tan, and Andrew Wan
- **Copyright**: Copyright © Ilias Diakonikolas, Rocco A. Servedio, Li-Yang Tan, and Andrew Wan (retained under CC BY 3.0).
- **Source**: `toc-v010a002`; DOI: https://doi.org/10.4086/toc.2014.v010a002; *Theory of Computing*, Vol. 10 (2014), Article 2, pp. 27–53 (https://theoryofcomputing.org/articles/v010a002/)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| --- | --- |
| `Papers.toc_v010a002.Defs` | PTF distance, `τ`-regularity, `L₂`-regularity, random restrictions, integer weight, critical index, decision-tree paths |
| `Papers.toc_v010a002.Background` | Theorems 2.1, 2.2, 2.3 (Bonami, hypercontractive tail bound, weak anti-concentration), Fact 3.4, Lemma 3.3 |
| `Papers.toc_v010a002.RegularityLemmas` | Section 3.1: Lemma 3.2, Definition 3.6 (`IsGoodRestriction`), Lemmas 3.5, 3.7, 3.8 |
| `Papers.toc_v010a002.Regularity` | Sections 3.2–3.3: Lemmas 3.9, 3.10, 3.11, Claims 3.12, 3.13, Lemma 3.14, **Theorem 1.1** |
| `Papers.toc_v010a002.CarberyWright1D` | One-dimensional log-concave Carbery–Wright inequality via Lagrange interpolation and superlevel block decomposition |
| `Papers.toc_v010a002.CarberyWrightLoc` | Prékopa–Leindler 1D Gaussian marginals and KLS bisection localization onto a line neighborhood |
| `Papers.toc_v010a002.CarberyWright` | **Theorem 2.4** (Carbery–Wright Gaussian anti-concentration) and **Theorem 2.5** (MOO Kolmogorov invariance) |
| `Papers.toc_v010a002.LowWeightRegular` | Section 4.1: Claim 4.2 and Lemma 4.1 (low-weight integer approximators for regular PTFs) |
| `Papers.toc_v010a002.LowWeight` | Section 4.2: path-indicator polynomials and **Theorem 1.2** |
| `Papers.toc_v010a002.LowerBounds` | Section 4.3: Lemma 4.6, **Theorem 4.5**, **Theorem 4.3**, **Theorem 4.4** |
| `Papers.toc_v010a002.Witnesses` | Unconditional non-degenerate joint-hypothesis non-vacuity witnesses |

## Formalized Results

| Paper Item | Lean Declaration (`namespace Papers.toc_v010a002`) |
| --- | --- |
| Theorem 1.1 (Regularity Lemma for Degree-$d$ PTFs) | `theorem_1_1` |
| Theorem 1.2 (Low-Weight Approximators for Degree-$d$ PTFs) | `theorem_1_2` |
| Theorem 2.1 (Bonami–Beckner Hypercontractivity) | `theorem_2_1` |
| Theorem 2.2 (Low-Degree Tail Bound) | `theorem_2_2` |
| Theorem 2.3 (Weak Anti-Concentration) | `theorem_2_3` |
| Theorem 2.4 (Carbery–Wright Gaussian Anti-Concentration) | `carberyWright_multilinear`, `theorem_2_4` |
| Theorem 2.5 (MOO Invariance Principle in Kolmogorov Distance) | `theorem_2_5` |
| Definition 3.1 ($\tau$-Critical Index) | `criticalIndex` |
| Lemma 3.2 (Geometric Decay of Tail Influence) | `lemma_3_2` |
| Lemma 3.3 (Expected Influence under Random Restriction) | `lemma_3_3` |
| Fact 3.4 (Fourier Coefficients under Random Restriction) | `fact_3_4_coeff`, `fact_3_4_expect_sq` |
| Lemma 3.5 (Large Critical Index Case) | `lemma_3_5` |
| Definition 3.6 (Good Restriction) | `IsGoodRestriction` |
| Lemma 3.7 (Lower Tail of Head Polynomial) | `lemma_3_7` |
| Lemma 3.8 (Upper Tail of Restricted Variance) | `lemma_3_8` |
| Lemma 3.9 (Small Critical Index Case) | `lemma_3_9` |
| Lemma 3.10 (Anti-Concentration of Restricted Total Influence) | `lemma_3_10` |
| Lemma 3.11 (Upper Tail of All Unrestricted Influences) | `lemma_3_11` |
| Claim 3.12 (Per-Coordinate Influence Tail Bound) | `claim_3_12` |
| Claim 3.13 (Per-Bucket Influence Tail Bound) | `claim_3_13` |
| Lemma 3.14 (Regularity Trichotomy) | `lemma_3_14` |
| Lemma 4.1 (Low-Weight Approximators for Regular PTFs) | `lemma_4_1` |
| Claim 4.2 (Anti-Concentration of Regular Polynomials) | `claim_4_2` |
| Theorem 4.3 ($\Omega_d(n^d / \log n)$ Weight Lower Bound for Degree-$K(d)$ Approximators) | `theorem_4_3` |
| Theorem 4.4 ($\Omega_d(n^{d-1})$ Weight Lower Bound for Arbitrary-Degree Approximators) | `theorem_4_4` |
| Theorem 4.5 (Exponentially Large Packing of Pairwise Far Degree-$d$ PTFs) | `theorem_4_5` |
| Lemma 4.6 (Bias & Variance of Random Homogeneous Polynomial Products) | `lemma_4_6` |

## Formalization Notes

- **Explicit universal constants and degree $d \ge 1$**: All asymptotic $O(\cdot)$ / $\Omega(\cdot)$ constants from the paper are instantiated with explicit universal real constants (`constC0`, `constC`, `constCW`, `constMOO`, `constC42`, `constW41`) under the standing assumption $d \ge 1$.
- **Exponent $1/(8d)$ in Theorem 2.5 and Claim 4.2**: `theorem_2_5` and `claim_4_2` formalize the exact exponent $\tau^{1/(8d)}$ stated in the source paper (consistent with $\tau = (\Theta(1) \cdot \varepsilon / d)^{8d}$ in Lemma 4.1 and Theorem 1.2).
- **Multilinear generality and non-constant variance in Theorem 2.4**: The source paper states Theorem 2.4 for nonzero degree-$d$ multilinear polynomials $p : \mathbb{R}^n \to \mathbb{R}$. `carberyWright_multilinear` proves this bound directly for arbitrary degree-$d$ multilinear coefficient families `c : Finset (Fin n) → ℝ` (`multilinearEval c`), and `theorem_2_4` specializes it to `multilinearEval (fourierCoeff p)` (with `variance_multilinearEval_gaussian` verifying $\operatorname{Var}_{\mathcal{G} \sim \mathcal{N}^n}[p(\mathcal{G})] = \operatorname{Var}[p]$). Both require non-constant variance (`0 < variance p`) rather than merely `p ≠ 0`, because a nonzero constant polynomial such as `p ≡ 1` has `Var[p] = 0` and violates the bound at `t = 1` as $\varepsilon \to 0^+$.
- **Nonzero hypothesis in Theorem 2.2**: `theorem_2_2` includes `0 < lpNorm 2 p`, since at `p ≡ 0` the left-hand side $\Pr_x[|0| \ge t \cdot 0] = 1$ exceeds $\exp(-(d/(2e)) \cdot t^{2/d}) < 1$ for $d \ge 1$ and $t > e^d$.
- **Zero-variable case in Theorem 1.2**: `theorem_1_2` writes `(max n 1)^d` in the weight bound so that the degenerate `n = 0` case holds (a constant Boolean function on zero variables requiring `0` or `1` weight still needs weight at least `1` when nonzero, whereas $0^d = 0$ for $d \ge 1$).
- **Parameter-domain guards where needed**: `lemma_4_1` assumes `0 < ε ≤ 1` (since strict PTF representation with integer coefficients forces `polyWeight q ≥ 1`, whereas `n^d · (constW41 · d / ε)^{18d} < 1` for sufficiently large `ε`); `lemma_3_5` and `lemma_3_8` assume `0 < β ≤ 1` (matching $\log(1/\beta)$ in `alphaLarge`); `lemma_3_9`, `lemma_3_11`, and `claim_3_13` assume `0 < τ ≤ 1` (matching $\ln(1/\tau)$ in `tauPrime`); and `theorem_4_3` requires `1 ≤ K d` (matching the source condition that $K(d)$ be positive-valued). Meanwhile `theorem_1_1`, `theorem_1_2`, `theorem_2_5`, and `claim_4_2` hold with no upper-bound restrictions on $\tau$ or $\varepsilon$.
- **Amplified regularity parameter `tauPrime` at $d = 1$ (and $\tau = 1$)**: In Section 3.2 (Lemmas 3.9 and 3.14), the paper writes $\tau' = \tau \cdot (C' d \ln d \cdot \ln(1/\tau))^d$, where $\ln d$ vanishes at $d = 1$ (and $\ln(1/\tau)$ vanishes at $\tau = 1$). The formalization uses `tauPrime d τ = (200 * d * (log(1/τ) + 1)) ^ d * τ`, which stays positive for every $d \ge 1$ and $0 < \tau \le 1$.
- **Sign convention at zero in Lemma 4.1**: To avoid any ambiguity at `q(x) = 0` when rounding the constant term of the integer-coefficient approximator in Lemma 4.1, we double the non-constant integer coefficients and set the constant term to the odd integer `2 * ⌊p̂(∅) / α⌋ + 1`. This guarantees `q(x) ≠ 0` everywhere on the Boolean cube (`StrictlyRepresentsPTF q (signRound q)`) while changing the weight by at most a constant factor.
- **Strict pairwise distance in Theorem 4.5**: Using the strict inequality in Theorem 2.3 (`C^{-d} < Pr[...]`), Theorem 4.5 establishes strict pairwise distance `constC⁻¹ ^ d < ptfDist (f i) (f j)` for all distinct pairs, so the closed-ball triangle inequality for `ptfDist ≤ constC⁻¹ ^ d / 2` in Theorems 4.3 and 4.4 holds cleanly.
