# Formalization of `arXiv:1406.0142v2`: *Orthogonal basis for functions over a slice of the Boolean hypercube*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Yuval Filmus's *Orthogonal basis for functions over a slice of
the Boolean hypercube* (`arXiv:1406.0142v2`, Electronic Journal of Combinatorics 23(1), P1.23,
2016). It covers all sections (§2–§6) of the paper:

- **Harmonic multilinear polynomials, top sets, and Young's basis (§2–3).** Defines `χ_{A,B}`,
  top sets, and `χ_B = ∑_{A < B} χ_{A,B}`; proves `dim H_{n,d} = C(n, d)` (`Dimension.lean`,
  Lemma 2.1), the top-set count `C(n, d) - C(n, d - 1)` (Lemma 2.2), harmonicity and linear
  independence/spanning of `{χ_B}` (Lemma 2.3), orthogonality of `{χ_B}` under every exchangeable
  measure via a sign-reversing involution (`Orthogonal*.lean`, Theorem 3.1), the squared-norm
  identity `‖χ_B‖² = c_B ‖χ_d‖²` (`NormsBernoulli.lean`, `Norms.lean`, Theorem 3.2), and the
  moments/averaging lemmas (Lemmas 3.3 and 3.4).
- **Functions on the slice (§4).** Constructs the orthogonal basis `{χ_B}` for functions on
  `slice n k` (`Slice.lean`, Theorems 4.1 and 4.2) and proves the spectral decomposition of
  random-transposition averaging (Lemma 4.3).
- **Influences and Poincaré inequality (§5).** Proves the triangle inequality (Lemma 5.1),
  existence of `O(Inf[f]/τ)` important coordinates (Lemma 5.2), transposition formulae in the
  Young–Fourier basis (Lemmas 5.3–5.5), and the Poincaré inequality `Var[f] ≤ Inf[f] ≤ d · Var[f]`
  (Lemma 5.6) across `Influence.lean`, `InfluenceBounds.lean`, `InfluenceTransposition.lean`, and
  `TotalInfluence.lean`.
- **Wimmer–Friedgut junta theorem (§6).** Defines the slice Laplacian `L` and noise operator
  `H_t = e^{-tL}` (Definition 6.1, Lemma 6.1) and proves the Wimmer–Friedgut junta theorem
  (`WimmerFriedgut.lean`, Theorem 6.3) under the explicit Lee–Yau hypercontractivity hypothesis
  `LeeYauHypercontractivityHyp` (Proposition 6.2).

## Source & Attribution

- **Title**: *Orthogonal basis for functions over a slice of the Boolean hypercube*
- **Author(s)**: Yuval Filmus
- **Copyright**: Copyright © 2014 Yuval Filmus (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1406.0142> (`arXiv:1406.0142v2`); DOI:
  <https://doi.org/10.37236/4567>; Electronic Journal of Combinatorics, volume 23, issue 1,
  article number P1.23, 2016
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This is a **full** formalization of all formalizable results in `arXiv:1406.0142v2` (§2–§6). In
Theorem 6.3 (`wimmer_friedgut_theorem`), the cited Lee–Yau (1998) / Gross log-Sobolev
hypercontractivity inequality (Proposition 6.2) is taken as an explicit `Prop` hypothesis
`LeeYauHypercontractivityHyp`.

Conventions:

- Sequences of length `d` in `[n]` are maps `Fin d → Fin n`. Indices and values are 0-based, so
  the paper's `b_i ≥ 2i` becomes `2 i + 1 ≤ B i`.
- `χ_{A,B}` and `χ_B` live in `MvPolynomial (Fin n) R` for any commutative ring `R` (the paper
  uses `R = ℝ`).
- An exchangeable distribution enters §5 only through expectations of polynomials. It is
  modeled by a linear functional `E` on `ℝ[x_1, …, x_n]` with `E[1] = 1`, `E[P^π] = E[P]` for
  every permutation `π` of the variables, and `E[P²] ≥ 0` (`IsExchangeable`). Every exchangeable
  probability distribution with finite moments gives such a functional. The influence is stated
  for all polynomials, not only for harmonic multilinear ones.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Definition 2.1 (harmonic multilinear polynomial) | `Papers.arxiv_1406_0142.laplacian`, `Papers.arxiv_1406_0142.IsMultilinear`, `Papers.arxiv_1406_0142.IsHarmonic` |
| Definition 2.2 (`χ_{A,B}`) | `Papers.arxiv_1406_0142.chiAB` |
| Definition 2.3 (`A < B`, top sets) | `Papers.arxiv_1406_0142.SeqLT`, `Papers.arxiv_1406_0142.SeqDisjoint`, `Papers.arxiv_1406_0142.IsTopSet` |
| Definition 3.2 (`χ_B`) | `Papers.arxiv_1406_0142.lowerSeqs`, `Papers.arxiv_1406_0142.chiB` |
| Definition 3.2 (`χ_d = χ_{2,4,…,2d}`) | `Papers.arxiv_1406_0142.chiB_stdTop`, `Papers.arxiv_1406_0142.lowerSeqs_stdTop` |
| Lemma 2.1 (`dim H_{n,d} = C(n, d)`) | `Papers.arxiv_1406_0142.finrank_harmonicHomogeneousSubspace` |
| Lemma 2.2 | `Papers.arxiv_1406_0142.card_topSets` |
| Lemma 2.2, closing binomial identity | `Papers.arxiv_1406_0142.ballot_binomial` |
| Lemma 2.3 (harmonicity and basis of `H_{n,d}`) | `Papers.arxiv_1406_0142.isHarmonic_chiAB`, `Papers.arxiv_1406_0142.basisChiB`, `Papers.arxiv_1406_0142.span_chiB_topSets` |
| Definition 3.1 (exchangeable measure) | `Papers.arxiv_1406_0142.IsExchangeable` |
| Theorem 3.1 (`χ_B ∈ Ĥ_{n,d}`, orthogonality, Young–Fourier expansion) | `Papers.arxiv_1406_0142.isHarmonic_chiB`, `Papers.arxiv_1406_0142.IsExchangeable.chiB_orthogonal`, `Papers.arxiv_1406_0142.IsExchangeable.chiB_orthogonal_of_ne_deg`, `Papers.arxiv_1406_0142.youngFourier_expansion` |
| Theorem 3.2: the constant `c_B` and `‖χ_B‖² = c_B ‖χ_d‖²` | `Papers.arxiv_1406_0142.cB`, `Papers.arxiv_1406_0142.cB_eq_prod_choose`, `Papers.arxiv_1406_0142.one_le_cB`, `Papers.arxiv_1406_0142.cB_stdTop`, `Papers.arxiv_1406_0142.IsExchangeable.chiB_sq_norm` |
| Lemma 3.3 (Parseval / variance formula) | `Papers.arxiv_1406_0142.IsExchangeable.norm_sq_eq_sum_youngFourierCoeff`, `Papers.arxiv_1406_0142.IsExchangeable.variance_eq_sum_youngFourierCoeff` |
| Lemma 3.4 (averaging over first `m` coordinates) | `Papers.arxiv_1406_0142.avgOverFirst_harmonic` |
| Theorems 4.1–4.2 (orthogonal basis on `slice n k`) | `Papers.arxiv_1406_0142.sliceChiB`, `Papers.arxiv_1406_0142.sliceChiBBasis` |
| Lemma 4.3 (random transposition spectral formula) | `Papers.arxiv_1406_0142.transpositionOp_chiB`, `Papers.arxiv_1406_0142.transpositionOp_of_isHarmonic`, `Papers.arxiv_1406_0142.johnson_eigenvalue_injective` |
| Definition 5.1 | `Papers.arxiv_1406_0142.influence`, `Papers.arxiv_1406_0142.partialTotalInfluence`, `Papers.arxiv_1406_0142.totalInfluence` |
| `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩` | `Papers.arxiv_1406_0142.IsExchangeable.influence_eq` |
| Lemma 5.1 | `Papers.arxiv_1406_0142.influence_triangle`, `Papers.arxiv_1406_0142.influence_le_six_three` |
| Lemma 5.2 (important coordinates) | `Papers.arxiv_1406_0142.influence_important_coords` |
| Lemma 5.3 (adjacent transposition in `χ_B` basis) | `Papers.arxiv_1406_0142.rename_swap_chiB_of_not_mem`, `Papers.arxiv_1406_0142.rename_swap_chiB_of_mem_both`, `Papers.arxiv_1406_0142.rename_swap_chiB_of_mem_left`, `Papers.arxiv_1406_0142.rename_swap_chiB_of_mem_right` |
| Lemma 5.4 (`∑_{i < m} f^{(i m)}`) | `Papers.arxiv_1406_0142.sum_transpositions_lt` |
| Lemma 5.5 (`Inf^m[f]` and `Inf[f]` formulas) | `Papers.arxiv_1406_0142.tau_eq`, `Papers.arxiv_1406_0142.partialTotalInfluence_eq`, `Papers.arxiv_1406_0142.totalInfluence_eq` |
| Lemma 5.6 (Poincaré inequality) | `Papers.arxiv_1406_0142.poincare_inequality` |
| Definition 6.1 & Lemma 6.1 (slice Laplacian & noise operator) | `Papers.arxiv_1406_0142.sliceLaplacian`, `Papers.arxiv_1406_0142.noiseOperator`, `Papers.arxiv_1406_0142.sliceLaplacian_eq`, `Papers.arxiv_1406_0142.partialTotalInfluence_noiseOperator` |
| Proposition 6.2 & Definition 6.2 | `Papers.arxiv_1406_0142.LeeYauHypercontractivityHyp`, `Papers.arxiv_1406_0142.DependsOnSlice` |
| Theorem 6.3 (Wimmer–Friedgut junta theorem) | `Papers.arxiv_1406_0142.wimmer_friedgut_theorem` |

Non-vacuity witnesses are in `Papers/arxiv_1406_0142/NonVacuity.lean`:

- `stdTop_witness`: `(2, 4, …, 2d)` is a top set, `(1, 3, …, 2d - 1)` lies below it, and
  `χ_{2,4,…,2d} ≠ 0`.
- `isExchangeable_cubeExpectation`: the uniform distribution on `{0, 1}^n` is exchangeable.

## Formalization Notes

1. **Proof of Lemma 2.2.** The paper encodes a sequence as `β_0, …, β_d`, setting
   `β_i = ±1` "for `i ∈ [d]`". Both should refer to `n`, i.e. `β_0, …, β_n` and `i ∈ [n]`: the
   sequence has `n - d + 1` entries `1` and `d` entries `-1`. The paper then applies Bertrand's ballot theorem. Our proof
   (`card_topSets`) avoids the ballot theorem:
   - Top sets correspond to the `d`-subsets `S ⊆ {0, …, n - 1}` with
     `2 |S ∩ [0, x]| ≤ x + 1` for all `x ∈ S` (`isTopSet_iff`, `bijective_toFinset'`).
   - These sets satisfy the recursion "`n - 1 ∉ S`, or `n - 1 = max S`"
     (`card_ballotSets_succ`), which matches Pascal's rule for `C(n, d) - C(n, d - 1)`.

   The converse direction of `isTopSet_iff` (`b_i ≥ 2i` implies that some `A < B` exists) uses
   Hall's marriage theorem.

2. **Harmonicity does not need disjointness.** `∑ i, ∂χ_{A,B}/∂x_i = 0` holds for all
   sequences `A`, `B` (`laplacian_chiAB`). Disjointness and distinctness are used only for
   multilinearity (`isMultilinear_chiAB`).

3. **Lemma 5.1.** The formal proof follows the paper. It shows
   `Inf_{ij} ≤ 6 Inf_{ik} + 3 Inf_{jk}` from `(i j) = (i k)(j k)(i k)` and averages it with the
   symmetric inequality. The bound `(a + b + c)² ≤ 3(a² + b² + c²)` is obtained from the
   identity `3(a² + b² + c²) - (a + b + c)² = (a - b)² + (b - c)² + (a - c)²` and the
   positivity of `E`, so no Cauchy–Schwarz inequality is needed.

4. **Rounding constant in Theorem 6.3.** In the proof of Theorem 6.3, the paper writes
   `Pr[f ≠ g] = ‖f - g‖² ≤ 2‖f - h‖²` when `g` is obtained by rounding `h` to `{0, 1}`. At
   `f(x) = 0`, `h(x) = 1/2`, `g(x) = 1`, we have `(f(x) - g(x))² = 1` while
   `(f(x) - h(x))² = 1/4`, so the factor `2` is too small and the sharp constant is `4`
   (`prob_ne_le_four_mul_sq`). Using `4` leaves the asymptotic statement of Theorem 6.3 unchanged
   (adjusting `d_0 = ⌈16 I / ε⌉` accordingly).
