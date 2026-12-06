# Formalization of `arXiv:1406.0142v2`: *Orthogonal basis for functions over a slice of the Boolean hypercube*

Standalone Lean 4 formalization of the exact algebraic and combinatorial core of Yuval Filmus's
*Orthogonal basis for functions over a slice of the Boolean hypercube* (`arXiv:1406.0142v2`,
Electronic Journal of Combinatorics 23(1), P1.23, 2016). It covers three parts of the paper:

- **The Frankl–Graham polynomials and Young's basis (§2–3).** The paper defines sequences, top
  sets, the polynomials `χ_{A,B} = ∏ (x_{a_i} - x_{b_i})` and the basis elements
  `χ_B = ∑_{A < B} χ_{A,B}`. We prove that `χ_{A,B}` and `χ_B` are harmonic multilinear
  polynomials of pure degree `d` (the first half of Lemma `lem:frankl-graham`). We also prove
  that `χ_{2,4,…,2d} = ∏ (x_{2i-1} - x_{2i})`.
- **Top sets (§2).** An increasing sequence is a top set iff `b_i ≥ 2i` for all `i`. The number
  of top sets of length `d ≤ n/2` is `C(n, d) - C(n, d - 1)` (Lemma `lem:top-sets`). We also
  prove the binomial identity that closes the paper's proof, and the properties of the constant
  `c_B` of Theorem `thm:norms`: `c_B ≥ 1` for top sets, and `c_{2,4,…,2d} = 1`.
- **Influences (§5).** This part contains the definition of the influence `Inf_{ij}`, the identity
  `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩`, and the triangle inequality for influences
  (Lemma `lem:triangle`). It also contains two algebraic steps: the closing identity of Lemma
  `lem:total-influence` and the distinctness of the eigenvalues in Lemma `lem:idempotents`.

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

This is a **partial** formalization. The following are **out of scope**:

- Lemma `lem:dimension` (`dim H_{n,d} = C(n, d)`), the linear independence half of Lemma
  `lem:frankl-graham`, and the basis statements of Theorems `thm:orthogonal` and
  `thm:slice-basis`;
- the orthogonality of Young's basis under every exchangeable measure (Theorem
  `thm:orthogonal`, a sign-reversing involution on quadratic products) and the norm formula
  `‖χ_B‖² = c_B ‖χ_d‖²` (Theorem `thm:norms`);
- the Young–Fourier expansion and its consequences: Lemmas `lem:moments` and `lem:averaging`,
  Theorems `thm:slice-basis` and `thm:slice-cube`, and Lemma `lem:idempotents` beyond the
  distinctness of the eigenvalues;
- Lemmas `lem:important`, `lem:transposition`, `lem:transposition-sum`, `lem:poincare` and the
  formulas of Lemma `lem:total-influence` that rely on the expansion;
- the Wimmer–Friedgut junta theorem (§6) and its analytic tools (hypercontractivity, the
  Kindler–Safra theorem).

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
| Definition `def:harmonic` (harmonic multilinear polynomial) | `Papers.arxiv_1406_0142.laplacian`, `Papers.arxiv_1406_0142.IsMultilinear`, `Papers.arxiv_1406_0142.IsHarmonic` |
| Definition `def:frankl-graham` (`χ_{A,B}`) | `Papers.arxiv_1406_0142.chiAB` |
| Definition `def:top-set` (`A < B`, top sets) | `Papers.arxiv_1406_0142.SeqLT`, `Papers.arxiv_1406_0142.SeqDisjoint`, `Papers.arxiv_1406_0142.IsTopSet` |
| Definition `def:young-basis` (`χ_B`) | `Papers.arxiv_1406_0142.lowerSeqs`, `Papers.arxiv_1406_0142.chiB` |
| Definition `def:young-basis` (`χ_d = χ_{2,4,…,2d}`) | `Papers.arxiv_1406_0142.chiB_stdTop`, `Papers.arxiv_1406_0142.lowerSeqs_stdTop` |
| Lemma `lem:frankl-graham` (harmonicity of `χ_{A,B}`) | `Papers.arxiv_1406_0142.isHarmonic_chiAB`, `Papers.arxiv_1406_0142.laplacian_chiAB` |
| Theorem `thm:orthogonal` (`χ_B ∈ Ĥ_{n,d}`) | `Papers.arxiv_1406_0142.isHarmonic_chiB` |
| Top sets: `b_i ≥ 2i` characterization (proof of `lem:top-sets`) | `Papers.arxiv_1406_0142.isTopSet_iff`, `Papers.arxiv_1406_0142.IsTopSet.two_mul_add_one_le` |
| Lemma `lem:top-sets` | `Papers.arxiv_1406_0142.card_topSets` |
| Lemma `lem:top-sets`, closing binomial identity | `Papers.arxiv_1406_0142.ballot_binomial` |
| Theorem `thm:norms`: the constant `c_B` | `Papers.arxiv_1406_0142.cB`, `Papers.arxiv_1406_0142.cB_eq_prod_choose`, `Papers.arxiv_1406_0142.one_le_cB` |
| Theorem `thm:norms`: `c_{2,4,…,2d} = 1` | `Papers.arxiv_1406_0142.cB_stdTop` |
| Definition `def:invariant` (exchangeable measure) | `Papers.arxiv_1406_0142.IsExchangeable` |
| Definition `def:influence` | `Papers.arxiv_1406_0142.influence` |
| `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩` (proof of `lem:total-influence`) | `Papers.arxiv_1406_0142.IsExchangeable.influence_eq` |
| Lemma `lem:triangle` | `Papers.arxiv_1406_0142.influence_triangle`, `Papers.arxiv_1406_0142.influence_le_six_three` |
| Lemma `lem:total-influence`, closing identity for `τ_m(B)` | `Papers.arxiv_1406_0142.tau_eq` |
| Lemma `lem:idempotents`: the eigenvalues are distinct | `Papers.arxiv_1406_0142.johnson_eigenvalue_injective` |

Non-vacuity witnesses are in `Papers/arxiv_1406_0142/NonVacuity.lean`:

- `stdTop_witness`: `(2, 4, …, 2d)` is a top set, `(1, 3, …, 2d - 1)` lies below it, and
  `χ_{2,4,…,2d} ≠ 0`.
- `isExchangeable_cubeExpectation`: the uniform distribution on `{0, 1}^n` is exchangeable.

## Formalization Notes

1. **Proof of Lemma `lem:top-sets`.** The paper encodes a sequence as `β_0, …, β_d`, setting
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

3. **Lemma `lem:triangle`.** The formal proof follows the paper. It shows
   `Inf_{ij} ≤ 6 Inf_{ik} + 3 Inf_{jk}` from `(i j) = (i k)(j k)(i k)` and averages it with the
   symmetric inequality. The bound `(a + b + c)² ≤ 3(a² + b² + c²)` is obtained from the
   identity `3(a² + b² + c²) - (a + b + c)² = (a - b)² + (b - c)² + (a - c)²` and the
   positivity of `E`, so no Cauchy–Schwarz inequality is needed.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
