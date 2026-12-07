# Explicit Representation of Central $(2k+1)$-nomial Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michelle Rudolph-Lilith and Lyle E. Muller,
*On an explicit representation of central $(2k+1)$-nomial coefficients* (`arXiv:1403.5942v1`).

## Formalization Notes

Verified discrepancies between the compiled source (`arXiv:1403.5942v1`, `main.tex`) and the formalized results.

1. **Shift parameter $m = 2kn - k$ in Lemma 1 (Eq. (6))**
   - **Location**: `main.tex`, Lemma 1, Eqs. (5)–(6) (lines 88–101).
   - **Note**: Lemma 1 states $M^{(2k,n)} = \frac{1}{2kn+1} \mathrm{Tr}[A^{(2kn-k)}]^n$ with shift parameter $m = 2kn - k$ in dimension $N = 2kn + 1$. However, the proof tracks the central coefficient column $kn$, so the inverse shift putting column $kn$ on the diagonal of $(A^{(m)})^n$ must satisfy $mn \equiv -kn \pmod{2kn+1}$, i.e., $m \equiv -k \equiv 2kn + 1 - k \pmod{2kn+1}$, which agrees with the symmetric centered vector displayed later in Eq. (11) (lines 167–177). When $n \ge 2$, the literal shift $m = 2kn - k$ shifts by $-k - 1 \pmod{2kn+1}$ instead of $-k$, placing $p_{(kn - n) \bmod (2kn+1)}^{(n)}$ rather than $M^{(2k,n)} = p_{kn}^{(n)}$ on the diagonal.
   - **Counterexample**: Formalized in `Papers.arxiv_1403_5942.lemma1_literal_shift_counterexample` (`Papers/arxiv_1403_5942/CirculantTraceFormula.lean`), taking $k = 1, n = 2$ (dimension $N = 5$, literal shift $m = 3$):
     $$\frac{1}{5} \mathrm{Tr}\big[(A^{(3)})^2\big] = \frac{5}{5} = 1 \neq 3 = M^{(2, 2)}.$$
   - **Formalized statement**: Formalized in `Papers.arxiv_1403_5942.centralMultinomial_eq_trace_circulantBlock`, `Papers.arxiv_1403_5942.centralMultinomial_eq_trace_centered`, and `Papers.arxiv_1403_5942.centralMultinomial_eq_trace_centered_div`, using `centeredCirculantMatrix R k n = circulantBlockMatrix R k n (2 * k * n + 1 - k)` (matching Eq. (11)).

2. **Cyclic shift multiplication rule in Eq. (7) and proof-display slips in Sections 2–3 (`arXiv:1403.5942v1`)**
   - **Locations**: `main.tex`, Eq. (7) (line 111), the unnumbered display following Eq. (9) through Eq. (10) (lines 144–162), Eq. (13) (line 207), and the unnumbered matrix-power display in Section 3 (line 251).
   - **Discrepancies**:
     - Eq. (7) (line 111): $B^n B^m = B^{(nm)\bmod(2kn+1)}$ should be $B^{(n+m)\bmod(2kn+1)}$ (formalized in `Papers.arxiv_1403_5942.shiftMatrix_pow_mul`, with explicit counterexample at $N = 3, a = 1, b = 2$ in `Papers.arxiv_1403_5942.shiftMatrix_mul_exponent_counterexample`).
     - Unnumbered display following Eq. (9) through Eq. (10) (lines 144–162): the modulus in the row-shift index for $(A^{(m)})^n = B^{mn}(A^{(0)})^n$ (Eq. (9)) is $2kn+1$ (not $2kn$), and $(l - n(2kn - k)) \bmod (2kn)$ should be $(l - n(2kn + 1 - k)) \bmod (2kn + 1) \equiv (l + kn) \bmod (2kn + 1)$.
     - Eq. (13) (line 207): denominator $N_N$ is a typographical slip for $N$.
     - Section 3 unnumbered display (line 251): $E_0^n$ refers to $E_1^n = (2k+1)^n$ in the $1$-indexed notation of Eq. (16) (lines 236–244).

## Source & Attribution

- **Title**: *On an explicit representation of central $(2k+1)$-nomial coefficients*
- **Author(s)**: Michelle Rudolph-Lilith, Lyle E. Muller
- **Copyright**: Copyright © 2014 Michelle Rudolph-Lilith, Lyle E. Muller (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1403.5942 (`arXiv:1403.5942v1`); arXiv math.CO (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

This formalization covers all definitions, Lemma 1 (Eqs. (5)–(6)), and Proposition 1 (Eq. (12)) of `arXiv:1403.5942v1`, together with the Chebyshev polynomial of the second kind (Eq. (17)) and Dirichlet kernel reformulations at the end of Section 3. All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Lemma 1 (Eq. (6)), the paper writes the shift parameter $m = 2kn - k$, whereas the centered circulant matrix in Eq. (11) corresponds to $m = 2kn + 1 - k \equiv -k \pmod{2kn + 1}$. We formalize both the repaired trace identity using the centered matrix $A^{(2kn + 1 - k)}$ and an explicit counterexample (`lemma1_literal_shift_counterexample`) showing that $m = 2kn - k$ fails at $k = 1, n = 2$; see `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(3)): $P(x)$, $p_l^{(n)}$, $M^{(2k,n)}$ | `Papers/arxiv_1403_5942/CentralMultinomial.lean` | `centralPoly`, `multinomialCoeff`, `coeff_centralPoly_pow`, `centralPoly_pow_eq_sum`, `eval_centralPoly_pow`, `centralMultinomial`, `centralMultinomial_eq_coeff`, `centralMultinomial_small_witnesses` |
| Section 2: Cyclic shifts (Eq. (7)), $A^{(m)}$ (Eq. (5)), Lemma 1 (Eq. (6)), Eq. (11) | `Papers/arxiv_1403_5942/CirculantTraceFormula.lean` | `shiftVec`, `shiftMatrix`, `shiftMatrix_pow`, `shiftMatrix_pow_mod`, `shiftMatrix_pow_eq_one`, `shiftMatrix_pow_mul`, `shiftMatrix_mul_exponent_counterexample`, `circulantBlockVec`, `circulantBlockMatrix`, `centeredCirculantVec`, `centeredCirculantMatrix`, `centeredCirculantMatrix_eq_circulantBlockMatrix`, `centralMultinomial_eq_trace_circulantBlock`, `centralMultinomial_eq_trace_centered`, `centralMultinomial_eq_trace_centered_div`, `lemma1_literal_shift_counterexample` |
| Section 3: Circulant diagonalization (Eqs. (13)–(16)), Proposition 1 (Eq. (12)), Chebyshev & Dirichlet forms (Eq. (17)) | `Papers/arxiv_1403_5942/CirculantTraceFormula.lean` | `centralMultinomial_eq_sin_sum`, `centralMultinomial_eq_chebyshevU_sum`, `chebyshevU_cos_eq_dirichletKernel`, `centralMultinomial_eq_dirichlet_sum` |
| Umbrella module | `Papers/arxiv_1403_5942.lean` | Re-exports all paper modules |
