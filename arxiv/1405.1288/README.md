# Formalization of `arXiv:1405.1288v3`: *Some remarks on $P$, $P_0$, $B$ and $B_0$ tensors*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the paper
*Some remarks on $P$, $P_0$, $B$ and $B_0$ tensors* by Pingzhi Yuan and Lihua You (`arXiv:1405.1288v3`).

## Source & Attribution

- **Title**: Some remarks on $P$, $P_0$, $B$ and $B_0$ tensors
- **Author(s)**: Pingzhi Yuan, Lihua You (School of Mathematical Sciences, South China Normal
  University)
- **Copyright**: Copyright © 2014 Pingzhi Yuan, Lihua You (retained by the authors under the CC BY
  3.0 license)
- **Source**: <https://arxiv.org/abs/1405.1288v3> (`arXiv:1405.1288v3`, arXiv TeX source:
  `BPtensor20140516.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  <https://creativecommons.org/licenses/by/3.0/> (legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 3.0 without
  warranties or representations of any kind (see Section 5 and Section 6 of
  <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1405_1288.lean`,
  `Papers/arxiv_1405_1288/Section*.lean`, and `Papers/arxiv_1405_1288/README.md`) is an
  AI-generated adapted work translating the definitions, theorems, and proofs of
  `arXiv:1405.1288v3` into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

All compiled definitions, theorems, propositions, corollaries, and remarks in Sections 1–4 of
`BPtensor20140516.tex` (up to `\end{document}`, excluding
commented-out draft lines) are formalized under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
The open questions quoted from Song and Qi in Section 1 (Questions 1.4, 1.5, and 1.6, citing
Song–Qi Questions 1, 4, and 2) are resolved by the paper's proved results in Sections 2 and 3.

Supporting general real cubic tensor theory (contractions, $P$-/$P_0$-/$Z$-tensors, diagonal
dominance, H- and Z-eigenvalues, principal sub-tensors, partially all-one tensors, and the
$B$-/$B_0$-tensor structural theory) resides in `PaperLib.LinearAlgebra.StructuredTensor`, and
all paper-specific theorems, counterexample families, and concrete witnesses reside under namespace
`Papers.arxiv_1405_1288`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Main Declarations (`Papers.arxiv_1405_1288.*` / `CubicTensor.*`) |
|:--- |:--- |:--- |
| Section 1 — Preliminaries (Eq. (1.1)) | `Papers/arxiv_1405_1288/Section1.lean` | `CubicTensor.homogForm`, `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef`, `odd_isPosSemidef_homogForm_eq_zero`, `odd_not_isPosDef` |
| Section 1 — Definitions 1.1 & 1.2 | `Papers/arxiv_1405_1288/Section1.lean` | `CubicTensor.IsP0Tensor`, `CubicTensor.IsPTensor`, `isPTensor_iff_max_pos`, `CubicTensor.IsBTensor`, `CubicTensor.IsB0Tensor` |
| Section 1 — Theorem 1.3 (citing Song–Qi Theorem 1) | `Papers/arxiv_1405_1288/Section1.lean` | `thm13_part1_p_h`, `thm13_part1_p_z`, `thm13_part1_p0_h`, `thm13_part1_p0_z`, `thm13_part2_p`, `thm13_part2_p0`, `thm13_part3`, `thm13_part4`, `thm13_part5` |
| Section 1 — Odd-order identity example | `Papers/arxiv_1405_1288/Section1.lean` | `identity_odd_isBTensor`, `identity_odd_not_isP0Tensor`, `identity_odd_not_isPTensor` |
| Section 2 — Proposition 2.1 & Corollary 2.2 | `Papers/arxiv_1405_1288/Section2.lean` | `prop21`, `prop21_not_exists`, `cor22_symm`, `cor22_nonSymm` |
| Section 2 — Proposition 2.3 | `Papers/arxiv_1405_1288/Section2.lean` | `prop23EvenDimTensor`, `prop23OddDimTensor`, `prop23`, `prop23_forall` |
| Section 2 — Remark 2.4 | `Papers/arxiv_1405_1288/Section2.lean` | `rem24_even_dim`, `rem24_four_le`, `rem24` |
| Section 3 — Proposition 3.1 | `Papers/arxiv_1405_1288/Section3.lean` | `prop31Tensor`, `prop31_b`, `prop31_b0` |
| Section 3 — Remark 3.2 | `Papers/arxiv_1405_1288/Section3.lean` | `rem32_order_two_b`, `rem32_order_two_b0`, `rem32_three_le` |
| Section 3 — Theorem 3.3 (citing Song–Qi Theorem 8) | `Papers/arxiv_1405_1288/Section3.lean` | `thm33_b`, `thm33_b0` |
| Section 3 — Theorem 3.4 & Corollary 3.5 (citing Song–Qi Theorem 3) | `Papers/arxiv_1405_1288/Section3.lean` | `thm34_b`, `thm34_b0`, `cor35_weak`, `cor35_strict` |
| Section 3 — Theorem 3.6 | `Papers/arxiv_1405_1288/Section3.lean` | `thm36_b`, `thm36_b0` |
| Section 3 — Remark 3.7 | `Papers/arxiv_1405_1288/Section3.lean` | `rem37Tensor`, `rem37_b_not_isPosDef`, `rem37` |
| Section 4 — Definitions 4.1 & 4.2, Eq. (4.1) | `Papers/arxiv_1405_1288/Section4.lean` | `principalSubtensorFinset`, `isPrincipalSubtensor_principalSubtensorFinset`, `principalSubtensorFinset_singleton`, `eq41_homogForm`, `eq41_isPosSemidef` |
| Section 4 — Theorem 4.3 (Eq. (4.2)) | `Papers/arxiv_1405_1288/Section4.lean` | `isPosOffDiagSymmetric_iff_delta`, `thm43_b0`, `thm43_b`, `order3PosOffDiagWitness_decomp` |
| Section 4 — Corollary 4.4 (citing Song–Qi Theorem 4) | `Papers/arxiv_1405_1288/Section4.lean` | `cor44_b0`, `cor44_b` |
| Umbrella export | `Papers/arxiv_1405_1288.lean` | Re-exports `Section1` through `Section4` |

## Formalization Notes

- **Standing order and dimension conventions**: Throughout the source paper, tensors in $T_{m,n}$
  are implicitly assumed to have positive order $m \ge 1$ and positive dimension $n \ge 1$. Where
  mathematically required to exclude degenerate empty-space or order-zero cases, the Lean
  theorems make these standing assumptions explicit via `0 < m` and `0 < n` hypotheses (and
  `3 ≤ m`, `2 ≤ n` in `prop23_forall` for existence of non-symmetric $P_0$-tensors).
- **Theorem 4.3 index-permutation notation**: In Theorem 4.3, the source prints the off-diagonal
  symmetry condition as $a_{i_1 \dots i_m} = a_{\sigma(i_1) \dots \sigma(i_m)}$ for
  $\sigma \in S_m$. From the permutation group $S_m$ and its specialization to symmetric tensors
  in Corollary 4.4, this denotes permuting the $m$ index positions,
  $a_{i_{\sigma(1)} \dots i_{\sigma(m)}}$, which is formalized in `CubicTensor.IsPosOffDiagSymmetric`
  as `A (idx ∘ π) = A idx`.
- **Theorem 1.3 generality**: Following Song–Qi (Theorem 1), the $Z$-eigenvalue statements in
  Theorem 1.3(1) (`thm13_part1_p_z`, `thm13_part1_p0_z`) hold for arbitrary order $m$, and
  Theorem 1.3(4) (`thm13_part4`) holds for all odd-order $P$-tensors regardless of symmetry; the
  formalization states these results in this natural generality.

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_1405_1288
```
