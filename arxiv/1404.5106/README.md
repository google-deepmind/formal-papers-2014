# The Hockey Stick Theorems in Pascal and Trinomial Triangles (`arXiv:1404.5106v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Hockey Stick Theorems in Pascal and Trinomial Triangles*
- **Author(s)**: Sima Mehri
- **Copyright**: Copyright © 2014 Sima Mehri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1404.5106 (`arXiv:1404.5106v2`, submitted 2014-04-21, revised 2016-05-30); arXiv math.HO (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

No statement discrepancies were found in `arXiv:1404.5106v2` (`hockeys.tex`, 268 lines); all theorems, concrete examples, and the Section 2 Pascal-pyramid translation hold as stated for all $n, k \in \mathbb{N}$.

- **Section 2 Pascal-pyramid multinomial translation (`hockeys.tex:245-246`)**: Following the standard convention that multinomial entries are nonnegative, `Papers.arxiv_1404_5106.pascal_pyramid_hockey_stick` states the nonnegativity conditions $n \le r$ (on the left) and $n + 2j + 1 \le r$ (on the right) explicitly, over exact `Finset.range` bounding boxes proved equivalent to all admissible $(r, s) \in \mathbb{N}^2$ by `PaperLib.Nat.mem_trinomial_pairs_iff`, avoiding truncated subtraction in `ℕ`.
- **Theorem 1.2 induction base step (`hockeys.tex:224`)**: In the proof prose for Theorem 1.2, the base case is written as $k = 1$ using $\binom{n}{n} = \binom{n+1}{n+1} = 1$; in `Papers.arxiv_1404_5106.pascal_hockey_stick`, the induction begins cleanly at $k = 0$ (where $\binom{n}{0} = \binom{n+1}{0} = 1$), proving Theorem 1.2 for all $n, k \in \mathbb{N}$.

## Scope & Axioms

This formalization covers all mathematical results, proofs, examples, and the Section 2 Pascal-pyramid multinomial translation in the compiled source `hockeys.tex` (`arXiv:1404.5106v2`). Every theorem is proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional assumptions.

## Formalization Overview

The trinomial triangle coefficients $\binom{n}{k}_2$ (Andrews 1990) and their generating-function, recurrence, symmetry, and multinomial decomposition properties are provided in `PaperLib.Combinatorics.Enumerative.TrinomialTriangle` (`PaperLib.Nat.trinomialTriangle`), bridging directly to `Nat.multinomial`, `Polynomial`, and `LaurentPolynomial`.

### Module Map

- `Papers/arxiv-1404.5106.lean`: top-level export module.
- `Papers/arxiv-1404.5106/PascalHockeyStick.lean`:
  - `Papers.arxiv_1404_5106.big_hockey_stick_and_puck` and `big_hockey_stick_and_puck_nat` — Theorem 1.1 (`hockeys.tex:52-55`, citing Hilton–Pedersen [2]; diagram in Figure 1, `hockeys.tex:57-61`):
    $$\binom{n}{0} + \binom{n+2}{1} + \binom{n+4}{2} + \binom{n+6}{3} = \binom{n+7}{3} - \binom{n+6}{1}$$
  - `Papers.arxiv_1404_5106.pascal_hockey_stick` — Theorem 1.2 and Eq. (1) (`hockeys.tex:63-67`, proved `hockeys.tex:223-234`):
    $$\sum_{i=0}^{k} \binom{n+2i}{i} = \sum_{j=0}^{\lfloor k/2 \rfloor} (-1)^j \binom{n+2k-j+1}{k-2j}$$
  - `Papers.arxiv_1404_5106.pascal_hockey_stick_example_one_three` — Figure 2 (`hockeys.tex:70-126`): $1 + 3 + 10 + 35 = 56 - 7$.
- `Papers/arxiv-1404.5106/TrinomialHockeyStick.lean`:
  - `Papers.arxiv_1404_5106.trinomial_hockey_stick` — Theorem 1.3 and Eq. (2) (`hockeys.tex:152-157`, proved `hockeys.tex:237-244`; trinomial triangle definitions at `hockeys.tex:130-136` and coefficient placement in Figure 3, `hockeys.tex:137-148`):
    $$\sum_{i=0}^{k} \binom{n+i}{n}_2 = \sum_{s=0}^{\lfloor k/2 \rfloor} (-1)^s \binom{n+k+1}{n+2s+1}_2$$
  - `Papers.arxiv_1404_5106.trinomial_hockey_stick_example_one_four` — Figure 4 (`hockeys.tex:160-220`): $1 + 2 + 6 + 16 + 45 = 90 - 21 + 1$.
  - `Papers.arxiv_1404_5106.pascal_pyramid_hockey_stick` and `pascal_pyramid_hockey_stick_example_one_four` — Section 2 Pascal-pyramid multinomial translation (`hockeys.tex:245-246`).
