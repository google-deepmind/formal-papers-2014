# Hom Gel'fand–Dorfman Bialgebras and Hom-Lie Conformal Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*, `arXiv:1401.3610v1` (*J. Math. Phys.* **55**, 043507 (2014)).

## Formalization Notes

Formalization notes for Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*, `arXiv:1401.3610v1` (`main.tex`).

### 1. Commutator Formula in Section 3, Example 3.13 (line 492)

- **Location in source**: Section 3, Example 3.13 (`main.tex`, line 492).
- **Note**: Given an abelian subgroup $\Delta \le \mathbb{C}$, an additive group homomorphism $f : \Delta \to \mathbb{C}$, and a scalar $\lambda \in \mathbb{C}$, the operation $x_a \circ x_b = (f(b) + \lambda) e^{a+b} x_{a+b}$ induces the commutator bracket $[x_a, x_b]^- = x_a \circ x_b - x_b \circ x_a$. Line 492 prints
  $$[x_a, x_b]^- = f(a + b) e^{a + b} x_{a + b},$$
  which sums $f(b)$ and $f(a)$ instead of taking their difference.
- **Counterexample (`Papers.arxiv_1401_3610.erratum_ex2_printed_bracket_false`)**: Taking $\Delta = \mathbb{Z} \le \mathbb{C}$, the inclusion homomorphism $f(n) = n$, $a = 1$, and $b = 0$, the actual commutator is
  $$[x_1, x_0]^- = (f(0) + \lambda) e^1 x_1 - (f(1) + \lambda) e^1 x_1 = -e^1 x_1,$$
  whereas the printed expression evaluates to $f(1 + 0) e^1 x_1 = e^1 x_1 \ne -e^1 x_1$.
- **Amended statement (`Papers.arxiv_1401_3610.erratum_ex2_repaired_bracket`)**: For all $\Delta \le \mathbb{C}$, $f : \Delta \to^+ \mathbb{C}$, $\lambda \in \mathbb{C}$, and $a, b \in \Delta$,
  $$[x_a, x_b]^- = (f(b) - f(a)) e^{a + b} x_{a + b},$$
  which is skew-symmetric and satisfies all Hom Gel'fand–Dorfman bialgebra identities (`groupAlgExpHomGD` in `Papers/arxiv-1401.3610/Examples.lean`).

### 2. Degree-$2$ Condition on Generators in Section 5, Theorem 5.2 (Section 2, eq. (2.12); Section 4, eqs. (4.5)–(4.6))

- **Location in source**: Section 2, eq. (2.12) (`main.tex`, lines 206–211); Section 4, eqs. (4.5)–(4.6) (`main.tex`, lines 588–597); Section 5, Theorem 5.2 (`main.tex`, lines 1034–1048 and 1154–1155).
- **Note**: Equations (2.12) and (4.5)–(4.6) state the degree-$m$ condition $[a_\lambda b] = \sum_{j \ge 0,\, i+j < m} \partial^i w_{i,j} \lambda^j$ for *all* $a, b \in \mathcal{R}$. Under left conformal sesquilinearity $[\partial a_\lambda b] = -\lambda [a_\lambda b]$, iterating $\partial^m$ gives $[(\partial^m a)_\lambda b] = (-\lambda)^m [a_\lambda b]$, whose $\lambda^{j+m}$-coefficient is $(-1)^m [a_\lambda b]_j$. Imposing the degree-$m$ bound on all elements therefore forces $[a_\lambda b] = 0$ identically (`HomLieConformalAlgebra.bracket_eq_zero_of_isDegreeLe` and `LieConformalAlgebra.bracket_eq_zero_of_isDegreeLe` in `Conformal.lean`).
- **Intended generator convention**: In the proof of Theorem 5.2 (`main.tex`, line 1155), the author applies eq. (4.6) to the generator bracket eq. (5.16) on $u, v \in \mathcal{A}$ rather than to arbitrary $\partial$-derivatives in $\mathcal{R}_{\mathcal{A}} = \mathbb{C}[\partial] \otimes \mathcal{A}$. Accordingly, `Equivalence.lean` formalizes Theorem 5.2 using generator-restricted degree $\le 2$ (`IsTensorGeneratorDegreeLe H 2` on $R[\partial] \otimes_R \mathcal{A}$ and `IsGeneratorDegreeLe H 2` on `FreeDiffModule R A`), while retaining the literal all-elements predicate `HomLieConformalAlgebra.IsDegreeLe` in `Conformal.lean`.

### 3. Conformal-Family Closure Remark after Section 4, Definition 4.10 (lines 801–806)

- **Location in source**: Unnumbered prose remark following Section 4, Definition 4.10 (`main.tex`, lines 801–806).
- **Note**: After Definition 4.10, `main.tex` notes in analogy with Kac's Dong-lemma construction for Lie conformal algebras that a formal distribution Hom-Lie algebra $(\mathcal{L}, F)$ gives a Hom-Lie conformal algebra on $\mathbb{C}[\partial]\bar{F}$, where $\bar{F}$ is the minimal conformal family containing $F$. Because a general Hom-Lie twisting map $\alpha$ need not preserve mutual locality without an additional compatibility hypothesis, `FormalDistHomLie.lean` states the induced Hom-Lie conformal algebra construction directly for any $R$-submodule $M \le \mathcal{L}[[z, z^{-1}]]$ that is already a conformal family (`IsConformalFamily.toHomLieConformalAlgebra`), together with linear-span closure (`IsConformalFamily.span`).

### 4. Proof-Level Index and Sign Adjustments in Section 5 (Theorem 5.1 and eq. (5.10))

- **Location in source**: Section 5, eq. (5.5) and Theorem 5.1 proof (`main.tex`, lines 959 and 987); eq. (5.10) (`main.tex`, line 1005).
- **Note**: In the proof of Theorem 5.1, `Affinization.lean` evaluates the $\Delta_3 = 0$ identity at $(m, n, k) = (1, 1, 0)$ (rather than the symmetric point $(1, 1, 1)$ printed at line 987) with the exact signs of $\Delta_2$ matching the mode expansion (5.3), and requires `[NoZeroSMulDivisors ℤ A]` (automatic over $\mathbb{C}$) in the converse direction to cancel the factor of $2$ at $(m, n, k) = (2, 0, 0)$. In the formal distribution calculation preceding Theorem 5.2, the mode bracket (5.8) expands to $[u(z_1), v(z_2)] = [u, v](z_2)\delta(z_1, z_2) + \partial_{z_2}(v \circ u)(z_2)\delta(z_1, z_2) + (u \circ v + v \circ u)(z_2)\partial_{z_2}\delta(z_1, z_2)$, whereas line 1005 prints $\partial_{z_2}(u \circ v)$ in the middle term (`affCommDist_eq_mulDeltaDeriv` and `affCommDist_swap_eq_mulDeltaDeriv` in `Equivalence.lean`).

## Source & Attribution

- **Title**: *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
- **Author(s)**: Lamei Yuan
- **Copyright**: Copyright © 2014 Lamei Yuan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.3610 (`arXiv:1401.3610v1`); DOI: https://doi.org/10.1063/1.4870870; *J. Math. Phys.* 55, 043507 (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, examples, propositions, theorems, and corollaries across Sections 2–5 of `main.tex` (`arXiv:1401.3610v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Base scalars**: Whereas the source paper works over $\mathbb{C}$, the formalization is stated over general commutative rings $R$ (including Proposition 4.7(3) `distJProd_hom_jacobi` without locality or $\mathbb{Q}$-algebra assumptions), specializing to $\mathbb{Q}$-algebras (`[Algebra ℚ R]`) in `FormalDist.lean`, `FormalDistHomLie.lean`, and `JProd.lean` where dividing by $j!$ converts $j$-products $a_{(j)} b$ to formal Fourier transform / $\lambda$-bracket coefficients $[a_\lambda b]_j = \frac{1}{j!} a_{(j)} b$, requiring `[NoZeroSMulDivisors ℤ A]` in the converse of Theorem 5.1, and using $\mathbb{C}$ in the exponential group algebra example (`Examples.lean`, `Errata.lean`).
- **Clarifications**: See `## Formalization Notes` above for the amended commutator formula in Section 3, Example 3.13 (line 492), the generator-restricted degree-$2$ convention in Section 5, Theorem 5.2, the conformal-family hypothesis after Section 4, Definition 4.10, and proof-level index/sign notes in Section 5.

## Module Map

All declarations live in `namespace Papers.arxiv_1401_3610` and are re-exported by `Papers/arxiv-1401.3610.lean`:

- `Papers/arxiv-1401.3610.lean`: Top-level umbrella module re-exporting all 12 submodules.
- `Papers/arxiv-1401.3610/Defs.lean`: Section 2 Definitions 2.1–2.4 (Novikov, Hom-Novikov, Hom-Lie, Gel'fand–Dorfman, and Hom Gel'fand–Dorfman bialgebras) and Section 3 Definitions 3.1, 3.7, and 3.14 (Hom-associative algebras, derivations, and Hom-Poisson algebras), together with canonical bridges to `LeftNovikovAlgebra` and `LieAlgebra`.
- `Papers/arxiv-1401.3610/Constructions.lean`: Section 3 Theorem 3.2 (Hom-Novikov commutator Hom-Lie algebra and Hom Gel'fand–Dorfman bialgebra), Proposition 3.3 and Corollary 3.4 (twisting Novikov algebras), Theorem 3.5 (twisting Gel'fand–Dorfman bialgebras), Theorem 3.8 and Corollaries 3.9–3.10 (commutative Hom-associative algebras with derivations), and Theorem 3.15 (Hom-Poisson algebras with compatible derivations).
- `Papers/arxiv-1401.3610/Examples.lean`: Section 3 Examples 3.6, 3.11, 3.12, and 3.13 (abelian-group polynomial algebras, differential polynomial algebras, nilpotent-derivation algebras, and exponential group algebras).
- `Papers/arxiv-1401.3610/Errata.lean`: Counterexample (`erratum_ex2_printed_bracket_false`) and amended commutator bracket (`erratum_ex2_repaired_bracket`) for Section 3, Example 3.13.
- `Papers/arxiv-1401.3610/Conformal.lean`: Section 2 Definition 2.5 (Lie conformal algebras) and Section 4 Definition 4.1 and Remarks 4.2–4.3 (Hom-Lie conformal algebras, degree-bound collapse lemmas, and right-$\partial$ sesquilinearity).
- `Papers/arxiv-1401.3610/FreeConformal.lean`: Section 4 Remark 4.12 (existence and uniqueness of extending generator $\lambda$-brackets and twisting maps on $R[\partial] \otimes_R V$ to Hom-Lie conformal algebras: `extendBracket`, `extendBracket_unique`, `homLieConformalAlgebraOfGenerators`, `homLieConformalAlgebraOfGenerators_unique`).
- `Papers/arxiv-1401.3610/FormalDist.lean`: Section 4 formal distributions in one and two variables, formal delta function $\delta(z - w)$, Definition 4.4 (locality), Theorem 4.5 (decomposition of local formal distributions), and formal Fourier transform / $j$-product composition identities.
- `Papers/arxiv-1401.3610/FormalDistHomLie.lean`: Section 4 Propositions 4.6–4.7 (unconditional formal-power-series $\lambda$-bracket and $j$-product identities, plus local skew-symmetry and polynomial specializations), Definitions 4.8 and 4.10 (local families and Hom-Lie conformal algebras of formal distributions), and Examples 4.9 and 4.11 (loop/current Hom-Lie conformal algebras).
- `Papers/arxiv-1401.3610/JProd.lean`: Section 4 Definition 4.14 and Remark 4.15 (equivalence between $\lambda$-bracket and $j$-product formulations of Hom-Lie conformal algebras over $\mathbb{Q}$-algebras).
- `Papers/arxiv-1401.3610/Virasoro.lean`: Section 4 Example 4.13 (explicit construction and classification of Virasoro-like Hom-Lie conformal algebras on $R[\partial] L$).
- `Papers/arxiv-1401.3610/Affinization.lean`: Section 5 affinization $\mathcal{L}(\mathcal{A}) = \mathcal{A} \otimes_R R[t, t^{-1}]$ and Theorem 5.1 (characterizing when $\mathcal{L}(\mathcal{A})$ is a Hom-Lie algebra).
- `Papers/arxiv-1401.3610/Equivalence.lean`: Section 5 Theorem 5.2 (equivalence between Hom Gel'fand–Dorfman bialgebras and free Hom-Lie conformal algebras $\mathcal{R}_{\mathcal{A}} = R[\partial] \otimes_R \mathcal{A}$ of generator degree $\le 2$).
