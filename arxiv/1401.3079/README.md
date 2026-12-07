# Barnes-type Daehee polynomials (`arXiv:1401.3079v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dae San Kim, Taekyun Kim, Takao Komatsu, and Jong-Jin Seo, *Barnes-type Daehee polynomials* (`arXiv:1401.3079v1`).

## Formalization Notes

Source: Dae San Kim, Taekyun Kim, Takao Komatsu, Jong-Jin Seo, *Barnes-type Daehee polynomials*, `arXiv:1401.3079v1` (submitted 2014-01-14), `main.tex` (compiled lines 1–1062).

### Note

None. All compiled lemmas and theorems (Lemma 1 and Theorems 1–10) in `main.tex` hold as stated and are formalized directly under standard Lean axioms.

### Standing Conventions Made Explicit in Lean

- **Nonzero Barnes parameters**: Section 1 (line 108) and Section 3.1 (line 238) state the standing assumption $a_1, \dots, a_r \neq 0$, passed explicitly as `(ha : ∀ j : Fin r, a j ≠ 0)` in the Lean statements that rely on invertibility of $(e^{a_j t} - 1)/t$ and $((1 + t)^{a_j} - 1)/t$.
- **Index domain in Theorem 6**: Equations (35) and (36) (lines 557–566) divide by $n$ and index $D_{n-1}$, and the proof explicitly restricts to $n \ge 1$ (lines 571 and 619); this domain condition is passed explicitly as `(hn : 1 ≤ n)`.
- **Frobenius-Euler parameter in Theorem 9**: Section 3.9 (line 878) assumes $\lambda \neq 1$, passed explicitly as `(hlam : lam ≠ 1)`.
- **Bernoulli number convention in Theorem 4**: The proof's generating expansion on line 464 uses the convention $B_1 = -1/2$, matching Mathlib's `_root_.bernoulli`.

## Source & Attribution

- **Title**: *Barnes-type Daehee polynomials*
- **Author(s)**: Dae San Kim, Taekyun Kim, Takao Komatsu, Jong-Jin Seo
- **Copyright**: Copyright © 2014 Dae San Kim, Taekyun Kim, Takao Komatsu, Jong-Jin Seo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1401.3079v1 (`arXiv:1401.3079v1`); arXiv math.NT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- Every formalizable compiled definition, lemma, and theorem in `main.tex` (compiled lines 1–1062: Section 1 definitions, Section 2 umbral calculus and Lemma 1, and Section 3 Theorems 1–10 for both first-kind and second-kind Barnes-type Daehee polynomials) is formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- All declarations live in `namespace Papers.arxiv_1401_3079` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: `ℂ[X]`, `ℂ⟦X⟧`, `Module.Dual ℂ ℂ[X]`, `PowerSeries.exp`, `PowerSeries.log`, `PowerSeries.binomialSeries`, `PowerSeries.substInvOfIsUnit`, `descPochhammer ℂ`, `Nat.descFactorial`, `Nat.signedStirlingFirst`, `PowerSeries.stirlingFirstPow`, `_root_.bernoulli`, `Polynomial.bernoulli`, `PowerSeries.daehee`, and `daeheeNumber`.

## Module Structure

- `Papers/arxiv-1401.3079.lean`: top-level umbrella re-exporting all seven modules.
- `Papers/arxiv-1401.3079/SpecialPolynomials.lean`: divided exponential, logarithmic, and binomial generating kernels (`expDivX`, `logDivX`, `binomDivX`, `daeheeFirstKernel`, `daeheeSecondKernel`), formal logarithmic derivatives, Barnes' multiple Bernoulli polynomials (`barnesBernoulliPoly`, `barnesBernoulli`), Cauchy numbers of order $s$ (`cauchyOrder`, `cauchyNumber`), higher-order Frobenius-Euler polynomials (`frobeniusEulerPoly`, `frobeniusEuler`), higher-order Bernoulli polynomials (`higherBernoulliPoly`, `higherBernoulli`), and bridges to `Polynomial.bernoulli` and `PowerSeries.daehee`.
- `Papers/arxiv-1401.3079/UmbralAlgebra.lean`: umbral algebra over $\mathbb{C}$, the linear isomorphism $\mathbb{C}[X]^* \simeq_{\mathbb{C}} \mathbb{C}\llbracket X \rrbracket$ (`dualUmbralEquiv`), umbral pairing (`umbralPair`), umbral operator action (`umbralOp`), invertible and delta series (`IsInvertibleSeries`, `IsDeltaSeries`), and compositional inversion (`compInv`).
- `Papers/arxiv-1401.3079/ShefferSequences.lean`: Sheffer sequences (`IsShefferFor`), exact degree preservation, Lemma 1 (`isShefferFor_iff_generatingFunction`), existence and uniqueness, and Roman's conjugate, delta-lowering, Sheffer binomial, transfer, connection-constant, recurrence, and differentiation identities, plus associated sequences $x^n$ and $(x)_n$.
- `Papers/arxiv-1401.3079/BarnesDaeheeDefs.lean`: Barnes-type Daehee polynomials and numbers of the first and second kind (`daeheeFirstPoly`, `daeheeFirst`, `daeheeFirstNum`, `daeheeSecondPoly`, `daeheeSecond`, `daeheeSecondNum`), order-$r$ specializations (`daeheeFirstOrderPoly`, `daeheeSecondOrderPoly`), exponential generating functions, bridge to `daeheeNumber`, shift identity, umbral log-power and Cauchy helpers, and Sheffer characterizations (`isShefferFor_daeheeFirst`, `isShefferFor_daeheeSecond`, `isShefferFor_barnesBernoulli`, `isShefferFor_frobeniusEuler`, `isShefferFor_higherBernoulli`).
- `Papers/arxiv-1401.3079/ExplicitAndBasicIdentities.lean`: Theorem 1 (explicit expressions in terms of Barnes' multiple Bernoulli polynomials, monomials, and falling factorials), Theorem 2 (Sheffer identities), Theorem 3 (difference relations), Theorem 5 (differentiation formulas), and Theorem 8 (falling-factorial expansions via connection constants).
- `Papers/arxiv-1401.3079/RecurrenceAndStirling.lean`: Theorem 4 (recurrence via ordinary Bernoulli numbers and Eq. (32)), Theorem 6 (Cauchy-number differential relations), and Theorem 7 (Stirling-number and Cauchy-number relations).
- `Papers/arxiv-1401.3079/ConnectionIdentities.lean`: Theorem 9 (higher-order Frobenius-Euler connection identities), Theorem 10 (higher-order Bernoulli and higher-order Cauchy connection identities), and the concrete multi-parameter non-vacuity witness `exists_barnes_daehee_witness`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1401_3079.*`) |
|:--- |:--- |
| Section 1, Eqs. (1)–(2) (L101–116) | `daeheeFirstPoly`, `daeheeFirst`, `daeheeFirstNum`, `daeheeSecondPoly`, `daeheeSecond`, `daeheeSecondNum`, `daeheeFirst_generating`, `daeheeSecond_generating`, `daeheeFirstOrder_eq_daeheeFirst_ones`, `daeheeSecondOrder_eq_daeheeSecond_ones` |
| Section 2, Eqs. (3)–(8) (L124–165) | `umbralToDual`, `umbralPair`, `dualUmbralEquiv`, `umbralOp`, `umbralPair_X_pow_X_pow`, `umbralPair_mul`, `umbralOp_X_pow`, `umbralOp_rescale_exp` |
| Section 2, Lemma 1 (L169–176) | `isShefferFor_iff_generatingFunction` |
| Section 2, Eqs. (9)–(12) & transfer formula (L178–202) | `IsShefferFor.umbralOp_delta`, `IsShefferFor.eq_sum_conjugate`, `IsShefferFor.eval_add`, `IsShefferFor.transfer_formula`, `IsShefferFor.eq_sum_connection`, `IsShefferFor.connection_coeff_eq` |
| Section 3, Eqs. (13)–(14) (L206–226) | `isShefferFor_daeheeFirst`, `isShefferFor_daeheeSecond` |
| Section 3.1, Eq. (15) (L233–238) | `barnesBernoulliPoly`, `barnesBernoulli`, `barnesBernoulli_generating`, `barnesBernoulli_generating_mul` |
| Section 3.1, Theorem 1, Eqs. (16)–(21) (L245–350) | `daeheeFirst_eq_sum_barnesBernoulli`, `daeheeSecond_eq_sum_barnesBernoulli`, `daeheeFirst_eq_sum_stirling_pow`, `daeheeSecond_eq_sum_stirling_pow`, `daeheeFirst_eq_sum_descPochhammer`, `daeheeSecond_eq_sum_descPochhammer` |
| Section 3.2, Theorem 2, Eqs. (25)–(26) (L356–380) | `daeheeFirst_add`, `daeheeSecond_add` |
| Section 3.3, Theorem 3, Eqs. (27)–(28) (L387–407) | `daeheeFirst_add_one_sub`, `daeheeSecond_add_one_sub` |
| Section 3.4, Theorem 4, Eqs. (29)–(30), (32) (L413–504) | `umbralOp_bernoulli_shift_X_pow`, `daeheeFirst_succ_recurrence`, `daeheeSecond_succ_recurrence` |
| Section 3.5, Theorem 5, Eqs. (33)–(34) (L509–542) | `derivative_daeheeFirstPoly`, `eval_derivative_daeheeFirstPoly`, `derivative_daeheeSecondPoly`, `eval_derivative_daeheeSecondPoly` |
| Section 3.6, Theorem 6, Eqs. (35)–(36) (L555–668) | `daeheeFirst_cauchy_relation`, `daeheeSecond_cauchy_relation` |
| Section 3.7, Theorem 7, Eqs. (37)–(38) (L675–835) | `daeheeFirst_stirling_relation`, `daeheeSecond_stirling_relation` |
| Section 3.8, Theorem 8, Eqs. (41)–(42) (L842–871) | `daeheeFirstPoly_eq_sum_descPochhammer`, `daeheeSecondPoly_eq_sum_descPochhammer` |
| Section 3.9, Theorem 9, Eqs. (43)–(45) (L884–927) | `isShefferFor_frobeniusEuler`, `daeheeFirst_eq_sum_frobeniusEuler`, `daeheeSecond_eq_sum_frobeniusEuler` |
| Section 3.10, Theorem 10, Eqs. (46)–(48) (L945–984) | `isShefferFor_higherBernoulli`, `daeheeFirst_eq_sum_higherBernoulli`, `daeheeSecond_eq_sum_higherBernoulli` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1401_3079'
lake exe axioms --module 'Papers.arxiv_1401_3079'
```
