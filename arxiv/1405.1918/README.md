# Generalizations of Generating Functions for Higher Continuous Hypergeometric Orthogonal Polynomials (`arXiv:1405.1918v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Michael A. Baeder, Howard S. Cohl, and Hans Volkmer, *"Generalizations of generating functions for higher continuous hypergeometric orthogonal polynomials in the Askey scheme"* (`arXiv:1405.1918v2`, submitted `2014-05-08`, `higher.tex`).

All definitions, lemmas, generating functions, $L^2$ orthogonality estimates, definite integral corollaries, and verified formalization notes counterexamples are isolated inside `namespace Papers.arxiv_1405_1918` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical discrepancies, omitted non-pole conditions, and typographic slips verified during the Lean 4 formalization of Michael A. Baeder, Howard S. Cohl, and Hans Volkmer, *"Generalizations of generating functions for higher continuous hypergeometric orthogonal polynomials in the Askey scheme"* (`arXiv:1405.1918v2`, submitted `2014-05-08`, `higher.tex`).

Every non-trivial discrepancy below is accompanied by both an amended theorem and an explicit Lean counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Section 2 (Wilson Polynomials)

### 1. Omitted non-pole condition $a + b + c + d \ne 1$ in Theorem 2.1 / Eq. (2.7)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:350–360`, Theorem 2.1, Eq. (2.7).
- **Note**: The hypotheses require $\mathrm{Re}\, a, \mathrm{Re}\, b, \mathrm{Re}\, c, \mathrm{Re}\, d, \mathrm{Re}\, h > 0$ with conjugate-pair invariance, which allows $a + b + c + d = 1$ (e.g., $a = b = c = d = 1/4$). At $k = 0$, the first lower parameter of ${}_4F_3$ is $a + b + c + d - 1 = 0$, creating a zero denominator in the ${}_4F_3$ hypergeometric series so that the $k = 0$ term does not match the column sum.
- **Formalization**: Add the hypothesis `a + b + c + d ≠ 1` in [`hasSum_wilson_genFun_one`](Papers/arxiv_1405_1918/WilsonGenFun.lean) and [`wilson_genFun_one`](Papers/arxiv_1405_1918/WilsonGenFun.lean).
- **Counterexample**: [`not_wilson_genFun_one_sum_eq_one`](Papers/arxiv_1405_1918/WilsonGenFun.lean) verifies at $a = b = c = d = 1/4$, $h = 5/4$, $x = 1$, $\rho = 1/2$ that the literal equality fails (the true $k = 0$ column sum contributes $7/8$, whereas the $k = 0$ degenerate ${}_4F_3$ term evaluates to $1$).

---

### Section 3 (Continuous Dual Hahn Polynomials)

### 2. Non-uniformity in $x$ in the polynomial growth bound of Lemma 3.2 / Eq. (3.4)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:537–546`, Lemma 3.2, Eq. (3.4).
- **Note**: The text writes parenthetically that $K > 0$ and $\sigma$ can be chosen "independent of $n$ (and $x$)" for $x \in (0, \infty)$:
  $$|S_n(x^2; a, b, c)| \le K (n!)^2 (1 + n)^\sigma.$$
  However, $S_n(x^2; a, b, c)$ is a non-constant polynomial of degree $n$ in $x^2$ (for instance, $S_1(x^2; 1, 1, 1) = 3 - x^2$), so $|S_1(x^2; 1, 1, 1)| \to \infty$ as $x \to \infty$ and no constants $K, \sigma$ are uniform over $x \in (0, \infty)$.
- **Formalization**: Allow $K, \sigma$ to depend on $(a, b, c, x)$ while remaining independent of $n$ in [`exists_norm_cdhPoly_le`](Papers/arxiv_1405_1918/ContinuousDualHahn.lean). All generating-function and $L^2$ proofs fix $x$ before summing over $n$ and thus do not depend on $x$-uniformity.
- **Counterexample**: [`not_exists_uniform_x_cdhPoly_bound`](Papers/arxiv_1405_1918/ContinuousDualHahn.lean) proves the negation of the $x$-uniform bound at $a = b = c = 1$.

### 3. Summation index and upper parameter $-d$ in Theorem 3.6 / Eq. (3.20)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:702–712`, Theorem 3.6, Eq. (3.20).
- **Discrepancies**:
  1. The summation index is printed as $\sum_{n=0}^\infty$ while the summand depends on $k$ ($\sum_{k=0}^\infty$).
  2. The first upper parameter of ${}_2F_1$ is printed as $-d$ instead of $c - d$.
- **Formalization**: Formalized with summation index $k$ and upper parameter $c - d$ in [`hasSum_cdh_genFun_three`](Papers/arxiv_1405_1918/ContinuousDualHahnGenFun.lean) and [`cdh_genFun_three`](Papers/arxiv_1405_1918/ContinuousDualHahnGenFun.lean).
- **Counterexample**: [`not_cdh_genFun_three_literal_neg_d`](Papers/arxiv_1405_1918/ContinuousDualHahnGenFun.lean) verifies at $a = b = c = d = \gamma = 1$, $x = 1$, $\rho = 1/16$ that the literal formula with $-d$ is false.

---

### Section 4 (Continuous Hahn Polynomials)

### 4. Omitted non-pole condition $\mathrm{Re}\, a + \mathrm{Re}\, b \ne 1/2$ in Theorem 4.3
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:886–900`, Theorem 4.3.
- **Note**: The standing hypotheses $\mathrm{Re}\, a, \mathrm{Re}\, b, \mathrm{Re}\, c > 0$ allow $\mathrm{Re}\, a + \mathrm{Re}\, b = 1/2$ (e.g., $a = b = 1/4$). At $k = 0$, the first lower parameter $\mathrm{Re}\, a + \mathrm{Re}\, b - 1/2$ of ${}_4F_5$ vanishes, creating a pole in the hypergeometric denominator.
- **Formalization**: Add `a.re + b.re ≠ 1 / 2` in [`hasSum_ch_genFun_one`](Papers/arxiv_1405_1918/ContinuousHahnGenFun.lean) and [`ch_genFun_one`](Papers/arxiv_1405_1918/ContinuousHahnGenFun.lean).
- **Counterexample**: [`not_ch_genFun_one_re_sum_eq_half`](Papers/arxiv_1405_1918/ContinuousHahnGenFun.lean) proves the literal formula fails at $a = b = 1/4$, $c = 5/4$, $x = 0$, $\rho = 1$.

---

### Section 5 (Meixner–Pollaczek Polynomials)

### 5. Typographic slips inside intermediate proof steps (Eq. (5.8) and proof of Theorem 5.5)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1095–1097` (Eq. (5.8)) and `higher.tex:1180, 1189` (proof of Theorem 5.5).
- **Discrepancies**:
  1. Eq. (5.8) prints the left-hand side as $|a_{n,k}|$ where the derivation and its application on line 1100 use $\sum_{k=0}^n |a_{n,k}|$.
  2. The proof of Theorem 5.5 prints $P_n^{(\lambda)}(x; \psi)$ (line 1180) and $P_k^{(\lambda)}(x; \phi)$ (line 1189) instead of $P_k^{(\lambda)}(x; \psi)$; the theorem statement Eq. (5.14) itself is exact.
- **Formalization**: Amended in [`norm_mpConnCoeff_sum_le`](Papers/arxiv_1405_1918/MeixnerPollaczek.lean) and [`mp_genFun_three`](Papers/arxiv_1405_1918/MeixnerPollaczek.lean).

---

### Section 6 (Definite Integrals)

### 6. Omitted non-pole condition $a + b + c + d \ne 1$ in Corollary 6.1 / Eq. (6.2)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1233–1249`, Corollary 6.1, Eq. (6.2).
- **Note**: Inherited from Theorem 2.1 / Eq. (2.7): at $a + b + c + d = 1$, the $k = 0$ lower parameter $a + b + c + d - 1$ of ${}_4F_3$ vanishes.
- **Formalization**: Guarded by `a + b + c + d ≠ 1` in [`integral_wilson_one`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexample**: [`not_integral_wilson_one_sum_eq_one`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) at $a = b = c = d = 1/4$, $h = 5/4$, $k = 0$, $\rho = 1/2$.

### 7. Removable singularity `{(k + a + b + c + d - 1)_k (a + b + c + d - 1)_k}^{-1}` in Corollary 6.2 / Eq. (6.4)
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1292–1307`, Corollary 6.2, Eq. (6.4).
- **Note**: The right-hand side places `{(k + a + b + c + d - 1)_k (a + b + c + d - 1)_k}^{-1}` in the denominator, which becomes undefined when $a + b + c + d = 1$ and $k \ge 1$ because $(a + b + c + d - 1)_k = (0)_k = 0$.
- **Formalization**: Formalized in equivalent numerator form `(k + a + b + c + d - 1)_k * (a + b + c + d - 1)_k` matching Theorem 2.2 / Eq. (2.13) in [`integral_wilson_two`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean), which holds unconditionally on the conjugate-pair domain.

### 8. Missing $\rho^k$, extraneous $k!$, and parameter-partition condition in Corollary 6.3
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1326–1336`, Corollary 6.3.
- **Discrepancies**:
  1. The factor $\rho^k$ is omitted from the right-hand side.
  2. The denominator retains $k!$, whereas the $k!$ from Theorem 3.4 / Eq. (3.7) cancels with the $k!$ factor in the orthogonality relation `(9.3.2)`.
  3. The conjugate-pair condition is stated collectively over $a, b, c, d, f$ (and $c$ is unused in the statement) instead of requiring $\mathrm{Re}(a + b) > 0$ and conjugate-pair invariance on $\{a, d, f\}$ itself.
- **Formalization**: [`integral_cdh_one`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexamples**: [`not_integral_cdh_one_missing_rho_pow`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) ($a = b = d = f = 1, k = 1, \rho = 0$), [`not_integral_cdh_one_extra_factorial`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) ($a = b = d = f = 1, k = 2, \rho = 1/2$), and [`not_integral_cdh_one_not_conj_adf`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) ($a = c = f = 1, b = 1 + i, d = 1 - i, k = 1, \rho = 0$).

### 9. Missing $2\pi$ prefactor in Corollary 6.4
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1347–1357`, Corollary 6.4.
- **Note**: The prefactor $2\pi$ from the continuous dual Hahn orthogonality norm `(9.3.2)` is omitted from the right-hand side.
- **Formalization**: [`integral_cdh_two`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexample**: [`not_integral_cdh_two_missing_two_pi`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) at $a = b = c = d = 1$, $k = 0$, $\rho = 0$.

### 10. Missing $2\pi$ prefactor and `-d` vs `c - d` in Corollary 6.5
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1366–1377`, Corollary 6.5.
- **Note**: Combines the omitted $2\pi$ prefactor from `(9.3.2)` with the misprinted first upper parameter $-d$ (instead of $c - d$) inherited from Theorem 3.6 / Eq. (3.20).
- **Formalization**: [`integral_cdh_three`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexamples**: [`not_integral_cdh_three_literal`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) and [`not_integral_cdh_three_neg_d_with_two_pi`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) at $a = b = c = d = \gamma = 1$, $k = 0$, $\rho = 1/2$.

### 11. Omitted non-pole guards $\mathrm{Re}\, a + \mathrm{Re}\, b \ne 1/2$ and $\mathrm{Re}\, a + \mathrm{Re}\, c \ne 1/2$ in Corollary 6.6
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1398–1423`, Corollary 6.6.
- **Note**: Requires $\mathrm{Re}\, a + \mathrm{Re}\, b \ne 1/2$ (inherited from Theorem 4.3) and $\mathrm{Re}\, a + \mathrm{Re}\, c \ne 1/2$ (since $\Gamma(a + \bar{a} + c + \bar{c} - 1) = \Gamma(2\mathrm{Re}\, a + 2\mathrm{Re}\, c - 1)$ has a pole at $\mathrm{Re}\, a + \mathrm{Re}\, c = 1/2$).
- **Formalization**: [`integral_ch_one`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexamples**: [`not_integral_ch_one_re_ab_eq_half`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) ($a = b = 1/4, c = 5/4, k = 0, \rho = 1$) and [`not_integral_ch_one_re_ac_eq_half`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) ($a = 1/4, b = 1, c = 1/4, k = 0, \rho = 0$).

### 12. Omitted non-pole guard $\mathrm{Re}\, a + \mathrm{Re}\, c \ne 1/2$ in Corollary 6.7
- **Source location**: `arXiv:1405.1918v2`, `higher.tex:1433–1450`, Corollary 6.7.
- **Note**: At $\mathrm{Re}\, a + \mathrm{Re}\, c = 1/2$, the denominator factors $\Gamma(2\mathrm{Re}\, a + 2\mathrm{Re}\, c - 1)$ and $(\mathrm{Re}\, a + \mathrm{Re}\, c - 1/2)_k$ (for $k \ge 1$) exhibit poles/zeros.
- **Formalization**: [`integral_ch_two`](Papers/arxiv_1405_1918/DefiniteIntegrals.lean).
- **Counterexample**: [`not_integral_ch_two_re_ac_eq_half`](Papers/arxiv_1405_1918/DefiniteIntegralsErrata.lean) at $a = 1/4, b = 1, c = 1/4, k = 0, \rho = 0$.

## Source & Attribution

- **Title**: *Generalizations of generating functions for higher continuous hypergeometric orthogonal polynomials in the Askey scheme*
- **Author(s)**: Michael A. Baeder, Howard S. Cohl, Hans Volkmer
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1405.1918 (`arXiv:1405.1918v2`, submitted `2014-05-08`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every formalizable definition, connection relation, polynomial/coefficient growth bound, generalized generating function, weighted-$L^2$ orthogonality estimate, and definite integral corollary from Sections 2–6 of `arXiv:1405.1918v2` (`higher.tex`) is formalized faithfully:

- **Section 2 (Wilson polynomials)**: connection formulas (`wilsonPolyC_connect_three`, `wilsonPolyC_connect_one`), coefficient/polynomial bounds (`norm_wilsonConnCoeff_le`, `exists_wilsonPolyC_bound`, `exists_sum_wilsonConnCoeff_mul_wilsonPolyC_bound`), generalized generating functions (`hasSum_wilson_genFun_one`, `wilson_genFun_one`, `hasSum_wilson_genFun_two`, `wilson_genFun_two`), conjugate-pair orthogonality (`integral_Ioi_wilsonPolyC_sq`), and $L^2$ summability (`exists_wilson_l2_bound`, `summable_wilson_genFun_one_l2`, `summable_wilson_genFun_two_l2`).
- **Section 3 (Continuous dual Hahn polynomials)**: connection formulas (`cdh_connect_two`, `cdh_connect_one`), pointwise polynomial bound (`exists_norm_cdhPoly_le`), generalized generating functions (`hasSum_cdh_genFun_one`–`cdh_genFun_three`), conjugate-pair orthogonality (`integral_Ioi_cdhPoly_sq`), and $L^2$ summability (`exists_cdh_l2_bound`, `summable_cdh_genFun_one_l2`–`summable_cdh_genFun_three_l2`).
- **Section 4 (Continuous Hahn polynomials)**: Wilson-to-continuous-Hahn limit (`tendsto_wilsonPolyC_div_eq_continuousHahnPoly`), connection formulas (`ch_connect_general`, `ch_connect`), coefficient/polynomial bounds (`norm_chConnCoeff_le`, `exists_chPoly_bound`), generalized generating functions (`hasSum_ch_genFun_one`–`ch_genFun_two`), orthogonality (`integral_chPoly_sq`), and $L^2$ summability (`exists_ch_l2_bound`, `summable_ch_genFun_one_l2`, `summable_ch_genFun_two_l2`).
- **Section 5 (Meixner–Pollaczek polynomials)**: connection formula (`mp_connect`), row-sum and polynomial bounds (`norm_mpConnCoeff_sum_le`, `mp_poly_bound`), generalized generating functions (`hasSum_mp_genFun_one`–`mp_genFun_three`), and $L^2$ summability (`exists_mp_l2_bound`, `summable_mp_genFun_one_l2`–`summable_mp_genFun_three_l2`).
- **Section 6 (Definite integrals & formalization notes)**: all ten definite integrals (`integral_wilson_one`, `integral_wilson_two`, `integral_cdh_one`–`integral_cdh_three`, `integral_ch_one`, `integral_ch_two`, `integral_mp_one`–`integral_mp_three`) proved via weighted-$L^2$ series extraction, together with Lean counterexamples demonstrating each verified source-paper typo and omitted non-pole guard (see [Formalization Notes](#formalization-notes)).

## Module Inventory

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv-1405.1918.lean` | Root umbrella importing and exporting all 13 formalized paper modules. |
| `Papers/arxiv-1405.1918/Defs.lean` | Complex Wilson carrier `wilsonPolyC`, `IsConjPairMultiset`, raw weights, and `MpRadiusCond`/`mpTildeRho`. |
| `Papers/arxiv-1405.1918/Wilson.lean` | Section 2 Wilson connection identities (Eqs. (2.1)–(2.2)) and polynomial/coefficient bounds. |
| `Papers/arxiv-1405.1918/WilsonGenFun.lean` | Section 2 Wilson generalized generating functions (Theorems 2.1–2.2, Eqs. (2.7), (2.13)) and `a + b + c + d ≠ 1` counterexample. |
| `Papers/arxiv-1405.1918/WilsonOrth.lean` | Section 2/6 Wilson conjugate-pair orthogonality via Barnes's first lemma and $L^2$ bounds. |
| `Papers/arxiv-1405.1918/ContinuousDualHahn.lean` | Section 3 continuous dual Hahn connection relations (Lemma 3.1, Eqs. (3.1), (3.3)), pointwise bound (Lemma 3.2), and $x$-uniformity counterexample. |
| `Papers/arxiv-1405.1918/ContinuousDualHahnGenFun.lean` | Section 3 continuous dual Hahn generating functions (Theorems 3.4–3.6, Eqs. (3.7), (3.13), (3.20)) and `-d` counterexample. |
| `Papers/arxiv-1405.1918/ContinuousDualHahnOrth.lean` | Section 3/6 continuous dual Hahn conjugate-pair orthogonality and $L^2$ bounds. |
| `Papers/arxiv-1405.1918/ContinuousHahn.lean` | Section 4 continuous Hahn limit (Eq. (4.1)), connection relations (Theorem 4.1, Eqs. (4.2)–(4.3)), and polynomial/coefficient bounds (Lemma 4.2). |
| `Papers/arxiv-1405.1918/ContinuousHahnGenFun.lean` | Section 4 continuous Hahn generating functions (Theorems 4.3–4.4) and `Re a + Re b ≠ 1/2` counterexample. |
| `Papers/arxiv-1405.1918/ContinuousHahnOrth.lean` | Section 4/6 continuous Hahn orthogonality and $L^2$ bounds. |
| `Papers/arxiv-1405.1918/MeixnerPollaczek.lean` | Section 5 Meixner–Pollaczek connection formula (Lemma 5.1), bounds (Lemma 5.2), generating functions (Theorems 5.3–5.5, Eqs. (5.6), (5.10), (5.14)), and $L^2$ bounds. |
| `Papers/arxiv-1405.1918/DefiniteIntegrals.lean` | Section 6 definite integrals (Corollaries 6.1–6.10) via weighted-$L^2$ orthogonality. |
| `Papers/arxiv-1405.1918/DefiniteIntegralsErrata.lean` | Counterexamples demonstrating every missing hypothesis, factor, and parameter typo in Section 6. |

### Shared Reusable Library Modules Added

Paper-independent prerequisite infrastructure was placed in reusable modules under `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.BarnesIntegral` — Barnes's first lemma via Mellin–Parseval duality.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.PochhammerBounds` — complex Pochhammer ratio estimates (Eqs. (2.3)–(2.6)), conjugate-pair decompositions, and factorial/Gamma lemmas.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation` — slit-plane analytic continuation and Pfaff's transformation for generalized hypergeometric functions.
- `PaperLib.MeasureTheory.Integral.OrthogonalSeries` — termwise integration and $L^2$ orthogonal series extraction lemmas.
- `PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekExt` — `Polynomial.meixnerPollaczekPoly`, weight function, orthogonality, and classical generating functions `(9.7.11)`–`(9.7.13)`.
