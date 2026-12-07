# Formalization of *A note on $q$-analogue of Boole polynomials* (`arXiv:1403.4447v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Dae San Kim, Taekyun Kim, and Jong Jin Seo
- **Title**: *A note on $q$-analogue of Boole polynomials*
- **Source**: `arXiv:1403.4447v1` (https://arxiv.org/abs/1403.4447)
- **Namespace**: `Papers.arxiv_1403_4447`
- **Umbrella Module**: `Papers/arxiv-1403.4447.lean`
- **Axiom Profile**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Overview

This directory formalizes Dae San Kim, Taekyun Kim, and Jong Jin Seo, *A note on $q$-analogue of Boole polynomials* (`arXiv:1403.4447v1`) in Lean 4 on canonical `Mathlib` and `PaperLib` carriers:

- Fermionic $p$-adic $q$-integral `PadicInt.fermionicQIntegral` and fermionic $q$-Riemann sum `PadicInt.fermionicQSum` (`PaperLib.NumberTheory.Padics.FermionicIntegral`),
- $p$-adic exponential, degenerate logarithm, and $q$-powers `Padic.exp`, `Padic.qPow`, `Padic.qBracket`, and `Padic.expRadius` (`PaperLib.NumberTheory.Padics.DegenerateExp`, `PaperLib.NumberTheory.Padics.QVolkenborn`, `PaperLib.NumberTheory.Padics.FermionicQDistribution`),
- Signed and unsigned Stirling numbers `Nat.signedStirlingFirst` and `Nat.stirlingSecond` and their formal power series generating identities (`PaperLib.Combinatorics.Enumerative.Stirling`, `PaperLib.Combinatorics.Enumerative.StirlingGenerating`),
- Falling factorials `descPochhammer` and binomial-ring coefficients `Ring.choose` and `PowerSeries.binomialSeries` (`Mathlib.RingTheory.Polynomial.Pochhammer`, `Mathlib.RingTheory.Binomial`),
- Classical Euler and Changhee polynomials `Polynomial.euler`, `Polynomial.changhee`, and `PowerSeries.changheePoly` (`PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial`, `PaperLib.NumberTheory.BernoulliPolynomial.ChangheePolynomial`).

All definitions, intermediate identities, and theorems of Sections 1 and 2 (equations (1.1)–(1.8) and (2.1)–(2.35), Theorems 2.1, 2.2, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, Corollary 2.3, and the closing upper-negation / Chu-Vandermonde identities) are proved in `namespace Papers.arxiv_1403_4447` under standard Lean axioms. Three minor typographical discrepancies in display equations (`main.tex:86`, `main.tex:384`, and `main.tex:408`) are documented in `## Formalization Notes` together with both counterexample theorems to the literal unedited expressions and proofs of the amended identities.

---

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-1403.4447/Defs.lean` | Section 1 definitions and identities (1.1)–(1.8) (`signedQBracket`, `tendsto_fermionicQSum_inv_signedQBracket`, `not_tendsto_unweighted_inv_signedQBracket_eq_fermionicQIntegral`, `fermionicQIntegral_pow_shift_add`, `fermionicQIntegral_one_shift_add`, `booleSeries`, `boolePoly`, `qBooleDenomSeries_one_mul_booleSeries`, `two_mul_boolePoly_one_eq_changhee`, `higherOrderEulerSeries`, `higherOrderEulerPoly`, `exp_add_one_pow_mul_higherOrderEulerSeries`, `log_pow_eq_factorial_mul_stirlingFirstPow`, `exp_sub_one_pow_eq_factorial_mul_stirlingSecondPow`), the $k$-fold iterated fermionic $p$-adic $q$-integral `iteratedFermionicQIntegral`, and Section 2 core definitions (`qEulerPoly`, `qEulerNumber`, `higherOrderQEulerPoly`, `higherOrderQEulerNumber`, `qBoolePoly`, `qBooleNumber`, `qChangheePoly`, `higherOrderQBoolePoly`, `higherOrderQBooleNumber`, `qBoolePolySecond`, `qBooleNumberSecond`, `higherOrderQBoolePolySecond`). |
| `Papers/arxiv-1403.4447/FirstKind.lean` | Falling-factorial and Stirling expansion bridges (`descPochhammer_eval_eq_sum_signedStirlingFirst`, `pow_eq_sum_stirlingSecond_descPochhammer_eval`, `descPochhammer_eval_add`), Section 2 moment and classical-limit identities (`fermionicQIntegral_add_pow_eq_qEulerPoly`, `iteratedFermionicQIntegral_add_pow_eq_higherOrderQEulerPoly`, `fermionicQIntegral_affinePadicMap_pow`, `tendsto_qEulerPoly_one`), analytic $p$-adic integrals and generating series (2.1)–(2.13) and (2.17)–(2.26) (`fermionicQIntegral_qPow_one_add_affine`, `fermionicQIntegral_exp_add_mul`, `q_mul_exp_add_one_mul_qEulerSeries`, `qBooleDenomSeries_mul_qBooleSeries`, `qBooleDenomSeries_one_mul_qChangheeSeries`, `qBooleDenomSeries_pow_mul_higherOrderQBooleNumberSeries`, `qBooleDenomSeries_pow_mul_higherOrderQBooleSeries`, `higherOrderQBooleSeries_eq_binomialSeries_mul`), and Theorems 2.1–2.8 & Corollary 2.3. |
| `Papers/arxiv-1403.4447/SecondKind.lean` | Reflection identity (2.35) (`higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg`, `qBoolePolySecond_eq_qBoolePoly_neg`), second-kind generating series (2.30) & (2.34) (`qBooleDenomSeries_neg_mul_qBooleSecondSeries`, `qBooleDenomSeries_neg_pow_mul_higherOrderQBooleSecondSeries`, `fermionicQIntegral_qPow_one_add_neg_affine`), Theorem 2.9 (`qEulerPoly_neg_div_eq_sum_qBoolePolySecond_stirlingSecond`, `qBoolePolySecond_eq_sum_signedStirlingFirst_qEulerPoly`), the higher-order Stirling expansion at `main.tex:384` (`mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst`) and its formalization notes counterexample (`not_mul_higherOrderQBoolePolySecond_eq_sum_qEulerPoly_of_k_eq_two`), closing upper-negation and Chu-Vandermonde identities (`neg_one_pow_mul_qBoolePoly_div_factorial_eq`, `neg_one_pow_mul_qBoolePolySecond_div_factorial_eq`) and formalization notes counterexample (`not_neg_one_pow_mul_qBoolePolySecond_eq_sum_qBoolePolySecond`), low-degree closed forms, and concrete $\mathbb{Q}_3$ evaluation and joint-hypothesis witnesses (`concrete_qBoole_eval_padic_three`, `joint_hypotheses_witness_padic_three`). |
| `Papers/arxiv-1403.4447.lean` | Top-level umbrella module re-exporting `Defs`, `FirstKind`, and `SecondKind`. |

---

## Correspondence Between Paper Claims and Lean Declarations

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration in `Papers.arxiv_1403_4447` |
|:--- |:--- |:--- |
| Eq. (1.1) (`main.tex:85-88`) | $I_{-q}(f) = \lim_{N \to \infty} \frac{1}{[p^N]_{-q}} \sum_{x=0}^{p^N-1} f(x) (-q)^x$ | `tendsto_fermionicQSum_inv_signedQBracket` (see also `not_tendsto_unweighted_inv_signedQBracket_eq_fermionicQIntegral` and `## Formalization Notes`) |
| Eq. (1.2) (`main.tex:90-93`) | $q^n I_{-q}(f_n) + (-1)^{n-1} I_{-q}(f) = [2]_q \sum_{l=0}^{n-1} (-1)^{n-1-l} q^l f(l)$ | `fermionicQIntegral_pow_shift_add` |
| Eq. (1.3) (`main.tex:95-97`) | $q I_{-q}(f_1) + I_{-q}(f) = [2]_q f(0)$ | `fermionicQIntegral_one_shift_add` |
| Eq. (1.4) (`main.tex:99-101`) | $(1 + (1 + t)^\lambda) \sum_{n=0}^\infty Bl_n(x \mid \lambda) \frac{t^n}{n!} = (1 + t)^x$ | `qBooleDenomSeries_one_mul_booleSeries` |
| Eq. (1.5) (`main.tex:102-105`) | $2 Bl_n(x \mid 1) = Ch_n(x)$ | `two_mul_boolePoly_one_eq_changhee`, `two_mul_booleSeries_one_eq_changheePoly` |
| Eq. (1.6) (`main.tex:107-109`) | $(e^t + 1)^\alpha \sum_{n=0}^\infty E_n^{(\alpha)}(x) \frac{t^n}{n!} = 2^\alpha e^{x t}$ | `exp_add_one_pow_mul_higherOrderEulerSeries` |
| Eq. (1.7) (`main.tex:113-115`) | $(\log(1 + t))^m = m! \sum_{l=m}^\infty S_1(l, m) \frac{t^l}{l!}$ | `log_pow_eq_factorial_mul_stirlingFirstPow` |
| Eq. (1.8) (`main.tex:117-119`) | $(e^t - 1)^m = m! \sum_{l=m}^\infty S_2(l, m) \frac{t^l}{l!}$ | `exp_sub_one_pow_eq_factorial_mul_stirlingSecondPow` |
| Eq. (2.1) (`main.tex:129-131`) | $\int_{\mathbb{Z}_p} (1 + t)^{x + \lambda y}\,\mathrm{d}\mu_{-q}(y) = \frac{[2]_q}{1 + q(1 + t)^\lambda} (1 + t)^x$ | `fermionicQIntegral_qPow_one_add_affine` |
| Eq. (2.2) (`main.tex:133-135`) | $(1 + q(1 + t)^\lambda) \sum_{n=0}^\infty Bl_{n,q}(x \mid \lambda) \frac{t^n}{n!} = (1 + t)^x$ | `qBooleDenomSeries_mul_qBooleSeries` |
| Eq. (2.3) & **Theorem 2.1** (`main.tex:138, 170-178`) | $Bl_{n,q}(x \mid \lambda) = \frac{1}{[2]_q} \sum_{m=0}^n \lambda^m E_{m,q}(x / \lambda) S_1(n, m)$ and $\int_{\mathbb{Z}_p} \binom{x + \lambda y}{n}\,\mathrm{d}\mu_{-q}(y) = \frac{[2]_q}{n!} Bl_{n,q}(x \mid \lambda)$ | `qBoolePoly_eq_sum_qEulerPoly_signedStirlingFirst`, `fermionicQIntegral_choose_eq_qBoolePoly`, `fermionicQIntegral_ringChoose_eq_qBoolePoly` |
| Eq. (2.5)–(2.7) & `main.tex:152` | Generating series, $p$-adic integral, and $\lim_{q \to 1} E_{n,q}(x) = E_n(x)$ for $q$-Euler polynomials | `q_mul_exp_add_one_mul_qEulerSeries`, `fermionicQIntegral_exp_add_mul`, `fermionicQIntegral_add_pow_eq_qEulerPoly`, `tendsto_qEulerPoly_one` |
| Eq. (2.8) (`main.tex:165-166`) | $\int_{\mathbb{Z}_p} (x + \lambda y)^m\,\mathrm{d}\mu_{-q}(y) = \lambda^m E_{m,q}(x / \lambda)$ | `fermionicQIntegral_affinePadicMap_pow` |
| Eq. (2.9)–(2.13) (`main.tex:185-204`) | $q$-Changhee polynomials $Ch_{n,q}(x)$ and $Bl_{n,q}(x \mid 1) = \frac{1}{[2]_q} Ch_{n,q}(x)$ | `qBoolePoly_one_right`, `qBooleDenomSeries_one_mul_qChangheeSeries`, `fermionicQIntegral_ringChoose_eq_qChangheePoly`, `qBoolePoly_one_eq_inv_qInt_two_mul_qChangheePoly` |
| **Theorem 2.2** (`main.tex:218-222`) | $\sum_{n=0}^m Bl_{n,q}(x \mid \lambda) S_2(m, n) = \frac{1}{[2]_q} E_{m,q}(x / \lambda) \lambda^m$ | `sum_qBoolePoly_stirlingSecond_eq` |
| Eq. (2.17) & **Corollary 2.3** (`main.tex:230-241`) | Generating power identity and multinomial expansion of $Bl_{n,q}^{(k)}(\lambda)$ | `qBooleDenomSeries_pow_mul_higherOrderQBooleNumberSeries`, `higherOrderQBooleNumberSeries_eq_pow`, `higherOrderQBooleNumber_eq_sum_multinomial` |
| Eq. (2.18) (`main.tex:244-251`) | Order-$k$ $q$-Euler $k$-fold exponential integral, formal generating series $(q e^t + 1)^k \sum_{n=0}^\infty E_{n,q}^{(k)}(x) \frac{t^n}{n!} = [2]_q^k e^{x t}$, and moment formula | `iteratedFermionicQIntegral_exp_multiAffine_mul`, `q_mul_exp_add_one_pow_mul_higherOrderQEulerSeries`, `iteratedFermionicQIntegral_add_pow_eq_higherOrderQEulerPoly` |
| **Theorem 2.4** (`main.tex:261-265`) | $Bl_{n,q}^{(k)}(\lambda) = \frac{1}{[2]_q^k} \sum_{l=0}^n S_1(n, l) \lambda^l E_{l,q}^{(k)}$ | `higherOrderQBooleNumber_eq_sum_signedStirlingFirst` |
| **Theorem 2.5** (`main.tex:279-283`) | $\sum_{n=0}^m Bl_{n,q}^{(k)}(\lambda) S_2(m, n) = \frac{1}{[2]_q^k} E_{m,q}^{(k)} \lambda^m$ | `sum_higherOrderQBooleNumber_stirlingSecond_eq` |
| Eq. (2.23)–(2.24) & **Theorem 2.6** (`main.tex:293-308`) | $Bl_{n,q}^{(k)}(x \mid \lambda) = \sum_{m=0}^n \binom{n}{m} Bl_{n - m, q}^{(k)}(\lambda) (x)_m$ | `qBooleDenomSeries_pow_mul_higherOrderQBooleSeries`, `higherOrderQBooleSeries_eq_binomialSeries_mul`, `higherOrderQBoolePoly_eq_sum_choose_descPochhammer` |
| **Theorem 2.7** (`main.tex:321-325`) | $\sum_{n=0}^m Bl_{n,q}^{(k)}(x \mid \lambda) S_2(m, n) = \frac{1}{[2]_q^k} \lambda^m E_{m,q}^{(k)}(x / \lambda)$ | `sum_higherOrderQBoolePoly_stirlingSecond_eq` |
| **Theorem 2.8** (`main.tex:335-339`) | $Bl_{n,q}^{(k)}(x \mid \lambda) = \frac{1}{[2]_q^k} \sum_{l=0}^n S_1(n, l) \lambda^l E_{l,q}^{(k)}(x / \lambda)$ | `higherOrderQBoolePoly_eq_sum_signedStirlingFirst` |
| Eq. (2.29)–(2.30) & **Theorem 2.9** (`main.tex:347-376`) | Stirling expansions and generating function of $\widehat{Bl}_{m,q}(x \mid \lambda)$ | `qEulerPoly_neg_div_eq_sum_qBoolePolySecond_stirlingSecond`, `qBoolePolySecond_eq_sum_signedStirlingFirst_qEulerPoly`, `qBooleDenomSeries_neg_mul_qBooleSecondSeries`, `fermionicQIntegral_qPow_one_add_neg_affine` |
| Display eq. (`main.tex:384`) | $[2]_q^k \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = \sum_{l=0}^n S_1(n, l) \lambda^l (-1)^l E_{l,q}^{(k)}(-x / \lambda)$ | `mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst` (see also `not_mul_higherOrderQBoolePolySecond_eq_sum_qEulerPoly_of_k_eq_two` and `## Formalization Notes`) |
| Eq. (2.34)–(2.35) (`main.tex:388-396`) | $\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = Bl_{n,q}^{(k)}(x \mid -\lambda)$ | `higherOrderQBoolePolySecond_eq_higherOrderQBoolePoly_neg`, `qBoolePolySecond_eq_qBoolePoly_neg`, `higherOrderQBooleSecondSeries_eq_higherOrderQBooleSeries_neg` |
| Display eqs. (`main.tex:398-409`) | Upper-negation and Chu-Vandermonde binomial relations between $Bl_{n,q}$ and $\widehat{Bl}_{n,q}$ | `neg_one_pow_mul_qInt_two_mul_qBoolePoly_div_factorial_eq`, `neg_one_pow_mul_qBoolePoly_div_factorial_eq`, `neg_one_pow_mul_qInt_two_mul_qBoolePolySecond_div_factorial_eq`, `neg_one_pow_mul_qBoolePolySecond_div_factorial_eq` (see also `not_neg_one_pow_mul_qBoolePolySecond_eq_sum_qBoolePolySecond` and `## Formalization Notes`) |

---

## Formalization Notes

- **Authors**: Dae San Kim, Taekyun Kim, and Jong Jin Seo
- **Source**: `arXiv:1403.4447v1` (https://arxiv.org/abs/1403.4447)

Below we record three minor, repairable typographical discrepancies in display equations of `arXiv:1403.4447v1`, together with their counterexample theorems and sharp amended theorems in `namespace Papers.arxiv_1403_4447` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All numbered theorems and corollaries of the paper (Theorems 2.1–2.9 and Corollary 2.3) hold as stated.

---

### 1. Equation (1.1) (`main.tex:85-88`, `arXiv:1403.4447v1`)

- **Printed display equation**:
  $$I_{-q}(f) = \int_{\mathbb{Z}_p} f(x)\,\mathrm{d}\mu_{-q}(x) = \lim_{N \to \infty} \frac{1}{[p^N]_{-q}} \sum_{x = 0}^{p^N - 1} f(x) (-1)^x, \quad \text{where } [x]_{-q} = \frac{1 - (-q)^x}{1 + q}.$$
- **Analysis**:
  In the Riemann-sum display (1.1) on `main.tex:86`, the factor $q^x$ was omitted from the alternating weight $(-q)^x = (-1)^x q^x$ inside the sum $\sum_{x = 0}^{p^N - 1} f(x) (-q)^x$. All subsequent identities in the paper — in particular the $n$-step shift equation (1.2) on `main.tex:90-93`, $q^n I_{-q}(f_n) + (-1)^{n - 1} I_{-q}(f) = [2]_q \sum_{l = 0}^{n - 1} (-1)^{n - 1 - l} q^l f(l)$ — use Kim's fermionic $p$-adic $q$-integral with the $(-q)^x$-weighted Riemann sum.
- **Counterexample to the literal display equation**:
  `Papers.arxiv_1403_4447.not_tendsto_unweighted_inv_signedQBracket_eq_fermionicQIntegral` (`Papers/arxiv-1403.4447/Defs.lean`) shows that for $p = 3$, $q = 4 \in \mathbb{Q}_3$ (satisfying $\lVert 1 - q \rVert_3 = 3^{-1} < r_3$), and the constant function $f = 1$, the printed sum $\frac{1}{[3^N]_{-4}} \sum_{x = 0}^{3^N - 1} f(x) (-1)^x = \frac{1 + 4}{1 + 4^{3^N}}$ converges to $\frac{5}{2}$ as $N \to \infty$, whereas $I_{-4}(1) = 1 \ne \frac{5}{2}$.
- **Amended identity**:
  `Papers.arxiv_1403_4447.tendsto_fermionicQSum_inv_signedQBracket` (`Papers/arxiv-1403.4447/Defs.lean`) proves that for every odd prime $p \ne 2$, every $q \in K$ with $\lVert q - 1 \rVert < 1$, and every $f \in C(\mathbb{Z}_p, K)$,
  $$\lim_{N \to \infty} \frac{1}{[p^N]_{-q}} \sum_{x = 0}^{p^N - 1} f(x) (-q)^x = I_{-q}(f).$$

---

### 2. Unnumbered Display Equation Following (2.33) (`main.tex:383-385`, `arXiv:1403.4447v1`)

- **Printed display equation**:
  Following the definition of the order-$k$ $q$-Boole polynomial of the second kind $\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda)$ in (2.33), line 384 states:
  $$[2]_q^k \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = \sum_{l = 0}^n S_1(n, l) \lambda^l (-1)^l E_{l,q}\left(-\frac{x}{\lambda}\right).$$
- **Analysis**:
  On the right-hand side, the order superscript $(k)$ on the higher-order $q$-Euler polynomial $E_{l,q}^{(k)}(-x / \lambda)$ was omitted by a typographical oversight (compare Theorem 2.8 on line 337 for the first kind).
- **Counterexample to the literal display equation**:
  `Papers.arxiv_1403_4447.not_mul_higherOrderQBoolePolySecond_eq_sum_qEulerPoly_of_k_eq_two` (`Papers/arxiv-1403.4447/SecondKind.lean`) proves that at $k = 2$, $q = 1$, $x = 0$, $\lambda = 1$, and $n = 1$, the left-hand side $[2]_1^2 \widehat{Bl}_{1,1}^{(2)}(0 \mid 1) = -E_{1,1}^{(2)}(0)$ equals $1$, whereas the literal right-hand side $-E_{1,1}(0)$ without the superscript $(k)$ equals $1/2 \ne 1$.
- **Amended identity**:
  `Papers.arxiv_1403_4447.mul_higherOrderQBoolePolySecond_eq_sum_signedStirlingFirst` (`Papers/arxiv-1403.4447/SecondKind.lean`) proves that for all $n \ge 0$, $k \in \mathbb{N}$, and $\lambda \ne 0$,
  $$[2]_q^k \widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = \sum_{l = 0}^n S_1(n, l) \lambda^l (-1)^l E_{l,q}^{(k)}\left(-\frac{x}{\lambda}\right).$$

---

### 3. Closing Unnumbered Display Equation (`main.tex:406-409`, `arXiv:1403.4447v1`)

- **Printed display equation**:
  $$\begin{aligned}
  (-1)^n [2]_q \frac{\widehat{Bl}_{n,q}(x \mid \lambda)}{n!}
  &= \sum_{m = 0}^n \binom{n - 1}{m - 1} \int_{\mathbb{Z}_p} \binom{-x + y \lambda}{m}\,\mathrm{d}\mu_{-q}(y) \\
  &= [2]_q \sum_{m = 1}^n \binom{n - 1}{m - 1} \frac{\widehat{Bl}_{m,q}(-x \mid \lambda)}{m!}.
  \end{aligned}$$
- **Analysis**:
  On line 407, the integral $\int_{\mathbb{Z}_p} \binom{-x + y \lambda}{m}\,\mathrm{d}\mu_{-q}(y)$ equals $\frac{[2]_q}{m!} Bl_{m,q}(-x \mid \lambda)$ (the $q$-Boole polynomial of the **first** kind at $-x$) by (2.3), rather than $\frac{[2]_q}{m!} \widehat{Bl}_{m,q}(-x \mid \lambda)$ (which was copy-pasted from line 403).
- **Counterexample to the literal display equation**:
  `Papers.arxiv_1403_4447.not_neg_one_pow_mul_qBoolePolySecond_eq_sum_qBoolePolySecond` (`Papers/arxiv-1403.4447/SecondKind.lean`) proves that at $n = 1$, $q = 1$, $x = 0$, and $\lambda = 1$, the left-hand side $(-1)^1 [2]_1 \frac{\widehat{Bl}_{1,1}(0 \mid 1)}{1!}$ equals $-1/2$, whereas the literal printed right-hand side $[2]_1 \frac{\widehat{Bl}_{1,1}(0 \mid 1)}{1!}$ equals $+1/2 \ne -1/2$.
- **Amended identity**:
  `Papers.arxiv_1403_4447.neg_one_pow_mul_qInt_two_mul_qBoolePolySecond_div_factorial_eq` and `Papers.arxiv_1403_4447.neg_one_pow_mul_qBoolePolySecond_div_factorial_eq` (`Papers/arxiv-1403.4447/SecondKind.lean`) prove that for all $n \ge 1$,
  $$(-1)^n [2]_q \frac{\widehat{Bl}_{n,q}(x \mid \lambda)}{n!} = [2]_q \sum_{m = 1}^n \binom{n - 1}{m - 1} \frac{Bl_{m,q}(-x \mid \lambda)}{m!}.$$

## Source & Attribution

- **Title**: *A note on q-analogue of Boole polynomials*
- **Authors**: Dae San Kim, Taekyun Kim, and Jong Jin Seo
- **Source**: https://arxiv.org/abs/1403.4447 (`arXiv:1403.4447v1`)
- **Copyright**: Copyright © 2014 Dae San Kim, Taekyun Kim, and Jong Jin Seo
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  - Canonical summary: https://creativecommons.org/licenses/by/3.0/
  - Full legal code: https://creativecommons.org/licenses/by/3.0/legalcode
- **Disclaimer of Warranty & Limitation of Liability**: Provided by the copyright holders "as is" without warranty of any kind, express or implied, to the extent permitted by applicable law (see CC BY 3.0 Section 5 / Section 6).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation in `Papers/arxiv-1403.4447/` are an AI-generated mathematical adaptation of the `arXiv:1403.4447v1` preprint onto canonical `Mathlib` and `PaperLib` carriers for the Formal Papers repository.
- **Non-Endorsement**: Nothing in this adaptation constitutes or implies endorsement by the original authors or copyright holders.
