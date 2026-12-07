# Formalization of `arXiv:1407.3865v1` — *Inequalities for Euler-Mascheroni constant*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two sign-convention discrepancies observed while formalizing Hongmin Xu and Xu
You, *Inequalities for Euler-Mascheroni constant* (`main.tex`,
`arXiv:1407.3865v1`).

### 1. Theorem 2, Equation `(1.6)` (`main.tex`, line 148)

- **Source statement (`arXiv:1407.3865v1`, `main.tex`, lines 146–148)**:
  With $r_{10}(n)$ and $C_{10} = -\frac{2755095121}{892586949408}$ as in Theorem 1 (line 135),
  equation `(1.6)` is written as
  $$C_{10} \frac{1}{(n+1)^{11}} < \gamma - r_{10}(n) < C_{10} \frac{1}{n^{11}}.$$
- **Mathematical note**:
  In Section 3 (`main.tex`, lines 369, 396–415), the authors set
  $D_1 = \frac{2755095121}{6762022344} > 0$ and establish in equations `(3.5)` and `(3.6)` that
  $$\frac{D_1}{132} \frac{1}{(n+1)^{11}} < \gamma - r_{10}(n) < \frac{D_1}{132} \frac{1}{n^{11}},$$
  where $\frac{D_1}{132} = \frac{2755095121}{892586949408} = -C_{10} = |C_{10}| > 0$ (analogous to
  equation `(1.3)` on line 99, where $\frac{1}{72} = -C_2 > 0$ multiplies $\frac{1}{(n+1)^3}$ and
  $\frac{1}{n^3}$). Because $C_{10} < 0$, the unnegated expression in `(1.6)` reverses the endpoint
  ordering ($C_{10} / (n+1)^{11} > C_{10} / n^{11}$) and places a negative upper bound above the
  strictly positive error $\gamma - r_{10}(n)$ for every positive integer $n$ (including all
  $n \ge 2$ under the standing assumption on line 177).
- **Lean counterexample and amended theorem (`Papers/arxiv-1407.3865/Inequalities.lean`)**:
  - Counterexample at $n = 2$ (satisfying the standing assumption $n \ge 2$) and for all $n \ge 1$:
    `Papers.arxiv_1407_3865.not_literal_xuYouSeq_ten_bounds_two` and
    `Papers.arxiv_1407_3865.not_literal_xuYouSeq_ten_bounds`.
  - Sharp repaired two-sided inequality for all $n \ge 1$:
    `Papers.arxiv_1407_3865.xuYouSeq_ten_bounds`
    (`-(xuYouConst 10 : ℝ) * (1 / ((n : ℝ) + 1) ^ 11) < eulerMascheroniConstant - xuYouSeq 10 n ∧`
    `eulerMascheroniConstant - xuYouSeq 10 n < -(xuYouConst 10 : ℝ) * (1 / (n : ℝ) ^ 11)`) and its
    signed rearrangement `Papers.arxiv_1407_3865.xuYouSeq_ten_sub_eulerMascheroni_bounds`.

### 2. Section 2, Intermediate Limit Display for $k = 8$ (`main.tex`, line 271)

- **Source display (`arXiv:1407.3865v1`, `main.tex`, lines 265–272)**:
  After establishing in `(2.12)` that
  $$r_8(n) - r_8(n+1) = \frac{58081}{2446472} \frac{1}{n^{10}} + O\left(\frac{1}{n^{11}}\right),$$
  the unnumbered concluding display on line 271 writes
  $$\lim_{n \to \infty} n^9 \bigl(r_8(n) - \gamma\bigr) = -\frac{58081}{22018248}.$$
- **Mathematical note**:
  Applying Lemma 1 (`main.tex`, lines 166–175) with $s = 10$ and
  $l = \frac{58081}{2446472} > 0$ divides $l$ by $s - 1 = 9$, giving the positive limit
  $\frac{l}{9} = +\frac{58081}{22018248}$, which agrees with $C_8 = \frac{58081}{22018248}$ stated
  in Theorem 1 (`main.tex`, line 133).
- **Lean disproof and verified limit (`Papers/arxiv-1407.3865/Asymptotics.lean`)**:
  - Disproof of the negative display value:
    `Papers.arxiv_1407_3865.not_tendsto_pow_nine_mul_xuYouSeq_eight_neg`.
  - Verified positive limit $C_8 = \frac{58081}{22018248}$:
    `Papers.arxiv_1407_3865.tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni` specialized to $k = 8$.

## Source & Attribution

- **Title**: *Inequalities for Euler-Mascheroni constant*
- **Authors**: Hongmin Xu and Xu You
- **Copyright**: Copyright © 2014 Hongmin Xu and Xu You (retained from the original preprint under
  the license below).
- **Source**: [https://arxiv.org/abs/1407.3865](https://arxiv.org/abs/1407.3865) (`arXiv:1407.3865v1`,
  dated June 26, 2014; submitted July 14, 2014; `main.tex`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Sections 5 and 6 of the CC BY 3.0 Legal Code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1407.3865.lean` and
  `Papers/arxiv-1407.3865/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint, translating its mathematical
  definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope & Foundations

- **Umbrella module**: `Papers/arxiv-1407.3865.lean` (`Papers.arxiv_1407_3865`)
- **Axiom & conjecture status**: Complete, `sorry`-free formalization proved entirely in Lean under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero megatheorem axioms and
  zero open-conjecture hypotheses are assumed on any theorem. The open problem posed on line 141 of
  `main.tex` ($a_{2k+1} = -a_{2k}$ for every $k \ge 1$) is formalized as the proposition
  `Papers.arxiv_1407_3865.EulerMascheroniCFAlternatingProblem`, and its verified cases
  $1 \le k \le 6$ are proved unconditionally for every optimal coefficient sequence
  (`Papers.arxiv_1407_3865.optimalEulerCF_odd_eq_neg_even_of_le_six`).
- **Reused mathematical libraries**:
  - `Mathlib.NumberTheory.Harmonic.EulerMascheroni` (`Real.eulerMascheroniConstant`, `harmonic`,
    `Real.tendsto_harmonic_sub_log`)

## Mathematical Overview

All declarations live in `namespace Papers.arxiv_1407_3865`.

1. **Continued-Fraction Approximants & Appendix Rational Identities (`Defs.lean`)**:
   - Models the general truncated Euler–Mascheroni continued fraction $R_k^{(a)}(x)$ (`eulerCF`)
     and the harmonic-logarithmic approximation sequence
     $r_k^{(a)}(n) = H_n - \ln n - R_k^{(a)}(n)$ (`eulerCFSeq`) for an arbitrary real coefficient
     sequence $a : \mathbb{N} \to \mathbb{R}$, specialized to the 13-term Xu–You parameters
     `xuYouCoeff` (`xuYouRem`, `xuYouSeq`) and asymptotic constants `xuYouConst`
     ($C_1, \dots, C_{13}$).
   - Proves strict positivity of all intermediate continued-fraction denominators on $[2, \infty)$
     (`eulerCFDenom_xuYouCoeff_pos_of_two_le`), non-vanishing at every positive integer $n \ge 1$
     (`eulerCFDenom_xuYouCoeff_nat_ne_zero`), the parametric rational formula `(2.9)` for $R_8(x)$
     (`eulerCF_eight_param`), all thirteen minimal-denominator rational identities in the Appendix
     (`xuYouRem_nat_eq_xuYouRat`), and convergence $\lim_{n \to \infty} r_k(n) = \gamma$ for
     $1 \le k \le 13$ (`tendsto_xuYouSeq`).
2. **Mortici's Lemma, Strict Midpoint Convexity & Logarithmic Series (`Preliminaries.lean`)**:
   - Proves Lemma 1 (Mortici's convergence-rate lemma) at full extended-real generality
     $l \in [-\infty, +\infty]$ (`EReal`) for $s > 1$
     (`tendsto_ereal_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`), together with real and
     integer-power specializations (`tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`,
     `tendsto_pow_mul_of_tendsto_pow_succ_mul_sub`) and a hypothesis-sharpness witness
     (`not_mortici_of_not_tendsto_zero`).
   - Proves Lemma 2 ($\int_a^{a+1} f(x)\,\mathrm{d}x > f(a + 1/2)$ when $f'' > 0$) in both global
     $C^2$ form (`midpoint_lt_integral_unit_of_iteratedDeriv_two_pos`) and interval-local form
     (`midpoint_lt_integral_unit_of_deriv2_pos_on`), plus the logarithmic power-series expansion
     `(2.8)` (`hasSum_log_one_add_inv_sub_inv_succ`) and quantitative truncation bounds
     (`abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le`).
3. **Theorem 1, Section 2 Rate Derivations & Optimal Coefficient Uniqueness (`Asymptotics.lean`)**:
   - Establishes the parametric rate formulas for $k = 1$
     (`tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni`) and $k = 8$
     (`tendsto_pow_eight_mul_eulerCFSeq_eight_param_sub`), the consecutive-difference limits
     $\lim_{n \to \infty} n^{k+2} (r_k(n) - r_k(n+1)) = (k+1) C_k$ across all $1 \le k \le 13$
     (`tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ`), and Theorem 1 (`(1.5)`):
     $$\lim_{n \to \infty} n^{k+1} \bigl(r_k(n) - \gamma\bigr) = C_k \qquad (1 \le k \le 13)$$
     (`tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni`).
   - Proves uniqueness of all 13 optimal continued-fraction parameters
     (`isOptimalEulerCFUpTo_iff_eq_xuYouCoeff`, Remark 3
     `tendsto_pow_mul_eulerCFSeq_sub_zero_iff`) and deduces $a_{2k+1} = -a_{2k}$ for
     $1 \le k \le 6$ for every optimal sequence (`optimalEulerCF_odd_eq_neg_even_of_le_six`).
4. **Theorem 2 & Section 3 Two-Sided Bounds (`Inequalities.lean`)**:
   - Formalizes Section 3 (`(3.1)`–`(3.11)`) via the exact rational derivative bounds `(3.3)` and
     `(3.8)` on $[1, \infty)$ (`xuYouStepTen_neg_deriv_bounds`,
     `xuYouStepEleven_neg_deriv_bounds`), proving for every integer $n \ge 1$ (generalizing the
     standing assumption $n \ge 2$):
     $$-C_{10} \frac{1}{(n+1)^{11}} < \gamma - r_{10}(n) < -C_{10} \frac{1}{n^{11}}, \qquad
       C_{11} \frac{1}{(n+1)^{12}} < r_{11}(n) - \gamma < C_{11} \frac{1}{n^{12}}$$
     (`xuYouSeq_ten_bounds`, `xuYouSeq_eleven_bounds`, `xuYouSeq_ten_and_eleven_bounds`), along
     with strict monotonicity of $r_{10}$ and $r_{11}$ (`strictMonoOn_xuYouSeq_ten`,
     `strictAntiOn_xuYouSeq_eleven`) and a concrete $n = 2$ bracketing witness of width
     $< 3 \times 10^{-6}$ (`xuYouSeq_ten_two_lt_eulerMascheroni_lt_eleven_two`).
5. **Remark 1 Unified Bounds Across $1 \le k \le 13$ & Lu's Bounds (`RemarkBounds.lean`)**:
   - Verifies Remark 1's analogous two-sided inequalities and strict monotonicity across all orders
     $1 \le k \le 13$ (`abs_xuYouSeq_sub_eulerMascheroni_bounds`,
     `xuYouSeq_sub_bounds_of_const_neg`, `xuYouSeq_sub_bounds_of_const_pos`,
     `strictMonoOn_xuYouSeq_of_const_neg`, `strictAntiOn_xuYouSeq_of_const_pos`), deduces Lu's
     inequalities `(1.3)` and `(1.4)` (`lu_xuYouSeq_two_bounds`, `lu_xuYouSeq_three_bounds`), and
     constructs an explicit sequence satisfying `(1.4)` that is neither monotone nor antitone on
     $\{n \ge 2\}$ (`exists_neither_mono_nor_anti_satisfying_lu_three_bounds`).

## Source-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_1407_3865`.

| Paper Item (`main.tex`, `arXiv:1407.3865v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. `(1.1)` ($\gamma(n) \to \gamma$, lines 57–59) | `Defs.lean` | `eulerMascheroniApprox`, `eulerMascheroniApprox_sub_succ`, `tendsto_eulerMascheroniApprox` |
| Sec. 1, Eqs. `(1.3)`–`(1.4)` (Lu's bounds, lines 98–101) | `RemarkBounds.lean` | `lu_xuYouSeq_two_bounds`, `sharp_xuYouSeq_three_bounds`, `lu_xuYouSeq_three_bounds` |
| Sec. 1, Theorem 1 & Eq. `(1.5)` (lines 106–138) | `Defs.lean`, `Asymptotics.lean` | `xuYouCoeff`, `xuYouConst`, `xuYouRem`, `xuYouSeq`, `tendsto_xuYouSeq`, `tendsto_pow_mul_xuYouSeq_sub_eulerMascheroni` |
| Sec. 1, Open Problem ($a_{2k+1} = -a_{2k}$, line 141) | `Defs.lean`, `Asymptotics.lean` | `IsOptimalEulerCF`, `EulerMascheroniCFAlternatingProblem`, `optimalEulerCF_odd_eq_neg_even_of_le_six` |
| Sec. 1 & 3, Theorem 2 & Eqs. `(1.6)`–`(1.7)` (lines 146–151, 362–466) | `Inequalities.lean` | `xuYouSeq_ten_bounds`, `xuYouSeq_eleven_bounds`, `xuYouSeq_ten_and_eleven_bounds`, `not_literal_xuYouSeq_ten_bounds_two` |
| Sec. 1, Remark 1 (monotonicity & $1 \le k \le 9$ bounds, lines 154–157) | `Inequalities.lean`, `RemarkBounds.lean` | `strictMonoOn_xuYouSeq_ten`, `strictAntiOn_xuYouSeq_eleven`, `abs_xuYouSeq_sub_eulerMascheroni_bounds`, `exists_not_antitoneOn_satisfying_lu_three_bounds` |
| Sec. 2, Lemma 1 (Mortici's lemma, lines 166–175) | `Preliminaries.lean` | `tendsto_ereal_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`, `tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`, `tendsto_pow_mul_of_tendsto_pow_succ_mul_sub` |
| Sec. 2, Eqs. `(2.3)`–`(2.8)` ($k = 1$ & $\ln$ series, lines 180–235) | `Preliminaries.lean`, `Asymptotics.lean` | `hasSum_log_one_add_inv_sub_inv_succ`, `tendsto_mul_eulerCFSeq_one_sub_eulerMascheroni`, `tendsto_mul_eulerCFSeq_one_sub_zero_iff` |
| Sec. 2, Step 1 & Step 2, Eqs. `(2.9)`–`(2.16)` & Remark 3 (lines 238–336) | `Defs.lean`, `Asymptotics.lean` | `eulerCF_eight_param`, `tendsto_pow_eight_mul_eulerCFSeq_eight_param_zero_iff`, `tendsto_pow_succ_succ_mul_xuYouSeq_sub_succ`, `tendsto_pow_mul_eulerCFSeq_sub_zero_iff`, `isOptimalEulerCFUpTo_iff_eq_xuYouCoeff` |
| Sec. 3, Lemma 2 (strict midpoint inequality, lines 345–358) | `Preliminaries.lean` | `midpoint_lt_integral_unit_of_iteratedDeriv_two_pos`, `midpoint_lt_integral_unit_of_deriv2_pos_on` |
| Appendix ($R_1(n), \dots, R_{13}(n)$ minimal denominators, lines 487–522) | `Defs.lean` | `xuYouRat`, `xuYouRem_eq_xuYouRat_of_two_le`, `xuYouRem_nat_eq_xuYouRat` |
