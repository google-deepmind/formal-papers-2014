# Multiple-Correction and Faster Approximation (`arXiv:1409.0968`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiaodong Cao, Hongmin Xu, and Xu You, *Multiple-correction and Faster Approximation* (`main.tex`, `arXiv:1409.0968`), inside `namespace Papers.arxiv_1409_0968`.

All formalized definitions, lemmas, propositions, theorems, and mathematical remarks are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with printed source discrepancies explicitly counterexampled and sharply repaired in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Multiple-correction and Faster Approximation*
- **Author(s)**: Xiaodong Cao, Hongmin Xu, Xu You
- **Copyright**: Copyright © 2014 Xiaodong Cao, Hongmin Xu, Xu You (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1409.0968 (`arXiv:1409.0968v1`); arXiv math.NT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Canonical carriers**: Built directly on `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`), `Real.eulerMascheroniConstant` and `Real.tendsto_harmonic_sub_log` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`), `Real.Gamma`, `GenContFract` (`PaperLib.Algebra.ContinuedFractions.{Equivalence,Convergence}`), `Filter.tendsto_stolz_cesaro_zero` (`PaperLib.Analysis.SpecificLimits.StolzCesaro`), `Real.centralBinomHalf` (`PaperLib.Analysis.SpecialFunctions.CentralBinom`), `TauCeti.Real.legendreK` (`TauCeti.Analysis.SpecialFunctions.EllipticIntegral.{Legendre,Hypergeometric}`), and `Real.eulerMascheroniConstant_{gt,lt}_d6` (`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner`).
- **Printed source discrepancies (repaired)**: Five minor typographical discrepancies in the compiled preprint—`(4.10)` denominator `5400` vs `540000`, Remark 7 display labels `(4.22)–(4.23)` `\eta_1, \eta_2` vs `\Phi_1, \Phi_2`, `(4.30)` denominator `16^2` vs `16^n`, `(4.47)` `b_5 n` vs `b_5 n^5`, and `(4.50)` / Theorem 3 `(4.54)–(4.55)` spurious leading minus sign on `C₂`—are documented in [Formalization Notes](#formalization-notes) with explicit disproof theorems and sharp repaired theorems.
- **Section 1 survey background typos**: Section 1 quotes prior literature results; `(1.3)` (`main.tex:71`) prints `\frac{227}{240}` in place of `\frac{227}{240}n` in Mortici's numerator, and `(1.19)` (`main.tex:174`) prints `371589` in place of `371589120` in Chen's expansion. Neither quoted background expression is used in the proofs of Sections 2–4.
- **Methodological remarks & heuristics**: Section 4 (`main.tex:512–534`) Conditions (i)–(iii) describe the general multiple-correction heuristic instantiated concretely in Sections 4.1–4.2 (with `eulerSeq_orders_doubling` recording the step-by-step order-doubling rates in Remark 5). Section 3 Remark 2 (`main.tex:402–405`) and Section 4.2 Remark 8 (`main.tex:903–907`) are qualitative remarks on symbolic series verification and initial-correction choices, realized by the computable `List ℤ` series certificates in [`PolyEval.lean`](Papers/arxiv_1409_0968/PolyEval.lean) and the asymptotic rates proved across Sections 3–4.

## Module Map

- Root export: [`Papers/arxiv_1409_0968.lean`](Papers/arxiv_1409_0968/)
- [`Lemmas.lean`](Papers/arxiv_1409_0968/Lemmas.lean): Section 2 Lemmas 1–3 (`lemma1_finite`, `lemma1_atTop`, `lemma1_atBot`, `lemma1_ereal`, `q`, `brounckerGCF`, `qApprox`, `tendsto_qApprox_atTop`, `strictMono_qApprox_even`, `strictAnti_qApprox_odd`, `qApprox_even_lt_q_lt_qApprox_odd`, `lemma3`) and logarithmic/difference transfer lemmas (`isBigO_log_one_add_mul_inv_sub_taylor`, `tendsto_sub_limit_of_diff_isBigO`).
- [`Watson.lean`](Papers/arxiv_1409_0968/Watson.lean): Landau constants `landauConstant`, Watson's constant `c₀`, initial remainder `u0`, and Watson's asymptotic limit (`tendsto_landauConstant_sub_harmonic`, `tendsto_u0_atTop`).
- [`PolyEval.lean`](Papers/arxiv_1409_0968/PolyEval.lean): Computable `List ℤ` polynomial arithmetic, series-remainder certification (`checkSeriesRem`, `isBigO_rat_sub_polyEval`), and rational-sum sign verification (`ratSumVal_pos_of_check`, `ratSumVal_neg_of_check`).
- [`EulerLu.lean`](Papers/arxiv_1409_0968/EulerLu.lean): Section 1 Euler sequence (`eulerSeq`, `eulerSeq_diff`, `tendsto_eulerSeq_atTop`) and Lu–Xu–You continued fraction approximants (`luRatCoeff`, `luRatFrac`, `luSeq`, `luRatFrac_two`, `luRatFrac_three`, `luRatFrac_four`, `luRatFrac_six`, `tendsto_luSeq_six_sub_gamma`).
- [`EulerExample1.lean`](Papers/arxiv_1409_0968/EulerExample1.lean): Section 3 Example 1 and Remark 1 (`theta0`, `nu0Ex1`, `nuEx1Param_diff_isBigO`, `ex1_system_unique`, `nuEx1`, `tendsto_nuEx1_sub_gamma`, `nuEx1StepA3_unique`, and intermediate stage rates `nuEx1Stage4`–`nuEx1Stage1`).
- [`EulerExample2.lean`](Papers/arxiv_1409_0968/EulerExample2.lean): Section 3 Example 2, Remark 3, Theorem 1, and Remark 4 (`eta0Ex2`, `mu0Ex2`, `ex2_params_unique`, `etaEx2`, `muEx2`, `tendsto_muEx2_sub_gamma`, `theorem1_muEx2_bounds`, `strictMonoOn_muEx2`).
- [`EulerCorrections.lean`](Papers/arxiv_1409_0968/EulerCorrections.lean): Section 4.1 Steps 1–4, `(4.10)` erratum disproof (`erratum_nu2Euler_diff_disproof`) and repair (`tendsto_nu2Euler_diff`), Theorem 2 (`theorem2_nu3Euler_diff`, `theorem2_nu3Euler_rate`), Remark 5 (`eulerSeq_orders_doubling`), and Remark 6 (`nu1Euler_eq_luSeq_two`, `tendsto_nu2Euler_div_luSeq_six`, `nu3Euler_bounds_at_ge_one`, `nu3Euler_32768_bounds`).
- [`EulerInitialCorr.lean`](Papers/arxiv_1409_0968/EulerInitialCorr.lean): Section 4.1 Remark 7 alternative initial-correction sequence (`eta0R7`, `nu0R7`, `phi1R7`, `phi2R7`, `eta1R7`, `eta2R7`, `nu2R7`, `tendsto_nu2R7_sub_gamma`) and display-label disproofs (`erratum_rem7_phi_typo`, `erratum_rem7_eta1_ne_phi1`, `erratum_rem7_eta2_ne_phi2`).
- [`LandauAsymptotics.lean`](Papers/arxiv_1409_0968/LandauAsymptotics.lean): Section 4.2 Steps 1–3, Remark 8, erratum disproofs and sharp repairs for `(4.30)` (`landauConstant_sub_prev`, `erratum_G_diff_16sq_disproof`), `(4.47)` (`erratum_phi2Landau_missing_pow5_disproof`), and Theorem 3 `(4.50)`, `(4.54)–(4.55)` (`C2Landau`, `tendsto_u2Landau_diff`, `tendsto_u2Landau_rate`, `erratum_thm3_diff_disproof`, `erratum_thm3_rate_disproof`).
- [`LandauBounds.lean`](Papers/arxiv_1409_0968/LandauBounds.lean): Section 4.2 Theorem 4 (`theorem4_landau_bounds` on all `n : ℕ`) and Remark 9 (`strictAnti_u1Landau`).

## Verification

Verified on frozen `HEAD` with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_1409_0968'`
- `lake exe axioms --module 'Papers.arxiv_1409_0968'`

## Formalization Notes

This note documents five typographical discrepancies identified during the formalization of Xiaodong Cao, Hongmin Xu, and Xu You, *Multiple-correction and Faster Approximation* (`main.tex`, `arXiv:1409.0968`). Each entry is accompanied by a verified disproof theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired formalization.

1. **Equation `(4.10)` (`main.tex:583`)**
   - **Printed formula**:
     $$\lim_{n\to\infty} n^8\bigl(\nu_2(n) - \nu_2(n+1)\bigr) = -\frac{7061}{5400}.$$
   - **Discrepancy**: Two trailing zeros were dropped from the denominator `540000` (whereas `(4.11)` immediately below prints the consistent rate constant `C_2 = -\frac{7061}{3780000} = \frac{-7061/540000}{7}`).
   - **Disproof**: `Papers.arxiv_1409_0968.erratum_nu2Euler_diff_disproof` in [`EulerCorrections.lean`](Papers/arxiv_1409_0968/EulerCorrections.lean).
   - **Repair**: `Papers.arxiv_1409_0968.tendsto_nu2Euler_diff` proves the limit `-7061 / 540000`, matching `tendsto_nu2Euler_sub_gamma` (`C_2 = -7061 / 3780000`).

2. **Section 4.1 Remark 7 display labels (`(4.22)–(4.23)`, `main.tex:661, 663–670`)**
   - **Printed formulas**: Equations `(4.22)` and `(4.23)` (`main.tex:661, 663–670`) write `\eta_1(n) = (n + 1/2)^4 + \cdots` and `\eta_2(n) = (n + 1/2)^{10} + \cdots`.
   - **Discrepancy**: Equations `(4.21)` (`main.tex:655–657`) define `\eta_1(n) = C_0 / \Phi_1(4; n)` and `\eta_2(n) = C_1 / \Phi_2(10; n)`, so the degree-4 and degree-10 polynomials printed in `(4.22)` (`L661`) and `(4.23)` (`L663–670`) are the denominator polynomials `\Phi_1(4; n)` and `\Phi_2(10; n)` rather than `\eta_1(n)` and `\eta_2(n)`.
   - **Disproofs**: `Papers.arxiv_1409_0968.erratum_rem7_eta1_ne_phi1` and `Papers.arxiv_1409_0968.erratum_rem7_eta2_ne_phi2` (together with `erratum_rem7_phi_typo` and `tendsto_phi2R7_atTop` showing `Φ₁, Φ₂ → +∞`) in [`EulerInitialCorr.lean`](Papers/arxiv_1409_0968/EulerInitialCorr.lean).
   - **Repair**: `phi1R7`, `phi2R7`, `eta1R7 = C0R7 / phi1R7`, and `eta2R7 = C1R7 / phi2R7` implement `(4.21)` directly and establish the order-22 convergence rate `tendsto_nu2R7_sub_gamma` (`(4.25)–(4.26)`).

3. **Equation `(4.30)` (`main.tex:712`)**
   - **Printed formula**:
     $$G(n) - G(n - 1) = \frac{(\Gamma(2n + 1))^2}{16^2 (\Gamma(n + 1))^4}.$$
   - **Discrepancy**: The denominator prints a fixed factor `16^2` instead of `16^n` (which agrees only at `n = 2`, whereas the second equality in `(4.30)` prints `\left(\frac{(2n)!}{4^n(n!)^2}\right)^2`).
   - **Disproofs**: `Papers.arxiv_1409_0968.erratum_G_diff_16sq_disproof_at_one` (`n = 1`) and `Papers.arxiv_1409_0968.erratum_G_diff_16sq_disproof` (`∀ n ≥ 1`) in [`LandauAsymptotics.lean`](Papers/arxiv_1409_0968/LandauAsymptotics.lean).
   - **Repair**: `Papers.arxiv_1409_0968.landauConstant_sub_prev` proves the identity with `16^n` for all `n ≥ 1`.

4. **Equation `(4.47)` (`main.tex:857`)**
   - **Printed formula**:
     $$\eta_2(n) = \frac{C_1}{n^6 + b_5 n + b_4 n^4 + b_3 n^3 + b_2 n^2 + b_1 n + b_0}.$$
   - **Discrepancy**: Typographical omission of the exponent `5` in `b_5 n` (intended `b_5 n^5`); the explicit polynomial `\Phi_2(6; n)` in `(4.53)` (`main.tex:887–892`) has `n^5` coefficient `9/2 ≠ 0`.
   - **Disproof**: `Papers.arxiv_1409_0968.erratum_phi2Landau_missing_pow5_disproof` in [`LandauAsymptotics.lean`](Papers/arxiv_1409_0968/LandauAsymptotics.lean).
   - **Repair**: `phi2Landau` uses the explicit polynomial `(4.53)` directly.

5. **Equation `(4.50)` (`main.tex:874`) and Theorem 3 `(4.54)–(4.55)` (`main.tex:896–899`)**
   - **Printed formulas**: `main.tex:874` prints `C_2 = -\frac{5691942495934169497683736629269380931519449}{65873649616252391923660120676946385934745600\,\pi} < 0`, and Theorem 3 prints `\lim_{n\to\infty} n^{15}(u_2(n) - u_2(n+1)) = 14 C_2` and `\lim_{n\to\infty} n^{14} u_2(n) = C_2`.
   - **Discrepancy**: Spurious leading minus sign in `C_2`; expanding `u_2(n) - u_2(n+1)` using `(4.53)` gives a positive `n^{-15}` leading coefficient `14 |C_2|` and positive asymptotic constant `|C_2|`.
   - **Disproofs**: `Papers.arxiv_1409_0968.erratum_thm3_diff_disproof` and `Papers.arxiv_1409_0968.erratum_thm3_rate_disproof` in [`LandauAsymptotics.lean`](Papers/arxiv_1409_0968/LandauAsymptotics.lean).
   - **Repairs**: `Papers.arxiv_1409_0968.tendsto_u2Landau_diff` and `Papers.arxiv_1409_0968.tendsto_u2Landau_rate` establish both limits with the positive constant `C2Landau = |C_2| > 0`.
