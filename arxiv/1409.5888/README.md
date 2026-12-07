# Taylor's Formula and Integral Inequalities for Conformable Fractional Derivatives (`arXiv:1409.5888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Douglas R. Anderson, *Taylor's formula and integral inequalities for conformable fractional derivatives* (`arXiv:1409.5888v1`).

## Source & Attribution

- **Title**: *Taylor's formula and integral inequalities for conformable fractional derivatives*
- **Author(s)**: Douglas R. Anderson
- **Copyright**: Copyright © 2014 Douglas R. Anderson (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1409.5888 (`arXiv:1409.5888v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, corollary, and remark in Sections 1–7 of `main.tex` (`arXiv:1409.5888v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable conformable calculus foundation**: `PaperLib/Analysis/FractionalCalculus/Conformable.lean` develops the Khalil–Anderson conformable derivative (`Real.conformableDerivWithin`, `Real.conformableDeriv`, `Real.HasConformableDerivWithinAt`, `Real.HasConformableDerivAt`), iterated conformable derivatives (`Real.iteratedConformableDerivWithin`, `Real.iteratedConformableDeriv`, `Real.ConformableDiffOrderOn`), conformable time reparametrization (`Real.conformableTime`, `Real.conformableInvTime`), and the conformable integral (`Real.conformableIntegral`, `Real.AlphaFractionalIntegrable`) with Fundamental Theorems of Calculus, integration by parts, and Mean Value Theorem.
- **Generalization to arbitrary order $\alpha > 0$**: Whereas the source preprint restricts $\alpha \in (0, 1]$, the formalization proves all results in Sections 1, 3, 5, 6, and 7 for arbitrary $\alpha > 0$ (retaining $\alpha \in (0, 1]$ in Sections 2 and 4 where concavity of $t \mapsto t^\alpha$ on $[0, \infty)$ is used).
- **Root module**: `Papers/arxiv_1409_5888.lean` re-exports all seven paper modules under `namespace Papers.arxiv_1409_5888`.

## Formalization Notes

- **Right-continuity at $t = 0$ and order $n > 0$**: Since the conformable derivative at $0$ is defined via the right-hand derivative limit $D_\alpha f(0) = \lim_{t \to 0^+} D_\alpha f(t)$, which alone permits jump discontinuities at $t = 0$ (witnessed by `Real.not_continuousWithinAt_ite_zero` in `Conformable.lean`), statements invoking the conformable Fundamental Theorem of Calculus or Taylor expansion from $0$ carry explicit right-continuity at $0$ (`ContinuousWithinAt f _ 0` or `ContinuousOn y (Ici 0)` in `IsConformableLinearSol`). Definition 1.1 and Theorem 1.1 also make the implicit $n > 0$ hypothesis explicit (since $D_\alpha^{n-1}$ appears in the initial conditions).
- **`BddAbove` guard for `sSup` in Ostrowski's inequality**: In `fractional_ostrowski` (Theorem 6.2, Eq. (6.3)), `BddAbove` of $\{|D_\alpha f(s)| : s \in (a, b)\}$ is assumed so that `sSup` in `ℝ` matches the true supremum rather than returning the junk value `0` on unbounded sets; `AlphaFractionalIntegrable` of $D_\alpha f$ is then derived automatically from boundedness.
- **Integrable Grüss for the jump-discontinuous Montgomery kernel**: In the source proof of Corollary 7.3 (Eq. (7.2)), the continuous Grüss inequality (Theorem 7.2, Eq. (7.1)) is applied to the Montgomery kernel $p(t, \cdot)$ (Eq. (6.2)), which has a jump discontinuity at $s = t$. The formalization resolves this cleanly by proving `fractional_gruss_of_integrable` for bounded $\alpha$-fractionally integrable functions and invoking it in `fractional_montgomery_gruss`.

## Section-to-Module Mapping

| Source item (`main.tex`, `arXiv:1409.5888v1`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §1 Eqs. (1.1)–(1.2): conformable derivative & $t^{1-\alpha} f'(t)$ | `PaperLib.Analysis.FractionalCalculus.Conformable` | `Real.conformableDerivWithin`, `Real.conformableDeriv`, `Real.conformableDeriv_eq_rpow_mul_deriv` |
| §1 Eqs. (1.3)–(1.4) & Def. 1.1: linear operator $L y$ & Cauchy function | `Papers.arxiv_1409_5888.Taylor` | `conformableLinearOp`, `IsConformableLinearSol`, `conformableCauchyFunction`, `conformableCauchyFunction_unique` |
| §1 Remark 1.1: Cauchy function for $D_\alpha^n y = 0$ | `Papers.arxiv_1409_5888.Taylor` | `conformableCauchyFunction_zero_coeff` |
| §1 Theorem 1.1: Variation of Constants | `Papers.arxiv_1409_5888.Taylor` | `variation_of_constants_solves`, `eq_variation_of_constants_of_isConformableLinearSol`, `variation_of_constants` |
| §1 Theorem 1.2: Conformable Taylor Formula | `Papers.arxiv_1409_5888.Taylor` | `conformable_taylor_formula_Icc`, `conformable_taylor_formula`, `conformable_taylor_formula_of_continuous` |
| §1 Corollary 1.3: Binomial sum identity | `Papers.arxiv_1409_5888.Taylor` | `conformable_taylor_binomial` |
| §2 Definition 2.1: $\alpha$-fractional integrability | `PaperLib.Analysis.FractionalCalculus.Conformable` | `Real.conformableIntegral`, `Real.AlphaFractionalIntegrable` |
| §2 Lemma 2.1, Eqs. (2.1)–(2.2): Steffensen length & kernel bounds | `Papers.arxiv_1409_5888.Steffensen` | `steffensenLength`, `steffensenLength_mem_Icc`, `steffensen_kernel_bounds` |
| §2 Theorem 2.2, Eq. (2.3): Fractional Steffensen Inequality | `Papers.arxiv_1409_5888.Steffensen` | `fractional_steffensen` |
| §2 Remark 2.1: Nonnegativity counterexample ($f \equiv -1$) | `Papers.arxiv_1409_5888.Steffensen` | `fractional_steffensen_nonneg_essential` |
| §3 Eq. (3.1): Taylor remainder & integral form | `Papers.arxiv_1409_5888.TaylorRemainder` | `conformableTaylorRemainderWithin`, `conformableTaylorRemainder`, `conformableTaylorRemainderWithin_Icc_eq_integral`, `conformableTaylorRemainder_eq_integral` |
| §3 Lemma 3.1: Remainder integral splitting identity | `Papers.arxiv_1409_5888.TaylorRemainder` | `integral_conformableTaylorRemainderWithin_Icc`, `integral_conformableTaylorRemainder` |
| §3 Corollary 3.2: Endpoint remainder integral identities | `Papers.arxiv_1409_5888.TaylorRemainder` | `integral_conformableTaylorRemainderWithin_Icc_left`, `integral_conformableTaylorRemainderWithin_Icc_right`, `integral_conformableTaylorRemainder_left`, `integral_conformableTaylorRemainder_right` |
| §4 Theorem 4.1: Steffensen Taylor remainder bounds | `Papers.arxiv_1409_5888.SteffensenApplications` | `conformable_taylorRemainder_steffensen_Icc`, `conformable_taylorRemainder_steffensen` |
| §4 Corollary 4.2: Hermite–Hadamard Inequality I | `Papers.arxiv_1409_5888.SteffensenApplications` | `conformable_hermite_hadamard_Icc`, `conformable_hermite_hadamard` |
| §4 Theorem 4.3, Eq. (4.1): Remainder bounds under $m \le D_\alpha^{n+1} f \le M$ | `Papers.arxiv_1409_5888.SteffensenApplications` | `conformable_taylorRemainder_bounds_Icc`, `conformable_taylorRemainder_bounds` |
| §4 Corollary 4.4, Eq. (4.2): First-order integral bounds under $m \le D_\alpha f \le M$ | `Papers.arxiv_1409_5888.SteffensenApplications` | `conformable_integral_bounds_Icc`, `conformable_integral_bounds` |
| §5 Theorem 5.1: Conformable Chebyshev Inequality | `Papers.arxiv_1409_5888.Chebyshev` | `fractional_chebyshev`, `fractional_chebyshev_anti`, `fractional_chebyshev_Ici`, `fractional_chebyshev_anti_Ici` |
| §5 Theorem 5.2: Chebyshev Taylor remainder bounds | `Papers.arxiv_1409_5888.Chebyshev` | `fractional_chebyshev_taylorRemainder_mono`, `fractional_chebyshev_taylorRemainder_anti`, `fractional_chebyshev_taylorRemainder_mono_Ici`, `fractional_chebyshev_taylorRemainder_anti_Ici` |
| §5 Corollary 5.3, Eq. (5.1): Hermite–Hadamard Inequality II | `Papers.arxiv_1409_5888.Chebyshev` | `fractional_hermite_hadamard_two_mono`, `fractional_hermite_hadamard_two_anti`, `fractional_hermite_hadamard_two_mono_Ici`, `fractional_hermite_hadamard_two_anti_Ici` |
| §6 Lemma 6.1, Eqs. (6.1)–(6.2): Montgomery Identity | `Papers.arxiv_1409_5888.MontgomeryOstrowski` | `montgomeryKernel`, `montgomery_identity`, `montgomery_identity_deriv` |
| §6 Theorem 6.2, Eq. (6.3): Sharp Conformable Ostrowski Inequality | `Papers.arxiv_1409_5888.MontgomeryOstrowski` | `fractional_ostrowski_of_bound`, `fractional_ostrowski`, `fractional_ostrowski_equality_witness`, `fractional_ostrowski_sharp` |
| §7 Theorem 7.1: Conformable Jensen Inequality | `Papers.arxiv_1409_5888.Gruss` | `fractional_jensen` |
| §7 Theorem 7.2, Eq. (7.1): Conformable Grüss Inequality | `Papers.arxiv_1409_5888.Gruss` | `fractional_gruss_of_integrable`, `fractional_gruss` |
| §7 Corollary 7.3, Eq. (7.2): Montgomery–Grüss Inequality | `Papers.arxiv_1409_5888.Gruss` | `fractional_montgomery_gruss` |
| §7 Corollary 7.4: Hermite–Hadamard Inequality III | `Papers.arxiv_1409_5888.Gruss` | `fractional_hermite_hadamard_three` |
