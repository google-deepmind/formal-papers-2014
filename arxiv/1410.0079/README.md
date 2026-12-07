# Dual Immaculate Creation Operators and a Dendriform Algebra Structure on Quasisymmetric Functions

> This formalization is of v10 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Darij Grinberg, *"Dual immaculate creation operators and a dendriform algebra structure on the quasisymmetric functions"*, `arXiv:1410.0079v10` (source `dimcreation.tex`, version 10.0, August 31, 2026; *Canad. J. Math.* 69 (2017), 21–53).

## Source & Attribution

- **Title**: *Dual immaculate creation operators and a dendriform algebra structure on the quasisymmetric functions*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1410.0079 (`arXiv:1410.0079v10`, source `dimcreation.tex` version 10.0, August 31, 2026); DOI: https://doi.org/10.4153/CJM-2016-018-8; *Canad. J. Math.* 69 (2017), 21–53
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Every declaration across all 11 modules under `Papers/arxiv_1410_0079/` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture assumptions.
- **Source coverage**: Both the compiled short version (`vershort`, default in `dimcreation.tex`) and the additional detailed-version results (`verlong`, compiled in `anc/dimcreation-long.pdf`) are formalized across Sections 2–7. For Theorem 3.7 and Lemma 5.4 (numbered Lemma 5.5 in `verlong`), where staged `v10` assumes that the constant term of `a` is `0`, the formalization proves the exact unconditional identity with the constant-term summand `C(a_0 * ε(b))`, generalizes both statements to `constantCoeff a = 0 ∨ counit = 0`, and includes sharpness witnesses at `a = 1, b = 1` (see [Formalization Notes](#formalization-notes)). Theorem 5.3 (`verlong` Theorem 5.4), Corollary 5.5 (`verlong` Corollary 5.6), and `verlong` Theorem 3.15 hold unconditionally. In Section 7, the antipode identity `S(a ⧵ b) = S(b) ⧴ S(a)` is proved on `NSym.QSymSeries R`, whereas the parenthetical remark noting its failure on `WQSym` is left aside because `WQSym` in the shared library carries its algebra and abelianization structure without a Hopf antipode.

## Canonical Shared Carriers

The formalization builds directly on canonical shared structures:
- `PaperLib.RingTheory.RotaBaxter.Dendriform`: `DendriformAlgebra R A`.
- `PaperLib.Combinatorics.NoncommSymmetricFunction.{QuasisymmetricSeries,HopfAlgebra,ImmaculateTableau}`: `NSym.QSymSeries R`, `NSym.qsymSeriesSubalgebra R`, `NSym.qsymMonomial R α`, `NSym.fundamentalQSymSeries R α`, `NSym.completeHomogQSym R n`, `NSym.elemSymmQSym R n`, `NSym.compOmega`, `NSym.nearConcat`, `NSym.RBasis`, `NSym.instHopfAlgebraQSymSeries`, `NSym.perpSeriesOp`, `NSym.ImmaculateTableau`, `NSym.HasContent`, `NSym.immaculateKostka`, and `NSym.dualImmaculate`.
- `TauCeti.RingTheory.WordSeries.Basic` & `PaperLib.Combinatorics.Words.{NoncommPowerSeries,WordPacking,WordQuasisymmetric}`: `TauCeti.WordSeries ℕ+ R`, `PackedWord`, `packWord`, `WordQuasisymmetric.WQSym R`, `WordQuasisymmetric.wqsymMonomial`, `WordQuasisymmetric.abelianizeWQSym`, `WordQuasisymmetric.FQSym R`, `WordQuasisymmetric.fqsymG`, `WordQuasisymmetric.stdWord`, and `WordQuasisymmetric.stdPermSigma`.

## Module Map

| Module | Sections / Contents | Key Lean Declarations |
| :--- | :--- | :--- |
| [RestrictedOperations.lean](Papers/arxiv_1410_0079/RestrictedOperations.lean) | Sec. 3 (Definitions 3.1 & 3.3, Remark 3.2, Proposition 3.4, `verlong` Definitions 3.11 & 3.13 / Remark 3.12) | `minSupp`, `maxSupp`, `prec`, `succeq`, `preceq`, `succ`, `belgthor`, `tvimadur`, `mvPowerSeriesDendriformLt`, `mvPowerSeriesDendriformLe`, `belgthor_assoc`, `tvimadur_assoc` |
| [SmapShuffles.lean](Papers/arxiv_1410_0079/SmapShuffles.lean) | Sec. 3 (Proposition 3.5 Claim 1, Remark 3.6) | `IsOverlappingShuffle`, `IsSmap`, `smapCount`, `overlappingShuffleCount`, `qsymMonomial_prec_qsymMonomial_eq_sum`, `qsymMonomial_mul_eq_sum_overlappingShuffle` |
| [QSymClosure.lean](Papers/arxiv_1410_0079/QSymClosure.lean) | Sec. 3 (Proposition 3.5, `verlong` Proposition 3.14, monomial formulas for `⧴`/`⧵`) | `qsymMonomial_belgthor_qsymMonomial`, `qsymMonomial_tvimadur_qsymMonomial`, `prec_mem_qsymSeriesSubalgebra`, `qsymDendriformLt`, `qsymDendriformLe`, `qsymBelgthor_assoc`, `qsymTvimadur_assoc` |
| [FundamentalProducts.lean](Papers/arxiv_1410_0079/FundamentalProducts.lean) | Sec. 3 (`verlong` Lemma 3.9, Proposition 3.8, Corollary 3.9 / `verlong` Corollary 3.10) & Sec. 7 `F_α` factorizations | `compPartialSums_nearConcat_int`, `compPartialSums_append_int`, `fundamentalQSymSeries_belgthor`, `fundamentalQSymSeries_belgthor_completeHomog`, `fundamentalQSymSeries_eq_foldr_tvimadur`, `fundamentalQSymSeries_compOmega_eq_foldr_belgthor` |
| [DualImmaculate.lean](Papers/arxiv_1410_0079/DualImmaculate.lean) | Sec. 4 (Definitions 4.1–4.2, Propositions 4.3–4.4, Lemma 4.5, Corollaries 4.6–4.7) | `dualImmaculateSeries`, `dualImmaculateSeries_eq_sum_kostka_le_lex`, `dualImmaculateSeries_eq_qsymEquivSeries`, `tableauStd`, `qsymMonomial_eq_hasSum_tableauMonomial_fiber`, `hasSum_tableauMonomial_dualImmaculateSeries`, `dualImmaculateSeries_cons`, `dualImmaculateSeries_eq_foldr_prec` |
| [AntipodeIdentities.lean](Papers/arxiv_1410_0079/AntipodeIdentities.lean) | Sec. 3 (Theorem 3.7 generalization + sharpness witness, `verlong` Theorem 3.15) & Sec. 7 antipode formulas | `cutoffLeHom`, `cutoffLtHom`, `belgthor_antipode_comul_eq_prec_add`, `belgthor_antipode_comul_eq_prec`, `belgthor_antipode_comul_one_one_ne_prec`, `tvimadur_antipode_comul_eq_preceq`, `tvimadur_antipode_comul_eq_flip_succeq`, `antipode_qsymTvimadur`, `antipode_qsymBelgthor` |
| [CreationOperators.lean](Papers/arxiv_1410_0079/CreationOperators.lean) | Sec. 5 (Lemma 5.1, Proposition 5.2, Theorem 5.3, Lemma 5.4, Corollary 5.5, Propositions 5.6–5.7) | `qsymWeightBound`, `sum_antipode_belgthor_perp_eq_prec_add`, `sum_antipode_belgthor_perp_eq_prec`, `sum_antipode_belgthor_perp_one_one_ne_prec`, `completeHomogQSym_qsymPrec_eq_sum`, `creationOperator`, `creationOperator_apply_eq_qsymPrec`, `dualImmaculateSeries_eq_foldr_creationOperator`, `counit_eq_sum_fundamental_perp`, `fundamentalTrunc`, `sum_fundamentalTrunc_perp_eq_counit_perp_replicate` |
| [WordLifts.lean](Papers/arxiv_1410_0079/WordLifts.lean) | Sec. 6 (Definition 6.1 (a)–(e) & abelianization intertwining) | `minWordSupp`, `maxWordSupp`, `ncRestrictMul`, `ncPrec`, `ncCirc`, `ncSucc`, `ncBelgthor`, `ncTvimadur`, `abelianize_ncPrec`, `abelianize_ncBelgthor`, `abelianize_ncTvimadur` |
| [WQSymOperations.lean](Papers/arxiv_1410_0079/WQSymOperations.lean) | Sec. 6 (Proposition 6.2, Remark 6.3 (a)–(e)) | `wqsymPrec`, `wqsymCirc`, `wqsymSucc`, `wqsymBelgthor`, `wqsymTvimadur`, `wqsymMonomial_wqsymPrec`, `wqsymMonomial_wqsymCirc`, `wqsymMonomial_wqsymSucc`, `wqsymMonomial_wqsymBelgthor_explicit`, `wqsymMonomial_wqsymTvimadur_explicit` |
| [As2Identities.lean](Papers/arxiv_1410_0079/As2Identities.lean) | Sec. 7 ($As^{\langle 2 \rangle}$ identities on noncommutative power series and `WQSym`) | `ncBelgthor_assoc`, `ncTvimadur_assoc`, `wqsymBelgthor_assoc`, `wqsymTvimadur_assoc`, `ncBelgthor_ncTvimadur_assoc_diff`, `ncTvimadur_ncBelgthor_assoc_diff`, `ncBelgthor_ncTvimadur_eq`, `wqsymBelgthor_wqsymTvimadur_eq` |
| [FQSymLifts.lean](Papers/arxiv_1410_0079/FQSymLifts.lean) | Sec. 6 (Proposition 6.4, Remark 6.5 (a)–(b)) & Sec. 7 $H_2 H_1$ non-membership | `minWordSupp_drop_lt_take_iff_stdWord`, `maxWordSupp_take_le_drop_iff_stdWord`, `fqsymSucc`, `fqsymBelgthor`, `wqsymPrec_not_closed_fqsym`, `fqsymG_fqsymSucc`, `fqsymG_fqsymBelgthor`, `fqsymH`, `fqsymH_two_mul_one_notMem_succSpan` |

Note on short vs. detailed numbering: because `dimcreation.tex` compiles the short version (`vershort`) by default rather than the detailed version (`verlong`, compiled in `anc/dimcreation-long.pdf`), `verlong` Lemma 3.9 shifts `vershort` Corollary 3.9 to `verlong` Corollary 3.10 (followed by `verlong` Proposition 3.14 and Theorem 3.15), and `verlong` Proposition 5.2 shifts `vershort` Proposition 5.2, Theorem 5.3, Lemma 5.4, Corollary 5.5, and Propositions 5.6–5.7 to 5.3–5.8 in `anc/dimcreation-long.pdf`.

## Formalization Notes

The notes below document generalizations, exact unconditional constant-term formulas, and sharpness witnesses accompanying the formalization of Darij Grinberg, *"Dual immaculate creation operators and a dendriform algebra structure on the quasisymmetric functions"*, `arXiv:1410.0079v10` (source `dimcreation.tex`, version 10.0, August 31, 2026; `anc/dimcreation-long.pdf`). Every numbered statement in both `vershort` and `verlong` is faithful to the staged `v10` manuscript without discrepancy.

### 1. Theorem 3.7 (`dimcreation.tex` lines 1509–1523)

- **Staged v10 statement**: Over any commutative ring $\mathbf{k}$, for any $a \in \mathbf{k}[[x_1, x_2, x_3, \ldots]]$ and $b \in \mathrm{QSym}$ such that the constant term of $a$ is $0$,
  $$\sum_{(b)} \bigl(S(b_{(1)}) ⧴ a\bigr) b_{(2)} = a \prec b.$$
- **Generalization and exact unconditional formula (`AntipodeIdentities.lean`)**:
  - `Papers.arxiv_1410_0079.belgthor_antipode_comul_eq_prec_add` (and Sweedler-representation form `sum_belgthor_antipode_mul_eq_prec_add`) establishes the exact unconditional identity for all $a \in \mathbf{k}[[x_1, x_2, x_3, \ldots]]$ and $b \in \mathrm{QSym}$:
    $$\sum_{(b)} \bigl(S(b_{(1)}) ⧴ a\bigr) b_{(2)} = a \prec b + C(a_0 \cdot \varepsilon(b)),$$
    where $a_0 = \mathrm{constantCoeff}(a)$ and $\varepsilon(b) = \mathrm{counit}(b)$.
  - `Papers.arxiv_1410_0079.belgthor_antipode_comul_eq_prec` (and `sum_belgthor_antipode_mul_eq_prec`) strictly generalizes the `v10` hypothesis by proving the equality under `MvPowerSeries.constantCoeff a = 0 ∨ Coalgebra.counit b = 0`.
- **Sharpness of the v10 hypothesis (`AntipodeIdentities.lean`)**:
  - Over every commutative ring $R$ with `[Nontrivial R]`, `Papers.arxiv_1410_0079.belgthor_antipode_comul_one_one_ne_prec` witnesses that the zero-constant-term hypothesis in Theorem 3.7 cannot be dropped: at $a = 1$ and $b = 1$, $\min(\mathrm{Supp}\,1) = \infty$ gives $1 ⧴ 1 = 1$ (since $\max\varnothing = 0 \le \infty$) whereas $1 \prec 1 = 0$ (since $\infty < \infty$ fails), so the left-hand side is $1$ and the right-hand side is $0$.
  - By contrast, `verlong` Theorem 3.15 (`tvimadur_antipode_comul_eq_preceq`) holds unconditionally without any constant-term restriction because $1 \preceq 1 = 1$.

### 2. Lemma 5.4 (`dimcreation.tex` lines 4741–4750; numbered Lemma 5.5 in `verlong`)

- **Staged v10 statement**: Over any commutative ring $\mathbf{k}$, for any $a, f \in \mathrm{QSym}$ such that the constant term of $a$ is $0$,
  $$\sum_{\alpha \in \mathrm{Comp}} (-1)^{|\alpha|} \bigl(F_\alpha ⧴ a\bigr) R_{\omega(\alpha)}^\perp f = a \prec f.$$
- **Generalization and exact unconditional formula (`CreationOperators.lean`)**:
  - `Papers.arxiv_1410_0079.sum_antipode_belgthor_perp_eq_prec_add` (and finite-sum form `sum_antipode_belgthor_perp_eq_prec_add_finset`) proves the exact unconditional identity for all $a, f \in \mathrm{QSym}$:
    $$\sum_{\alpha \in \mathrm{Comp}} (-1)^{|\alpha|} \bigl(F_\alpha ⧴ a\bigr) R_{\omega(\alpha)}^\perp f = a \prec f + a_0 \varepsilon(f) \cdot 1.$$
  - `Papers.arxiv_1410_0079.sum_antipode_belgthor_perp_eq_prec` (and `sum_antipode_belgthor_perp_eq_prec_finset`) strictly generalizes the `v10` hypothesis by proving the equality whenever `MvPowerSeries.constantCoeff a.1 = 0 ∨ NSym.counitQSymSeries R f = 0`.
- **Sharpness of the v10 hypothesis (`CreationOperators.lean`)**:
  - Over every commutative ring $R$ with `[Nontrivial R]`, `Papers.arxiv_1410_0079.sum_antipode_belgthor_perp_one_one_ne_prec` witnesses that the zero-constant-term hypothesis in Lemma 5.4 cannot be dropped: at $a = 1$ and $f = 1$, the only nonzero summand occurs at $\alpha = \varnothing$, evaluating to $(1 ⧴ 1) \cdot 1 = 1$, whereas $1 \prec 1 = 0$.
  - Downstream results Theorem 5.3 (`verlong` Theorem 5.4, `completeHomogQSym_qsymPrec_eq_sum`) and Corollary 5.5 (`verlong` Corollary 5.6, `dualImmaculateSeries_eq_foldr_creationOperator`) apply Lemma 5.4 only to $a = h_m$ with $m \in \mathbb{N}_+$, whose constant coefficient vanishes (`constantCoeff_completeHomogQSym`), and hold unconditionally.
