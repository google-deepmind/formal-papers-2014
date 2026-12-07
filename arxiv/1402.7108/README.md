# On Certain 2-Categories Admitting Localisation by Bicategories of Fractions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Michael Roberts, *On certain 2-categories admitting localisation by
bicategories of fractions* (`arXiv:1402.7108v4`).

## Formalization Notes

Source: David Michael Roberts, *On certain 2-categories admitting localisation by bicategories of
fractions*, `arXiv:1402.7108v4` (`anafunctors2short.tex`, staged as `main.tex`; published in *Applied
Categorical Structures* 24(4), 2016, pp. 373–384, DOI `10.1007/s10485-015-9400-4`).

None.

All compiled mathematical statements in `main.tex` formalize cleanly
without mathematical discrepancies. (Routine typographical slips in diagram labels in the compiled
source—such as `$u$` for `$q$` in the BF2 isomorphism diagram, `$w$` for `$t$` in the BF4
pasting diagram, and `2-cateories` in Corollary 3.6—do not affect any mathematical statement
or proof.)

## Source & Attribution

- **Title**: On certain 2-categories admitting localisation by bicategories of fractions
- **Author**: David Michael Roberts
- **Source**: <https://arxiv.org/abs/1402.7108> (`arXiv:1402.7108v4`, compiled TeX source
  matching the published version in *Applied Categorical Structures*, Vol. 24, Issue 4 (2016),
  pp. 373–384; DOI: <https://doi.org/10.1007/s10485-015-9400-4>)
- **Copyright / Dedication**: Public-domain dedication by the author under CC0 1.0 (as declared in
  the compiled source: *"This document is released under a CC0 license
  http://creativecommons.org/publicdomain/zero/1.0/"*; arXiv license record:
  <http://creativecommons.org/licenses/publicdomain/>)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source work is dedicated without warranties as set forth in
  Section 4(b) of the CC0 1.0 Universal legal code
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1402_7108/`,
  `Papers/arxiv_1402_7108.lean`, and this `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint. No endorsement by or affiliation with the original
  author is implied.

## Scope & Axiom Status

All formalizable definitions, lemmas, propositions, theorems, corollaries, and examples from the
compiled LaTeX source (`main.tex`) are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Standard Lean axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Generalized to arbitrary bicategories where valid**: The core definitions (`IsFFOneArrow`,
  `IsTwoSite`, `IsLocallySplit`, `weakEquivalences`, `HasBicategoryOfFractions`, `IsCofinalIn`,
  `LocallyEssentiallySmall`), Tommasini's normal-form lemma (Lemma 2.5,
  `exists_twoCell_rep_of_filler`), Theorem 3.1 (`hasBicategoryOfFractions_weakEquivalences`), and
  the local essential smallness results (Proposition 3.2, `essentiallySmall_fraction`, and
  Corollary 3.3, `essentiallySmall_fraction_weakEquivalences`) hold for an arbitrary bicategory `K`,
  specializing immediately to strict `2`-categories.
- **Hom-categories of `K[W⁻¹]`**: Matching Section 2 of the paper, which specifies the
  hom-categories of Pronk's `K[W⁻¹]` as the exact structure needed for the local essential
  smallness results, `Fraction W x y` formalizes the hom-categories of `K[W⁻¹]` (objects = spans
  `x ←w— u —f→ y` with `w ∈ W`; morphisms = Pronk equivalence classes of `2`-cell diagrams, with
  full category axioms) rather than constructing horizontal bicategory composition on `K[W⁻¹]`.
- **Non-theorem remarks**: The passing historical reference to ZF models without Choice (Gitik,
  Karagila, Roberts 2015) and Remark 3.7 announcing future work on subcanonical `2`-sites are
  narrative remarks without stated proofs and are not formalized.

## Paper-to-Module Mapping

| Source item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 | `Papers.arxiv_1402_7108.TwoSite` | `IsFFOneArrow`, `IsTwoSite` |
| Section 2, Definition 2.2 | `Papers.arxiv_1402_7108.TwoSite` | `IsLocallySplit`, `weakEquivalences`, `le_weakEquivalences`, `isCofinalIn_weakEquivalences` |
| Section 2, Example 2.3 | `PaperLib.CategoryTheory.FiberedCategory.InternalBicategory`, `Papers.arxiv_1402_7108.TwoSite` | `InternalCategory`, `InternalGroupoid`, `IsSingletonPretopology`, `internalCover`, `internalGroupoidCover`, `isTwoSite_internalCover`, `isTwoSite_internalGroupoidCover` |
| Section 2, Definition 2.4 | `PaperLib.CategoryTheory.Bicategory.Fractions.Basic` | `IsCofinalIn`, `IsLocallySmallClass`, `IsLocallySmallCofinalIn` |
| Section 2, BF1–BF4 (including Eq. (2.1)) & hom-categories of `B[W⁻¹]` | `PaperLib.CategoryTheory.Bicategory.Fractions.Basic` | `LocallyEssentiallySmall`, `HasBicategoryOfFractions`, `Fraction`, `TwoCellRep`, `TwoCellRel`, `TwoCell`, `instCategoryFraction`, `Fraction.isoOfPrecomp` |
| Section 2, Lemma 2.5 (Tommasini) | `Papers.arxiv_1402_7108.LocalEssentialSmallness` | `twoCellRepOfFiller`, `exists_twoCell_rep_of_filler` |
| Section 3, Theorem 3.1 | `Papers.arxiv_1402_7108.TwoSite` | `hasBicategoryOfFractions_weakEquivalences` |
| Section 3, Proposition 3.2 | `Papers.arxiv_1402_7108.LocalEssentialSmallness` | `small_skeleton_fraction`, `locallySmall_fraction`, `essentiallySmall_fraction` |
| Section 3, Corollary 3.3 | `Papers.arxiv_1402_7108.SliceSites` | `essentiallySmall_fraction_weakEquivalences` |
| Section 3, Example 3.4 (`fpqc` on `Gpd(Sch)`, Stacks Tag `022A`) | `Papers.arxiv_1402_7108.FpqcCounterexample` | `fpqcMorphism`, `fpqcSingleton`, `not_exists_locallySmall_cofinal_fpqcMorphism`, `not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqc`, `not_exists_locallySmallCofinalIn_weakEquivalences_fpqc`, `not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqcSingleton`, `not_exists_locallySmallCofinalIn_weakEquivalences_fpqcSingleton` |
| Section 3, `Cat(S)/_l X`, `Cat(S)/X`, `Gpd(S)/X` & local smallness | `PaperLib.CategoryTheory.Bicategory.LaxSlice`, `Papers.arxiv_1402_7108.SliceSites` | `LaxSlice`, `PseudoSlice`, `laxSliceCover`, `pseudoSliceCover`, `locallyEssentiallySmall_laxSlice_internalCategory`, `locallyEssentiallySmall_pseudoSlice_internalCategory`, `locallyEssentiallySmall_pseudoSlice_internalGroupoid` |
| Section 3, Proposition 3.5 & Eq. (3.1) | `Papers.arxiv_1402_7108.SliceSites` | `isTwoSite_laxSlice_internalCategory`, `isTwoSite_pseudoSlice_internalCategory`, `isTwoSite_pseudoSlice_internalGroupoid` |
| Section 3, Corollary 3.6 | `Papers.arxiv_1402_7108.SliceSites` | `hasBicategoryOfFractions_laxSlice_internalCategory`, `hasBicategoryOfFractions_pseudoSlice_internalCategory`, `hasBicategoryOfFractions_pseudoSlice_internalGroupoid` |
| Section 3, WISC & local essential smallness of slice localizations (following Corollary 3.6) | `Papers.arxiv_1402_7108.SliceSites` | `HasWeaklyInitialSliceSet`, `hasWeaklyInitialSliceSet_laxSliceCover`, `hasWeaklyInitialSliceSet_pseudoSliceCover`, `essentiallySmall_fraction_laxSlice_internalCategory_of_wisc`, `essentiallySmall_fraction_pseudoSlice_internalCategory_of_wisc`, `essentiallySmall_fraction_pseudoSlice_internalGroupoid_of_wisc` |
| Section 3, non-`(2,1)` witnesses (following Remark 3.7) | `Papers.arxiv_1402_7108.TwoSite`, `Papers.arxiv_1402_7108.SliceSites` | `exists_nonInvertible_twoCell_internalCategory_twoSite`, `exists_nonInvertible_laxSlice_internalCategory_twoSite` |
