# On Certain 2-Categories Admitting Localisation by Bicategories of Fractions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Michael Roberts, *On certain 2-categories admitting localisation by
bicategories of fractions* (`arXiv:1402.7108v4`).

## Formalization Notes

Source: David Michael Roberts, *On certain 2-categories admitting localisation by bicategories of
fractions*, `arXiv:1402.7108v4` (`anafunctors2short.tex`; published in *Applied Categorical
Structures* 24(4), 2016, pp. 373–384, DOI `10.1007/s10485-015-9400-4`).

No mathematical discrepancies were identified in the source paper during formalization. (Routine
typographical slips in diagram labels in the compiled source—such as $u$ for $q$ in the BF2
isomorphism diagram, $w$ for $t$ in the BF4 pasting diagram, and `2-cateories` in
Corollary 3.6—do not affect any mathematical statement or proof.) See
[Scope & Axiom Status](#scope--axiom-status) below for the exact formalization scope, including
items omitted from the formalization (Lie groupoids, horizontal composition/universal property of
`K[W⁻¹]`, and examples constructed in external papers).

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
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1402_7108/`
  and this `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original author is implied.

## Scope & Axiom Status

All formalizable definitions, lemmas, propositions, theorems, and corollaries stated with proofs
in `anafunctors2short.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra axioms. The items explicitly listed as omitted
below are not formalized.

- **Standard Lean axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Generalized to arbitrary bicategories where valid**: The core definitions (`IsFFOneArrow`,
  `IsTwoSite`, `IsLocallySplit`, `weakEquivalences`, `HasBicategoryOfFractions`, `IsCofinalIn`,
  `LocallyEssentiallySmall`), Tommasini's normal-form lemma (Lemma 2.5,
  `exists_twoCell_rep_of_filler`), Theorem 3.1 (`hasBicategoryOfFractions_weakEquivalences`), and
  the local essential smallness results (Proposition 3.2, `essentiallySmall_fraction`, and
  Corollary 3.3, `essentiallySmall_fraction_weakEquivalences`) hold for an arbitrary bicategory `K`,
  specializing immediately to strict `2`-categories.
- **Pullback-square vs. representable full faithfulness (`Example 2.3`)**: `PaperLib`'s
  `internalCover` and `internalGroupoidCover` define the cover class on `InternalCategory S` and
  `InternalGroupoid S` using the representable `ff` `1`-arrow condition
  (`∀ A, (postcomp A w).Full ∧ (postcomp A w).Faithful`). In `InternalFullyFaithful.lean`, we
  also define the classical pullback-square notion `IsInternallyFullyFaithful` (`IsPullback w.map
  (prod.lift U.src U.tgt) (prod.lift Z.src Z.tgt) (prod.map w.obj w.obj)`, yielding
  `internalCoverPullback` and `internalGroupoidCoverPullback`) and prove that it coincides with
  `IsFFOneArrow` whenever `S` has binary products (`isInternallyFullyFaithful_iff_isFFOneArrow`,
  `isInternallyFullyFaithful_iff_isFFOneArrow_groupoid`, `internalCoverPullback_eq_internalCover`,
  `internalGroupoidCoverPullback_eq_internalGroupoidCover`), with a product-free cone-level
  equivalence (`IsInternallyFullyFaithfulCone`) holding for arbitrary `S`, and a bridge in
  `Type u` to ordinary `Functor.Full ∧ Functor.Faithful`
  (`isInternallyFullyFaithful_ofFunctor_iff`).
- **Bunge–Paré weak equivalences (`Example 2.3`, Roberts 2012 Lemma 4.13)**: `BungePare.lean`
  proves that the `2`-site weak equivalences match the Bunge–Paré weak equivalences (internally
  fully faithful plus `T`-locally split iso-comma projection to `Z.obj`) for both
  `InternalGroupoid S` (assuming `[HasPullbacks S] [HasBinaryProducts S]`) and `InternalCategory S`
  (assuming `[HasPullbacks S] [HasBinaryProducts S] [HasEqualizers S]`, in particular any finitely
  complete category), together with the simplification to direct `T`-membership of the iso-comma
  projection when `T` is right-cancellable.
- **Hom-categories of `K[W⁻¹]` (omits horizontal composition and universal property)**: Matching
  Section 2 of the paper, which specifies the hom-categories of Pronk's `K[W⁻¹]` as the exact
  structure needed for the local essential smallness results, `Fraction W x y` formalizes the
  hom-categories of `K[W⁻¹]` (objects = spans `x ←w— u —f→ y` with `w ∈ W`; morphisms = Pronk
  equivalence classes of `2`-cell diagrams, with full category axioms). Horizontal composition on
  `K[W⁻¹]` and the universal property of the localization pseudofunctor `K → K[W⁻¹]` (Pronk 1996)
  are **not** formalized here.
- **Omitted examples from external papers / remarks**:
  - *Lie groupoids* (`Example 2.3`, `anafunctors2short.tex`, line 279): the non-finitely-complete
    setting of Lie groupoids with surjective submersions is **not** formalized.
  - *ZF / WISC counterexamples* (Section 3, following Example 3.4; `anafunctors2short.tex`, lines
    686–688): the referenced models of ZF without the Axiom of Choice failing WISC (Gitik via van
    den Berg–Moerdijk, Karagila, and Roberts 2015, `arXiv:1311.3074`) are constructed in external
    papers and are **not** formalized.
  - *Surveyed examples & remarks*: the passing reference to examples in Roberts (2012,
    `arXiv:1101.2363`) (`anafunctors2short.tex`, line 692) and Remark 3.7 announcing future work on
    subcanonical `2`-sites are narrative remarks without stated proofs in the source paper and are
    **not** formalized.

## Paper-to-Module Mapping

| Source item (`arXiv:1402.7108v4`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 | `Papers.arxiv_1402_7108.TwoSite` | `IsFFOneArrow`, `IsTwoSite` |
| Section 2, Definition 2.2 | `Papers.arxiv_1402_7108.TwoSite` | `IsLocallySplit`, `weakEquivalences`, `le_weakEquivalences`, `isCofinalIn_weakEquivalences` |
| Section 2, Example 2.3 (`Cat(S)`, `Gpd(S)` `2`-sites) | `PaperLib.CategoryTheory.FiberedCategory.InternalBicategory`, `Papers.arxiv_1402_7108.TwoSite` | `InternalCategory`, `InternalGroupoid`, `IsSingletonPretopology`, `internalCover`, `internalGroupoidCover`, `isTwoSite_internalCover`, `isTwoSite_internalGroupoidCover` |
| Section 2, Example 2.3 (pullback-square vs. representable `ff` equivalence) | `Papers.arxiv_1402_7108.InternalFullyFaithful` | `IsInternallyFullyFaithfulCone`, `IsInternallyFullyFaithful`, `isInternallyFullyFaithful_iff_isFFOneArrow`, `isInternallyFullyFaithful_iff_isFFOneArrow_groupoid`, `internalCoverPullback`, `internalGroupoidCoverPullback`, `internalCoverPullback_eq_internalCover`, `internalGroupoidCoverPullback_eq_internalGroupoidCover`, `isTwoSite_internalCoverPullback`, `isTwoSite_internalGroupoidCoverPullback`, `isInternallyFullyFaithful_ofFunctor_iff` |
| Section 2, Example 2.3 (Bunge–Paré weak equivalences, Roberts 2012 Lemma 4.13) | `Papers.arxiv_1402_7108.BungePare` | `inducedInternalCategory`, `inducedInternalGroupoid`, `isoCommaProjGroupoid`, `IsBungePareWeakEquivGroupoid`, `weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare`, `internalIsoMor`, `isoCommaProj`, `IsBungePareWeakEquiv`, `weakEquivalences_internalCoverPullback_iff_isBungePare` |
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
