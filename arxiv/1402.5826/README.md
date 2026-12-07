# Depth and Stanley Depth of the Canonical Form of a Factor of Monomial Ideals (`arXiv:1402.5826`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Depth and Stanley Depth of the Canonical Form of a factor of monomial ideals*
- **Author(s)**: Adrian Popescu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1402.5826 (`arXiv:1402.5826v3`); arXiv math.AC (2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

This formalization covers all definitions, remarks, lemmas, propositions, theorems, corollaries, and mathematical examples in `main.tex` (`arXiv:1402.5826`). All results—including Proposition 1 (proved combinatorially via exponent-cone partitions), Lemma 2 (proved via graded Nakayama finiteness, homogeneous prime avoidance, local cohomology / depth-0 reductions, and Noetherian induction), Theorem 1, Theorem 2, Theorem 3, and all worked examples over $\mathbb{Q}$—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

The wall-clock benchmark timings (`Singular` and `CoCoA` execution times in Example 3) and the literal `Singular` imperative script (`putIn` / `canonical` in Section 3, lines 359–448) are computational software/timing remarks rather than mathematical theorem statements; the corresponding algebraic ideals, canonical-form equalities, depth/Stanley-depth invariance identities, and the variable-by-variable sequential algorithm (`canonicalFormIdeal_eq_foldl` / `canonicalFormFactor_eq_foldl` and the step-by-step Appendix trace in Example 4) are formalized in full.

## Module Inventory

All Lean declarations reside in `namespace Papers.arxiv_1402_5826` on canonical shared carriers (`MvPolynomial.stanleyDepth`, `MvPolynomial.mvPolyGradedDepth`, `MvPolynomial.SatisfiesStanleyConjecture`, `MvPolynomial.IsMonomialIdeal`, `MvPolynomial.coordVarIdeal`):

- [`Papers/arxiv_1402_5826.lean`](Papers/arxiv_1402_5826/) — root umbrella exporting all submodules.
- [`MonomialFactor.lean`](Papers/arxiv_1402_5826/MonomialFactor.lean) — monomial factor module `MonomialFactor K σ I J`, induced $\mathbb{Z}^\sigma$-multigrading, and equivalences `I / J ≃ I / (I ⊓ J)`, `I / ⊥ ≃ I`, and `⊤ / J ≃ S / J`.
- [`CanonicalFormTypes.lean`](Papers/arxiv_1402_5826/CanonicalFormTypes.lean) — `EntersInMonomial`, ideal/factor types (`HasIdealTypeAt`, `HasFactorTypeAt`), canonical-form predicates (`IsCanonicalFormIdeal*`, `IsCanonicalFormFactor*`), and coordinate rank compression (`compressCoord`, `compressExponentAt`, `compressExponent`).
- [`CanonicalForm.lean`](Papers/arxiv_1402_5826/CanonicalForm.lean) — canonical form operators (`canonicalFormIdealAt`, `canonicalFormIdeal`, `canonicalFormFactorAt`, `canonicalFormFactor`), fixed-point/idempotence/squarefree results, and sequential fold characterizations.
- [`ShiftAndReduction.lean`](Papers/arxiv_1402_5826/ShiftAndReduction.lean) — threshold shift (`shiftIdealAt`), inverse gap reduction (`reduceGapIdealAt`), and master shift-invariance induction principles.
- [`StanleyDepthInvariance.lean`](Papers/arxiv_1402_5826/StanleyDepthInvariance.lean) — combinatorial proof of `stanleyDepth_monomialFactor_shiftIdealAt` (Proposition 1), gap-reduction invariance (Lemma 1), and canonical-form invariance for Stanley depth (Theorem 1).
- [`Examples.lean`](Papers/arxiv_1402_5826/Examples.lean) — concrete examples over $\mathbb{Q}$ (Example 1, Example 2, `timingExampleIdeal` from Example 3, and the variable-by-variable Appendix trace in Example 4).
- [`PolynomialTower.lean`](Papers/arxiv_1402_5826/PolynomialTower.lean) — polynomial-extension tower ideals `polyTowerIdeal` and `polyTowerExtIdeal`, exact sequence `0 → J/V → T_k/W_k → H_k → 0`, $R$-module decomposition of `H_k` and its graded depth, graded Nakayama finiteness, and homogeneous prime avoidance.
- [`DepthConstancy.lean`](Papers/arxiv_1402_5826/DepthConstancy.lean) — tower depth constancy for $k > e$ (`mvPolyGradedDepth_polyTowerExtIdeal_eq`, Lemma 2).
- [`MonomialSlice.lean`](Papers/arxiv_1402_5826/MonomialSlice.lean) — coefficient slices `monomialSliceIdeal` / tail colon `monomialTailIdeal` recovering $T_{e+1} = A$ and $T_{e+2} = \mathrm{shiftIdealAt}(e+1, A)$, threshold-zero multiplication equivalence, and variable-splitting transfer.
- [`DepthInvariance.lean`](Papers/arxiv_1402_5826/DepthInvariance.lean) — shift invariance (Corollary 1), canonical-form depth invariance (Theorem 2), Stanley conjecture equivalence (Theorem 3), 10-variable benchmark ideals (`timingExample3I`, `timingExample3J`), and joint non-vacuity witness for Lemma 2.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Monomial factor $I/J$, $\mathrm{sdepth}$, $\mathrm{depth}$, $I/(I \cap J)$, $I/0$, $S/J$ (§1–2) | `MonomialFactor`, `monomialFactorPiece`, `monomialFactorInfEquiv`, `monomialFactorBotEquiv`, `monomialFactorTopEquiv` |
| Proposition 1 (lines 151–153) | `shiftIdealAt`, `stanleyDepth_monomialFactor_shiftIdealAt` |
| Definition 1 (lines 166–178) | `EntersInMonomial`, `entersInMonomial_iff_dvd_monomial`, `HasIdealTypeAt`, `IsCanonicalFormIdealAt`, `IsCanonicalFormIdeal` |
| Remark 1 (lines 180–182) | `canonicalFormIdealAt`, `canonicalFormIdeal`, `isCanonicalFormIdeal_canonicalFormIdeal`, `canonicalFormIdeal_eq_foldl`, `isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal`, `canonicalFormIdeal_eq_self_of_isSquarefree` |
| Definition 2 (lines 184–190) | `HasFactorTypeAt`, `IsCanonicalFormFactorAt`, `IsCanonicalFormFactor` |
| Remark 2 (lines 192–196) | `canonicalFormFactorAt`, `canonicalFormFactor`, `isCanonicalFormFactor_canonicalFormFactor`, `canonicalFormFactor_eq_foldl` |
| Example 1(1) (line 201) | `exampleCanonicalIdeal1`, `canonicalFormIdeal_exampleCanonicalIdeal1`, `stanleyDepth_exampleCanonicalIdeal1` |
| Example 1(2) (lines 203–206) | `exampleFactorI`, `exampleFactorJ`, `exampleFactorJ_lt_exampleFactorI`, `canonicalFormFactor_exampleFactor`, `stanleyDepth_exampleFactor`, `mvPolyGradedDepth_exampleFactor`, `satisfiesStanleyConjecture_exampleFactor` |
| Example 2 (lines 211–217) | `noncommExampleI`, `noncommExampleJ`, `noncommExampleJ_lt_noncommExampleI`, `not_canonicalFormIdeal_noncommExampleJ_le_I`, `canonicalFormFactor_noncommExample` |
| Theorem 1 (lines 221–223) | `stanleyDepth_monomialFactor_canonicalFormFactorAt`, `stanleyDepth_monomialFactor_canonicalFormFactor`, `stanleyDepth_canonicalFormIdeal` |
| Lemma 1 (lines 227–230) | `reduceGapIdealAt`, `reduceGapExponentAt_eq_of_hasFactorTypeAt_gap`, `stanleyDepth_monomialFactor_reduceGapIdealAt`, `stanleyDepth_monomialFactor_of_hasFactorTypeAt_gap` |
| Lemma 2 (lines 236–270) | `polyTowerIdeal`, `polyTowerExtIdeal`, `polyTowerInl`, `polyTowerSnd`, `mvPolyGradedDepth_polyTowerQuotient`, `mvPolyGradedDepth_polyTowerExtIdeal_eq`, `exists_mvPolyGradedDepth_polyTowerExtIdeal_const`, `exists_polyTowerExtIdeal_depth_constancy_witness` |
| Corollary 1 (lines 275–278) | `monomialSliceIdeal`, `monomialTailIdeal`, `polyTowerExtIdeal_succ_eq_self`, `polyTowerExtIdeal_add_two_eq_shiftIdealAt`, `mvPolyGradedDepth_monomialFactor_shiftIdealAt` |
| Theorem 2 (lines 282–284) | `mvPolyGradedDepth_monomialFactor_canonicalFormFactorAt`, `mvPolyGradedDepth_monomialFactor_canonicalFormFactor`, `mvPolyGradedDepth_canonicalFormIdeal` |
| Theorem 3 (lines 292–294) | `satisfiesStanleyConjecture_monomialFactor_canonicalFormFactorAt`, `satisfiesStanleyConjecture_monomialFactor_canonicalFormFactor`, `satisfiesStanleyConjecture_canonicalFormIdeal` |
| Example 3(1)–(3) (lines 298–323) | `timingExampleIdeal`, `canonicalFormIdeal_timingExampleIdeal`, `stanleyDepth_timingExampleIdeal`, `mvPolyGradedDepth_timingExampleIdeal`, `timingExample3I`, `timingExample3J`, `timingExample3J_lt_timingExample3I`, `mvPolyGradedDepth_timingExample3`, `satisfiesStanleyConjecture_timingExample3` |
| Example 4 & Appendix sequential algorithm (lines 326–448) | `appendixIdeal0`–`appendixIdeal3`, `hasIdealTypeAt_*`, `canonicalFormIdealAt_*`, `isCanonicalFormIdealAt_*`, `canonicalFormIdeal_appendixIdeal0`, `isCanonicalFormIdeal_appendixIdeal3`, `canonicalFormIdeal_eq_foldl` |
