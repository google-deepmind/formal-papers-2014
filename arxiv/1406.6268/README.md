# Type Theoretical Databases (`arXiv:1406.6268v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the simplicial database model, its indexed category and type-forming operations, the Martin-Löf dependent type theory with simplicial context/substitution constants, the soundness theorem (Theorem 1), and the worked relational-database and query examples from *Type theoretical databases*.

## Source & Attribution

- **Title**: *Type theoretical databases*
- **Authors**: Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak
- **Copyright**: Copyright © 2014 the authors (retained under CC BY 3.0)
- **Source**: [https://arxiv.org/abs/1406.6268](https://arxiv.org/abs/1406.6268) (`arXiv:1406.6268v3`, 2014-06-24; DOI [`10.1093/logcom/exaa009`](https://doi.org/10.1093/logcom/exaa009); compiled LaTeX source `database-model.tex`, lines 1–1693)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Sections 5–6 of CC BY 3.0 ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in `Papers/arxiv_1406_6268/`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, statements, proofs, and worked examples were translated into Lean 4, with verified source statement discrepancies repaired and documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Compiled source coverage**: Covers all formalizable definitions (Definitions 1–4), Lemmas 1–5 (and their Appendix Part 1 restatements Lemmas 6–9), Theorem 1 (soundness), all 85 syntactic rules of the dependent type theory (including the full Appendix Part 2 rules), and all worked examples of Sections 2.2.1, 2.3 (Example 1), 3.3 (Example 2), 3.8 (Examples 3–5), and Appendix Part 2 (Example 6). Verified completely in Lean under standard Lean axioms with zero `sorry`s and zero custom axioms. Section 1 consists of informal background and future-work discussion.
- **Discrepancies and repairs**: Statement discrepancies identified during formalization (cosimplicial face indices, empty subsets in Definition 1(3), literal tuple-form preservation under pullback in Lemma 3 / Lemma 8, strict equality vs. canonical isomorphism in `Π`-substitution in Lemma 5 / Lemma 9, and `1`-elimination context typing, together with Appendix typographical fixes) are documented in `## Formalization Notes` with formal counterexample witnesses and sharp amended theorems in [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean).
- **Terminal instance representation note**: Section 2.2 (Definition 3) defines $1_X(x) = \{x\}$, whereas [`Instances.lean`](Papers/arxiv_1406_6268/Instances.lean) defines `terminalInstance` as the constant `PUnit` functor and establishes the canonical isomorphism `terminalInstanceIsoSingleton`.

## Formalization Notes

Statement discrepancies and typographical adjustments encountered while formalizing Henrik Forssell, Håkon Robbestad Gylterud, and David I. Spivak, *Type theoretical databases* (`arXiv:1406.6268v3`, 2014-06-24; compiled LaTeX source `database-model.tex`, lines 1–1693).

### Statement Discrepancies (with Formal Witnesses and Amended Theorems)

#### 1. Cosimplicial face identity

* **Compiled source location (`arXiv:1406.6268v3`)**: `database-model.tex`, Section 2.1 (line 236), Section 3.6 (lines 1075, 1085–1088), and Appendix Part 2 (lines 1668, 1678–1681).
* **Note**: The source states that for $i < j$ (with $j \le n + 2$ in Section 3.6 / Appendix Part 2),
  $$d_i^{n+1} \circ d_j^n = d_{j-1}^{n+1} \circ d_i^n : \Delta_n \to \Delta_{n+2}.$$
  Here the inner and outer face indices are interchanged relative to the standard cosimplicial identity. For instance, at $n = 0$, $i = 0$, $j = 1$, evaluating at $\{0\} \in \Delta_0$ gives $(d_0^1 \circ d_1^0)(\{0\}) = \{1\}$ while $(d_0^1 \circ d_0^0)(\{0\}) = \{2\}$. Moreover, when $j = n + 2$, the right-most map $d_j^n$ on the left-hand side would lie outside $\{0, \dots, n+1\}$ (`Fin (n + 2)`).
* **Formal witness & repair**: [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) proves `Papers.arxiv_1406_6268.Errata.erratum_simplicial_identity_counterexample` (showing `faceMap 0 1 ≫ faceMap 1 0 ≠ faceMap 0 0 ≫ faceMap 1 0`, values `{1}` vs `{2}`, and `∀ n, ¬ ∃ j : Fin (n + 2), j.val = n + 2`) and the amended identity `erratum_simplicial_identity_repaired` ($d_j^{n+1} \circ d_i^n = d_i^{n+1} \circ d_{j-1}^n$ for $i < j \le n + 2$). Also proved in [`Defs.lean`](Papers/arxiv_1406_6268/Defs.lean) (`faceMap_comp_faceMap`, `faceMap_comp_faceMap_nat`) and used in [`TypeTheory.lean`](Papers/arxiv_1406_6268/TypeTheory.lean) (`SubEq.faceComp`).

#### 2. Empty-subset clause in Definition 1(3) (simplicial complex)

* **Compiled source location (`arXiv:1406.6268v3`)**: `database-model.tex`, Section 2.1, Definition 1(3) (line 216).
* **Note**: Definition 1(3) writes *"for all $x \in X$ and $Y \subseteq B_{\le x}$ there exists $y \in X$ such that $B_{\le y} = Y$,"* omitting $Y \ne \emptyset$ even though Definition 1(1c) (line 210) requires $B_{\le y} \ne \emptyset$ for every $y \in X$. Prose on line 233 later clarifies *"for any (nonempty) subset of the attributes"*.
* **Formal witness & repair**: [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) proves `Papers.arxiv_1406_6268.Errata.erratum_empty_subset_simplicial_complex` on the standard $0$-simplex $(\Delta_0)^{\mathrm{op}}$ (via `IsBasedPoset.exists_empty_subset_no_basis_eq` in [`Defs.lean`](Papers/arxiv_1406_6268/Defs.lean)). `IsSimplicialComplex` requires `Y.Nonempty`.

#### 3. Literal tuple-form pullback along display maps (Lemma 3 / Appendix Part 1 Lemma 8)

* **Compiled source location (`arXiv:1406.6268v3`)**: `database-model.tex`, Section 2.3 (Lemma 3, lines 471–481) and Appendix Part 1 (Lemma 8, lines 1261–1267).
* **Note**: Under the paper's literal definition of *tuple form* (where $J(x) \subseteq \prod_{A \in B_{\le x}} J(A)$), $J[f] = J \circ f$ need not literally remain on tuple form even when $f : X \to Y$ is a display isomorphism or face inclusion:
  1. **Attribute-swap automorphism**: For `swapDelta1 : Δ₁ → Δ₁` swapping $\{0\} \leftrightarrow \{1\}$ and fixing $\{0, 1\}$, and `literalSwapInstance` on tuple form over $\Delta_1$, literal tuple evaluation at attribute $\{0\}$ gives `false` while projection of `substInstance swapDelta1 literalSwapInstance` along $\{0\} \ge \{0, 1\}$ gives `true`.
  2. **Domain shift along display inclusions**: Along `faceMap 1 0 : Δ₁ → Δ₂`, $B_{\le \{0, 1\}} = \{\{0\}, \{1\}\}$ whereas $B_{\le d_0^1(\{0, 1\})} = \{\{1\}, \{2\}\}$, so elements of $J(d_0^1(\{0, 1\}))$ are indexed by $\{1, 2\}$ rather than $\{0, 1\}$ unless reindexed along the bijection $B_{\le x} \xrightarrow{\sim} B_{\le f(x)}$.
* **Formal witness & repair**: [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) proves `erratum_lemma3_swap_counterexample`, `erratum_lemma3_domain_counterexample`, and the repaired characterization `erratum_lemma3_repaired` (`isDisplay_iff_bijective_tupleReindex` and canonical isomorphism `substTuplifyIso` in [`Operations.lean`](Papers/arxiv_1406_6268/Operations.lean)).

#### 4. Strict equality vs. canonical isomorphism in dependent-product substitution (Lemma 5 / Appendix Part 1 Lemma 9)

* **Compiled source location (`arXiv:1406.6268v3`)**: `database-model.tex`, Section 2.3 (Lemma 5, lines 509–536) and Appendix Part 1 (Lemma 9, lines 1269–1296); referenced in Section 3.4 (line 922) and Section 3.7 (line 1110).
* **Note**: Item 2 states $(\Pi_J G)[f] = \Pi_{J[f]} G[\tilde{f}]$ as an equality of instances when $f$ is a display map. Even when `J` is the terminal instance and `G` is relational over $\int_{\Delta_1} 1_{\Delta_1}$, along the display automorphism `swapDelta1` the literal tuple sets of $(\Pi_J G)[\mathrm{swap}]$ and $\Pi_{J[\mathrm{swap}]} G[\widetilde{\mathrm{swap}}]$ over $\{0, 1\}$ are nonempty, disjoint, and distinct, and no equality between them preserves coordinate projections at $\{0\}$. Along `faceMap 1 0`, attribute domains also differ ($\{1, 2\}$ vs. $\{0, 1\}$). Semantically, the construction yields a canonical isomorphism $(\Pi_J G)[f] \cong \Pi_{J[f]} G[\tilde{f}]$ (matching the bijection computed in the Appendix proof of Lemma 9, Equation (2)) preserving $\lambda$-abstraction.
* **Formal witness & repair**: [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) proves `erratum_pi_subst_strict_eq_counterexample` and `erratum_pi_subst_repaired` (`piProdSubstIso` and `piProdSubstIso_lambdaPi` in [`PiOperations.lean`](Papers/arxiv_1406_6268/PiOperations.lean)); [`Soundness.lean`](Papers/arxiv_1406_6268/Soundness.lean) verifies `TyEq.piSubst` via this canonical isomorphism.

#### 5. Context premise in `1-elimination`

* **Compiled source location (`arXiv:1406.6268v3`)**: `database-model.tex`, Section 3.5 (line 1066) and Appendix Part 2 (line 1659).
* **Note**: The rule `1-elimination` writes the first premise as $\Gamma.0 \vdash C\ \mathtt{type}$ while the second premise and conclusion are $\Gamma \vdash c_0 : C[*\uparrow]$ and $\Gamma.1 \vdash \mathrm{rec}_1\,c_0 : C$. Extending a nonempty context such as $\Delta_0$ by the empty type $0$ produces an empty schema whereas extending by $1$ produces a nonempty schema, so $\Gamma.0 \ne \Gamma.1$ and the first premise must be $\Gamma.1 \vdash C\ \mathtt{type}$.
* **Formal witness & repair**: [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) proves `erratum_zero_vs_one_elements_ne`; [`TypeTheory.lean`](Papers/arxiv_1406_6268/TypeTheory.lean) uses $\Gamma.1 \vdash C\ \mathtt{type}$ in `TmWf.oneElim`.

### Additional Typographical and Proof-Reference Notes

The following compiled-source typographical slips in `arXiv:1406.6268v3` were adjusted in the Lean 4 formalization so all definitions, rules, and examples typecheck cleanly:

1. **Section 2.3 (line 437)**: Prints $p_J : \int_Y J \to X$ with codomain $X$ rather than $Y$ (`elementsProj J : elementsSchema J ⟶ Y` in [`Instances.lean`](Papers/arxiv_1406_6268/Instances.lean)).
2. **Section 2.3 (lines 496 and 539)**: Line 496 prints $x_0 \in G_{\le x}$ for $B_{\le x}$; line 539 prints $I \in \int_{\Delta_2} S$ for $I \in \mathrm{Rel}(\int_{\Delta_2} S)$ (`hornFibredInstance : RelCat (elementsSchema hornAsDelta2Instance)` in [`NaturalJoinExamples.lean`](Papers/arxiv_1406_6268/NaturalJoinExamples.lean)).
3. **Appendix Part 1, Lemma 6 (restating Lemma 1) proof (line 1232)**: Writes that if $F$ is not relational then condition `1.b` of Definition 1 is violated. In fact, two distinct keys in $F(x)$ with identical attribute projections preserve the antichain property `1.b` on the attribute basis $\{\langle A, a \rangle \mid A \in X_0,\ a \in F(A)\}$ and violate condition `1.a` ($u \le v \iff B_{\le u} \subseteq B_{\le v}$ by antisymmetry), as proved in `isSimplicialComplex_dual_elements_iff` in [`Instances.lean`](Papers/arxiv_1406_6268/Instances.lean).
4. **Appendix Part 1, Lemma 9 (restating Lemma 5) proof (lines 1270, 1286, 1289)**: Minor typographical slips (`in be a display`, `c \in \Pi_{J[f]}` for `\Xi_{J[f]}`, `y \le fz'` for `y \le fz`, and `a \in J(A(fz'))` with stray `A`).
5. **Section 3 & Appendix Part 2 inference rules**:
   - `subst-id-left` (Appendix Part 2, line 1331): writes $\mathrm{id}_\Gamma \circ \sigma \equiv \sigma : \Gamma \to \Delta$ instead of $\mathrm{id}_\Delta \circ \sigma \equiv \sigma$ (`SubEq.substIdLeft`).
   - `term-transfer-id` (Appendix Part 2, line 1386): writes $\Delta \vdash a[\mathrm{id}_\Gamma] \equiv a : A$ with stray $\Delta$ instead of $\Gamma \vdash a[\mathrm{id}_\Gamma] \equiv a : A$ (`TmEq.termTransferId`).
   - `variable-lift` (Section 3.3, line 865; Appendix Part 2, line 1458): writes $v[f.A] \equiv v : \Delta.A[\sigma]$ with stray $f$ instead of $\Delta.A[\sigma] \vdash v[\sigma.A] \equiv v : A[\sigma][\downarrow]$ (`TmEq.variableLift`).
   - `diagonal-lift` (Appendix Part 2, line 1475): premise lists an unused context variable $\Delta$ (`SubEq.diagonalLift`).
   - `Π-subst` (Section 3.4, line 922; Appendix Part 2, line 1515): conclusion writes $\Gamma \vdash \Pi_A B[\sigma] \equiv \Pi_{A[\Sigma]} B[\sigma.A]$ instead of $\Delta \vdash (\Pi_A B)[\sigma] \equiv \Pi_{A[\sigma]} B[\sigma.A]$ (`TyEq.piSubst`).
   - `Σ-comp` (Appendix Part 2, line 1561): right-hand side writes $c$ instead of $c_0$ (`TmEq.sigmaComp`).
   - `Id` semantic display (Appendix Part 2, line 1598): prints $\llbracket \mathrm{Id}_A \rrbracket = \mathrm{Id}_{\llbracket A \rrbracket}\llbracket B \rrbracket$ with stray $\llbracket B \rrbracket$.
   - `+-intro-right` (Appendix Part 2, line 1617): second premise repeats $\Gamma \vdash A\ \mathtt{type}$ instead of $\Gamma \vdash B\ \mathtt{type}$ (`TmWf.sumIntroRight`).
   - `+-elim` (Appendix Part 2, line 1621): minor premises omit $\uparrow$ on $[\mathrm{left}]$ and $[\mathrm{right}]$, written $[\mathrm{left}\uparrow]$ and $[\mathrm{right}\uparrow]$ in `+-comp-left`/`+-comp-right` (`TmWf.sumElim`).
6. **Section 3.8 Examples 3–4 (lines 1134, 1161, 1163–1168, 1178–1179)**:
   - Example 3 (line 1134): right-hand boundary judgement for attribute $C$ writes $S[d_2 \circ d_0]$ instead of $S[d_0 \circ d_0]$ (`introRelQ_face0` in [`QueryExamples.lean`](Papers/arxiv_1406_6268/QueryExamples.lean)).
   - Example 4 (lines 1161, 1163–1168, 1178–1179): right-hand boundary and join equations repeat $I[(d_2 \circ d_1).S][A\uparrow]$ or $I[(d_2 \circ d_1).S][B\uparrow]$ on entries for $B$ ($I[(d_2 \circ d_0).S][B\uparrow]$) and $C$ ($I[(d_0 \circ d_0).S][C\uparrow]$); formalized with the matching face types in [`QueryExamples.lean`](Papers/arxiv_1406_6268/QueryExamples.lean).

## Module Map

| Source section / compiled item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1 (Definition 1, $\Delta_n$, $d_i^n$) | [`Defs.lean`](Papers/arxiv_1406_6268/Defs.lean) | `IsBasedPoset`, `IsSimplicialComplex`, `orderIsoAbstractSimplicialComplex`, `SimplicialSchema`, `SimplicialSchemaHom`, `IsDisplay`, `simplexSchema`, `faceMap`, `faceMap_comp_faceMap` |
| §2.2 (Definitions 2–3, Lemma 1) & Appendix Part 1 (Lemma 6) | [`Instances.lean`](Papers/arxiv_1406_6268/Instances.lean) | `IsRelationalInstance`, `RelCat`, `SchemaElem`, `elementsSchema`, `elementsProj`, `isSimplicialComplex_dual_elements_iff`, `elements_isSimplicialSchema_and_display_iff`, `terminalInstance`, `Trm`, `sectionHom`, `substInstance`, `relIndexedCat` |
| §2.3 (Definition 4, Lemmas 2–3) & Appendix Part 1 (Lemmas 7–8) | [`Operations.lean`](Papers/arxiv_1406_6268/Operations.lean) | `substTrm`, `genericVar`, `liftHom`, `soundness_for_substitution`, `elementsHom`, `elementsIso`, `liftIso`, `tupleMap`, `tuplify`, `tuplifyIso`, `tuplifyCong`, `isDisplay_iff_bijective_tupleReindex`, `substTuplifyIso` |
| §2.3 (Lemmas 4–5) & Appendix Part 1 (Lemma 9) | [`PiOperations.lean`](Papers/arxiv_1406_6268/PiOperations.lean) | `XiElem`, `xiProd`, `isRelational_xiProd`, `xiProdCounit`, `isRightKanExtension_xiProd`, `lambdaXi`, `appXi`, `piProd`, `piProdIsoXiProd`, `lambdaPi`, `appPi`, `xiProdSubstIso`, `piProdSubstIso`, `piProdSubstIso_lambdaPi`, `piProdAttrEquiv`, `xiProdCong`, `piProdCong` |
| §2.3 (`0`, `1`, `Σ`, `Id`, `+`) | [`TypeFormers.lean`](Papers/arxiv_1406_6268/TypeFormers.lean) | `zeroInstance`, `recZero`, `starTrm`, `recOne`, `sigmaProd`, `pairTrm`, `recSigma`, `sigmaProdCong`, `idInstance`, `reflTrm`, `recId`, `idInstance_subst`, `idInstanceCong`, `sumInstance`, `inlTrm`, `inrTrm`, `recSum`, `sumInstanceCong` |
| §3.1–3.6 (Example 2) & Appendix Part 2 (Example 6) | [`TypeTheory.lean`](Papers/arxiv_1406_6268/TypeTheory.lean) | `CtxExpr`, `SubExpr`, `TyExpr`, `TmExpr`, `CtxWf`, `SubWf`, `TyWf`, `TmWf`, `CtxEq`, `SubEq`, `TyEq`, `TmEq`, `wf_presuppositions`, `reading_subst_example_part1`, `reading_subst_example_part2` |
| §3.7 encodings & uniqueness infrastructure | [`Encodings.lean`](Papers/arxiv_1406_6268/Encodings.lean) | `SEnc`, `REnc`, `SC`, `RC`, `RO`, `TC`, `SL`, `TL`, constructor coherence lemmas (`piRCoh`, `sgRCoh`, `idREncCoh`, `smRCoh`, `zrRCoh`, `tmRCoh`) |
| §3.7 semantic interpretation relations | [`Interpretation.lean`](Papers/arxiv_1406_6268/Interpretation.lean) | `ICtx`, `ISub`, `ITy`, `ITm`, `iSubCv`, `iTyCv`, `iTmCv`, `iSubDisp`, `iCtxU`, `iSubU`, `iTyU`, `iTmU`, `sigmaExtract`, `idExtract`, `sumExtract`, `oneExtract` |
| §3.7 Theorem 1 & consistency | [`Soundness.lean`](Papers/arxiv_1406_6268/Soundness.lean) | `ctxWf_sound`..`tmEq_sound`, `interpCtx`, `interpSub`, `interpTy`, `interpTm`, `typeTheory_soundness`, `empty_type_uninhabited_in_delta`, `true_and_false_distinct_in_delta`, `empty_type_not_eq_unit_in_delta` |
| §2.2.1 (Examples items 1–3) | [`Examples.lean`](Papers/arxiv_1406_6268/Examples.lean) | `hornSchema`, `hornInstance`, `ncard_trm_hornInstance`, `delta2ExampleInstance`, `hornToDelta2`, `substDelta2ExampleIsoHorn` |
| §2.3 Example 1 (natural join) | [`NaturalJoinExamples.lean`](Papers/arxiv_1406_6268/NaturalJoinExamples.lean) | `hornAsDelta2Instance`, `hornSchemaIsoElements`, `hornFibredInstance`, `naturalJoinInstance`, `naturalJoinTopEquiv`, `ncard_naturalJoin_*` |
| §3.8 Examples 3–5 (schema/instance specification & queries) | [`QueryExamples.lean`](Papers/arxiv_1406_6268/QueryExamples.lean) | `HornElimInput`, `recHorn`, `recHornEquiv`, `introRowR0`–`introRowQ1`, `queryResult1`, `queryResult2`, `queryResult1_ne_queryResult2`, `queryResult_exhaustive`, `ncard_trm_naturalJoin` |
| Statement discrepancy witnesses & repairs | [`ErrataWitnesses.lean`](Papers/arxiv_1406_6268/ErrataWitnesses.lean) | `erratum_simplicial_identity_*`, `erratum_lemma3_*`, `erratum_pi_subst_*`, `erratum_empty_subset_simplicial_complex`, `erratum_zero_vs_one_elements_ne` |

## Core Statement Correspondence

| Compiled item (`database-model.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1(1)–(6) (lines 203–230) | `Papers.arxiv_1406_6268.IsBasedPoset`, `posetLevel`, `IsSimplicialComplex`, `SimplicialSchema`, `SimplicialSchemaHom`, `IsDisplay` |
| Definition 2 (lines 251–253) | `Papers.arxiv_1406_6268.IsRelationalInstance`, `RelCat` |
| Lemma 1 / Lemma 6 (lines 260–262, 1228–1234) | `Papers.arxiv_1406_6268.elements_isSimplicialSchema_and_display_iff`, `isSimplicialComplex_dual_elements_iff` |
| Definition 3(1)–(4) (lines 264–278) | `Papers.arxiv_1406_6268.terminalInstance`, `Trm`, `elementsSchema`, `elementsProj`, `sectionHom` |
| Definition 4(1)–(4) (lines 430–442) | `Papers.arxiv_1406_6268.substInstance`, `substTrm`, `genericVar`, `liftHom` |
| Lemma 2 / Lemma 7 (lines 446–469, 1236–1258) | `Papers.arxiv_1406_6268.soundness_for_substitution`, `sectionHom_comp_elementsProj`, `substTrm_sectionHom_genericVar`, `liftHom_comp_elementsProj`, `sectionHom_substTrm_comp_liftHom`, `substTrm_liftHom_genericVar`, `liftHom_comp`, `sectionHom_genericVar_comp_liftHom_elementsProj` |
| Lemma 3 / Lemma 8 (lines 473–481, 1261–1266) | `Papers.arxiv_1406_6268.isDisplay_iff_bijective_tupleReindex`, `substTuplifyIso` |
| Lemma 4 (lines 498–500) | `Papers.arxiv_1406_6268.xiProd`, `isRelational_xiProd` |
| Lemma 5 / Lemma 9 & Eq. (2) (lines 509–536, 1269–1295) | `Papers.arxiv_1406_6268.appPi_lambdaPi`, `piProdSubstIso`, `piProdSubstIso_lambdaPi`, `xiProdSubstIso` |
| Theorem 1 (lines 1104–1107) | `Papers.arxiv_1406_6268.TypeTheory.typeTheory_soundness` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_1406_6268.Soundness
```
