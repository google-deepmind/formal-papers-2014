# Formalization of `arxiv:1404.3955`

> This formalization is of v1 of the paper on arXiv; see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The centre of the extended Haagerup subfactor has 22 simple objects*
- **Author(s)**: Kim Morrison, Kevin Walker
- **Copyright**: Copyright (c) 2014 Kim Morrison, Kevin Walker (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1404.3955 (`arXiv:1404.3955v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5-6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalization License**: Apache-2.0.

## Overview

Morrison and Walker determine the number of simple objects of the Drinfeld centre of the extended Haagerup subfactor, together with the induction functors from the two even parts $EH1$ and $EH2$ at the level of Grothendieck rings, by a combinatorial method. The matrix $\mathcal{M}$ of dimensions of Hom spaces between induced objects can be computed from the fusion rules alone (Equation (1.1)); the stacked induction matrix $\mathcal{A}$ satisfies $\mathcal{M} = \mathcal{A}\mathcal{A}^t$, and each of its columns pairs with the dimension vectors to a number that is an Ostrik $d$-number and divides the global dimension (Theorem 2.1). Such an $\mathcal{A}$ is called an *algebraic decomposition* of $\mathcal{M}$. For the extended Haagerup subfactor a computer search shows that there is exactly one, with 22 columns.

This package formalizes the whole argument, including the computer search, which is carried out inside the Lean kernel. The headline statement is

```lean
theorem extended_haagerup_center_has_22_simple_objects
    (C : Fusion2CategoryCenterData ℂ) (eObj : C.Obj ≃ Fin 2)
    (e00 : C.HomSimple (eObj.symm 0) (eObj.symm 0) ≃ Fin 6)
    (e11 : C.HomSimple (eObj.symm 1) (eObj.symm 1) ≃ Fin 8)
    (e01 : C.HomSimple (eObj.symm 0) (eObj.symm 1) ≃ Fin 6)
    (hEH1 : ∀ x y z, C.homMult (e00.symm x) (e00.symm y) (e00.symm z) = eh1Fusion x y z)
    (hEH2 : ∀ x y z, C.homMult (e11.symm x) (e11.symm y) (e11.symm z) = eh2Fusion x y z)
    (hLeft : ∀ x m n, C.homMult (e00.symm x) (e01.symm m) (e01.symm n) = ehLeftMod x m n)
    (hRight : ∀ m y n, C.homMult (e01.symm m) (e11.symm y) (e01.symm n) = ehRightMod m y n)
    (hDim1 : ∀ x, C.dimEnd (eObj.symm 0) (e00.symm x) = (eh1DimCubic x).toComplex)
    (hDim2 : ∀ y, C.dimEnd (eObj.symm 1) (e11.symm y) = (eh2DimCubic y).toComplex) :
    Fintype.card C.CenterSimple = 22 ∧
    ∃ eC : C.CenterSimple ≃ Fin 22,
      (∀ i j, C.indMat (eObj.symm 0) (e00.symm i) (eC.symm j) = ehIEH1 i j) ∧
      (∀ i j, C.indMat (eObj.symm 1) (e11.symm i) (eC.symm j) = ehIEH2 i j)
```

Here `Fusion2CategoryCenterData` packages what Section 1 of the paper uses about a fusion 2-category and its centre (see Formalization Note 1): if the fusion rules, the bimodule structure and the dimensions are those of the extended Haagerup subfactor, then the centre has exactly 22 simple objects, and they can be ordered so that the induction matrices are the matrices $I_{EH1}$ and $I_{EH2}$ displayed on the first page of the paper. The hypotheses are satisfiable (`extended_haagerup_nonvacuous`).

All proofs are checked by the Lean kernel with no `sorry` and no `native_decide`.

## Guide to the modules

All modules are in `Papers/arxiv_1404_3955/`.

**Section 1: background on fusion categories.**

- `OstrikDNumber.lean`: Ostrik $d$-numbers (`IsOstrikDNumber`) and divisibility of algebraic integers (`AlgIntDvd`), with criteria for quadratic and cubic algebraic integers.
- `Fusion2Category.lean`: the structure `Fusion2CategoryCenterData`, which records the Grothendieck-ring data of a fusion 2-category and of its centre together with Facts 1 to 4; the matrix of Equation (1.1) (`annularHomMatrix`); Theorem 2.1; and the remark after it that $k\mathcal{D}$ is an eigenvalue of $\mathcal{M}$.

**Section 2: algebraic decompositions.**

- `AlgebraicDecomposition.lean`: decompositions, algebraic decompositions, partial algebraic decompositions, reverse lexicographic order, and Lemma 2.3.
- `RankReduction.lean`: Theorem 2.2, which reduces the problem for a matrix $\mathcal{M}$ of rank $r$ to a nonsingular $r \times r$ submatrix $\mathcal{M}'$.
- `NewColumn.lean`: the six conditions for a "new column" and Theorem 2.4, the correctness of the column-by-column enumeration.

**Section 3: the extended Haagerup subfactor.**

- `CubicField13.lean`: the cubic subfield $\mathbb{Q}(\eta_1)$ of $\mathbb{Q}(\zeta_{13})$ generated by Gaussian periods, in which all the dimensions lie, and the ring `CubicInt` $= \mathbb{Z}[\eta_1, \eta_2]$ with exact arithmetic.
- `CubicIntegers13.lean`: $\mathbb{Z}[\eta_1, \eta_2]$ is the full ring of integers of $\mathbb{Q}(\eta_1)$ (`cubicRat_isIntegral_iff`).
- `OstrikCriterion13.lean`: a Boolean test on integer coordinates for "$x$ is a $d$-number dividing the global dimension $\mathcal{D}$" (`ehIsValidCubic_iff`).
- `ExtendedHaagerupData.lean`: the fusion rules of $EH1$ and $EH2$, the bimodule structure, the matrices $\mathcal{M}$, $\mathcal{M}'$ and $\mathcal{R}$, and the dimension vectors, as printed in the paper, with the relations among them (`ehM_eq_equation_1_1`, `ehM_eq_R_MPrime_RT`, `ehV_mul_ehR_eq_ehVR`).
- `ExtendedHaagerupInduction.lean`: the induction matrices $I_{EH1}$ and $I_{EH2}$ of page 1 and the proof that they form an algebraic decomposition of $\mathcal{M}$ (`ehA_isAlgDecomp`), with the two observations made there (`ehA_col5_is_unit`, `ehA_four_groups_of_four`).
- `SchurPSD.lean`: an exact positive semidefiniteness test for integer $6 \times 6$ matrices by fraction-free elimination, with its soundness proof (`posSemidef_imp_isPSD6`).
- `SearchCert.lean`: the column-by-column search of Section 2 as a function the kernel can run, with the proof that it finds every decomposition in reverse lexicographic order whose columns come from a given candidate list (`searchCols_complete`).
- `ExtendedHaagerupCandidates.lean`: every column of an algebraic decomposition of $\mathcal{M}'$ is one of 35 explicit vectors (`eh_col_mem_candidates`), by an entry bound, an ellipsoid bound (`IsDecomposition.col_quadForm_le`) and an exhaustive enumeration.
- `ExtendedHaagerupSearch.lean`: the search itself (`eh_search_unique`), which is the "2 minutes of computer time" of the paper, and uniqueness of the reverse lexicographic algebraic decomposition of $\mathcal{M}'$.
- `ExtendedHaagerup.lean`: uniqueness for $\mathcal{M}'$ and $\mathcal{M}$ up to permuting columns, and the main theorem.
- `ExtendedHaagerupCenter.lean`: a `Fusion2CategoryCenterData` satisfying every hypothesis of the main theorem (`ehFusion2CategoryData`), so that the theorem is not vacuous.
- `NonUniquenessExample.lean`: the example `(bwd1v4v1duals1v1, bwd1v4v1duals1v1)` from the last paragraph, where the method does not give a unique answer.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Main theorem (title, page 1 and Section 3): the centre has 22 simple objects, with induction matrices $I_{EH1}$, $I_{EH2}$ | `Papers.arxiv_1404_3955.extended_haagerup_center_has_22_simple_objects` | `Papers/arxiv_1404_3955/ExtendedHaagerup.lean` |
| The hypotheses of the main theorem are satisfiable | `Papers.arxiv_1404_3955.extended_haagerup_nonvacuous`, `Papers.arxiv_1404_3955.ehHomMult_assoc` | `Papers/arxiv_1404_3955/ExtendedHaagerupCenter.lean` |
| Section 3: $\mathcal{M}$ has a unique algebraic decomposition | `Papers.arxiv_1404_3955.ehM_algDecomp_unique` | `Papers/arxiv_1404_3955/ExtendedHaagerup.lean` |
| Section 3: $\mathcal{M}'$ has a unique algebraic decomposition | `Papers.arxiv_1404_3955.ehMPrime_algDecomp_unique` | `Papers/arxiv_1404_3955/ExtendedHaagerup.lean` |
| Section 3: the computer search | `Papers.arxiv_1404_3955.eh_search_unique`, `Papers.arxiv_1404_3955.eh_col_mem_candidates` | `Papers/arxiv_1404_3955/ExtendedHaagerupSearch.lean`, `Papers/arxiv_1404_3955/ExtendedHaagerupCandidates.lean` |
| Theorem 2.1 (the induction matrix is an algebraic decomposition) | `Papers.arxiv_1404_3955.theorem_2_1_induction_isAlgDecomp` | `Papers/arxiv_1404_3955/Fusion2Category.lean` |
| Remark after Theorem 2.1 ($k\mathcal{D}$ is an eigenvalue of $\mathcal{M}$) | `Papers.arxiv_1404_3955.annularHomMatrix_mulVec_totalDim` | `Papers/arxiv_1404_3955/Fusion2Category.lean` |
| Theorem 2.2 (rank reduction) | `Papers.arxiv_1404_3955.theorem_2_2_reduce`, `Papers.arxiv_1404_3955.theorem_2_2_existsUnique_R` | `Papers/arxiv_1404_3955/RankReduction.lean` |
| Lemma 2.3 (deleting a column of a partial algebraic decomposition) | `Papers.arxiv_1404_3955.lemma_2_3_deleteCol` | `Papers/arxiv_1404_3955/AlgebraicDecomposition.lean` |
| Theorem 2.4 (new columns and completeness of the enumeration) | `Papers.arxiv_1404_3955.theorem_2_4_prefix_isNewCol`, `Papers.arxiv_1404_3955.theorem_2_4_algDecomp_reachable` | `Papers/arxiv_1404_3955/NewColumn.lean` |
| Equation (1.1) for the extended Haagerup subfactor ($\mathcal{M}$ from the fusion rules) | `Papers.arxiv_1404_3955.ehM_eq_equation_1_1` | `Papers/arxiv_1404_3955/ExtendedHaagerupData.lean` |
| Page 1: $I_{EH1}$, $I_{EH2}$ form an algebraic decomposition of $\mathcal{M}$ | `Papers.arxiv_1404_3955.ehA_isAlgDecomp` | `Papers/arxiv_1404_3955/ExtendedHaagerupInduction.lean` |
| Page 1: the fifth column is the unit; four sets of four columns restrict the same way | `Papers.arxiv_1404_3955.ehA_col5_is_unit`, `Papers.arxiv_1404_3955.ehA_four_groups_of_four` | `Papers/arxiv_1404_3955/ExtendedHaagerupInduction.lean` |
| Section 3: the algebraic conditions in $\mathbb{Z}[\eta_1, \eta_2]$, decidably | `Papers.arxiv_1404_3955.ehIsValidCubic_iff`, `Papers.arxiv_1404_3955.cubicRat_isIntegral_iff` | `Papers/arxiv_1404_3955/OstrikCriterion13.lean`, `Papers/arxiv_1404_3955/CubicIntegers13.lean` |
| Last paragraph: non-uniqueness for `bwd1v4v1duals1v1` | `Papers.arxiv_1404_3955.bwd_nonunique_algDecomps`, `Papers.arxiv_1404_3955.bwdSol4a_not_perm_bwdSol4b`, `Papers.arxiv_1404_3955.bwd_algDecomp_complete` | `Papers/arxiv_1404_3955/NonUniquenessExample.lean` |

## How the search is verified

The paper's computation is a `Mathematica` notebook. Here it is replaced by three statements, each checked by the kernel.

1. *Finitely many candidate columns.* If $\mathcal{M}' = \mathcal{A}'\mathcal{A}'^t$, each column $w$ of $\mathcal{A}'$ satisfies $w_i w_k \le \mathcal{M}'_{ik}$ and $w^t \mathcal{M}'^{-1} w \le 1$. Exactly 35 vectors in this region pass the algebraic conditions (`ehCandidates`, `eh_col_mem_candidates`). The algebraic conditions are decided by exact arithmetic in $\mathbb{Z}[\eta_1, \eta_2]$ (`ehIsValidCubic_iff`), which uses that this ring is the ring of integers of $\mathbb{Q}(\eta_1)$.
2. *A complete search.* `searchColsAux` builds decompositions column by column in reverse lexicographic order, discarding a partial decomposition when the residual $\mathcal{M}' - \mathcal{B}\mathcal{B}^t$ has a negative entry or fails an exact positive semidefiniteness test. Since the test never rejects a positive semidefinite matrix (`posSemidef_imp_isPSD6`), no decomposition is lost (`searchCols_complete`).
3. *One evaluation.* The kernel evaluates the search on $\mathcal{M}'$ and the 35 candidates; the output is the single matrix $\mathcal{A}'$ (`eh_search_unique`).

Rank reduction (Theorem 2.2, `rank_reduction_idx_algDecomp_iff`) then transfers uniqueness from $\mathcal{M}'$ to $\mathcal{M}$.

## Formalization Notes

1. **Grothendieck 2-ring abstraction boundary (Section 1 and `[BMPS12]`)**: In line with the paper itself ("The only input is the fusion ring $K(\mathcal{C})$ and the dimension function $K(\mathcal{C}) \to \mathbb{C}$"), this package does not construct planar algebras, subfactors, principal graphs, annular categories $\mathcal{C}(S^1)$, or categorical Drinfeld centers $Z(\mathcal{C})$. Instead, the fusion 2-ring axioms (associativity, units, duality, Frobenius reciprocity, and dimension multiplicativity), semisimplicity of $Z(\mathcal{C})$, and the cited background facts of Section 1 (Facts 1 to 4 from `[EG98, Ost09, ENO05]`) are formalized as the Grothendieck-ring interface `Fusion2CategoryCenterData`. Similarly, the extended Haagerup fusion and bimodule tables from `[BMPS12]` and `FusionAtlas` are transcribed directly in `ExtendedHaagerupData.lean`, while all combinatorial, linear-algebraic, cubic-field, positive-semidefinite, and branch-and-bound results of Sections 2 and 3 are proved from first principles in the Lean 4 kernel. The headline theorem `extended_haagerup_center_has_22_simple_objects` derives $\mathcal{M} = \mathrm{ehM}$ and $\mathcal{D} = \mathrm{ehDimD}$ from those fusion/bimodule tables and dimensions, and `ehFusion2CategoryData` (`ExtendedHaagerupCenter.lean`) witnesses algebraic satisfiability of the full `Fusion2CategoryCenterData ℂ` interface using $[I_{\mathrm{EH1}}; I_{\mathrm{EH2}}]$.
2. **Fact 3 wording (induction vs. restriction)**: In Section 1, Fact 3 states that the induction functor $I : \mathrm{End}_{\mathcal{C}}(a) \to Z(\mathcal{C})$ is a pivotal functor, induces a ring homomorphism $K(\mathrm{End}_{\mathcal{C}}(a)) \to K(Z(\mathcal{C}))$, and preserves dimensions. All three properties fail for induction whenever $\dim(\mathcal{C}) > 1$ (for instance, on page 1, $I(\mathbf{1}_{EH1})$ is a sum of 6 simple objects in $Z(\mathcal{C})$ of total dimension $\dim(\mathcal{C}) \approx 570.25 \neq 1$, and $I$ is not monoidal). Mathematically, these three properties hold for its biadjoint, the restriction (forgetful) functor $R_a : Z(\mathcal{C}) \to \mathrm{End}_{\mathcal{C}}(a)$, which is pivotal/monoidal, induces a ring homomorphism $K(Z(\mathcal{C})) \to K(\mathrm{End}_{\mathcal{C}}(a))$ in the reverse direction, and preserves quantum dimensions, yielding the formula $\dim(U) = \sum_X A_a(X, U) \dim(X) = v_a \cdot w$ used in Theorem 2.1. Our `Fusion2CategoryCenterData.fact3_dim_restrict` formalizes this exact dimension relation.
3. **Row-ordering and column-ordering conventions (Section 1 vs. page 1 and Section 3)**: Section 1 states that the simples in $\mathrm{End}_{\mathcal{C}}(a)$ are ordered by dimension and that the simples in $Z(\mathcal{C})$ are ordered so that the columns of $A_a$ appear in reverse lexicographic order. Neither convention matches the paper's actual matrices (and the second cannot in general hold simultaneously for multiple objects $a$). In Section 3, the simples of $EH1$ and $EH2$ are ordered by principal-graph depth (`FusionAtlas` vertex order) rather than by quantum dimension: in $EH1$ the dimensions are approximately $(1, 3.38, 7.03, 13.33, 15.98, 8.68)$ where $8.68 < 13.33 < 15.98$, and in $EH2$ they are approximately $(1, 3.38, 7.03, 13.33, 12.33, 12.33, 3.65, 3.65)$. On page 1, the 22 columns of $I_{\mathrm{EH1}}$ and $I_{\mathrm{EH2}}$ are ordered so that the 6-row reduced matrix $\mathcal{A}'$ (on basis rows $\{1, 7, 13, 8, 6, 4\}$) appears in reverse lexicographic order rather than $I_{\mathrm{EH1}}$, $I_{\mathrm{EH2}}$, or $[I_{\mathrm{EH1}}; I_{\mathrm{EH2}}]$ (for example, column 5 of $I_{\mathrm{EH1}}$ is $(1, 0, 0, 0, 0, 0)^T < (1, 0, 3, 2, 3, 2)^T$, column 6). Our formalization fixes the paper's principal-graph basis order for $EH1$ and $EH2$, states uniqueness up to column permutation (`ehM_algDecomp_unique`, `extended_haagerup_center_has_22_simple_objects`), and matches all printed matrices entry-for-entry.
4. **Frobenius-Perron field-generation remark after Theorem 2.1**: After Theorem 2.1, the paper remarks that one can take the field generator $d$ to be the Frobenius-Perron eigenvalue $d = k \mathcal{D}$ of $\mathcal{M}$, where $k$ is the number of simple objects of $\mathcal{C}$. Two qualifications are needed in general. First, $\mathbb{Q}(k \mathcal{D}) = \mathbb{Q}(\mathcal{D})$ need not contain the entries of $v_a$ (for example, in the Ising fusion category with $k = 1$, $v = (1, 1, \sqrt{2})$ while $\mathcal{D} = 4 \in \mathbb{Z}$, so $\sqrt{2} \notin \mathbb{Q}(k \mathcal{D}) = \mathbb{Q}$). Second, $k \mathcal{D}$ is an eigenvalue of $\mathcal{M}$ only when $\mathcal{C}$ is connected ($\mathrm{Hom}_{\mathcal{C}}(b, a) \neq 0$ for all objects $a, b$; for disconnected $\mathrm{Vec} \boxplus \mathrm{Vec}$ with $k = 2, \mathcal{D} = 1$, $\mathcal{M} = I_2$ has eigenvalue $1 \neq k \mathcal{D} = 2$). Our formalization avoids the field-generation assumption by working over any ambient field `K` containing the dimension vectors and $\mathcal{D}$ (for extended Haagerup, $\mathbb{Q}(\mathcal{D}) = K_{13}$ happens to coincide with the full dimension field), and proves the eigenvalue property under the explicit connectedness hypothesis in `annularHomMatrix_mulVec_totalDim`.
5. **Theorem 2.2 normalization of $\mathcal{R}$ and wording**: Without fixing the $r \times r$ identity block of $\mathcal{R}$ on the chosen basis rows, $\mathcal{R}$ is not unique: for $n = r = 2$ and $\mathcal{M} = \mathcal{M}' = I_2$, both $\mathcal{R} = I_2$ and the row-swap matrix satisfy $\mathcal{M} = \mathcal{R} \mathcal{M}' \mathcal{R}^T$ as well as the full decomposition and algebraic decomposition bijections for every $\{v_a\}$ and $\mathcal{D}$ (formalized in `theorem_2_2_unnormalized_not_unique`; in addition, $-\mathcal{R}$ satisfies $\mathcal{M} = (-\mathcal{R}) \mathcal{M}' (-\mathcal{R})^T$). Fixing the basis submatrix of $\mathcal{R}$ to $I_r$ (as done in Section 3 for extended Haagerup) makes $\mathcal{R}$ unique (`theorem_2_2_existsUnique_R`, `theorem_2_2_reduce`). In addition, the final sentence of Theorem 2.2 refers to "algebraic decompositions of $(\mathcal{M}', \{v_i \mathcal{R}\}, \mathcal{D})$ with non-negative integer entries" (omitting $\mathcal{R}$), and the proof writes "take exactly those $\mathcal{R} \mathcal{A}'$ which are integral" (omitting "and non-negative"); the intended condition is that the reconstructed matrix $\mathcal{R} \mathcal{A}'$ has non-negative integer entries, which is what `theorem_2_2_reduce` and `rank_reduction_idx_algDecomp_iff` state and prove.
6. **Section 2 terminology ("minor", "non-negative matrix", and Condition (4))**: In Section 2, "top left $p$-by-$p$ minor ... is exactly zero" refers to the top-left $p \times p$ principal submatrix being identically zero (not merely having zero determinant, which would break Condition (2) on singular residuals such as $\mathrm{diag}(\begin{pmatrix}1 & 1\\ 1 & 1\end{pmatrix}, 1)$; formalized as `TopLeftMinorZero`). Similarly, "non-negative matrix" for residuals $\mathcal{M} - \mathcal{B}\mathcal{B}^T$ must mean both entrywise nonnegative and positive semidefinite (`IsNonnegResidual`) in order for Condition (4) to be redundant with Condition (6) (since positive semidefiniteness alone allows negative off-diagonal entries, as in $3 I_2 - (1, 1)^T (1, 1)$). We also clear the denominator in Condition (4) to $w_i w_j \le (\mathcal{M} - \mathcal{B}\mathcal{B}^T)_{ij}$ to avoid unguarded division by zero when $w_j = 0$, and prove redundancy in `isNewCol_cond4_of_cond6`.
7. **Theorem 2.4 scope for arbitrary partial decompositions**: Condition (2) of "new column" requires the next column to be strictly positive in the first non-zero diagonal row $p$ of $\mathcal{M} - \mathcal{B} \mathcal{B}^T$. For an arbitrary reverse-lexicographic partial algebraic decomposition $\mathcal{B}$ (not necessarily a prefix of a reverse-lexicographic complete decomposition), this condition can fail (for example $\mathcal{M} = I_2$ and $\mathcal{B} = (0, 1)^T$; see `theorem_2_4_arbitrary_partial_counterexample`). Condition (2) holds for every prefix of any complete reverse-lexicographic algebraic decomposition (`theorem_2_4_prefix_isNewCol`), which yields the completeness of the reverse-lexicographic enumeration algorithm (`theorem_2_4_algDecomp_reachable`).
8. **Concluding remarks (Asaeda-Haagerup and `bwd1v4v1duals1v1`)**: The concluding paragraph displays the combinatorial induction matrices $I_{\mathrm{AH1}}, I_{\mathrm{AH2}}$ for the Asaeda-Haagerup subfactor without listing its fusion rules in the paper, so the Asaeda-Haagerup computation is left out of this package. For the non-uniqueness example `(bwd1v4v1duals1v1, bwd1v4v1duals1v1)`, the text mentions four compatible combinatorial induction functors with 4, 6, 7, or 12 simple objects, while the algebraic decomposition definition (and the companion notebook `Decompositions.nb`) admits exactly seven reverse-lexicographic algebraic decompositions of sizes 4 (two permutation-inequivalent solutions), 6, 7, 9, 10, and 12 (and additionally requiring a unit column $(1, 0, 1, 0)^T$ corresponding to $\mathbf{1} \in Z(\mathcal{C})$ would leave only one of the seven, of size 4). All seven are verified in `bwd_nonunique_algDecomps`, the two 4-column matrices are proved permutation-inequivalent in `bwdSol4a_not_perm_bwdSol4b`, and exhaustiveness is proved in `bwd_algDecomp_complete`.
9. **Minor typographical slips in `ZEH.tex`**: The source preprint also contains a few harmless typographical slips (an unmatched parenthesis in $\dim \mathrm{Hom}_{(Z(\mathcal{C})}(I(X), I(Y))$ in Section 1, "dimesions" in Section 2, and "there are a unique fusion rings" and "we need to need permute" in Section 3), none of which affect the mathematics.
