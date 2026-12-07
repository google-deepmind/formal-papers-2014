# Algebras of Open Dynamical Systems on the Operad of Wiring Diagrams (`arXiv:1408.1598`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Vagner, David I. Spivak, and Eugene Lerman, *Algebras of Open Dynamical Systems on the Operad of Wiring Diagrams* (`arXiv:1408.1598`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic assumptions.

## Formalization Notes

The following minor discrepancies were identified in `main.tex` (`arXiv:1408.1598`, Dmitry Vagner, David I. Spivak, and Eugene Lerman, *Algebras of Open Dynamical Systems on the Operad of Wiring Diagrams*). Each item is verified in Lean 4 under standard Lean axioms by a concrete counterexample on the intended carriers together with the amended statement used in the downstream formalization.

### 1. Off-diagonal block domain/codomain types in Definition 5.2

- **Location**: `main.tex`, lines 1526–1529 (`arXiv:1408.1598`).
- **Source statement**: For a linear wiring diagram $\Phi = (X, Y, \varphi)$ with $\overline{\varphi} : \overline{X^{\mathrm{out}}} \times \overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{in}}} \times \overline{Y^{\mathrm{out}}}$, the four block components are printed as:
  - $\overline{\varphi}^{X,X} : \overline{X^{\mathrm{out}}} \to \overline{X^{\mathrm{in}}}$,
  - $\overline{\varphi}^{X,Y} : \overline{X^{\mathrm{out}}} \to \overline{Y^{\mathrm{out}}}$,
  - $\overline{\varphi}^{Y,X} : \overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{out}}}$,
  - $\overline{\varphi}^{Y,Y} : \overline{Y^{\mathrm{in}}} \to \overline{Y^{\mathrm{out}}}$.
- **Note**: In the $2 \times 2$ block matrix for $\overline{\varphi} : \overline{X^{\mathrm{out}}} \times \overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{in}}} \times \overline{Y^{\mathrm{out}}}$, the $(1,2)$ block must map $\overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{in}}}$ and the $(2,1)$ block must map $\overline{X^{\mathrm{out}}} \to \overline{Y^{\mathrm{out}}}$. In fact, the later formulas Eq. (13) (line 1559) and Eq. (14) (lines 1577–1578) compose with $\overline{\varphi}^{X,Y} : \overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{in}}}$ and $\overline{\varphi}^{Y,X} : \overline{X^{\mathrm{out}}} \to \overline{Y^{\mathrm{out}}}$.
- **Formal counterexample**: `Papers.arxiv_1408_1598.erratum_def_rewrite2_dim_mismatch` (`Papers/arxiv_1408_1598/ExamplesBrine.lean`) verifies on the paper's own two-tank brine wiring diagram `brineWiringDiagram ⟨1⟩` that $\dim(\overline{X^{\mathrm{out}}}) = 3 \neq 2 = \dim(\overline{Y^{\mathrm{in}}})$ and $\dim(\overline{Y^{\mathrm{out}}}) = 1 \neq 4 = \dim(\overline{X^{\mathrm{in}}})$, confirming that the printed off-diagonal types cannot form the off-diagonal blocks of $\overline{\varphi}$.
- **Formalization**: `linPhiXY : Y.input.depProdObj ⟶ X.input.depProdObj` and `linPhiYX : X.output.depProdObj ⟶ Y.output.depProdObj` in `Papers/arxiv_1408_1598/LinearWiringBlocks.lean`, with which Eqs. (13), (14), and (15) hold verbatim.

### 2. Permutation matrix in Example 5.7 (Eq. (17))

- **Location**: `main.tex`, lines 1677–1686 (`arXiv:1408.1598`).
- **Source statement**: From Table 3 (lines 1220–1229, reproduced as Table 4 at lines 1665–1668), which specifies $\varphi(X_{1a}^{\mathrm{in}}) = Y_b^{\mathrm{in}}$, $\varphi(X_{1b}^{\mathrm{in}}) = X_{2b}^{\mathrm{out}}$, $\varphi(X_{2a}^{\mathrm{in}}) = Y_a^{\mathrm{in}}$, $\varphi(X_{2b}^{\mathrm{in}}) = X_{1a}^{\mathrm{out}}$, $\varphi(Y_a^{\mathrm{out}}) = X_{2a}^{\mathrm{out}}$, Eq. (17) prints:
  $$
  \begin{bmatrix} X_{1a}^{\mathrm{out}} \\ X_{2a}^{\mathrm{out}} \\ X_{2b}^{\mathrm{out}} \\ Y_a^{\mathrm{in}} \\ Y_b^{\mathrm{in}} \end{bmatrix}
  =
  \begin{bmatrix}
  0 & 0 & I & 0 & 0 \\
  0 & 0 & 0 & 0 & I \\
  0 & I & 0 & 0 & 0 \\
  I & 0 & 0 & 0 & 0 \\
  0 & 0 & 0 & I & 0
  \end{bmatrix}
  \begin{bmatrix} X_{1a}^{\mathrm{in}} \\ X_{1b}^{\mathrm{in}} \\ X_{2a}^{\mathrm{in}} \\ X_{2b}^{\mathrm{in}} \\ Y_a^{\mathrm{out}} \end{bmatrix}.
  $$
- **Note**: First, the displayed equation is oriented in the inverse direction $\overline{\varphi}^{-1} : \overline{X^{\mathrm{in}}} \times \overline{Y^{\mathrm{out}}} \to \overline{X^{\mathrm{out}}} \times \overline{Y^{\mathrm{in}}}$ rather than $\overline{\varphi} : \overline{X^{\mathrm{out}}} \times \overline{Y^{\mathrm{in}}} \to \overline{X^{\mathrm{in}}} \times \overline{Y^{\mathrm{out}}}$. Second, three rows of the $5 \times 5$ matrix disagree with Table 3: row 1 pairs $X_{1a}^{\mathrm{out}}$ with $X_{2a}^{\mathrm{in}}$ (instead of $X_{2b}^{\mathrm{in}}$), row 4 pairs $Y_a^{\mathrm{in}}$ with $X_{1a}^{\mathrm{in}}$ (instead of $X_{2a}^{\mathrm{in}}$), and row 5 pairs $Y_b^{\mathrm{in}}$ with $X_{2b}^{\mathrm{in}}$ (instead of $X_{1a}^{\mathrm{in}}$).
- **Formal counterexample**: `Papers.arxiv_1408_1598.erratum_eqn_phimatrix_counterexample` (`Papers/arxiv_1408_1598/ExamplesBrine.lean`) proves that `printedPhiMatrix` differs from both the true inverse matrix `actualBrineInvMatrix` (with explicit entry mismatches at `(0, 2)`, `(3, 0)`, `(4, 3)`) and the true forward matrix `actualBrineHomMatrix`.
- **Formalization**: `actualBrineHomMatrix` (verified by `brinePhiHomCoords_toMatrix`) and `actualBrineInvMatrix` (verified by `brinePhiInvCoords_toMatrix`) in `Papers/arxiv_1408_1598/ExamplesBrine.lean`.

### 3. Readout entry in the final combined matrix of Example 5.7

- **Location**: `main.tex`, line 1712 (`arXiv:1408.1598`).
- **Source statement**: Applying Eq. (13) to Eq. (19) produces a $3 \times 4$ matrix for $(\dot{Q}_1, \dot{Q}_2, Y^{\mathrm{out}})$ in terms of $(Q_1, Q_2, Y_a^{\mathrm{in}}, Y_b^{\mathrm{in}})$ whose third row is printed as $\begin{bmatrix} 0 & 1 & 0 & 0 \end{bmatrix}$.
- **Note**: From Eq. (18) (line 1693) and Table 3, $Y_a^{\mathrm{out}} = X_{2a}^{\mathrm{out}} = 0.125\,Q_2 = \frac{1}{8} Q_2$ (corresponding to $2.5\text{ gal/min}$ leaving a $20\text{ gal}$ tank), so the $(3, 2)$ entry is $0.125 = 1/8$, not $1$.
- **Formal counterexample**: `Papers.arxiv_1408_1598.erratum_final_matrix_counterexample` (`Papers/arxiv_1408_1598/ExamplesBrine.lean`) evaluates the wired readout at $(Q_1, Q_2) = (0, 1)$, proving $Y_a^{\mathrm{out}} = 1/8 \neq 1$ and `brineOuterMatrix ≠ printedBrineOuterMatrix`.
- **Formalization**: `brineOuterMatrix`, `brineOuterRaw_toMatrix`, and `brineOuterRaw_eq` in `Papers/arxiv_1408_1598/ExamplesBrine.lean`.

### 4. State-variable isomorphism quotient for lax symmetric monoidal coherence (Propositions 4.5 and 5.5)

- **Location**: `main.tex`, Proposition 4.5 (lines 1459–1498) and Proposition 5.5 (lines 1570–1594) (`arXiv:1408.1598`).
- **Source statement**: The coherence map $\mu_{X, X'}((S, f), (S', f')) = (S + S', f \times f')$ on raw pairs $(S, f)$ is asserted to satisfy the lax (symmetric) monoidal coherence axioms strictly as equalities in $\mathbf{Set}$.
- **Note**: Because disjoint union $S + S'$ is only associative, unital, and symmetric up to canonical bijection of typed finite sets, the lax monoidal associator, unitor, and braiding diagrams on unquotiented pairs $(S, f)$ commute only up to canonical state-variable isomorphism, not as literal equalities. Even for two systems on the same box $X$ with the same 1-element state set $S$, swapping the order of factors in $\mu_{X,X}$ exchanges the two summands of $S + S$ and produces distinct functions on $\overline{S + S}$.
- **Formal counterexamples**: `Papers.arxiv_1408_1598.rawMu_braiding_ne` (`Papers/arxiv_1408_1598/GeneralAlgebra.lean`) and `Papers.arxiv_1408_1598.rawLinMu_braiding_ne` (`Papers/arxiv_1408_1598/LinearAlgebra.lean`) exhibit concrete pairs of smooth and linear open systems on a single-output real box for which literal braiding equality fails on unquotiented pairs.
- **Formalization**: Quotienting raw open systems by canonical state-variable isomorphism (`StateIso` in `GeneralAlgebra.lean` and `LinStateIso` in `LinearAlgebra.lean`) yields strict symmetric lax monoidal functors (`Functor.LaxBraided`) `generalFunctor` / `generalAlgebra` and `linearFunctor` / `linearAlgebra`, while preserving the exact raw constructions and all operadic evaluation formulas.

## Source & Attribution

- **Title**: *Algebras of Open Dynamical Systems on the Operad of Wiring Diagrams*
- **Author(s)**: Dmitry Vagner, David I. Spivak, Eugene Lerman
- **Copyright**: Copyright © 2014 Dmitry Vagner, David I. Spivak, Eugene Lerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1408.1598 (`arXiv:1408.1598v2`); arXiv math.CT (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled definitions, lemmas, propositions, and concrete examples in `main.tex` (together with the paper's structural remarks) are formalized inside `namespace Papers.arxiv_1408_1598` and re-exported by `Papers/arxiv_1408_1598.lean` (two brief expository/external-literature remarks—Remark 3.13 referencing `1-Cob/M` and Remark 4.4 noting a pointed-manifold variant `Man_*` for initial conditions—are commentary outside the paper's theorem/example chain, and Remark 3.9 on closed boxes is covered via `OpenDynSys.equivVectorField`):

- **Symmetric monoidal categories, operads, and algebras (§2.1)**: the colored operad underlying a symmetric monoidal category (`MonoidalOperad.Hom`), the operad of sets bridged to `CategoryTheory.SymmetricMulticategory` on `Type u`, and set-valued algebras (`SMCAlgebra`, `OperadAlgebra`).
- **Typed finite sets and dependent products (§2.2)**: the cocartesian symmetric monoidal category `TypedFinSet C`, the strong symmetric monoidal dependent product functor `TypedFinSet.depProdFunctor : (TypedFinSet C)ᵒᵖ ⥤ C` (Lemma 2.6), and base-change functoriality.
- **Smooth manifolds, Euclidean spaces, and open dynamical systems (§2.2–2.3, §5)**: the essentially small category `SmoothMan` of smooth real manifolds with finite products and tangent bundle functor `SmoothMan.tangent`, the preadditive Cartesian category `LinEuc` of finite-dimensional Euclidean spaces with faithful finite-product-preserving inclusion `linToMan : LinEuc ⥤ SmoothMan`, smooth open dynamical systems `OpenDynSys` (`ODS`) with finite products (Lemma 2.14), and linear open dynamical systems `LinOpenDynSys` (`ODS_L`) with block-matrix decompositions and faithful inclusion `linOpenToOpenFunctor : LinOpenDynSys ⥤ OpenDynSys`.
- **The symmetric monoidal category and operad of wiring diagrams (§3)**: boxes `WiringBox C`, wiring diagrams `WiringDiagram X Y`, composition and associativity (`WiringDiagram.prop_comp_associativity`), monoidal product `⊕` and symmetric monoidal category structure (`WiringBox.instSymmetricCategory`, Proposition 3.11), dependent-product presentation of wiring diagrams, and the faithful strong symmetric monoidal inclusion `linToManWiringFunctor : WiringBox LinEuc ⥤ WiringBox SmoothMan`.
- **The general smooth algebra `𝒢` (§4)**: raw open dynamical systems `RawOpenSystem`, wiring-diagram action `rawMap` (functoriality and composition diagram Eq. (11)), state-variable isomorphism `StateIso`, and the quotiented symmetric lax monoidal functor `generalFunctor` / `generalAlgebra` (Proposition 4.5).
- **The linear algebra `ℒ` and comparison natural transformation `ε` (§5)**: `2 × 2` block decomposition of linear wiring diagrams (`linPhiXX`, `linPhiXY`, `linPhiYX`, `linPhiYY`), standard-coordinate permutation-matrix characterization (`depProdIso_isPermutationMatrix`, Remark 5.3), block-matrix composition (`depProdIso_comp_blockHom`, Eq. (14)), the quotiented symmetric lax monoidal functor `linearFunctor` / `linearAlgebra` (Proposition 5.5), and the monoidal natural transformation `linearToGeneral : linearFunctor ⟶ linToManWiringFunctor ⋙ generalFunctor` (Remark 5.6, Eq. (16)).
- **Concrete examples (§§1, 3, 4, 5)**: all pictorial boxes, feedback diagrams, wiring-diagram compositions, exposed-port/passing-wire obstructions, stacked monoidal products, and the full two-tank brine example (Examples 1.1, 4.1, and 5.7).

Four minor source discrepancies (three typographical/arithmetic discrepancies in Section 5 and the state-variable isomorphism quotient required for strict symmetric lax monoidal coherence in Propositions 4.5 and 5.5) are formally documented with explicit counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1408_1598.lean` | Umbrella | Re-exports all 16 modules below |
| `Papers/arxiv_1408_1598/Operads.lean` | §2.1 (Definition 2.1, Example 2.2, Definition 2.3) | `MonoidalOperad.Hom`, `MonoidalOperad.comp`, `MonoidalOperad.mapFunctor`, `SetsOperad.equivTypeMultihom`, `SMCAlgebra`, `OperadAlgebra` |
| `Papers/arxiv_1408_1598/TypedFinSet.lean` | §2.2 (Definition 2.4) | `TypedFinSet`, `TypedFinSet.instCategory`, `TypedFinSet.isIso_iff_isTypedBijection`, `TypedFinSet.instSymmetricCategory`, `TypedFinSet.mapFunctor` |
| `Papers/arxiv_1408_1598/SmoothManifolds.lean` | §2.2 (Remark 2.7) | `SmoothMan`, `SmoothMan.instCartesianMonoidalCategory`, `SmoothMan.pi`, `SmoothMan.tangent`, `SmoothMan.instPreservesFiniteProductsTangent`, `SmoothMan.tangentEuclidIso` |
| `Papers/arxiv_1408_1598/DepProd.lean` | §2.2 (Definition 2.5, Lemma 2.6) | `TypedFinSet.depProdFunctor`, `TypedFinSet.depProdSigmaIso`, `TypedFinSet.instMonoidalDepProdFunctor`, `TypedFinSet.instBraidedDepProdFunctor` |
| `Papers/arxiv_1408_1598/LinEuc.lean` | §2.2 (Remark 2.8), §5 (Definition 5.1) | `LinEuc`, `LinEuc.instPreadditive`, `LinEuc.blockHom`, `LinEuc.toMatrix`, `LinEuc.ofMatrix`, `linToMan`, `instFaithfulLinToMan`, `instPreservesFiniteProductsLinToMan` |
| `Papers/arxiv_1408_1598/OpenSystems.lean` | §2.3 (Definition 2.9, Definition 2.13, Lemma 2.14) | `VectorField`, `OpenDynSys`, `OpenDynSys.equivProdHom`, `OpenDynSys.equivVectorField`, `OpenDynSys.feedbackSelf`, `OpenDynSys.feedbackTwo`, `OpenDynSys.instCartesianMonoidalCategory`, `OpenDynSys.isLimitPi` |
| `Papers/arxiv_1408_1598/LinOpenSystems.lean` | §2.3, §5 (Definition 5.1, Eq. (12)) | `LinOpenDynSys`, `LinOpenDynSys.toProdHom_eq_blockHom`, `LinOpenDynSys.equivThreeBlocks`, `linOpenToOpenFunctor`, `instPreservesFiniteProductsLinOpenToOpen` |
| `Papers/arxiv_1408_1598/WiringDiagrams.lean` | §3 (Definition 3.1, Eq. (6)) | `WiringBox`, `WiringDiagram`, `WiringDiagram.inMap`, `WiringDiagram.outMap`, `WiringDiagram.comp`, `WiringDiagram.prop_comp_associativity`, `WiringDiagram.instCategory` |
| `Papers/arxiv_1408_1598/WiringDiagramsMonoidal.lean` | §3 (Definition 3.8, Proposition 3.11) | `WiringBox.empty`, `WiringBox.sum`, `WiringDiagram.sumMap`, `WiringBox.instMonoidalCategory`, `WiringBox.instSymmetricCategory` |
| `Papers/arxiv_1408_1598/WiringDiagramsDepProd.lean` | §3 (Remark 3.2, Eq. (7), Eq. (8)) | `WiringBox.mapFunctor`, `linToManWiringFunctor`, `WiringDiagram.depProdIso`, `WiringDiagram.depProdIn_comp_diag`, `WiringDiagram.depProdIn_tensorHom` |
| `Papers/arxiv_1408_1598/GeneralAlgebra.lean` | §4 (Definition 4.2, Proposition 4.5, Eq. (11)) | `RawOpenSystem`, `rawMap_comp`, `StateIso`, `rawMu_braiding_ne`, `generalFunctor`, `generalAlgebra`, `generalEval_list` |
| `Papers/arxiv_1408_1598/LinearWiringBlocks.lean` | §5 (Definition 5.2, Remark 5.3, Eq. (14)) | `linPhiXX`, `linPhiXY`, `linPhiYX`, `linPhiYY`, `depProdIso_hom_eq_blockHom`, `depProdIso_isPermutationMatrix`, `depProdIso_comp_blockHom` |
| `Papers/arxiv_1408_1598/LinearAlgebra.lean` | §5 (Definition 5.4, Eq. (13), Proposition 5.5, Eq. (15)) | `RawLinOpenSystem`, `rawLinMap_toProdHom_blockHom`, `rawLinMap_comp`, `LinStateIso`, `rawLinMu_braiding_ne`, `linearFunctor`, `linearAlgebra`, `linearEval_list` |
| `Papers/arxiv_1408_1598/LinearComparison.lean` | §5 (Remark 5.6, Eq. (16)) | `depProdLinToManIso`, `rawLinToRaw`, `linearToGeneral`, `instIsMonoidalLinearToGeneral`, `linearToGeneral_eval_list` |
| `Papers/arxiv_1408_1598/ExamplesBasic.lean` | §§2.3, 3 (Examples 3.3, 3.4, 3.6, 3.12; Remarks 2.12, 3.7) | `pictorialBox`, `exWiringDiagram`, `rawMap_exWiringDiagram_eq_feedbackSelf`, `comp_trace_in`, `unsafeBox_no_wiringDiagram`, `brineWiringDiagram`, `brineOperadicWD` |
| `Papers/arxiv_1408_1598/ExamplesBrine.lean` | §§1, 4, 5 (Examples 1.1, 4.1, 5.7; Eqs. (18)–(19)) | `tank1System_toMatrix`, `tank2System_toMatrix`, `brineCombinedRaw_toMatrix`, `brineOuterRaw_toMatrix`, `brineOuterRaw_eq`, `erratum_def_rewrite2_dim_mismatch`, `erratum_eqn_phimatrix_counterexample`, `erratum_final_matrix_counterexample` |
