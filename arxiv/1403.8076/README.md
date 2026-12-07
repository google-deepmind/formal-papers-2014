# Gröbner–Shirshov Basis for Finitely Presented Algebras Defined by Permutation Relations of Symmetric Type (`arXiv:1403.8076v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Jianjun Qiu and Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined by permutation relations of symmetric type* (`arXiv:1403.8076v1`, `main.tex`), answering the symmetric-group case of the canonical normal-form problem of Cedó, Jespers, and Okniński (2010) for homogeneous permutation monoids $S_n(\mathrm{Sym}_n)$ and their semigroup algebras $\mathbf{k}[S_n(\mathrm{Sym}_n)]$.

## Formalization Notes

All mathematical definitions, lemmas, theorems, and corollaries in `main.tex` (`arXiv:1403.8076v1`) hold verbatim for all positive degrees $n \ge 1$ (`[NeZero n]`) over every field $\mathbf{k}$ (and more generally over any nontrivial commutative ring). For traceability, note four minor typographical slips in intermediate display lines of the proof and appendix of `arXiv:1403.8076v1` that do not affect any theorem statement or conclusion:
- `main.tex:701`: writes `&\equiv& mod (\widetilde{S}, w).` with `0` omitted before `mod (\widetilde{S}, w)` (printed as `0\ mod (\widetilde{S}, w)` in the corresponding appendix calculation at line 954).
- `main.tex:860`: in the appendix calculation of $1 \wedge 5$, writes `x_{j_t}f_4` on the first display line in place of `x_{j_t}f_5`.
- `main.tex:890–892`: in the appendix calculation of $2 \wedge 1$, retains $x_1$ inside $x_i x_1 x_2 \cdots x_t$ on the right-hand term after factoring $x_1$ to the front of $\mathbf{x}_\varepsilon$ (compare $3 \wedge 1$ at line 964, which writes $x_i x_2 \cdots x_t$).
- `main.tex:1075`: at the end of the second subcase ($w_2$) of $4 \wedge 1$, writes `mod (\widetilde{S}, w_1)` in place of `mod (\widetilde{S}, w_2)`.

## Source & Attribution

- **Title**: *Gröbner-Shirshov basis for the finitely presented algebras defined by permutation relations of symmetric type*
- **Authors**: Jianjun Qiu, Yuqun Chen
- **Copyright**: Copyright © 2014 Jianjun Qiu, Yuqun Chen (retained under the source license)
- **Source**: https://arxiv.org/abs/1403.8076 — formalized from `arXiv:1403.8076v1` (submitted 2014-03-25; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" without warranties or representations of any kind, as set forth in Sections 5–6 of `CC BY 3.0` (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in [`Papers/arxiv-1403.8076.lean`](Papers/arxiv_1403_8076/) and [`Papers/arxiv-1403.8076/`](.) together with [`README.md`](README.md) constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Axiom Disclosure

- **Unconditional under standard Lean axioms**: Every declaration in [`Papers.arxiv_1403_8076`](Papers/arxiv_1403_8076/) and its supporting `PaperLib.RingTheory.Groebner.DiamondLemma` modules is proved from scratch under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `megatheorem`s, **zero** open-conjecture hypotheses, **zero** custom axioms, and **zero** `sorry`s.
- **Full compiled-source coverage**: Covers Sections 1–4 of `arXiv:1403.8076v1` in full for every positive degree $n \ge 1$ (`[NeZero n]`) over any field $\mathbf{k}$ (and more generally over nontrivial commutative rings where appropriate):
  - **Section 2 (Composition-Diamond Lemma)**: Reusable theory of monomial well-orders (`FreeMonoid.IsMonomialOrder`), non-decreasing word sorting (`FreeMonoid.sortWord`), intersection and inclusion compositions, Gröbner–Shirshov bases (`MonoidAlgebra.IsGrobnerShirshovBasis`), the Bokut–Shirshov Composition-Diamond Lemma (`MonoidAlgebra.composition_diamond_tfae`, `MonoidAlgebra.composition_diamond_field_tfae`), and the semigroup-algebra isomorphism and normal-form bijection for presented monoids (`MonoidAlgebra.monoidAlgebraPresentedMonoidAlgEquiv`, `MonoidAlgebra.IsGrobnerShirshovBasis.equivPresentedMonoid`) in `PaperLib.RingTheory.Groebner.DiamondLemma.{WordSort,Shirshov}`.
  - **Section 3 (Presentation Equivalence, Gröbner–Shirshov Basis, and Normal Forms)**:
    - Homogeneous permutation monoids $S_n(H)$ (`PermMonoid H`) and $S_n(\mathrm{Sym}_n)$ (`SymPermMonoid n`), cyclic shift $\varsigma$ (`cyclicPerm n`, Equation (1)), initial binomial set $S$ (`symInitSet k n`), and the five-family set $\widetilde{S}$ (`symGSBasis k n`).
    - **Lemma 3.1**: Ideal equality $\mathrm{Id}(\widetilde{S}) = \mathrm{Id}(S)$ and $\mathbf{k}$-algebra isomorphisms $\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_{\mathbf{k}} \mathbf{k}\langle X \mid S \rangle \simeq_{\mathbf{k}} \mathbf{k}\langle X \mid \widetilde{S} \rangle$ (`twoSidedIdeal_span_symGSBasis_eq_symInitSet`, `symMonoidAlgebraAlgEquivInitQuotient`, `symInitQuotientAlgEquivGSQuotient`, `symMonoidAlgebraAlgEquivGSQuotient`).
    - **Theorem 3.2**: $\widetilde{S}$ is a Gröbner–Shirshov basis in $\mathbf{k}\langle X \rangle$ under degree-lexicographic order (`isGrobnerShirshovBasis_symGSBasis`, `isGrobnerShirshovBasis_symGSBasis_field`), while $S$ itself fails to be a Gröbner–Shirshov basis for $n \ge 3$ (`not_isGrobnerShirshovBasis_symInitSet_of_three_le`).
    - **Corollary 3.3**: Exact decomposition $\mathrm{Irr}(\widetilde{S}) = (X^* \setminus \bigcup_{\sigma \in \mathrm{Sym}_n} X^* \{\mathbf{x}_\sigma\} X^*) \cup \{x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots x_n^{m_n} \mid m_i \ge 0\}$ (`shirshovIrreducibles_symGSBasis_eq`), $\mathbf{k}$-linear bases of $\mathbf{k}[S_n(\mathrm{Sym}_n)]$ (`basisSymPermMonoidAlgebraField`, `basisSymPermMonoidAlgebraExplicitField`), and canonical normal-form bijections for the monoid $S_n(\mathrm{Sym}_n)$ (`shirshovIrreduciblesEquivSymPermMonoid`, `normalFormEquivSymPermMonoid`, `existsUnique_normalForm_symPermMonoid`).
  - **Section 4 (Appendix)**: Triviality of all intersection and inclusion compositions $i \wedge j$ ($1 \le i, j \le 5$) across the five polynomial families of $\widetilde{S}$ (`isTrivialMod_intersectionComp_symTypeFamily`, `isTrivialMod_inclusionComp_symTypeFamily`).
- **Formalization notes**: All theorem statements hold verbatim; see `## Formalization Notes` for four minor display-line typographical slips in the proof and appendix.

## Module Mapping

| Module | Source section (`main.tex`) | Key Lean declarations (`namespace Papers.arxiv_1403_8076` / `MonoidAlgebra`) |
|:--- |:--- |:--- |
| [`PaperLib/RingTheory/Groebner/DiamondLemma/WordSort.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Groebner/DiamondLemma/WordSort.lean) | Section 3 (word sorting $\underline{u}$, lines 229–237) | `FreeMonoid.sortWord`, `FreeMonoid.perm_toList_sortWord`, `FreeMonoid.sortWord_le_self`, `FreeMonoid.sortWord_lt_self_iff_not_pairwise` |
| [`PaperLib/RingTheory/Groebner/DiamondLemma/Shirshov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Groebner/DiamondLemma/Shirshov.lean) | Section 2 (Composition-Diamond Lemma, lines 103–201) | `FreeMonoid.IsMonomialOrder`, `MonoidAlgebra.leadingWord`, `MonoidAlgebra.IsMonicPoly`, `MonoidAlgebra.intersectionComp`, `MonoidAlgebra.inclusionComp`, `MonoidAlgebra.IsGrobnerShirshovBasis`, `MonoidAlgebra.shirshovIrreducibles`, `MonoidAlgebra.composition_diamond_tfae`, `MonoidAlgebra.composition_diamond_field_tfae`, `MonoidAlgebra.monoidAlgebraPresentedMonoidAlgEquiv`, `MonoidAlgebra.IsGrobnerShirshovBasis.basisMonoidAlgebra`, `MonoidAlgebra.IsGrobnerShirshovBasis.equivPresentedMonoid` |
| [`Defs.lean`](Papers/arxiv_1403_8076/Defs.lean) | Sections 1 & 3 (lines 60–102, 206–264, 711–718) | `genWord`, `permWord`, `idPermWord`, `cyclicPerm`, `genWord_zero_mul_permWord_cyclicPerm`, `permRel`, `PermMonoid`, `symPermRel`, `SymPermMonoid`, `symInitSet`, `symType1Set`..`symType5Set`, `symGSBasis`, `isMonicSet_symGSBasis`, `permFreeWords`, `canonicalPermWord`, `canonicalPermWords` |
| [`IdealEq.lean`](Papers/arxiv_1403_8076/IdealEq.lean) | Section 3 (Lemma 3.1, lines 265–391) | `twoSidedIdeal_span_symGSBasis_eq_symInitSet`, `symMonoidAlgebraAlgEquivInitQuotient`, `symInitQuotientAlgEquivGSQuotient`, `symMonoidAlgebraAlgEquivGSQuotient`, `symMonoidAlgebraAlgEquivGSQuotientField` |
| [`IrreducibleWords.lean`](Papers/arxiv_1403_8076/IrreducibleWords.lean) | Section 3 (lines 244–264, 711–722) | `eq_of_canonicalPermWord_eq_mul_permWord_mul`, `shirshovIrreducibles_symGSBasis_eq`, `shirshovIrreducibles_symGSBasis_field_eq`, `symWordInvariant`, `symWordInvariantLinearMap`, `linearIndependent_permFree_union_canonical_mod_symInitSet`, `linearIndependent_shirshovIrreducibles_symGSBasis_mod_symInitSet` |
| [`MainResults.lean`](Papers/arxiv_1403_8076/MainResults.lean) | Section 3 (Theorem 3.2, Corollary 3.3) & Section 4 (Appendix, lines 395–1251) | `isGrobnerShirshovBasis_symGSBasis`, `isGrobnerShirshovBasis_symGSBasis_field`, `not_isGrobnerShirshovBasis_symInitSet_of_three_le`, `isTrivialMod_intersectionComp_symTypeFamily`, `isTrivialMod_inclusionComp_symTypeFamily`, `basisSymPermMonoidAlgebraField`, `basisSymPermMonoidAlgebraExplicitField`, `shirshovIrreduciblesEquivSymPermMonoid`, `normalFormEquivSymPermMonoid`, `existsUnique_normalForm_symPermMonoid`, `symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq`, `nonempty_all_five_families_three` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.RingTheory.Groebner 'Papers.arxiv_1403_8076'
lake exe runLinter --no-build PaperLib.RingTheory.Groebner 'Papers.arxiv_1403_8076'
lake exe module-system PaperLib
lake exe axioms --module PaperLib.RingTheory.Groebner.DiamondLemma
lake exe axioms --module 'Papers.arxiv_1403_8076'
```
