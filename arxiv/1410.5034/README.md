# Ordered Combinatory Algebras and Realizability (`arXiv:1410.5034v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo,
Octavio Malherbe, and Alexandre Miquel, *Ordered combinatory algebras and realizability*
(`arXiv:1410.5034v1`, 2014-10-19).

## Formalization Notes

Statement discrepancies identified while formalizing Walter Ferrer Santos, Jonas Frey, Mauricio
Guillermo, Octavio Malherbe, and Alexandre Miquel, *Ordered combinatory algebras and realizability*
(`main.tex`, `arXiv:1410.5034v1`, 2014-10-19). Each item below
concerns compiled TeX in `arXiv:1410.5034v1` and is accompanied by a machine-checked counterexample
on genuine domain carriers along with the sharp amended statement.

---

### 1. Section 3.1, Definition 3.5 and Lemma 3.6

- **Source location**: `main.tex`, Section 3.1, Definition
  3.5 (lines 983–1000, specifically lines 988–992) and Lemma 3.6
  (lines 1001–1011, specifically line 1004) of `arXiv:1410.5034v1`.
- **Note**: Definition 3.5 defines the combinator $\mathsf{c}$ by
  $\mathsf{c} = \lambda^* x \lambda^* y \lambda^* z\, (z x y)$ (the same bracket-abstraction
  expression used to define the pairing combinator $\mathsf{p}$ on line 991), and Lemma 3.6 asserts
  that $\mathsf{c} a b c \le a c b$ for all $a, b, c \in A$. Under the printed definition,
  $(\lambda^* x \lambda^* y \lambda^* z\, (z x y))\, a b c$ reduces to $c a b$ rather than $a c b$;
  the inequality $\mathsf{c} a b c \le a c b$ requires Curry's argument-flipping combinator
  $\lambda^* x \lambda^* y \lambda^* z\, (x z y)$.
- **Machine-checked counterexample**: `Papers.arxiv_1410_5034.exists_pairComb_not_flip` in
  `Papers/arxiv-1410.5034/OrderedCombinatoryAlgebra.lean` constructs a non-degenerate ordered
  combinatory algebra (the free SK-term ordered combinatory algebra modulo mutual weak reduction,
  separated via simple-type subject reduction) and elements $a, b, c$ for which
  $(\lambda^* x \lambda^* y \lambda^* z\, (z x y))\, a b c \not\le a c b$.
- **Amended formalization**: `Papers.arxiv_1410_5034.pairComb` formalizes
  $\lambda^* x \lambda^* y \lambda^* z\, (z x y)$ with reduction
  `Papers.arxiv_1410_5034.pairComb_app` ($\mathsf{p} a b c \le c a b$), while
  `Papers.arxiv_1410_5034.flipComb` formalizes Curry's flipping combinator
  $\lambda^* x \lambda^* y \lambda^* z\, (x z y)$ with filter membership
  `Papers.arxiv_1410_5034.flipComb_mem` and reduction `Papers.arxiv_1410_5034.flipComb_app`
  ($\mathsf{c} a b c \le a c b$).

---

### 2. Section 3.1, Theorem 3.4

- **Source location**: `main.tex`, Section 3.1, Theorem 3.4
  (lines 957–977) of `arXiv:1410.5034v1`.
- **Note**: Theorem 3.4 states that bracket abstraction defines a function
  $\lambda^* y : A[x_1, \dots, x_k, y] \to A[x_1, \dots, x_k]$ on the quotient term algebra
  $A[\mathcal{V}] = A(\mathcal{V})/{\equiv_R}$, and defines $\lambda^* y$ in its proof by structural
  recursion on raw applicative terms ($\lambda^* y(x) = \mathsf{k} x$ for $y \ne x$,
  $\lambda^* y(y) = \mathsf{s}\mathsf{k}\mathsf{k}$, and
  $\lambda^* y(p q) = \mathsf{s}(\lambda^* y(p))(\lambda^* y(q))$). Because $\equiv_R$ identifies
  formal applications of constants with their algebra product in $A$ without assuming combinatorial
  extensionality, raw-term bracket abstraction is not invariant under $\equiv_R$ and therefore does
  not descend directly via the printed recursion formula to a single-valued map on $A[\mathcal{V}]$.
- **Machine-checked counterexample**: `Papers.arxiv_1410_5034.exists_termEquiv_not_bracketAbstract`
  in `Papers/arxiv-1410.5034/OrderedCombinatoryAlgebra.lean` exhibits a non-degenerate ordered
  combinatory algebra $A$ equipped with a proper filter $\Phi$ and raw terms $p, q \in A(\mathbb{N})$
  with coefficients in $\Phi$ and $p \equiv_R q$ such that
  $\lambda^* x_0(p) \not\equiv_R \lambda^* x_0(q)$.
- **Amended formalization**: `Papers.arxiv_1410_5034.bracketAbstract` defines the standard
  recursive bracket abstraction on raw terms `Papers.arxiv_1410_5034.Term` together with its exact
  reduction, variable-support, and filter-coefficient theorems
  (`Papers.arxiv_1410_5034.termLe_app_bracketAbstract`,
  `Papers.arxiv_1410_5034.not_mem_vars_bracketAbstract`,
  `Papers.arxiv_1410_5034.hasConstsIn_bracketAbstract`,
  `Papers.arxiv_1410_5034.eval_bracketAbstract_app_le`), and
  `Papers.arxiv_1410_5034.termQuot_combinatory_completeness` establishes combinatory completeness
  directly on the quotient `Papers.arxiv_1410_5034.TermQuot`.

---

### 3. Section 4.2, Definition 4.13(3) and Lemma 4.14(4)

- **Source location**: `main.tex`, Section 4.2, Definition
  4.13(3) (lines 1284–1295, specifically line 1293) and Lemma 4.14(4)
  (lines 1303–1315, specifically line 1311), compared
  with Section 5.2, Lemma 5.7(1) (lines 1622–1639, specifically line 1628)
  of `arXiv:1410.5034v1`.
- **Note**: Definition 4.13(3) specifies only "an element $\top \in \Phi$" without
  fixing $\top := \mathsf{k}$, and Lemma 4.14(4) then asserts that
  $\mathsf{k}\mathsf{k} \Vdash a \sqsubseteq \top$. By the $\mathsf{k}$-axiom
  $(\mathsf{k}\mathsf{k}) a \le \mathsf{k}$, the specific combinator $\mathsf{k}\mathsf{k}$ realizes
  $a \sqsubseteq \mathsf{k}$ (matching Section 5.2, Lemma 5.7(1), where the top predicate is
  explicitly defined as the constant $\mathsf{k}$ function), whereas for an arbitrary $t \in \Phi$
  one has $(\mathsf{k} t) a \le t$ (so $\mathsf{k} t \in \Phi$ realizes $a \sqsubseteq t$), while
  $(\mathsf{k}\mathsf{k}) a \le t$ need not hold.
- **Machine-checked counterexample**:
  `Papers.arxiv_1410_5034.exists_filter_mem_not_kComb_kComb_realizesEntail` in
  `Papers/arxiv-1410.5034/OCATripos.lean` exhibits a non-degenerate filtered ordered combinatory
  algebra $(A, \Phi)$ (with proper filter $\Phi$ and non-trivial entailment preorder
  $\sqsubseteq_\Phi$) and elements $t \in \Phi$ and $a \in A$ for which $\mathsf{k}\mathsf{k}$ does
  not realize $a \sqsubseteq_\Phi t$.
- **Amended formalization**: `Papers/arxiv-1410.5034/OCATripos.lean` proves both sharp forms:
  `Papers.arxiv_1410_5034.Filter.kComb_kComb_realizesEntail_kComb` and
  `Papers.arxiv_1410_5034.Filter.meetPreorder` for the canonical choice $\top := \mathsf{k}$, and
  `Papers.arxiv_1410_5034.Filter.kComb_realizesEntail_of_mem` and
  `Papers.arxiv_1410_5034.Filter.meetPreorderOfTop` showing that every $t \in \Phi$ serves as a
  top element for $\sqsubseteq_\Phi$ with realizer $\mathsf{k} t \in \Phi$.

---

### 4. Section 4.4, Remark 4.24(2) (Pullback Square Characterization)

- **Source location**: `main.tex`, Section 4.4, Remark
  4.24(2) (lines 1502–1513, specifically lines 1508–1512, referring to equation `(4.3)` in
  Definition 4.23, lines 1481–1501) of `arXiv:1410.5034v1`.
- **Note**: Remark 4.24(2) states that for the square `(p, q, f, g)` in
  equation `(4.3)` to be a pullback square of sets and functions means explicitly
  $\forall j \in J,\, k \in K,\; f(j) = g(k) \Leftrightarrow (\exists! x \in P,\; p(x) = j \wedge
  q(x) = k)$. When square commutativity $f \circ p = g \circ q$ is not stated separately, the
  converse implication $(\exists! x \in P,\; p(x) = j \wedge q(x) = k) \Rightarrow f(j) = g(k)$ can
  hold vacuously on fibers with two or more elements even when $f(p(x)) \ne g(q(x))$, in which case
  Beck–Chevalley fails on the power-set tripos.
- **Machine-checked counterexample**:
  `Papers.arxiv_1410_5034.remark_pullback_biconditional_not_comm` and
  `Papers.arxiv_1410_5034.remark_pullback_biconditional_fails_powerSet_beckChevalley` in
  `Papers/arxiv-1410.5034/Tripos.lean` exhibit sets $P, J, K, I$ and functions $p, q, f, g$
  satisfying $\forall j \in J,\, k \in K,\; f(j) = g(k) \Leftrightarrow (\exists! x \in P,\;
  p(x) = j \wedge q(x) = k)$ while $f \circ p \ne g \circ q$ and the Beck–Chevalley isomorphism
  fails for `Papers.arxiv_1410_5034.Tripos.powerSet`.
- **Amended formalization**: `Papers.arxiv_1410_5034.IsPullbackSquare` requires square
  commutativity together with unique lifting on matching pairs,
  `Papers.arxiv_1410_5034.IsPullbackSquare.iff_existsUnique` derives the printed biconditional
  from `IsPullbackSquare`, and
  `Papers.arxiv_1410_5034.isPullbackSquare_iff_comm_and_iff_existsUnique` proves that
  `IsPullbackSquare` is equivalent to the conjunction of square commutativity and the printed
  biconditional.

## Source & Attribution

- **Title**: *Ordered combinatory algebras and realizability*
- **Author(s)**: Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and
  Alexandre Miquel
- **Copyright**: Dedicated to the public domain by the authors (2014-10-19) under the Creative
  Commons Public Domain Dedication and Certification (`CC-PDDC`, recorded in `formalization.yaml`,
  https://creativecommons.org/licenses/publicdomain/).
- **Source**: https://arxiv.org/abs/1410.5034 (`arXiv:1410.5034v1`, submitted 2014-10-19;
  arXiv `math.LO`)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/; see also CC0 1.0 Universal Public Domain
  Dedication, https://creativecommons.org/publicdomain/zero/1.0/ and
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties or representations of any kind
  (see https://creativecommons.org/licenses/publicdomain/ and Section 4(b) of
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-1410.5034/`, the
  umbrella `Papers/arxiv-1410.5034.lean`, and the companion `README.md` are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All compiled definitions, lemmas, propositions, theorems, and mathematical remarks across Sections
2–6 of `main.tex` (`arXiv:1410.5034v1`) are formalized in
`namespace Papers.arxiv_1410_5034` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no imported megatheorems and no open-conjecture hypotheses. Four minor
statement discrepancies in Sections 3.1, 4.2, and 4.4 of `arXiv:1410.5034v1` are documented with
machine-checked counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 2.1–2.3 | [`RealizabilityLattice.lean`](Papers/arxiv_1410_5034/RealizabilityLattice.lean) | Realizability lattices (`RealizabilityLattice`), Galois completion of closed term and stack sets (`ClosedTermSet`, `ClosedStackSet`, `closedOrderIso`), push realizability lattices (`PushRealizabilityLattice`), half-adjunction (`half_adjunction`), abstract Krivine structures (`AbstractKrivineStructure`), combinators $\mathsf{I}, \mathsf{B}, \mathsf{E}$, comparison of $\circ$ and $\diamond$ (`circClosed_le_diamond`), property $(\mathsf{S}_\eta)$ and the adjunction converse (`SatisfiesSEta`, `adjunctionConverse`), and the non-degenerate two-valued model `boolModel`. |
| Section 2.3 (Remark), Section 4.2 (AKS), Section 5.1 | [`AKSPreorder.lean`](Papers/arxiv_1410_5034/AKSPreorder.lean) | Hilbert-style classical implicational calculus (`HilbertPropForm`, `HilbertDeriv`) and its quasi-proof soundness (`orthSet_evalStack`, `orthSet_evalClosedStack`), AKS entailment preorders on stack sets and closed stack sets (`entailPreorder`, `closedEntailPreorder`), preorder equivalence (`closedInclusionEquiv`), and indexed preorders associated to an AKS (`indexedPreorder`, `closedIndexedPreorder`, `closedInclusionIndexedEquiv`). |
| Section 3.1 | [`OrderedCombinatoryAlgebra.lean`](Papers/arxiv_1410_5034/OrderedCombinatoryAlgebra.lean) | Ordered combinatory algebras (`OrderedCombinatoryAlgebra`), filters and applicative closures (`Filter`, `appClosure`, `filterClosure`), raw applicative terms and preorder extension (`Term`, `TermLe`, `TermEquiv`), the quotient OCA $A[\mathcal{V}]$ (`TermQuot`, `termQuotOCA`), bracket abstraction and combinatory completeness (`bracketAbstract`, `termQuot_combinatory_completeness`), and standard combinators $\mathsf{b}, \mathsf{i}, \mathsf{c}, \mathsf{w}, \mathsf{t}, \mathsf{f}, \mathsf{p}, \mathsf{p}_0, \mathsf{p}_1, \mathsf{a}, \mathsf{d}$. |
| Section 3.2–3.3 | [`ImplicativeOCA.lean`](Papers/arxiv_1410_5034/ImplicativeOCA.lean) | Implicative ordered combinatory algebras (`ImplicativeOCA`, `ofInfComplete`), derived application half-adjunction and adjunctor laws, Krivine ordered combinatory algebras (`KrivineOCA`), implicative quadruples and properness (`ImplicativeQuadruple`, `IsProper`, `toKrivineOCA`), and complete Boolean algebra models (`KrivineOCA.ofCompleteBooleanAlgebra`). |
| Section 4.1, Section 4.3, Section 4.4 | [`Tripos.lean`](Papers/arxiv_1410_5034/Tripos.lean) | Preorder isomorphisms, equivalences, and Galois adjunctions (`PreorderIso`, `IsPreorderEquiv`, `PreorderEquivalence`, `IsPreorderAdjoint`), preordered meet semi-lattices and Heyting preorders (`MeetPreorder`, `MeetPreorder.ofSemilatticeInf`, `HeytingPreorder`, `HeytingPreorder.ofGeneralizedHeytingAlgebra`), indexed preorders, pseudo-natural indexed monotone maps, and indexed equivalences (`IndexedPreorder`, `IndexedMeetPreorder`, `IndexedHeytingPreorder`, `IndexedMonotoneMap`, `IndexedEquivalence`), pullback squares, triposes, transport along indexed equivalence (`IsPullbackSquare`, `isPullbackSquare_iff_comm_and_iff_existsUnique`, `Tripos`, `Tripos.ofIndexedEquiv`), and the power-set tripos (`Tripos.powerSet`). |
| Section 4.2 (OCA/IOCA), Section 5.2, Section 5.3 | [`OCATripos.lean`](Papers/arxiv_1410_5034/OCATripos.lean) | Realizability entailment preorders and meet semi-lattices for filtered OCAs (`Filter.entailPreorder`, `OrderedCombinatoryAlgebra.meet`, `Filter.meetPreorder`, `Filter.meetPreorderOfTop`), Heyting preorders for IOCAs (`ImplicativeOCA.heytingPreorder`), classical double-negation elimination in KOCAs (`KrivineOCA.cComb_realizesEntail_neg_neg`), indexed meet semi-lattices (`Filter.indexedMeetPreorder`), and realizability triposes over IOCAs and KOCAs (`ImplicativeOCA.tripos`, `KrivineOCA.tripos`, `KrivineOCA.preorderIso_neg_neg`). |
| Section 5.4, Section 5.5 | [`AKSKOCATripos.lean`](Papers/arxiv_1410_5034/AKSKOCATripos.lean) | Streicher's construction of a KOCA on $(\mathcal{P}_\perp(\Pi))^\mathrm{op}$ from an AKS (`AbstractKrivineStructure.toKrivineOCA`), indexed preorder equivalence (`toKrivineOCAIndexedEquiv`), and AKS triposes (`closedTripos`, `tripos`); converse construction of an AKS on $A$ from a KOCA (`KrivineOCA.toAKS`), Galois correspondence with principal ideals and principal filters (`toAKS_leftOrth_eq_principalIdeal`, `toAKS_rightOrth_eq_principalFilter`, `toAKSClosedStackSetDualOrderIso`), compatibility of implication infima (`sInf_toAKS_impClosed_eq_imp`), and equivalence of triposes (`toAKSIndexedEquiv`, `toAKSFullIndexedEquiv`). |
| Section 6 | [`HigherOrderRealizability.lean`](Papers/arxiv_1410_5034/HigherOrderRealizability.lean) | Higher-order language $\mathcal{L}^\omega$ (`LOmegaKind`, `LOmegaExpr`, `LOmegaFormula`), set-theoretic semantics in a KOCA (`LOmegaModel`, `LOmegaExpr.eval`), polynomial typing rules and adequacy (`LOmegaDeriv`, `LOmegaDeriv.satisfiesSequent`), Leibniz equality (`leibnizEq`, `leibnizEq_realized`), theory of a KOCA (`LOmegaModel.theory`), and realizability of higher-order Peano arithmetic $(\mathrm{PA})^\omega$ including non-induction axioms and Dedekind relativization (`standardPAModel`, `paSuccNeZero_mem_theory`, `paSuccInj_mem_theory`, `paNatPred`, `paRelativizedInduction_mem_theory`). |

The root umbrella module [`Papers/arxiv-1410.5034.lean`](Papers/arxiv_1410_5034/) re-exports all
eight modules under `namespace Papers.arxiv_1410_5034`.
