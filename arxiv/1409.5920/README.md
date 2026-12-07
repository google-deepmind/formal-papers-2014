# Congruence Lattices of Certain Finite Algebras with Three Commutative Binary Operations (`arXiv:1409.5920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian T. Chan, *Congruence Lattices of Certain Finite Algebras with Three Commutative Binary Operations* (`arXiv:1409.5920v1`, dated 2014-09-20).

## Formalization Notes

Notes on Brian T. Chan, *Congruence Lattices of Certain Finite Algebras with Three Commutative Binary Operations* (`arXiv:1409.5920v1`, dated 2014-09-20, `main.tex`).

### 1. Congruence Lattice $\mathrm{Con}\, E'$ and Partition Family $\theta_A'$ When $D$ Is Non-Boolean

- **Source location**: `arXiv:1409.5920v1`, Section 2 (*The Finite Algebras*), Theorem 1 (`main.tex`, lines 85 and 89–90) and proof (`main.tex`, lines 115–121).
- **Note**: Theorem 1 states that for every finite distributive lattice $D$ and finite Boolean lattice $B_n$ with $n = \lvert J(D) \rvert$ atoms, there are algebras $E = \langle D; \#, \$, \vee \rangle$ and $E' = \langle B_n; (\#), (\$), \curlyvee \rangle$ with an onto homomorphism $f : E' \twoheadrightarrow E$ such that $D \cong \mathrm{Con}\, E \cong \mathrm{Con}\, E'$, and that the congruences of $E'$ are the partitions $\theta_A'$ indexed by all subsets $A \subseteq J(B_n)$.
  - Every conclusion concerning $E$ ($D \cong \mathrm{Con}\, E$, the algebraic identities, and the partition classification $\theta_a$ for $a \in D$) holds unconditionally.
  - However, whenever $D$ is not a Boolean lattice, $\lvert D \rvert < 2^n = \lvert B_n \rvert$:
    1. By the Correspondence (Fourth Isomorphism) Theorem applied to any surjective homomorphism $f : E' \twoheadrightarrow E$, the upper interval $[\ker f, \top]$ in $\mathrm{Con}\, E'$ is order-isomorphic to $\mathrm{Con}\, E \cong D$. Because $\lvert E' \rvert > \lvert E \rvert$, $f$ is not injective, so the discrete congruence $\bot_{E'}$ satisfies $\bot_{E'} < \ker f$ and lies strictly outside $[\ker f, \top]$. Consequently $\lvert \mathrm{Con}\, E' \rvert \ge \lvert D \rvert + 1 > \lvert D \rvert$ for *any* choice of binary operations on $D$ and $B_n$ admitting a surjective homomorphism $E' \twoheadrightarrow E$ with $\mathrm{Con}\, E \cong D$.
    2. Likewise, the partitions $\theta_A'$ indexed by all $A \subseteq J(B_n)$ are pairwise distinct ($2^n$ partitions in total), and when $A$ corresponds to a subset of $J(D)$ that is not downward-closed, $\theta_A'$ is not preserved by $(\$)$ on $E'$: on the 3-element chain $D = \mathrm{Fin}\, 3$ ($0 < 1 < 2$, $J(D) = \{1 < 2\}$, $n = 2$) and $B_2 = \mathrm{Bool} \times \mathrm{Bool}$, taking $A = \{a_2\}$ corresponding to $\{2\} \subseteq J(D)$ places $a_2$ and $\bot$ in the zero block $[\bot, a_2]$, whereas $a_2\ (\$)\ a_1 = a_1 \notin [\bot, a_2]$ while $\bot\ (\$)\ a_1 = \bot \in [\bot, a_2]$.
- **Lean counterexamples** (`Papers/arxiv_1409_5920/CongruenceRepresentation.lean`):
  - `Papers.arxiv_1409_5920.not_exists_algebras_congrIso_fin3_boolProd`: operation-independent disproof showing that no `(2, 2, 2)`-algebra structures on `Fin 3` and `Bool × Bool` with a surjective homomorphism `(Bool × Bool) →[ternaryBinLanguage] Fin 3` can simultaneously satisfy `Fin 3 ≃o Congruence (Fin 3)` and `Fin 3 ≃o Congruence (Bool × Bool)`.
  - `Papers.arxiv_1409_5920.isEmpty_congrOrderIso_boolAtomAlg_fin3`: `IsEmpty (Fin 3 ≃o ternaryBinLanguage.Congruence (BoolAtomAlg fin3AtomEquiv))` (where `Con E'` has 4 congruences while `|Fin 3| = 3`).
  - `Papers.arxiv_1409_5920.boolThetaPartition_not_congruence_fin3` and `Papers.arxiv_1409_5920.congruence_classes_boolAtomAlg_ne_range_boolThetaPartition_fin3`: `boolThetaPartition fin3AtomEquiv {fin3AtomTwo}` is not the partition of equivalence classes of any congruence on `BoolAtomAlg fin3AtomEquiv`.
- **Amended statements** (`Papers/arxiv_1409_5920/CongruenceRepresentation.lean`):
  - Unconditional representation on $E$: `Papers.arxiv_1409_5920.distribAlgCongrOrderIso`, `Papers.arxiv_1409_5920.classes_distribAlgCongrOrderIso`, `Papers.arxiv_1409_5920.congruence_classes_distribAlg_eq_range_thetaPartition`, and `Papers.arxiv_1409_5920.congruence_representation`.
  - Unconditional upper-interval representation on $E'$ above $\ker f$: `Papers.arxiv_1409_5920.powersetAlgUpperCongrOrderIso` and `Papers.arxiv_1409_5920.boolAtomAlgUpperCongrOrderIso` (`{θ : Congruence (BoolAtomAlg m) // Congruence.ker (quotientHom m) ≤ θ} ≃o D`), realized by the symmetric-difference congruences `powersetCongruence I` ($X^M \mathbin{\Delta} Y^M \subseteq I$ for $I \in \mathcal{O}(J(D))$, `main.tex` line 121).
  - Exact Boolean equivalence on $E'$: `Papers.arxiv_1409_5920.nonempty_congrOrderIso_boolAtomAlg_iff` (`Nonempty (D ≃o Congruence (BoolAtomAlg m)) ↔ ComplementedLattice D`), `Papers.arxiv_1409_5920.boolAtomAlgCongrOrderIsoOfComplemented`, and `Papers.arxiv_1409_5920.congruence_classes_boolAtomAlg_eq_range_boolThetaPartition`.

### 2. Unprojected Inequality $a \curlywedge b \preceq a\ (\$)\ b$ in Theorem 2's First Four-Way Equivalence

- **Source location**: `arXiv:1409.5920v1`, Section 2 (*The Finite Algebras*), Theorem 2, first numbered list item 1 (`main.tex`, lines 133–140) and proof (`main.tex`, line 157).
- **Note**: Theorem 2 asserts that (1) $\forall a, b \in B_n,\, a \curlywedge b \preceq a\ (\$)\ b$, (2) $\$$ is associative, (3) $\$ = \wedge$, and (4) there are no $x, y, z \in J(D)$ with $y \parallel z$ and $x \le y \wedge z$ (i.e., $J(D)$ is forest-like) are equivalent. Items (2), (3), and (4) are indeed mutually equivalent for all finite distributive lattices $D$. However, in item (1), setting $b = a$ together with the governing inequality $a\ (\$)\ a \preceq a \curlyvee a = a$ forces $a = a \curlywedge a \preceq a\ (\$)\ a \preceq a$, so $(\$)$ (and hence $(\#)$, since $a\ (\#)\ a = a\ (\$)\ a$) must be idempotent on $B_n$. By the second four-way equivalence of Theorem 2 itself (`main.tex`, lines 144–148 and 169), this holds if and only if $D$ is a Boolean lattice, rather than whenever $J(D)$ is forest-like. In the proof (`main.tex`, line 157), for $x \in (X \cap Y) \setminus (X\ (\$)\ Y)$ one obtains $y \in X^M$ and $z \in Y^M$ strictly above $x$, but $y$ and $z$ may coincide (or be comparable): on $D = \mathrm{Fin}\, 3$ ($J(D) = \{1 < 2\}$, which is linearly ordered and therefore forest-like) and $X = Y = \{1, 2\}$, one has $X \cap Y = \{1, 2\} \not\subseteq \{2\} = X\ (\$)\ Y$.
- **Lean counterexample** (`Papers/arxiv_1409_5920/OrderCharacterizations.lean`):
  - `Papers.arxiv_1409_5920.fin3_forestLike_not_forall_inf_le_boolDollarOp`: on $D = \mathrm{Fin}\, 3$ and $B_2 = \mathrm{Bool} \times \mathrm{Bool}$, $J(\mathrm{Fin}\, 3)$ is forest-like, $\$$ equals $\wedge$, and $\$$ is associative on $\mathrm{Fin}\, 3$, yet $\neg (\forall a, b \in \mathrm{Bool} \times \mathrm{Bool},\, a \sqcap b \le a\ (\$)\ b)$ (witnessed at $a = b = \top$).
  - `Papers.arxiv_1409_5920.forall_inf_le_boolDollarOp_iff_complementedLattice`: `(∀ a b : B, a ⊓ b ≤ boolDollarOp m a b) ↔ ComplementedLattice D`.
- **Amended statements** (`Papers/arxiv_1409_5920/OrderCharacterizations.lean`):
  - Three-way equivalence of items (2), (3), and (4) on $D$: `Papers.arxiv_1409_5920.forestLike_distrib_tfae`.
  - Four-way equivalence restoring item (1) via the canonical homomorphism $f : E' \twoheadrightarrow E$ (`∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩`, equivalently $X \cap Y \subseteq \downarrow(X\ (\$)\ Y)$ on $\mathcal{P}(J(D))$): `Papers.arxiv_1409_5920.forestLike_characterization_tfae` and `Papers.arxiv_1409_5920.forestLike_characterization_tfae_of_natCard_eq`.

### 3. Standing Conventions & Proof-Body Notes (Not Statement Discrepancies)

- **Non-bottom join-irreducible elements (`main.tex`, lines 58, 60, 72, 78, 83)**: Line 58 informally summarizes join-irreducibility without mentioning $x \ne 0$, whereas line 60 (*"in any boolean lattice, a join irreducible element is an atom"*), line 72 ($\mathcal{O}(J(D)) \cong D$ via $X \mapsto \bigvee X$), line 78 ($\lvert J(B_n) \rvert = n$), and Theorem 2 item 4 all follow the standard Davey–Priestley convention (`SupIrred` in Mathlib) excluding $\bot$ from $J(D)$, and finite lattices are nonempty (`[BoundedOrder D]`).
- **Intermediate symmetric-difference step in Theorem 1's proof (`main.tex`, line 113)**: Line 113 writes $\downarrow(X^M \setminus Y^M) = X\ \#\ \downarrow((X^M \cup Y^M) \setminus (X^M \cap Y^M))$, where an element of $X^M \setminus Y^M$ lying strictly below an element of $Y^M$ need not remain maximal in $X^M \mathbin{\Delta} Y^M$. Multiplying $X \equiv Y\ (\theta)$ directly by $\downarrow(X^M \setminus Y^M)$ (since $X^M \setminus Y^M \subseteq X^M$ is already an antichain) yields $\downarrow(X^M \setminus Y^M) = X\ \#\ \downarrow(X^M \setminus Y^M) \equiv Y\ \#\ \downarrow(X^M \setminus Y^M) = \bot\ (\theta)$ and establishes the target equivalence $X \equiv Y\ (\theta) \iff \downarrow(X^M \setminus Y^M) \equiv \downarrow(Y^M \setminus X^M)\ (\theta)$ (`Papers.arxiv_1409_5920.congr_iff_maxSet_diff`) without alteration.

## Source & Attribution

- **Title**: Congruence Lattices of Certain Finite Algebras with Three Commutative Binary Operations
- **Author**: Brian T. Chan
- **Source**: `arXiv:1409.5920v1` ([https://arxiv.org/abs/1409.5920](https://arxiv.org/abs/1409.5920)), `arXiv math.RA (2014)`, publication date `2014-09-20`
- **Copyright**: Copyright © 2014 Brian T. Chan (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" basis, without warranties or conditions of any kind (see Sections 5–6 of CC BY 3.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1409.5920.lean`, `Papers/arxiv-1409.5920/*.lean`, and `README.md`) is an AI-generated adaptation translated and formalized from `main.tex`.
- **Non-Endorsement**: No endorsement by or affiliation with Brian T. Chan or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero open-conjecture or conditional hypotheses.
- **Namespace & Carriers**: All paper-specific definitions and theorems reside in `namespace Papers.arxiv_1409_5920`, modeled over genuine universal-algebraic `(2, 2, 2)`-structures (`FirstOrder.Language.Structure` and `FirstOrder.Language.Congruence` for `ternaryBinLanguage`), Mathlib distributive lattices (`[DistribLattice D] [BoundedOrder D] [Finite D]`), Boolean algebras (`[BooleanAlgebra B] [Finite B]`), lower-set lattices (`LowerSet`), and non-bottom join-irreducible posets (`JoinIrred D`).
- **Statement Discrepancies on the Auxiliary Boolean Algebra $E'$ (`## Formalization Notes`)**:
  - Every result concerning the primary representing algebra $E = \langle D; \#, \$, \vee \rangle$ — namely $D \cong \mathrm{Con}\, E$, commutativity/idempotence/associativity laws, the explicit congruence partition formula $\theta_a$, the governing inequalities, the three-way forest-like characterization on $E$, and the four-way Boolean lattice characterization — holds unconditionally as stated.
  - On the auxiliary Boolean-carrier algebra $E' = \langle B_n; (\#), (\$), \curlyvee \rangle$ ($n = \lvert J(D) \rvert$), two non-Boolean edge cases are documented with counterexamples on $D = \mathrm{Fin}\, 3$ and $B_2 = \mathrm{Bool} \times \mathrm{Bool}$ and sharp amended statements in `## Formalization Notes`:
    1. By the Correspondence Theorem applied to the surjective homomorphism $f : E' \twoheadrightarrow E$, the upper interval $[\ker f, \top]$ in $\mathrm{Con}\, E'$ is unconditionally order-isomorphic to $\mathrm{Con}\, E \cong D$ (`boolAtomAlgUpperCongrOrderIso`), whereas global $\mathrm{Con}\, E' \cong D$ and the $\theta_A'$ partition family over all $A \subseteq J(B_n)$ hold if and only if $D$ is Boolean (`nonempty_congrOrderIso_boolAtomAlg_iff`).
    2. In Theorem 2's first four-way equivalence, the unprojected inequality $\forall a, b \in B_n,\, a \curlywedge b \preceq a\ (\$)\ b$ forces $a = a\ (\$)\ a$ at $b = a$ and is therefore equivalent to $D$ being Boolean (`forall_inf_le_boolDollarOp_iff_complementedLattice`); projecting along $f : E' \twoheadrightarrow E$ (`∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩`, i.e., $X \cap Y \subseteq \downarrow(X\ (\$)\ Y)$) restores the four-way equivalence with associativity of $\$$, $\$ = \wedge$, and forest-like $J(D)$ (`forestLike_characterization_tfae`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv-1409.5920.lean`](Papers/arxiv_1409_5920/) | Re-exports `Defs`, `CongruenceRepresentation`, `OrderCharacterizations` |
| Section 1 (*Introduction*, lines 32–73) & Section 2 setup (lines 74–108) | [`Defs.lean`](Papers/arxiv_1409_5920/Defs.lean) | `TernaryBinFunc`, `ternaryBinLanguage`, `maxSet`, `JoinIrred`, `isAtom_imp_supIrred`, `supIrred_iff_isAtom`, `birkhoffOrderIso`, `powersetSharp`, `powersetDollar`, `lowerSetSharp`, `lowerSetDollar`, `sharpOp`, `dollarOp`, `boolSharpOp`, `boolDollarOp`, `PowersetAlg`, `LowerSetAlg`, `DistribAlg`, `BoolAtomAlg`, `birkhoffAlgEquiv`, `atomSetAlgEquiv`, `lowerClosureHom`, `quotientHom` |
| Section 2 (*The Finite Algebras*, Theorem 1, lines 82–123) | [`CongruenceRepresentation.lean`](Papers/arxiv_1409_5920/CongruenceRepresentation.lean) | `lowerSetCongruence`, `zeroIdeal`, `lowerSetAlgCongrOrderIso`, `distribAlgCongrOrderIso`, `thetaPartition`, `classes_distribAlgCongrOrderIso`, `congruence_classes_distribAlg_eq_range_thetaPartition`, `congruence_representation`, `boolAtomAlgUpperCongrOrderIso`, `boolThetaPartition`, `boolAtomAlgCongrOrderIsoOfComplemented`, `nonempty_congrOrderIso_boolAtomAlg_iff`, `not_exists_algebras_congrIso_fin3_boolProd`, `boolThetaPartition_not_congruence_fin3` |
| Section 2 (*The Finite Algebras*, Theorem 2, lines 124–172) | [`OrderCharacterizations.lean`](Papers/arxiv_1409_5920/OrderCharacterizations.lean) | `Incomp`, `IsForestLike`, `governing_inequalities_of_natCard_eq`, `forestLike_distrib_tfae`, `forestLike_characterization_tfae`, `forall_inf_le_boolDollarOp_iff_complementedLattice`, `fin3_forestLike_not_forall_inf_le_boolDollarOp`, `boolean_ops_eq_inf_of_complementedLattice`, `boolean_characterization_tfae`, `boolProd_boolean_regime_benchmark`, `fin3_forestLike_nonBoolean_regime_benchmark`, `withBotBoolProd_nonForestLike_regime_benchmark` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1409_5920'
lake exe axioms --module 'Papers.arxiv_1409_5920'
```
