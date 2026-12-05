module

public import Papers.arxiv_1410_5034.AKSPreorder
public import Papers.arxiv_1410_5034.OCATripos

/-!
# Equivalence of Triposes Between Abstract Krivine Structures and Krivine OCAs (`arXiv:1410.5034v1`)

Formalization of Sections 5.4 and 5.5 of Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo,
Octavio Malherbe, and Alexandre Miquel, *Ordered combinatory algebras and realizability*
(`main.tex`, `arXiv:1410.5034v1`):

- **Section 5.4 (From AKSs to KOCAs)**: Streicher's construction associating a Krivine ordered
  combinatory algebra `K.toKrivineOCA` on `(K.ClosedStackSet)ᵒᵈ` to every abstract Krivine
  structure `K`, the fiberwise order-preserving bijection and indexed preorder equivalence between
  `K.closedIndexedPreorder` and `K.toKrivineOCA.toFilter.indexedPreorder`, and the resulting
  triposes `K.closedTripos` on `K.closedIndexedPreorder` and `K.tripos` on `K.indexedPreorder`.
- **Section 5.5 (From KOCAs to AKSs)**: The converse construction associating an abstract Krivine
  structure `A.toAKS` on `A.carrier` to every Krivine ordered combinatory algebra `A`, the Galois
  correspondence between orthogonals and principal ideals/filters on `A.carrier`, the isomorphism
  between `A.carrier` and `(A.toAKS.ClosedStackSet)ᵒᵈ`, compatibility of closed and raw implication
  infima with `A.imp`, and the equivalence of triposes between `A.tripos` and
  `A.toAKS.closedTripos` (as well as `A.toAKS.tripos`).

## Main declarations

- **From AKSs to KOCAs (Section 5.4)**:
  - `AbstractKrivineStructure.closedSingletonTerm`, `AbstractKrivineStructure.qpFilterSet`,
    `AbstractKrivineStructure.toImplicativeOCA`, `AbstractKrivineStructure.toKrivineOCA`,
    `AbstractKrivineStructure.funEntail_iff_toKrivineOCA_funEntail`,
    `AbstractKrivineStructure.toKrivineOCAFiberEquiv`,
    `AbstractKrivineStructure.toKrivineOCAIndexedMap`,
    `AbstractKrivineStructure.ofKrivineOCAIndexedMap`,
    `AbstractKrivineStructure.toKrivineOCAIndexedEquiv`,
    `AbstractKrivineStructure.isIndexedEquiv_toKrivineOCAIndexedMap`,
    `AbstractKrivineStructure.closedIndexedEquivalent_toKrivineOCA`,
    `AbstractKrivineStructure.closedTripos`, `AbstractKrivineStructure.tripos`.
- **Principal filters and ideals (Section 5.5)**:
  - `principalFilter`, `IsPrincipalFilter`, `principalIdeal`, `IsPrincipalIdeal`.
- **From KOCAs to AKSs and Galois correspondence (Section 5.5)**:
  - `KrivineOCA.aksBComb`, `KrivineOCA.aksKComb`, `KrivineOCA.aksSComb`, `KrivineOCA.aksCCComb`,
    `KrivineOCA.toAKS`, `KrivineOCA.toAKS_leftOrth_eq_principalIdeal`,
    `KrivineOCA.toAKS_rightOrth_eq_principalFilter`, `KrivineOCA.sInf_principalFilter`,
    `KrivineOCA.sSup_principalIdeal`, `KrivineOCA.mem_toAKS_closedStackSet_iff_isPrincipalFilter`,
    `KrivineOCA.toAKSClosedPrincipalFilter`, `KrivineOCA.toAKSClosedStackSetEquiv`,
    `KrivineOCA.toAKSClosedStackSetDualOrderIso`, `KrivineOCA.sInf_toAKS_impClosed_eq_sInf_impRaw`,
    `KrivineOCA.sInf_toAKS_impRaw_eq_imp`, `KrivineOCA.sInf_toAKS_impClosed_eq_imp`,
    `KrivineOCA.funEntail_iff_toAKS_funEntail`, `KrivineOCA.toAKSFiberEquiv`,
    `KrivineOCA.toAKSIndexedMap`, `KrivineOCA.ofAKSIndexedMap`, `KrivineOCA.toAKSIndexedEquiv`,
    `KrivineOCA.isIndexedEquiv_toAKSIndexedMap`,
    `KrivineOCA.tripos_indexedEquivalent_toAKS_closedTripos`, `KrivineOCA.toAKSFullIndexedEquiv`,
    `KrivineOCA.tripos_indexedEquivalent_toAKS_tripos`.
- **Non-vacuity checks**:
  - `not_boolModel_toKrivineOCA_funEntail_bot_top`,
    `not_bool_krivineOCA_toAKS_funEntail_true_false`.

## Source correspondence

- `main.tex` (`arXiv:1410.5034v1`):
  - Section 5.4 (Definition 5.9, Theorem 5.10, lines 1733–1884):
    `AbstractKrivineStructure.closedSingletonTerm`, `AbstractKrivineStructure.qpFilterSet`,
    `AbstractKrivineStructure.toImplicativeOCA`, `AbstractKrivineStructure.toKrivineOCA`,
    `AbstractKrivineStructure.funEntail_iff_toKrivineOCA_funEntail`,
    `AbstractKrivineStructure.toKrivineOCAFiberEquiv`,
    `AbstractKrivineStructure.toKrivineOCAIndexedEquiv`,
    `AbstractKrivineStructure.closedIndexedEquivalent_toKrivineOCA`,
    `AbstractKrivineStructure.closedTripos`, `AbstractKrivineStructure.tripos`.
  - Section 5.5 (Definition 5.11, Theorem 5.12, Definition 5.13, Lemma 5.14(1)–(4), Theorem 5.15,
    lines 1886–2111): `principalFilter`, `IsPrincipalFilter`, `principalIdeal`,
    `IsPrincipalIdeal`, `KrivineOCA.aksBComb`, `KrivineOCA.aksKComb`, `KrivineOCA.aksSComb`,
    `KrivineOCA.aksCCComb`, `KrivineOCA.toAKS`,
    `KrivineOCA.toAKS_leftOrth_eq_principalIdeal`,
    `KrivineOCA.toAKS_rightOrth_eq_principalFilter`, `KrivineOCA.sInf_principalFilter`,
    `KrivineOCA.sSup_principalIdeal`,
    `KrivineOCA.mem_toAKS_closedStackSet_iff_isPrincipalFilter`,
    `KrivineOCA.toAKSClosedPrincipalFilter`, `KrivineOCA.toAKSClosedStackSetEquiv`,
    `KrivineOCA.toAKSClosedStackSetDualOrderIso`,
    `KrivineOCA.sInf_toAKS_impClosed_eq_sInf_impRaw`,
    `KrivineOCA.sInf_toAKS_impRaw_eq_imp`, `KrivineOCA.sInf_toAKS_impClosed_eq_imp`,
    `KrivineOCA.funEntail_iff_toAKS_funEntail`, `KrivineOCA.toAKSFiberEquiv`,
    `KrivineOCA.toAKSIndexedEquiv`, `KrivineOCA.tripos_indexedEquivalent_toAKS_closedTripos`,
    `KrivineOCA.toAKSFullIndexedEquiv`, `KrivineOCA.tripos_indexedEquivalent_toAKS_tripos`.
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u v w

/-! ### Section 5.4: From Abstract Krivine Structures to Krivine OCAs -/

namespace AbstractKrivineStructure

section AKSToKOCA

variable (K : AbstractKrivineStructure.{u, v})

/-- The closed stack set `{t}⊥` orthogonal to a single term `t : K.Term`. -/
def closedSingletonTerm (t : K.Term) : K.ClosedStackSet where
  carrier := K.rightOrth {t}
  biorth_eq := K.rightOrth_leftOrth_rightOrth {t}

/-- Definitional unfolding of `AbstractKrivineStructure.closedSingletonTerm`. -/
theorem closedSingletonTerm_def (t : K.Term) :
    (K.closedSingletonTerm t).carrier = K.rightOrth {t} := rfl

/-- Underlying stack set of `K.closedSingletonTerm t`. -/
@[simp, grind =]
theorem coe_closedSingletonTerm (t : K.Term) :
    ((K.closedSingletonTerm t : K.ClosedStackSet) : Set K.Stack) = K.rightOrth {t} := rfl

/-- Membership in `K.closedSingletonTerm t` holds iff `K.orth t π`. -/
@[simp, grind =]
theorem mem_closedSingletonTerm_iff {t : K.Term} {π : K.Stack} :
    π ∈ K.closedSingletonTerm t ↔ K.orth t π := by
  change π ∈ K.rightOrth {t} ↔ K.orth t π
  exact K.mem_rightOrth_singleton

/-- Inclusion characterization `P ≤ K.closedSingletonTerm t ↔ K.orthSet t P`. -/
theorem le_closedSingletonTerm_iff {P : K.ClosedStackSet} {t : K.Term} :
    P ≤ K.closedSingletonTerm t ↔ K.orthSet t P := by
  rw [RealizabilityLattice.ClosedStackSet.le_iff_subset, coe_closedSingletonTerm,
    RealizabilityLattice.subset_rightOrth_iff_subset_leftOrth, Set.singleton_subset_iff,
    RealizabilityLattice.orthSet_iff_mem_leftOrth]

/-- Every term `t` realizes `K.closedSingletonTerm t`. -/
theorem orthSet_closedSingletonTerm (t : K.Term) :
    K.orthSet t (K.closedSingletonTerm t) :=
  (K.le_closedSingletonTerm_iff).1 le_rfl

/-- Filter of closed stack sets in `(K.ClosedStackSet)ᵒᵈ` realized by at least one quasi-proof in
`K.qp`: `Φ = {P ∈ P_⊥(Π) | ∃ t ∈ QP, t ⊥ P}`. -/
def qpFilterSet : Set (K.ClosedStackSet)ᵒᵈ :=
  {P | ∃ t ∈ K.qp, K.orthSet t (OrderDual.ofDual P : K.ClosedStackSet)}

/-- Definitional unfolding of `AbstractKrivineStructure.qpFilterSet`. -/
theorem qpFilterSet_def :
    K.qpFilterSet =
      {P : (K.ClosedStackSet)ᵒᵈ |
        ∃ t ∈ K.qp, K.orthSet t (OrderDual.ofDual P : K.ClosedStackSet)} := rfl

/-- Membership characterization for `K.qpFilterSet`. -/
@[simp, grind =]
theorem mem_qpFilterSet_iff {P : (K.ClosedStackSet)ᵒᵈ} :
    P ∈ K.qpFilterSet ↔ ∃ t ∈ K.qp, K.orthSet t (OrderDual.ofDual P : K.ClosedStackSet) :=
  Iff.rfl

/-- If `t ∈ K.qp`, then `OrderDual.toDual (K.closedSingletonTerm t)` belongs to `K.qpFilterSet`. -/
theorem toDual_closedSingletonTerm_mem_qpFilterSet {t : K.Term} (ht : t ∈ K.qp) :
    OrderDual.toDual (K.closedSingletonTerm t) ∈ K.qpFilterSet :=
  ⟨t, ht, K.orthSet_closedSingletonTerm t⟩

/-- Closure of `K.qpFilterSet` under reverse-inclusion circle application. -/
theorem qpFilterSet_circClosed {P Q : (K.ClosedStackSet)ᵒᵈ}
    (hP : P ∈ K.qpFilterSet) (hQ : Q ∈ K.qpFilterSet) :
    OrderDual.toDual
      (K.circClosed (OrderDual.ofDual P : K.ClosedStackSet)
        (OrderDual.ofDual Q : K.ClosedStackSet)) ∈ K.qpFilterSet := by
  rcases hP with ⟨t, htqp, ht⟩
  rcases hQ with ⟨s, hsqp, hs⟩
  exact ⟨K.app t s, K.qp_app htqp hsqp, K.orthSet_app_circClosed ht hs⟩

/-- Closed-stack `K`-combinator inequality `(A ∘_⊥ B) ⊆ (({K}⊥ ∘_⊥ A) ∘_⊥ B)` in an AKS,
corresponding to `k a b ≤ a` in `(K.ClosedStackSet)ᵒᵈ`. -/
theorem kComb_circClosed_le (A B : K.ClosedStackSet) :
    A ≤ K.circClosed (K.circClosed (K.closedSingletonTerm K.kComb) A) B := by
  have hK : K.orthSet K.kComb (K.impRaw A (K.impRaw B A)) := K.orthSet_kComb_impRaw A B
  have hSub1 : K.impRaw A (K.impRaw B A) ⊆ K.closedSingletonTerm K.kComb := by
    rw [coe_closedSingletonTerm, RealizabilityLattice.subset_rightOrth_iff_subset_leftOrth,
      Set.singleton_subset_iff, ← RealizabilityLattice.orthSet_iff_mem_leftOrth]
    exact hK
  have hSub2 : K.impRaw B A ⊆ K.circRaw (K.closedSingletonTerm K.kComb) A :=
    K.pushSet_subset_iff.1 hSub1
  have hSub3 : K.impRaw B A ⊆ K.circClosed (K.closedSingletonTerm K.kComb) A :=
    hSub2.trans (K.circRaw_subset_circClosed _ A)
  have hLe : K.impClosed B A ≤ K.circClosed (K.closedSingletonTerm K.kComb) A :=
    K.closeStack_le_iff.2 hSub3
  exact K.half_adjunction hLe

/-- Closed-stack `S`-combinator inequality
`((A ∘_⊥ C) ∘_⊥ (B ∘_⊥ C)) ≤ ((({S}⊥ ∘_⊥ A) ∘_⊥ B) ∘_⊥ C)` in an AKS, corresponding to
`s a b c ≤ (a c)(b c)` in `(K.ClosedStackSet)ᵒᵈ`. -/
theorem sComb_circClosed_le (A B C : K.ClosedStackSet) :
    K.circClosed (K.circClosed A C) (K.circClosed B C) ≤
      K.circClosed (K.circClosed (K.circClosed (K.closedSingletonTerm K.sComb) A) B) C := by
  have hS : K.orthSet K.sComb
      (K.pushSet (K.leftOrth A)
        (K.pushSet (K.leftOrth B)
          (K.pushSet (K.leftOrth C) (K.circClosed (K.circClosed A C) (K.circClosed B C))))) := by
    rintro _ ⟨t, ht, _, ⟨s, hs, _, ⟨u, hu, π, hπ, rfl⟩, rfl⟩, rfl⟩
    have htu : K.orthSet (K.app t u) (K.circClosed A C) := K.orthSet_app_circClosed ht hu
    have hsu : K.orthSet (K.app s u) (K.circClosed B C) := K.orthSet_app_circClosed hs hu
    have htusu : K.orthSet (K.app (K.app t u) (K.app s u))
        (K.circClosed (K.circClosed A C) (K.circClosed B C)) :=
      K.orthSet_app_circClosed htu hsu
    exact K.orth_axS3 (htusu π hπ)
  have hSub0 :
      K.pushSet (K.leftOrth A)
        (K.pushSet (K.leftOrth B)
          (K.pushSet (K.leftOrth C) (K.circClosed (K.circClosed A C) (K.circClosed B C)))) ⊆
        K.closedSingletonTerm K.sComb := by
    rw [coe_closedSingletonTerm, RealizabilityLattice.subset_rightOrth_iff_subset_leftOrth,
      Set.singleton_subset_iff, ← RealizabilityLattice.orthSet_iff_mem_leftOrth]
    exact hS
  have hSub1 :
      K.pushSet (K.leftOrth B)
        (K.pushSet (K.leftOrth C) (K.circClosed (K.circClosed A C) (K.circClosed B C))) ⊆
        K.circClosed (K.closedSingletonTerm K.sComb) A :=
    (K.pushSet_subset_iff.1 hSub0).trans (K.circRaw_subset_circClosed _ A)
  have hSub2 :
      K.pushSet (K.leftOrth C) (K.circClosed (K.circClosed A C) (K.circClosed B C)) ⊆
        K.circClosed (K.circClosed (K.closedSingletonTerm K.sComb) A) B :=
    (K.pushSet_subset_iff.1 hSub1).trans (K.circRaw_subset_circClosed _ B)
  have hSub3 :
      (K.circClosed (K.circClosed A C) (K.circClosed B C) : Set K.Stack) ⊆
        K.circClosed (K.circClosed (K.circClosed (K.closedSingletonTerm K.sComb) A) B) C :=
    (K.pushSet_subset_iff.1 hSub2).trans (K.circRaw_subset_circClosed _ C)
  exact hSub3

/-- Closed-stack Peirce inequality `(((A ⇒_⊥ B) ⇒_⊥ A) ⇒_⊥ A) ≤ {cc}⊥` in an AKS,
corresponding to `c ≤ ((a → b) → a) → a` in `(K.ClosedStackSet)ᵒᵈ`. -/
theorem ccComb_impClosed_le (A B : K.ClosedStackSet) :
    K.impClosed (K.impClosed (K.impClosed A B) A) A ≤ K.closedSingletonTerm K.ccComb :=
  (K.le_closedSingletonTerm_iff).2 (K.orthSet_ccComb_impClosed A B)

/-- Implicative OCA on `(K.ClosedStackSet)ᵒᵈ` associated to an abstract Krivine structure `K` by
Streicher's construction. -/
def toImplicativeOCA : ImplicativeOCA.{v} where
  carrier := (K.ClosedStackSet)ᵒᵈ
  app P Q := OrderDual.toDual
    (K.circClosed (OrderDual.ofDual P : K.ClosedStackSet)
      (OrderDual.ofDual Q : K.ClosedStackSet))
  app_mono {_ _ _ _} hP hQ := K.circClosed_mono hP hQ
  imp P Q := OrderDual.toDual
    (K.impClosed (OrderDual.ofDual P : K.ClosedStackSet)
      (OrderDual.ofDual Q : K.ClosedStackSet))
  imp_mono {_ _ _ _} hP hQ :=
    (K.impClosed_anti_left _ hP).trans (K.impClosed_mono_right _ hQ)
  filter := K.qpFilterSet
  filter_app {_ _} hP hQ := K.qpFilterSet_circClosed hP hQ
  kComb := OrderDual.toDual (K.closedSingletonTerm K.kComb)
  sComb := OrderDual.toDual (K.closedSingletonTerm K.sComb)
  eComb := OrderDual.toDual (K.closedSingletonTerm K.adjunctor)
  kComb_mem := K.toDual_closedSingletonTerm_mem_qpFilterSet K.kComb_mem_qp
  sComb_mem := K.toDual_closedSingletonTerm_mem_qpFilterSet K.sComb_mem_qp
  eComb_mem := K.toDual_closedSingletonTerm_mem_qpFilterSet K.adjunctor_mem_qp
  kComb_app P Q := K.kComb_circClosed_le (OrderDual.ofDual P) (OrderDual.ofDual Q)
  sComb_app P Q R :=
    K.sComb_circClosed_le (OrderDual.ofDual P) (OrderDual.ofDual Q) (OrderDual.ofDual R)
  halfAdj {_ _ _} h := K.half_adjunction h
  adjunctor_le {_ _ _} h := K.impClosed_le_circClosed_adjunctor h

/-- Krivine ordered combinatory algebra `A_K` on `(K.ClosedStackSet)ᵒᵈ` associated to an abstract
Krivine structure `K`. -/
def toKrivineOCA : KrivineOCA.{v} where
  toImplicativeOCA := K.toImplicativeOCA
  cComb := OrderDual.toDual (K.closedSingletonTerm K.ccComb)
  cComb_mem := K.toDual_closedSingletonTerm_mem_qpFilterSet K.ccComb_mem_qp
  cComb_le P Q := K.ccComb_impClosed_le (OrderDual.ofDual P) (OrderDual.ofDual Q)

/-- Underlying implicative OCA of `K.toKrivineOCA`. -/
@[simp, grind =]
theorem toKrivineOCA_toImplicativeOCA :
    K.toKrivineOCA.toImplicativeOCA = K.toImplicativeOCA := rfl

/-- Carrier of `K.toImplicativeOCA`. -/
@[grind =]
theorem toImplicativeOCA_carrier :
    K.toImplicativeOCA.carrier = (K.ClosedStackSet)ᵒᵈ := rfl

/-- Carrier of `K.toKrivineOCA`. -/
@[grind =]
theorem toKrivineOCA_carrier :
    K.toKrivineOCA.carrier = (K.ClosedStackSet)ᵒᵈ := rfl

/-- Application in `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_app (P Q : (K.ClosedStackSet)ᵒᵈ) :
    K.toImplicativeOCA.app P Q =
      OrderDual.toDual
        (K.circClosed (OrderDual.ofDual P : K.ClosedStackSet)
          (OrderDual.ofDual Q : K.ClosedStackSet)) := rfl

/-- Application in `K.toKrivineOCA`. -/
theorem toKrivineOCA_app (P Q : (K.ClosedStackSet)ᵒᵈ) :
    K.toKrivineOCA.app P Q =
      OrderDual.toDual
        (K.circClosed (OrderDual.ofDual P : K.ClosedStackSet)
          (OrderDual.ofDual Q : K.ClosedStackSet)) := rfl

/-- Implication in `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_imp (P Q : (K.ClosedStackSet)ᵒᵈ) :
    K.toImplicativeOCA.imp P Q =
      OrderDual.toDual
        (K.impClosed (OrderDual.ofDual P : K.ClosedStackSet)
          (OrderDual.ofDual Q : K.ClosedStackSet)) := rfl

/-- Implication in `K.toKrivineOCA`. -/
theorem toKrivineOCA_imp (P Q : (K.ClosedStackSet)ᵒᵈ) :
    K.toKrivineOCA.imp P Q =
      OrderDual.toDual
        (K.impClosed (OrderDual.ofDual P : K.ClosedStackSet)
          (OrderDual.ofDual Q : K.ClosedStackSet)) := rfl

/-- Filter of `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_filter :
    K.toImplicativeOCA.filter = K.qpFilterSet := rfl

/-- Filter of `K.toKrivineOCA`. -/
theorem toKrivineOCA_filter :
    K.toKrivineOCA.filter = K.qpFilterSet := rfl

/-- Constant combinator `k` of `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_kComb :
    K.toImplicativeOCA.kComb = OrderDual.toDual (K.closedSingletonTerm K.kComb) := rfl

/-- Constant combinator `k` of `K.toKrivineOCA`. -/
theorem toKrivineOCA_kComb :
    K.toKrivineOCA.kComb = OrderDual.toDual (K.closedSingletonTerm K.kComb) := rfl

/-- Substitution combinator `s` of `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_sComb :
    K.toImplicativeOCA.sComb = OrderDual.toDual (K.closedSingletonTerm K.sComb) := rfl

/-- Substitution combinator `s` of `K.toKrivineOCA`. -/
theorem toKrivineOCA_sComb :
    K.toKrivineOCA.sComb = OrderDual.toDual (K.closedSingletonTerm K.sComb) := rfl

/-- Adjunctor combinator `e` of `K.toImplicativeOCA`. -/
@[simp, grind =]
theorem toImplicativeOCA_eComb :
    K.toImplicativeOCA.eComb = OrderDual.toDual (K.closedSingletonTerm K.adjunctor) := rfl

/-- Adjunctor combinator `e` of `K.toKrivineOCA`. -/
theorem toKrivineOCA_eComb :
    K.toKrivineOCA.eComb = OrderDual.toDual (K.closedSingletonTerm K.adjunctor) := rfl

/-- Peirce combinator `c` of `K.toKrivineOCA`. -/
@[simp, grind =]
theorem toKrivineOCA_cComb :
    K.toKrivineOCA.cComb = OrderDual.toDual (K.closedSingletonTerm K.ccComb) := rfl

/-- Exact coincidence of uniform entailment in `K.closedIndexedPreorder` with uniform entailment in
`K.toKrivineOCA` along `OrderDual.toDual`. -/
theorem funEntail_iff_toKrivineOCA_funEntail {I : Type w}
    (φ ψ : I → K.ClosedStackSet) :
    K.funEntail (fun i ↦ (φ i : Set K.Stack)) (fun i ↦ (ψ i : Set K.Stack)) ↔
      K.toImplicativeOCA.funEntail
        (fun i ↦ (OrderDual.toDual (φ i) : (K.ClosedStackSet)ᵒᵈ))
        (fun i ↦ (OrderDual.toDual (ψ i) : (K.ClosedStackSet)ᵒᵈ)) := by
  rw [K.funEntail_iff_impClosed]
  refine (Iff.rfl : _).trans ?_
  rw [ImplicativeOCA.funEntail_iff_exists_le_imp K.toImplicativeOCA
    (fun i ↦ (OrderDual.toDual (φ i) : (K.ClosedStackSet)ᵒᵈ))
    (fun i ↦ (OrderDual.toDual (ψ i) : (K.ClosedStackSet)ᵒᵈ))]
  constructor
  · rintro ⟨t, htqp, ht⟩
    refine ⟨OrderDual.toDual (K.closedSingletonTerm t),
      K.toDual_closedSingletonTerm_mem_qpFilterSet htqp, fun i ↦ ?_⟩
    change K.impClosed (φ i) (ψ i) ≤ K.closedSingletonTerm t
    exact (K.le_closedSingletonTerm_iff).2 (ht i)
  · rintro ⟨P, ⟨t, htqp, htP⟩, hP⟩
    refine ⟨t, htqp, fun i ↦ ?_⟩
    have hSub : (K.impClosed (φ i) (ψ i) : Set K.Stack) ⊆ (OrderDual.ofDual P : K.ClosedStackSet) :=
      hP i
    exact K.orthSet_mono hSub htP

/-- Fiberwise order isomorphism between `K.closedIndexedPreorder.fiber I` and
`K.toKrivineOCA.toFilter.indexedPreorder.fiber I` given by postcomposition with
`OrderDual.toDual`. -/
def toKrivineOCAFiberEquiv (I : Type w) :
    K.closedIndexedPreorder.{u, v, w}.fiber I ≃o
      K.toKrivineOCA.toFilter.indexedPreorder.{v, w}.fiber I where
  toFun φ i := OrderDual.toDual (φ i)
  invFun ψ i := OrderDual.ofDual (ψ i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {φ ψ} := (K.funEntail_iff_toKrivineOCA_funEntail φ ψ).symm

/-- Forward evaluation of `K.toKrivineOCAFiberEquiv I`. -/
@[simp, grind =]
theorem toKrivineOCAFiberEquiv_apply (I : Type w)
    (φ : K.closedIndexedPreorder.{u, v, w}.fiber I) :
    K.toKrivineOCAFiberEquiv I φ =
      fun i ↦ (OrderDual.toDual (φ i) : K.toKrivineOCA.toOCA.carrier) := rfl

/-- Inverse evaluation of `K.toKrivineOCAFiberEquiv I`. -/
@[simp, grind =]
theorem toKrivineOCAFiberEquiv_symm_apply (I : Type w)
    (ψ : K.toKrivineOCA.toFilter.indexedPreorder.{v, w}.fiber I) :
    (K.toKrivineOCAFiberEquiv I).symm ψ =
      fun i ↦ OrderDual.ofDual (ψ i : (K.ClosedStackSet)ᵒᵈ) := rfl

/-- Indexed monotone map from `K.closedIndexedPreorder` to
`K.toKrivineOCA.toFilter.indexedPreorder`. -/
def toKrivineOCAIndexedMap :
    IndexedMonotoneMap K.closedIndexedPreorder.{u, v, w}
      K.toKrivineOCA.toFilter.indexedPreorder.{v, w} where
  app I :=
    { toFun := K.toKrivineOCAFiberEquiv I
      monotone' := (K.toKrivineOCAFiberEquiv I).monotone }
  naturality _ _ :=
    ⟨K.toKrivineOCA.toFilter.funEntail_refl _, K.toKrivineOCA.toFilter.funEntail_refl _⟩

/-- Componentwise evaluation of `K.toKrivineOCAIndexedMap`. -/
@[simp, grind =]
theorem toKrivineOCAIndexedMap_app_apply (I : Type w)
    (φ : K.closedIndexedPreorder.{u, v, w}.fiber I) :
    K.toKrivineOCAIndexedMap.app I φ =
      fun i ↦ (OrderDual.toDual (φ i) : K.toKrivineOCA.toOCA.carrier) := rfl

/-- Inverse indexed monotone map from `K.toKrivineOCA.toFilter.indexedPreorder` to
`K.closedIndexedPreorder`. -/
def ofKrivineOCAIndexedMap :
    IndexedMonotoneMap K.toKrivineOCA.toFilter.indexedPreorder.{v, w}
      K.closedIndexedPreorder.{u, v, w} where
  app I :=
    { toFun := (K.toKrivineOCAFiberEquiv I).symm
      monotone' := (K.toKrivineOCAFiberEquiv I).symm.monotone }
  naturality _ _ := ⟨K.funEntail_refl _, K.funEntail_refl _⟩

/-- Componentwise evaluation of `K.ofKrivineOCAIndexedMap`. -/
@[simp, grind =]
theorem ofKrivineOCAIndexedMap_app_apply (I : Type w)
    (ψ : K.toKrivineOCA.toFilter.indexedPreorder.{v, w}.fiber I) :
    K.ofKrivineOCAIndexedMap.app I ψ =
      fun i ↦ OrderDual.ofDual (ψ i : (K.ClosedStackSet)ᵒᵈ) := rfl

/-- Left composition of `K.ofKrivineOCAIndexedMap` with `K.toKrivineOCAIndexedMap` is strictly the
identity on every fiber. -/
@[simp]
theorem ofKrivineOCAIndexedMap_comp_toKrivineOCAIndexedMap :
    K.ofKrivineOCAIndexedMap.{u, v, w}.comp K.toKrivineOCAIndexedMap =
      IndexedMonotoneMap.id K.closedIndexedPreorder.{u, v, w} := by
  refine IndexedMonotoneMap.ext (funext fun I ↦ ?_)
  apply OrderHom.ext
  funext φ
  rfl

/-- Right composition of `K.toKrivineOCAIndexedMap` with `K.ofKrivineOCAIndexedMap` is strictly the
identity on every fiber. -/
@[simp]
theorem toKrivineOCAIndexedMap_comp_ofKrivineOCAIndexedMap :
    K.toKrivineOCAIndexedMap.{u, v, w}.comp K.ofKrivineOCAIndexedMap =
      IndexedMonotoneMap.id K.toKrivineOCA.toFilter.indexedPreorder.{v, w} := by
  refine IndexedMonotoneMap.ext (funext fun I ↦ ?_)
  apply OrderHom.ext
  funext ψ
  rfl

/-- Bundled isomorphism (strict mutual-inverse indexed equivalence) between
`K.closedIndexedPreorder` and `K.toKrivineOCA.toFilter.indexedPreorder`. -/
def toKrivineOCAIndexedEquiv :
    IndexedEquivalence K.closedIndexedPreorder.{u, v, w}
      K.toKrivineOCA.toFilter.indexedPreorder.{v, w} where
  toFun := K.toKrivineOCAIndexedMap
  invFun := K.ofKrivineOCAIndexedMap
  left_inv := by
    rw [K.ofKrivineOCAIndexedMap_comp_toKrivineOCAIndexedMap]
  right_inv := by
    rw [K.toKrivineOCAIndexedMap_comp_ofKrivineOCAIndexedMap]

/-- Forward map of `K.toKrivineOCAIndexedEquiv`. -/
@[simp, grind =]
theorem toKrivineOCAIndexedEquiv_toFun :
    K.toKrivineOCAIndexedEquiv.{u, v, w}.toFun = K.toKrivineOCAIndexedMap := rfl

/-- Inverse map of `K.toKrivineOCAIndexedEquiv`. -/
@[simp, grind =]
theorem toKrivineOCAIndexedEquiv_invFun :
    K.toKrivineOCAIndexedEquiv.{u, v, w}.invFun = K.ofKrivineOCAIndexedMap := rfl

/-- `K.toKrivineOCAIndexedMap` is an equivalence of indexed preorders. -/
theorem isIndexedEquiv_toKrivineOCAIndexedMap :
    IsIndexedEquiv K.toKrivineOCAIndexedMap.{u, v, w} :=
  K.toKrivineOCAIndexedEquiv.isIndexedEquiv

/-- The indexed preorders `K.closedIndexedPreorder` and `K.toKrivineOCA.toFilter.indexedPreorder`
are equivalent. -/
theorem closedIndexedEquivalent_toKrivineOCA :
    IndexedEquivalent K.closedIndexedPreorder.{u, v, w}
      K.toKrivineOCA.toFilter.indexedPreorder.{v, w} :=
  ⟨K.toKrivineOCAIndexedEquiv⟩

/-- Tripos structure `P_⊥(K)` on `K.closedIndexedPreorder.{u, v, v}` induced via the isomorphism
with `K.toKrivineOCA.tripos`. -/
noncomputable def closedTripos : Tripos.{v, v} :=
  Tripos.ofIndexedEquiv K.toKrivineOCA.tripos K.toKrivineOCAIndexedEquiv.{u, v, v}

/-- Underlying indexed preorder of `K.closedTripos`. -/
@[simp, grind =]
theorem closedTripos_toIndexedPreorder :
    K.closedTripos.toIndexedPreorder = K.closedIndexedPreorder.{u, v, v} := rfl

/-- Tripos structure `P(K)` on `K.indexedPreorder.{u, v, v}` induced via `K.closedTripos` and the
biorthogonal-closure equivalence `K.closedInclusionIndexedEquiv.symm`. -/
noncomputable def tripos : Tripos.{v, v} :=
  Tripos.ofIndexedEquiv K.closedTripos K.closedInclusionIndexedEquiv.{u, v, v}.symm

/-- Underlying indexed preorder of `K.tripos`. -/
@[simp, grind =]
theorem tripos_toIndexedPreorder :
    K.tripos.toIndexedPreorder = K.indexedPreorder.{u, v, v} := rfl

end AKSToKOCA

end AbstractKrivineStructure

/-! ### Section 5.5: Principal Filters, Principal Ideals, and KOCAs to AKSs -/

section PrincipalFiltersAndIdeals

/-- Principal filter `↑d₀ = {d : D | d₀ ≤ d}` generated by an element `d₀` of a preorder `D`. -/
def principalFilter {D : Type*} [Preorder D] (d₀ : D) : Set D :=
  {d : D | d₀ ≤ d}

/-- Definitional unfolding of `principalFilter`. -/
theorem principalFilter_def {D : Type*} [Preorder D] (d₀ : D) :
    principalFilter d₀ = {d : D | d₀ ≤ d} := rfl

/-- Membership characterization for `principalFilter d₀`. -/
@[simp, grind =]
theorem mem_principalFilter_iff {D : Type*} [Preorder D] {d₀ d : D} :
    d ∈ principalFilter d₀ ↔ d₀ ≤ d := Iff.rfl

/-- Reflexivity membership `d₀ ∈ principalFilter d₀`. -/
theorem self_mem_principalFilter {D : Type*} [Preorder D] (d₀ : D) :
    d₀ ∈ principalFilter d₀ := le_rfl

/-- Subset `S ⊆ Set D` is a principal filter when `S = principalFilter d₀` for some `d₀ : D`. -/
def IsPrincipalFilter {D : Type*} [Preorder D] (S : Set D) : Prop :=
  ∃ d₀ : D, S = principalFilter d₀

/-- Definitional unfolding of `IsPrincipalFilter`. -/
theorem isPrincipalFilter_def {D : Type*} [Preorder D] (S : Set D) :
    IsPrincipalFilter S = (∃ d₀ : D, S = principalFilter d₀) := rfl

/-- Characterization of `IsPrincipalFilter`. -/
@[simp, grind =]
theorem isPrincipalFilter_iff {D : Type*} [Preorder D] {S : Set D} :
    IsPrincipalFilter S ↔ ∃ d₀ : D, S = principalFilter d₀ := Iff.rfl

/-- Principal ideal `↓d₀ = {d : D | d ≤ d₀}` generated by an element `d₀` of a preorder `D`. -/
def principalIdeal {D : Type*} [Preorder D] (d₀ : D) : Set D :=
  {d : D | d ≤ d₀}

/-- Definitional unfolding of `principalIdeal`. -/
theorem principalIdeal_def {D : Type*} [Preorder D] (d₀ : D) :
    principalIdeal d₀ = {d : D | d ≤ d₀} := rfl

/-- Membership characterization for `principalIdeal d₀`. -/
@[simp, grind =]
theorem mem_principalIdeal_iff {D : Type*} [Preorder D] {d₀ d : D} :
    d ∈ principalIdeal d₀ ↔ d ≤ d₀ := Iff.rfl

/-- Reflexivity membership `d₀ ∈ principalIdeal d₀`. -/
theorem self_mem_principalIdeal {D : Type*} [Preorder D] (d₀ : D) :
    d₀ ∈ principalIdeal d₀ := le_rfl

/-- Subset `S ⊆ Set D` is a principal ideal when `S = principalIdeal d₀` for some `d₀ : D`. -/
def IsPrincipalIdeal {D : Type*} [Preorder D] (S : Set D) : Prop :=
  ∃ d₀ : D, S = principalIdeal d₀

/-- Definitional unfolding of `IsPrincipalIdeal`. -/
theorem isPrincipalIdeal_def {D : Type*} [Preorder D] (S : Set D) :
    IsPrincipalIdeal S = (∃ d₀ : D, S = principalIdeal d₀) := rfl

/-- Characterization of `IsPrincipalIdeal`. -/
@[simp, grind =]
theorem isPrincipalIdeal_iff {D : Type*} [Preorder D] {S : Set D} :
    IsPrincipalIdeal S ↔ ∃ d₀ : D, S = principalIdeal d₀ := Iff.rfl

end PrincipalFiltersAndIdeals

namespace KrivineOCA

section KOCAToAKS

variable (A : KrivineOCA.{u})

/-- Composition combinator $\mathsf{b} := \mathsf{s} (\mathsf{k} \mathsf{s}) \mathsf{k}$ in a
`KrivineOCA`. -/
def aksBComb : A.carrier :=
  A.app (A.app A.sComb (A.app A.kComb A.sComb)) A.kComb

/-- Definitional unfolding of `KrivineOCA.aksBComb`. -/
theorem aksBComb_def :
    A.aksBComb = A.app (A.app A.sComb (A.app A.kComb A.sComb)) A.kComb := rfl

/-- `A.aksBComb` belongs to `A.filter`. -/
theorem aksBComb_mem : A.aksBComb ∈ A.filter :=
  A.filter_app (A.filter_app A.sComb_mem (A.filter_app A.kComb_mem A.sComb_mem)) A.kComb_mem

/-- Reduction inequality `(s (k s) k) a b c ≤ a (b c)` in a `KrivineOCA`. -/
theorem aksBComb_app (a b c : A.carrier) :
    A.app (A.app (A.app A.aksBComb a) b) c ≤ A.app a (A.app b c) := by
  have h1 : A.app (A.app (A.app A.aksBComb a) b) c ≤
      A.app (A.app (A.app (A.app (A.app A.kComb A.sComb) a) (A.app A.kComb a)) b) c :=
    A.app_mono_left (A.sComb_app (A.app A.kComb A.sComb) A.kComb a |> A.app_mono_left)
  have h2 : A.app (A.app (A.app (A.app A.kComb A.sComb) a) (A.app A.kComb a)) b ≤
      A.app (A.app A.sComb (A.app A.kComb a)) b :=
    A.app_mono_left (A.app_mono_left (A.kComb_app A.sComb a))
  have h3 : A.app (A.app (A.app A.sComb (A.app A.kComb a)) b) c ≤
      A.app (A.app (A.app A.kComb a) c) (A.app b c) :=
    A.sComb_app (A.app A.kComb a) b c
  have h4 : A.app (A.app (A.app A.kComb a) c) (A.app b c) ≤ A.app a (A.app b c) :=
    A.app_mono_left (A.kComb_app a c)
  exact h1.trans ((A.app_mono_left h2).trans (h3.trans h4))

/-- AKS `K`-combinator `e (b e k)` constructed from a `KrivineOCA`. -/
def aksKComb : A.carrier :=
  A.app A.eComb (A.app (A.app A.aksBComb A.eComb) A.kComb)

/-- Definitional unfolding of `KrivineOCA.aksKComb`. -/
theorem aksKComb_def :
    A.aksKComb = A.app A.eComb (A.app (A.app A.aksBComb A.eComb) A.kComb) := rfl

/-- `A.aksKComb` belongs to `A.filter`. -/
theorem aksKComb_mem : A.aksKComb ∈ A.filter :=
  A.filter_app A.eComb_mem (A.filter_app (A.filter_app A.aksBComb_mem A.eComb_mem) A.kComb_mem)

/-- AKS `S`-combinator `e (b (b e (b e)) s)` constructed from a `KrivineOCA`. -/
def aksSComb : A.carrier :=
  A.app A.eComb
    (A.app (A.app A.aksBComb (A.app (A.app A.aksBComb A.eComb) (A.app A.aksBComb A.eComb)))
      A.sComb)

/-- Definitional unfolding of `KrivineOCA.aksSComb`. -/
theorem aksSComb_def :
    A.aksSComb =
      A.app A.eComb
        (A.app (A.app A.aksBComb (A.app (A.app A.aksBComb A.eComb) (A.app A.aksBComb A.eComb)))
          A.sComb) := rfl

/-- `A.aksSComb` belongs to `A.filter`. -/
theorem aksSComb_mem : A.aksSComb ∈ A.filter :=
  A.filter_app A.eComb_mem
    (A.filter_app
      (A.filter_app A.aksBComb_mem
        (A.filter_app (A.filter_app A.aksBComb_mem A.eComb_mem)
          (A.filter_app A.aksBComb_mem A.eComb_mem)))
      A.sComb_mem)

/-- AKS `cc`-combinator `e c` constructed from a `KrivineOCA`. -/
def aksCCComb : A.carrier :=
  A.app A.eComb A.cComb

/-- Definitional unfolding of `KrivineOCA.aksCCComb`. -/
theorem aksCCComb_def : A.aksCCComb = A.app A.eComb A.cComb := rfl

/-- `A.aksCCComb` belongs to `A.filter`. -/
theorem aksCCComb_mem : A.aksCCComb ∈ A.filter :=
  A.filter_app A.eComb_mem A.cComb_mem

/-- Abstract Krivine structure `K_A` associated to a `KrivineOCA` `A`: terms and stacks are
`A.carrier`, orthogonality is `≤`, push is `A.imp`, application is `A.app`, store is
`A.toImplicativeOCA.neg`, and quasi-proofs are `A.filter`. -/
def toAKS : AbstractKrivineStructure.{u, u} where
  Term := A.carrier
  Stack := A.carrier
  pole := {p : A.carrier × A.carrier | p.1 ≤ p.2}
  push := A.imp
  app := A.app
  store := A.toImplicativeOCA.neg
  qp := A.filter
  qp_app {_ _} ht hu := A.filter_app ht hu
  kComb := A.aksKComb
  sComb := A.aksSComb
  ccComb := A.aksCCComb
  kComb_mem_qp := A.aksKComb_mem
  sComb_mem_qp := A.aksSComb_mem
  ccComb_mem_qp := A.aksCCComb_mem
  axS1 {_ _ _} h := A.halfAdj h
  axS2 {t s π} h := by
    have h1 : A.app (A.app A.kComb t) s ≤ π := (A.kComb_app t s).trans h
    have h2 : A.app A.eComb (A.app A.kComb t) ≤ A.imp s π := A.adjunctor_le h1
    have h3 : A.app (A.app (A.app A.aksBComb A.eComb) A.kComb) t ≤ A.imp s π :=
      (A.aksBComb_app A.eComb A.kComb t).trans h2
    exact A.adjunctor_le h3
  axS3 {t u v π} h := by
    have h1 : A.app (A.app (A.app A.sComb t) u) v ≤ π := (A.sComb_app t u v).trans h
    have h2 : A.app A.eComb (A.app (A.app A.sComb t) u) ≤ A.imp v π := A.adjunctor_le h1
    have h3 : A.app (A.app (A.app A.aksBComb A.eComb) (A.app A.sComb t)) u ≤ A.imp v π :=
      (A.aksBComb_app A.eComb (A.app A.sComb t) u).trans h2
    have h4 : A.app A.eComb (A.app (A.app A.aksBComb A.eComb) (A.app A.sComb t)) ≤
        A.imp u (A.imp v π) :=
      A.adjunctor_le h3
    have h5 :
        A.app (A.app (A.app A.aksBComb A.eComb) (A.app A.aksBComb A.eComb)) (A.app A.sComb t) ≤
          A.imp u (A.imp v π) :=
      (A.aksBComb_app A.eComb (A.app A.aksBComb A.eComb) (A.app A.sComb t)).trans h4
    have h6 :
        A.app
          (A.app
            (A.app A.aksBComb
              (A.app (A.app A.aksBComb A.eComb) (A.app A.aksBComb A.eComb)))
            A.sComb)
          t ≤ A.imp u (A.imp v π) :=
      (A.aksBComb_app _ A.sComb t).trans h5
    exact A.adjunctor_le h6
  axS4 {t π} h := by
    have hc : A.cComb ≤ A.imp (A.imp (A.imp π ⊥) π) π := A.cComb_le π ⊥
    have hct : A.app A.cComb t ≤
        A.app (A.imp (A.imp (A.imp π ⊥) π) π) (A.imp (A.imp π ⊥) π) :=
      A.app_mono hc h
    have hmp : A.app (A.imp (A.imp (A.imp π ⊥) π) π) (A.imp (A.imp π ⊥) π) ≤ π :=
      A.toImplicativeOCA.halfAdj_app (A.imp (A.imp π ⊥) π) π
    exact A.adjunctor_le (hct.trans hmp)
  axS5 {_ π π'} h := A.imp_mono h bot_le

/-- Term type of `A.toAKS`. -/
@[grind =] theorem toAKS_term : A.toAKS.Term = A.carrier := rfl
/-- Stack type of `A.toAKS`. -/
@[grind =] theorem toAKS_stack : A.toAKS.Stack = A.carrier := rfl

/-- Orthogonality in `A.toAKS` is the lattice order `≤` on `A.carrier`. -/
@[simp, grind =]
theorem toAKS_orth_iff {s π : A.carrier} :
    A.toAKS.orth s π ↔ s ≤ π := Iff.rfl

/-- Push in `A.toAKS` is `A.imp`. -/
@[simp, grind =]
theorem toAKS_push (s π : A.carrier) :
    A.toAKS.push s π = A.imp s π := rfl

/-- Term application in `A.toAKS` is `A.app`. -/
@[simp, grind =]
theorem toAKS_app (s t : A.carrier) :
    A.toAKS.app s t = A.app s t := rfl

/-- Store in `A.toAKS` is `A.toImplicativeOCA.neg`. -/
@[simp, grind =]
theorem toAKS_store (π : A.carrier) :
    A.toAKS.store π = A.toImplicativeOCA.neg π := rfl

/-- Quasi-proofs of `A.toAKS` coincide with `A.filter`. -/
@[simp, grind =]
theorem toAKS_qp : A.toAKS.qp = A.filter := rfl

/-- Left orthogonal in `A.toAKS` equals the principal ideal `↓(sInf U)`. -/
theorem toAKS_leftOrth_eq_principalIdeal (U : Set A.carrier) :
    A.toAKS.leftOrth U = principalIdeal (sInf U) := by
  refine Set.ext fun (a : A.carrier) ↦ ?_
  have h1 : (a : A.toAKS.Term) ∈ A.toAKS.leftOrth U ↔ ∀ π ∈ U, a ≤ π := Iff.rfl
  exact h1.trans le_sInf_iff.symm

/-- Right orthogonal in `A.toAKS` equals the principal filter `↑(sSup U)`. -/
theorem toAKS_rightOrth_eq_principalFilter (U : Set A.carrier) :
    A.toAKS.rightOrth U = principalFilter (sSup U) := by
  refine Set.ext fun (a : A.carrier) ↦ ?_
  have h1 : (a : A.toAKS.Stack) ∈ A.toAKS.rightOrth U ↔ ∀ t ∈ U, t ≤ a := Iff.rfl
  exact h1.trans sSup_le_iff.symm

/-- Infimum of the principal filter `↑a` equals `a`. -/
@[simp, grind =]
theorem sInf_principalFilter (a : A.carrier) :
    sInf (principalFilter a) = a :=
  le_antisymm (sInf_le (self_mem_principalFilter a)) (le_sInf fun _ hd ↦ hd)

/-- Supremum of the principal ideal `↓a` equals `a`. -/
@[simp, grind =]
theorem sSup_principalIdeal (a : A.carrier) :
    sSup (principalIdeal a) = a :=
  le_antisymm (sSup_le fun _ hd ↦ hd) (le_sSup (self_mem_principalIdeal a))

/-- Biorthogonal closure `(⊥P)⊥` in `A.toAKS` equals `principalFilter (sInf P)`. -/
theorem toAKS_rightOrth_leftOrth_eq_principalFilter_sInf (P : Set A.carrier) :
    A.toAKS.rightOrth (A.toAKS.leftOrth P) = principalFilter (sInf P) := by
  rw [A.toAKS_leftOrth_eq_principalIdeal, A.toAKS_rightOrth_eq_principalFilter,
    A.sSup_principalIdeal]

/-- Infimum in `A.carrier` of a closed stack set `P : A.toAKS.ClosedStackSet`. -/
noncomputable def closedStackInf (P : A.toAKS.ClosedStackSet) : A.carrier :=
  @sInf A.carrier _ P.carrier

/-- Definitional unfolding of `KrivineOCA.closedStackInf`. -/
theorem closedStackInf_def (P : A.toAKS.ClosedStackSet) :
    A.closedStackInf P = @sInf A.carrier _ P.carrier := rfl

/-- Every closed stack set `P : A.toAKS.ClosedStackSet` is the principal filter generated by
`A.closedStackInf P`. -/
theorem coe_toAKS_closedStackSet_eq_principalFilter (P : A.toAKS.ClosedStackSet) :
    (P.carrier : Set A.carrier) = principalFilter (A.closedStackInf P) := by
  let Q : Set A.carrier := P.carrier
  have h : A.toAKS.rightOrth (A.toAKS.leftOrth Q) = Q := P.biorth_eq
  exact h.symm.trans (A.toAKS_rightOrth_leftOrth_eq_principalFilter_sInf Q)

/-- A subset `P : Set A.carrier` is biorthogonally closed in `A.toAKS` if and only if `P` is a
principal filter in `A.carrier`. -/
theorem mem_toAKS_closedStackSet_iff_isPrincipalFilter (P : Set A.carrier) :
    A.toAKS.rightOrth (A.toAKS.leftOrth P) = P ↔ IsPrincipalFilter P := by
  rw [A.toAKS_rightOrth_leftOrth_eq_principalFilter_sInf]
  constructor
  · intro h
    exact ⟨sInf P, h.symm⟩
  · rintro ⟨a, rfl⟩
    rw [A.sInf_principalFilter]

/-- Principal filter `↑a` packaged as an element of `A.toAKS.ClosedStackSet`. -/
def toAKSClosedPrincipalFilter (a : A.carrier) : A.toAKS.ClosedStackSet where
  carrier := (principalFilter a : Set A.carrier)
  biorth_eq := by
    have h := A.toAKS_rightOrth_leftOrth_eq_principalFilter_sInf (principalFilter a)
    rw [A.sInf_principalFilter] at h
    exact h

/-- Underlying set of `A.toAKSClosedPrincipalFilter a`. -/
@[simp, grind =]
theorem coe_toAKSClosedPrincipalFilter (a : A.carrier) :
    (A.toAKSClosedPrincipalFilter a : Set A.toAKS.Stack) =
      (principalFilter a : Set A.carrier) := rfl

/-- Membership in `A.toAKSClosedPrincipalFilter a`. -/
@[simp, grind =]
theorem mem_toAKSClosedPrincipalFilter_iff {a d : A.carrier} :
    (d : A.toAKS.Stack) ∈ A.toAKSClosedPrincipalFilter a ↔ a ≤ d := Iff.rfl

/-- `A.closedStackInf` is left inverse to `A.toAKSClosedPrincipalFilter`. -/
@[simp, grind =]
theorem closedStackInf_toAKSClosedPrincipalFilter (a : A.carrier) :
    A.closedStackInf (A.toAKSClosedPrincipalFilter a) = a :=
  A.sInf_principalFilter a

/-- `A.toAKSClosedPrincipalFilter` is right inverse to `A.closedStackInf`. -/
@[simp, grind =]
theorem toAKSClosedPrincipalFilter_closedStackInf (P : A.toAKS.ClosedStackSet) :
    A.toAKSClosedPrincipalFilter (A.closedStackInf P) = P :=
  RealizabilityLattice.ClosedStackSet.ext (A.coe_toAKS_closedStackSet_eq_principalFilter P).symm

/-- Bijection between `A.carrier` and `A.toAKS.ClosedStackSet` given by
`f : a ↦ ↑a` and `g : P ↦ sInf P`. -/
noncomputable def toAKSClosedStackSetEquiv : A.carrier ≃ A.toAKS.ClosedStackSet where
  toFun := A.toAKSClosedPrincipalFilter
  invFun := A.closedStackInf
  left_inv := A.closedStackInf_toAKSClosedPrincipalFilter
  right_inv := A.toAKSClosedPrincipalFilter_closedStackInf

/-- Forward map of `A.toAKSClosedStackSetEquiv`. -/
@[simp, grind =]
theorem toAKSClosedStackSetEquiv_apply (a : A.carrier) :
    A.toAKSClosedStackSetEquiv a = A.toAKSClosedPrincipalFilter a := rfl

/-- Inverse map of `A.toAKSClosedStackSetEquiv`. -/
@[simp, grind =]
theorem toAKSClosedStackSetEquiv_symm_apply (P : A.toAKS.ClosedStackSet) :
    A.toAKSClosedStackSetEquiv.symm P = A.closedStackInf P := rfl

/-- Order isomorphism between `A.carrier` and `(A.toAKS.ClosedStackSet)ᵒᵈ` (reverse inclusion on
closed stack sets). -/
noncomputable def toAKSClosedStackSetDualOrderIso : A.carrier ≃o (A.toAKS.ClosedStackSet)ᵒᵈ where
  toEquiv := A.toAKSClosedStackSetEquiv.trans OrderDual.toDual
  map_rel_iff' {a b} := by
    change (principalFilter b : Set A.carrier) ⊆ (principalFilter a : Set A.carrier) ↔ a ≤ b
    exact ⟨fun h ↦ h (self_mem_principalFilter b), fun hab _ hbd ↦ hab.trans hbd⟩

/-- Forward evaluation of `A.toAKSClosedStackSetDualOrderIso`. -/
@[simp, grind =]
theorem toAKSClosedStackSetDualOrderIso_apply (a : A.carrier) :
    A.toAKSClosedStackSetDualOrderIso a = OrderDual.toDual (A.toAKSClosedPrincipalFilter a) := rfl

/-- Inverse evaluation of `A.toAKSClosedStackSetDualOrderIso`. -/
@[simp, grind =]
theorem toAKSClosedStackSetDualOrderIso_symm_apply (P : (A.toAKS.ClosedStackSet)ᵒᵈ) :
    A.toAKSClosedStackSetDualOrderIso.symm P =
      A.closedStackInf (OrderDual.ofDual P) := rfl

/-- Infimum of raw implication between principal filters: `sInf ((↑a) ⇒ (↑b)) = A.imp a b`. -/
theorem sInf_toAKS_impRaw_principalFilter (a b : A.carrier) :
    @sInf A.carrier _
      (A.toAKS.impRaw (principalFilter a : Set A.carrier) (principalFilter b : Set A.carrier)) =
      A.imp a b := by
  let Pa : Set A.toAKS.Stack := (principalFilter a : Set A.carrier)
  let Pb : Set A.toAKS.Stack := (principalFilter b : Set A.carrier)
  let S : Set A.carrier := A.toAKS.impRaw Pa Pb
  change sInf S = A.imp a b
  apply le_antisymm
  · refine sInf_le ?_
    have hMem : Set.Mem (A.toAKS.impRaw Pa Pb) (A.imp a b : A.toAKS.Stack) := by
      refine (PushRealizabilityLattice.mem_impRaw_iff A.toAKS.toPushRealizabilityLattice).2 ?_
      refine ⟨(a : A.toAKS.Term), ?_, (b : A.toAKS.Stack), self_mem_principalFilter b, rfl⟩
      have hLeft := A.toAKS_leftOrth_eq_principalIdeal (principalFilter a)
      rw [A.sInf_principalFilter] at hLeft
      have ha : a ∈ principalIdeal a := self_mem_principalIdeal a
      exact Set.ext_iff.1 hLeft.symm a |>.1 ha
    exact hMem
  · refine le_sInf ?_
    intro σ hσ
    have hσ' : Set.Mem (A.toAKS.impRaw Pa Pb) (σ : A.toAKS.Stack) := hσ
    rcases (PushRealizabilityLattice.mem_impRaw_iff A.toAKS.toPushRealizabilityLattice).1 hσ' with
      ⟨c, hc, d, hd, rfl⟩
    have hLeft := A.toAKS_leftOrth_eq_principalIdeal (principalFilter a)
    rw [A.sInf_principalFilter] at hLeft
    have hc' : (c : A.carrier) ∈ principalIdeal a := Set.ext_iff.1 hLeft c |>.1 hc
    exact A.imp_mono (mem_principalIdeal_iff.1 hc') (mem_principalFilter_iff.1 hd)

/-- For closed stack sets `P, Q : A.toAKS.ClosedStackSet`, the infimum of `P ⇒_⊥ Q` equals the
infimum of `P ⇒ Q`. -/
theorem sInf_toAKS_impClosed_eq_sInf_impRaw (P Q : A.toAKS.ClosedStackSet) :
    A.closedStackInf (A.toAKS.impClosed P Q) =
      @sInf A.carrier _ (A.toAKS.impRaw P Q) := by
  let R : Set A.carrier := A.toAKS.impRaw P Q
  have h := A.toAKS_rightOrth_leftOrth_eq_principalFilter_sInf R
  have hEq :
      (A.toAKS.rightOrth (A.toAKS.leftOrth R) : Set A.carrier) = principalFilter (sInf R) := h
  change @sInf A.carrier _ (A.toAKS.rightOrth (A.toAKS.leftOrth R)) = sInf R
  rw [hEq, A.sInf_principalFilter]

/-- For closed stack sets `P, Q : A.toAKS.ClosedStackSet`, `sInf (P ⇒ Q) = A.imp (sInf P) (sInf Q)`.
-/
theorem sInf_toAKS_impRaw_eq_imp (P Q : A.toAKS.ClosedStackSet) :
    @sInf A.carrier _ (A.toAKS.impRaw P Q) =
      A.imp (A.closedStackInf P) (A.closedStackInf Q) := by
  have hP : (P : Set A.toAKS.Stack) = (principalFilter (A.closedStackInf P) : Set A.carrier) :=
    A.coe_toAKS_closedStackSet_eq_principalFilter P
  have hQ : (Q : Set A.toAKS.Stack) = (principalFilter (A.closedStackInf Q) : Set A.carrier) :=
    A.coe_toAKS_closedStackSet_eq_principalFilter Q
  rw [hP, hQ]
  exact A.sInf_toAKS_impRaw_principalFilter (A.closedStackInf P) (A.closedStackInf Q)

/-- Closed implication infimum identity: for `P, Q : A.toAKS.ClosedStackSet`,
`sInf (P ⇒_⊥ Q) = A.imp (sInf P) (sInf Q)`. -/
theorem sInf_toAKS_impClosed_eq_imp (P Q : A.toAKS.ClosedStackSet) :
    A.closedStackInf (A.toAKS.impClosed P Q) =
      A.imp (A.closedStackInf P) (A.closedStackInf Q) :=
  (A.sInf_toAKS_impClosed_eq_sInf_impRaw P Q).trans (A.sInf_toAKS_impRaw_eq_imp P Q)

/-- Uniform entailment in `A` coincides with uniform entailment in `A.toAKS` along
`A.toAKSClosedPrincipalFilter`. -/
theorem funEntail_iff_toAKS_funEntail {I : Type w} (φ ψ : I → A.carrier) :
    A.toImplicativeOCA.funEntail φ ψ ↔
      A.toAKS.funEntail
        (fun i ↦ (A.toAKSClosedPrincipalFilter (φ i) : Set A.toAKS.Stack))
        (fun i ↦ (A.toAKSClosedPrincipalFilter (ψ i) : Set A.toAKS.Stack)) := by
  rw [ImplicativeOCA.funEntail_iff_exists_le_imp, AbstractKrivineStructure.funEntail_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  let R : Set A.carrier :=
    A.toAKS.impRaw (principalFilter (φ i) : Set A.carrier) (principalFilter (ψ i) : Set A.carrier)
  have hOrth :
      A.toAKS.orthSet (a : A.toAKS.Term)
        (A.toAKS.impRaw (A.toAKSClosedPrincipalFilter (φ i) : Set A.toAKS.Stack)
          (A.toAKSClosedPrincipalFilter (ψ i) : Set A.toAKS.Stack)) ↔
        Set.Mem (A.toAKS.leftOrth R) (a : A.toAKS.Term) :=
    RealizabilityLattice.orthSet_iff_mem_leftOrth A.toAKS.toRealizabilityLattice
  have hLeft : A.toAKS.leftOrth R = principalIdeal (sInf R) :=
    A.toAKS_leftOrth_eq_principalIdeal R
  have hInf : sInf R = A.imp (φ i) (ψ i) :=
    A.sInf_toAKS_impRaw_principalFilter (φ i) (ψ i)
  have hMem : Set.Mem (A.toAKS.leftOrth R) (a : A.toAKS.Term) ↔ a ≤ A.imp (φ i) (ψ i) := by
    refine (Set.ext_iff.1 hLeft a).trans ?_
    rw [hInf]
    exact @mem_principalIdeal_iff A.carrier _ _ _
  exact (hOrth.trans hMem).symm

/-- Fiberwise order isomorphism between `A.toFilter.indexedPreorder.fiber I` and
`A.toAKS.closedIndexedPreorder.fiber I` induced by postcomposition with
`A.toAKSClosedStackSetEquiv`. -/
noncomputable def toAKSFiberEquiv (I : Type w) :
    A.toFilter.indexedPreorder.{u, w}.fiber I ≃o
      A.toAKS.closedIndexedPreorder.{u, u, w}.fiber I where
  toFun φ i := A.toAKSClosedStackSetEquiv (φ i)
  invFun ψ i := A.toAKSClosedStackSetEquiv.symm (ψ i)
  left_inv φ := funext fun i ↦ A.toAKSClosedStackSetEquiv.left_inv (φ i)
  right_inv ψ := funext fun i ↦ A.toAKSClosedStackSetEquiv.right_inv (ψ i)
  map_rel_iff' {φ ψ} := (A.funEntail_iff_toAKS_funEntail φ ψ).symm

/-- Forward evaluation of `A.toAKSFiberEquiv I`. -/
@[simp, grind =]
theorem toAKSFiberEquiv_apply (I : Type w) (φ : A.toFilter.indexedPreorder.{u, w}.fiber I) :
    A.toAKSFiberEquiv I φ = fun i ↦ A.toAKSClosedPrincipalFilter (φ i) := rfl

/-- Inverse evaluation of `A.toAKSFiberEquiv I`. -/
@[simp, grind =]
theorem toAKSFiberEquiv_symm_apply (I : Type w)
    (ψ : A.toAKS.closedIndexedPreorder.{u, u, w}.fiber I) :
    (A.toAKSFiberEquiv I).symm ψ =
      fun i ↦ (A.closedStackInf (ψ i) : A.toOCA.carrier) := rfl

/-- Indexed monotone map from `A.toFilter.indexedPreorder` to `A.toAKS.closedIndexedPreorder`. -/
noncomputable def toAKSIndexedMap :
    IndexedMonotoneMap A.toFilter.indexedPreorder.{u, w}
      A.toAKS.closedIndexedPreorder.{u, u, w} where
  app I :=
    { toFun := A.toAKSFiberEquiv I
      monotone' := (A.toAKSFiberEquiv I).monotone }
  naturality _ _ := ⟨A.toAKS.funEntail_refl _, A.toAKS.funEntail_refl _⟩

/-- Componentwise evaluation of `A.toAKSIndexedMap`. -/
@[simp, grind =]
theorem toAKSIndexedMap_app_apply (I : Type w)
    (φ : A.toFilter.indexedPreorder.{u, w}.fiber I) :
    A.toAKSIndexedMap.app I φ = fun i ↦ A.toAKSClosedPrincipalFilter (φ i) := rfl

/-- Inverse indexed monotone map from `A.toAKS.closedIndexedPreorder` to
`A.toFilter.indexedPreorder`. -/
noncomputable def ofAKSIndexedMap :
    IndexedMonotoneMap A.toAKS.closedIndexedPreorder.{u, u, w}
      A.toFilter.indexedPreorder.{u, w} where
  app I :=
    { toFun := (A.toAKSFiberEquiv I).symm
      monotone' := (A.toAKSFiberEquiv I).symm.monotone }
  naturality _ _ := ⟨A.toFilter.funEntail_refl _, A.toFilter.funEntail_refl _⟩

/-- Componentwise evaluation of `A.ofAKSIndexedMap`. -/
@[simp, grind =]
theorem ofAKSIndexedMap_app_apply (I : Type w)
    (ψ : A.toAKS.closedIndexedPreorder.{u, u, w}.fiber I) :
    A.ofAKSIndexedMap.app I ψ =
      fun i ↦ (A.closedStackInf (ψ i) : A.toOCA.carrier) := rfl

/-- Left composition of `A.ofAKSIndexedMap` with `A.toAKSIndexedMap` is strictly the identity. -/
@[simp]
theorem ofAKSIndexedMap_comp_toAKSIndexedMap :
    A.ofAKSIndexedMap.{u, w}.comp A.toAKSIndexedMap =
      IndexedMonotoneMap.id A.toFilter.indexedPreorder.{u, w} := by
  refine IndexedMonotoneMap.ext (funext fun I ↦ ?_)
  apply OrderHom.ext
  funext φ
  exact (A.toAKSFiberEquiv I).left_inv φ

/-- Right composition of `A.toAKSIndexedMap` with `A.ofAKSIndexedMap` is strictly the identity. -/
@[simp]
theorem toAKSIndexedMap_comp_ofAKSIndexedMap :
    A.toAKSIndexedMap.{u, w}.comp A.ofAKSIndexedMap =
      IndexedMonotoneMap.id A.toAKS.closedIndexedPreorder.{u, u, w} := by
  refine IndexedMonotoneMap.ext (funext fun I ↦ ?_)
  apply OrderHom.ext
  funext ψ
  exact (A.toAKSFiberEquiv I).right_inv ψ

/-- Bundled equivalence of indexed preorders between `A.toFilter.indexedPreorder` and
`A.toAKS.closedIndexedPreorder`. -/
noncomputable def toAKSIndexedEquiv :
    IndexedEquivalence A.toFilter.indexedPreorder.{u, w}
      A.toAKS.closedIndexedPreorder.{u, u, w} where
  toFun := A.toAKSIndexedMap
  invFun := A.ofAKSIndexedMap
  left_inv := by rw [A.ofAKSIndexedMap_comp_toAKSIndexedMap]
  right_inv := by rw [A.toAKSIndexedMap_comp_ofAKSIndexedMap]

/-- Forward map of `A.toAKSIndexedEquiv`. -/
@[simp, grind =]
theorem toAKSIndexedEquiv_toFun :
    A.toAKSIndexedEquiv.{u, w}.toFun = A.toAKSIndexedMap := rfl

/-- Inverse map of `A.toAKSIndexedEquiv`. -/
@[simp, grind =]
theorem toAKSIndexedEquiv_invFun :
    A.toAKSIndexedEquiv.{u, w}.invFun = A.ofAKSIndexedMap := rfl

/-- `A.toAKSIndexedMap` is an equivalence of indexed preorders. -/
theorem isIndexedEquiv_toAKSIndexedMap :
    IsIndexedEquiv A.toAKSIndexedMap.{u, w} :=
  A.toAKSIndexedEquiv.isIndexedEquiv

/-- The associated triposes `A.tripos` (`P(A)`) and `A.toAKS.closedTripos` (`P_⊥(K_A)`) have
equivalent underlying indexed preorders. -/
theorem tripos_indexedEquivalent_toAKS_closedTripos :
    IndexedEquivalent A.tripos.toIndexedPreorder A.toAKS.closedTripos.toIndexedPreorder :=
  ⟨A.toAKSIndexedEquiv.{u, u}⟩

/-- Composed equivalence of indexed preorders between `A.toFilter.indexedPreorder` (`P(A)`) and
`A.toAKS.indexedPreorder` (`P(K_A)`). -/
noncomputable def toAKSFullIndexedEquiv :
    IndexedEquivalence A.toFilter.indexedPreorder.{u, w}
      A.toAKS.indexedPreorder.{u, u, w} :=
  A.toAKSIndexedEquiv.trans A.toAKS.closedInclusionIndexedEquiv

/-- The associated triposes `A.tripos` (`P(A)`) and `A.toAKS.tripos` (`P(K_A)`) have equivalent
underlying indexed preorders. -/
theorem tripos_indexedEquivalent_toAKS_tripos :
    IndexedEquivalent A.tripos.toIndexedPreorder A.toAKS.tripos.toIndexedPreorder :=
  ⟨A.toAKSFullIndexedEquiv.{u, u}⟩

end KOCAToAKS

end KrivineOCA

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity of `AbstractKrivineStructure.toKrivineOCA` on `boolModel`: in the dual closed-stack
algebra `boolModel.toKrivineOCA`, truth (`OrderDual.toDual ⊥`) does not entail falsity
(`OrderDual.toDual ⊤`). -/
theorem not_boolModel_toKrivineOCA_funEntail_bot_top :
    ¬ AbstractKrivineStructure.boolModel.toImplicativeOCA.funEntail
      (fun _ : Unit ↦
        (OrderDual.toDual (⊥ : AbstractKrivineStructure.boolModel.ClosedStackSet) :
          AbstractKrivineStructure.boolModel.toImplicativeOCA.carrier))
      (fun _ : Unit ↦
        (OrderDual.toDual (⊤ : AbstractKrivineStructure.boolModel.ClosedStackSet) :
          AbstractKrivineStructure.boolModel.toImplicativeOCA.carrier)) :=
  fun h ↦
    AbstractKrivineStructure.not_boolModel_closedIndexedPreorder_le_bot_top (I := Unit)
      ((AbstractKrivineStructure.boolModel.funEntail_iff_toKrivineOCA_funEntail _ _).2 h)

/-- Non-vacuity of `KrivineOCA.toAKS` on `KrivineOCA.ofCompleteBooleanAlgebra Bool`: the principal
filter of `true` does not entail the principal filter of `false` in `toAKS`. -/
theorem not_bool_krivineOCA_toAKS_funEntail_true_false :
    ¬ (KrivineOCA.ofCompleteBooleanAlgebra Bool).toAKS.funEntail
      (fun _ : Unit ↦
        ((KrivineOCA.ofCompleteBooleanAlgebra Bool).toAKSClosedPrincipalFilter true :
          Set (KrivineOCA.ofCompleteBooleanAlgebra Bool).toAKS.Stack))
      (fun _ : Unit ↦
        ((KrivineOCA.ofCompleteBooleanAlgebra Bool).toAKSClosedPrincipalFilter false :
          Set (KrivineOCA.ofCompleteBooleanAlgebra Bool).toAKS.Stack)) :=
  fun h ↦
    not_bool_krivineOCA_funEntail_true_false
      (((KrivineOCA.ofCompleteBooleanAlgebra Bool).funEntail_iff_toAKS_funEntail _ _).2 h)

end NonVacuity

end Papers.arxiv_1410_5034
