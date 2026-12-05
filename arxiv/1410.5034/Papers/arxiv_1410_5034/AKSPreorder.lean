module

public import Papers.arxiv_1410_5034.RealizabilityLattice
public import Papers.arxiv_1410_5034.Tripos

/-!
# Hilbert Calculus, Entailment Preorders, and Indexed Preorders for Abstract Krivine Structures

This module formalizes the Hilbert-style classical implicational calculus interpretation
(Section 2.3 Remark), the entailment preorder on stack sets and closed stack sets (Section 4.2),
and the indexed entailment preorders associated to an abstract Krivine structure (Section 5.1) from
Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and Alexandre Miquel,
*Ordered combinatory algebras and realizability* (`main.tex`,
`arXiv:1410.5034v1`).

## Main declarations

- **Hilbert-style classical implicational calculus**: `HilbertPropForm`,
  `HilbertPropForm.evalStack`, `HilbertPropForm.evalClosedStack`, `HilbertDeriv`,
  `HilbertDeriv.evalTerm`, `HilbertDeriv.evalTerm_mem_qp`, `HilbertDeriv.orthSet_evalStack`,
  `HilbertDeriv.evalClosedTerm`, `HilbertDeriv.evalClosedTerm_mem_qp`,
  `HilbertDeriv.orthSet_evalClosedStack`, `exists_aks_not_orthSet_evalTerm_evalClosedStack`.
- **AKS entailment preorders and equivalence**: `AbstractKrivineStructure.entail`,
  `AbstractKrivineStructure.entail_iff_impClosed`, `AbstractKrivineStructure.entail_refl`,
  `AbstractKrivineStructure.entail_trans`, `AbstractKrivineStructure.entailPreorder`,
  `AbstractKrivineStructure.closedEntailPreorder`,
  `AbstractKrivineStructure.closedInclusionOrderHom`,
  `AbstractKrivineStructure.closeStackOrderHom`,
  `AbstractKrivineStructure.isPreorderEquiv_closedInclusion`,
  `AbstractKrivineStructure.closedInclusionEquiv`.
- **Indexed preorders associated to an AKS**: `AbstractKrivineStructure.funEntail`,
  `AbstractKrivineStructure.funEntail_iff_impClosed`, `AbstractKrivineStructure.funEntail_refl`,
  `AbstractKrivineStructure.funEntail_trans`, `AbstractKrivineStructure.funEntail_comp`,
  `AbstractKrivineStructure.indexedPreorder`, `AbstractKrivineStructure.closedIndexedPreorder`,
  `AbstractKrivineStructure.closedInclusionIndexedMap`,
  `AbstractKrivineStructure.closeStackIndexedMap`,
  `AbstractKrivineStructure.isIndexedEquiv_closedInclusionIndexedMap`,
  `AbstractKrivineStructure.closedInclusionIndexedEquiv`.
- **Non-vacuity on `boolModel`**: `AbstractKrivineStructure.boolModel_entail_univ_empty`,
  `AbstractKrivineStructure.not_boolModel_entail_empty_univ`,
  `AbstractKrivineStructure.not_boolModel_closedEntail_bot_top`,
  `AbstractKrivineStructure.not_boolModel_indexedPreorder_le_bot_top`,
  `AbstractKrivineStructure.not_boolModel_closedIndexedPreorder_le_bot_top`.

## Source correspondence

- `main.tex` (`arXiv:1410.5034v1`):
  - Section 2.3, Remark 2.11 (lines 744–763): `HilbertPropForm`, `HilbertPropForm.evalStack`,
    `HilbertDeriv`, `HilbertDeriv.evalTerm`, `HilbertDeriv.evalTerm_mem_qp`,
    `HilbertDeriv.orthSet_evalStack`.
  - Section 4.2 (Definition 4.9 / equation `(4.1)`, Remark 4.10, Lemma 4.11, Lemma 4.12,
    lines 1230–1281): `AbstractKrivineStructure.entail`,
    `AbstractKrivineStructure.entail_iff_impClosed`, `AbstractKrivineStructure.entail_refl`,
    `AbstractKrivineStructure.entail_trans`, `AbstractKrivineStructure.entailPreorder`,
    `AbstractKrivineStructure.closedEntailPreorder`,
    `AbstractKrivineStructure.closedInclusionOrderHom`,
    `AbstractKrivineStructure.isPreorderEquiv_closedInclusion`,
    `AbstractKrivineStructure.closedInclusionEquiv`.
  - Section 5.1 (Definition 5.1 / equation `(5.1)`, Remark 5.2, Lemma 5.3, Definition 5.4, and
    Lemma 5.5, lines 1542–1610): `AbstractKrivineStructure.funEntail`,
    `AbstractKrivineStructure.funEntail_iff_impClosed`,
    `AbstractKrivineStructure.funEntail_refl`, `AbstractKrivineStructure.funEntail_trans`,
    `AbstractKrivineStructure.funEntail_comp`, `AbstractKrivineStructure.indexedPreorder`,
    `AbstractKrivineStructure.closedIndexedPreorder`,
    `AbstractKrivineStructure.closedInclusionIndexedMap`,
    `AbstractKrivineStructure.isIndexedEquiv_closedInclusionIndexedMap`,
    `AbstractKrivineStructure.closedInclusionIndexedEquiv`.

## Formalization notes

In Section 2.3, Remark 2.11, the informal statement that $\varphi[P_1,\dots,P_n] \subseteq \Pi$
"contains a quasi-proof" means that the evaluated quasi-proof term realizes
$\varphi[P_1,\dots,P_n]$, i.e. belongs to ${}^\perp(\varphi[P_1,\dots,P_n])$, formalized via
`K.orthSet (d.evalTerm K) (φ.evalStack K P)`.
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u v w w'

section HilbertCalculus

/-- Formulas of the classical implicational propositional calculus over a type `α` of variables. -/
inductive HilbertPropForm (α : Type*)
  /-- A propositional variable. -/
  | var : α → HilbertPropForm α
  /-- An implicational formula `φ → ψ`. -/
  | imp : HilbertPropForm α → HilbertPropForm α → HilbertPropForm α

namespace HilbertPropForm

/-- Evaluate a propositional formula in an abstract Krivine structure `K` using raw implication
`K.impRaw` and variable assignment `P : α → Set K.Stack`. -/
def evalStack {α : Type*} (K : AbstractKrivineStructure.{u, v}) (P : α → Set K.Stack) :
    HilbertPropForm α → Set K.Stack
  | .var a => P a
  | .imp φ ψ => K.impRaw (evalStack K P φ) (evalStack K P ψ)

/-- Definitional unfolding of `HilbertPropForm.evalStack`. -/
theorem evalStack_def {α : Type*} (K : AbstractKrivineStructure.{u, v}) (P : α → Set K.Stack)
    (φ : HilbertPropForm α) :
    φ.evalStack K P = match φ with
      | .var a => P a
      | .imp ψ χ => K.impRaw (ψ.evalStack K P) (χ.evalStack K P) := by
  cases φ <;> rfl

@[simp, grind =]
theorem evalStack_var {α : Type*} (K : AbstractKrivineStructure.{u, v}) (P : α → Set K.Stack)
    (a : α) : (var a).evalStack K P = P a := rfl

@[simp, grind =]
theorem evalStack_imp {α : Type*} (K : AbstractKrivineStructure.{u, v}) (P : α → Set K.Stack)
    (φ ψ : HilbertPropForm α) :
    (imp φ ψ).evalStack K P = K.impRaw (φ.evalStack K P) (ψ.evalStack K P) := rfl

/-- Evaluate a propositional formula in an abstract Krivine structure `K` using closed implication
`K.impClosed` and variable assignment `P : α → K.ClosedStackSet`. -/
def evalClosedStack {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (P : α → K.ClosedStackSet) : HilbertPropForm α → K.ClosedStackSet
  | .var a => P a
  | .imp φ ψ => K.impClosed (evalClosedStack K P φ) (evalClosedStack K P ψ)

/-- Definitional unfolding of `HilbertPropForm.evalClosedStack`. -/
theorem evalClosedStack_def {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (P : α → K.ClosedStackSet) (φ : HilbertPropForm α) :
    φ.evalClosedStack K P = match φ with
      | .var a => P a
      | .imp ψ χ => K.impClosed (ψ.evalClosedStack K P) (χ.evalClosedStack K P) := by
  cases φ <;> rfl

@[simp, grind =]
theorem evalClosedStack_var {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (P : α → K.ClosedStackSet) (a : α) : (var a).evalClosedStack K P = P a := rfl

@[simp, grind =]
theorem evalClosedStack_imp {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (P : α → K.ClosedStackSet) (φ ψ : HilbertPropForm α) :
    (imp φ ψ).evalClosedStack K P =
      K.impClosed (φ.evalClosedStack K P) (ψ.evalClosedStack K P) := rfl

end HilbertPropForm

/-- Derivations in the Hilbert-style classical implicational calculus with axioms `K`, `S`, Peirce's
law, and modus ponens. -/
inductive HilbertDeriv {α : Type*} : HilbertPropForm α → Type _
  /-- Axiom schema `K`: `φ → (ψ → φ)`. -/
  | axK (φ ψ : HilbertPropForm α) : HilbertDeriv (.imp φ (.imp ψ φ))
  /-- Axiom schema `S`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axS (φ ψ χ : HilbertPropForm α) :
      HilbertDeriv (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Peirce's law: `((φ → ψ) → φ) → φ`. -/
  | axPeirce (φ ψ : HilbertPropForm α) : HilbertDeriv (.imp (.imp (.imp φ ψ) φ) φ)
  /-- Modus ponens: from `φ → ψ` and `φ`, derive `ψ`. -/
  | mp {φ ψ : HilbertPropForm α} : HilbertDeriv (.imp φ ψ) → HilbertDeriv φ → HilbertDeriv ψ

namespace HilbertDeriv

/-- Evaluate a Hilbert derivation `d` to a proof term in an abstract Krivine structure `K`,
sending `axK ↦ K.kComb`, `axS ↦ K.sComb`, `axPeirce ↦ K.ccComb`, and `mp ↦ K.app`. -/
def evalTerm {α : Type*} (K : AbstractKrivineStructure.{u, v}) :
    {φ : HilbertPropForm α} → HilbertDeriv φ → K.Term
  | _, .axK _ _ => K.kComb
  | _, .axS _ _ _ => K.sComb
  | _, .axPeirce _ _ => K.ccComb
  | _, .mp d₁ d₂ => K.app (evalTerm K d₁) (evalTerm K d₂)

@[simp, grind =]
theorem evalTerm_axK {α : Type*} (K : AbstractKrivineStructure.{u, v}) (φ ψ : HilbertPropForm α) :
    (axK φ ψ).evalTerm K = K.kComb := rfl

@[simp, grind =]
theorem evalTerm_axS {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (φ ψ χ : HilbertPropForm α) : (axS φ ψ χ).evalTerm K = K.sComb := rfl

@[simp, grind =]
theorem evalTerm_axPeirce {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (φ ψ : HilbertPropForm α) : (axPeirce φ ψ).evalTerm K = K.ccComb := rfl

@[simp, grind =]
theorem evalTerm_mp {α : Type*} (K : AbstractKrivineStructure.{u, v}) {φ ψ : HilbertPropForm α}
    (d₁ : HilbertDeriv (.imp φ ψ)) (d₂ : HilbertDeriv φ) :
    (mp d₁ d₂).evalTerm K = K.app (d₁.evalTerm K) (d₂.evalTerm K) := rfl

/-- The term obtained by evaluating any Hilbert derivation belongs to the quasi-proofs `K.qp`. -/
theorem evalTerm_mem_qp {α : Type*} (K : AbstractKrivineStructure.{u, v}) {φ : HilbertPropForm α}
    (d : HilbertDeriv φ) : d.evalTerm K ∈ K.qp := by
  induction d with
  | axK _ _ => exact K.kComb_mem_qp
  | axS _ _ _ => exact K.sComb_mem_qp
  | axPeirce _ _ => exact K.ccComb_mem_qp
  | mp _ _ ih₁ ih₂ => exact K.qp_app ih₁ ih₂

/-- Every Hilbert derivation `d` of `φ` evaluates to a term realizing `φ.evalStack K P` under raw
implication `K.impRaw`. -/
theorem orthSet_evalStack {α : Type*} (K : AbstractKrivineStructure.{u, v}) (P : α → Set K.Stack)
    {φ : HilbertPropForm α} (d : HilbertDeriv φ) :
    K.orthSet (d.evalTerm K) (φ.evalStack K P) := by
  induction d with
  | axK φ ψ => exact K.orthSet_kComb_impRaw (φ.evalStack K P) (ψ.evalStack K P)
  | axS φ ψ χ =>
    exact K.orthSet_sComb_impRaw (φ.evalStack K P) (ψ.evalStack K P) (χ.evalStack K P)
  | axPeirce φ ψ => exact K.orthSet_ccComb_impRaw (φ.evalStack K P) (ψ.evalStack K P)
  | mp _ _ ih₁ ih₂ => exact K.orthSet_app_of_orthSet_impRaw ih₁ ih₂

/-- Evaluate a Hilbert derivation `d` to a proof term realizing the closed-implication semantics
`K.impClosed`, inserting the `Sη`-combinator `K.eComb` and `K.adjunctor` on `axK` and `axS`. -/
def evalClosedTerm {α : Type*} (K : AbstractKrivineStructure.{u, v}) :
    {φ : HilbertPropForm α} → HilbertDeriv φ → K.Term
  | _, .axK _ _ => K.app K.eComb K.kComb
  | _, .axS _ _ _ => K.app (K.app K.bComb K.adjunctor) K.sComb
  | _, .axPeirce _ _ => K.ccComb
  | _, .mp d₁ d₂ => K.app (evalClosedTerm K d₁) (evalClosedTerm K d₂)

@[simp, grind =]
theorem evalClosedTerm_axK {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (φ ψ : HilbertPropForm α) : (axK φ ψ).evalClosedTerm K = K.app K.eComb K.kComb := rfl

@[simp, grind =]
theorem evalClosedTerm_axS {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (φ ψ χ : HilbertPropForm α) :
    (axS φ ψ χ).evalClosedTerm K = K.app (K.app K.bComb K.adjunctor) K.sComb := rfl

@[simp, grind =]
theorem evalClosedTerm_axPeirce {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (φ ψ : HilbertPropForm α) : (axPeirce φ ψ).evalClosedTerm K = K.ccComb := rfl

@[simp, grind =]
theorem evalClosedTerm_mp {α : Type*} (K : AbstractKrivineStructure.{u, v})
    {φ ψ : HilbertPropForm α} (d₁ : HilbertDeriv (.imp φ ψ)) (d₂ : HilbertDeriv φ) :
    (mp d₁ d₂).evalClosedTerm K = K.app (d₁.evalClosedTerm K) (d₂.evalClosedTerm K) := rfl

/-- The closed-semantics evaluated term of any Hilbert derivation belongs to `K.qp`. -/
theorem evalClosedTerm_mem_qp {α : Type*} (K : AbstractKrivineStructure.{u, v})
    {φ : HilbertPropForm α} (d : HilbertDeriv φ) : d.evalClosedTerm K ∈ K.qp := by
  induction d with
  | axK _ _ => exact K.qp_app K.eComb_mem_qp K.kComb_mem_qp
  | axS _ _ _ => exact K.qp_app (K.qp_app K.bComb_mem_qp K.adjunctor_mem_qp) K.sComb_mem_qp
  | axPeirce _ _ => exact K.ccComb_mem_qp
  | mp _ _ ih₁ ih₂ => exact K.qp_app ih₁ ih₂

/-- Every Hilbert derivation `d` of `φ` evaluates via `evalClosedTerm` to a term realizing
`φ.evalClosedStack K P` under closed implication `K.impClosed`. -/
theorem orthSet_evalClosedStack {α : Type*} (K : AbstractKrivineStructure.{u, v})
    (P : α → K.ClosedStackSet) {φ : HilbertPropForm α} (d : HilbertDeriv φ) :
    K.orthSet (d.evalClosedTerm K) (φ.evalClosedStack K P) := by
  induction d with
  | axK φ ψ =>
    rw [HilbertPropForm.evalClosedStack_imp, HilbertPropForm.evalClosedStack_imp,
      RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]
    rintro _ ⟨t, ht, π, hπ, rfl⟩
    refine K.orth_eComb_app_push ?_
    have hkt : K.orthSet (K.app K.kComb t)
        (K.impRaw (ψ.evalClosedStack K P) (φ.evalClosedStack K P)) := by
      rintro _ ⟨u, _, σ, hσ, rfl⟩
      exact K.orth_axS1 (K.orth_axS2 u (ht σ hσ))
    rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, ← K.leftOrth_impClosed] at hkt
    exact hkt π hπ
  | axS φ ψ χ =>
    simp only [HilbertPropForm.evalClosedStack_imp, RealizabilityLattice.orthSet_iff_mem_leftOrth,
      K.leftOrth_impClosed]
    rintro _ ⟨t, ht, σ, hσ, rfl⟩
    refine K.orth_axS1 (K.orth_axS1 (K.orth_bComb_push ?_))
    rw [K.adjunctor_def]
    refine K.orth_eComb_app_push ?_
    have hEt : K.orthSet (K.app K.eComb (K.app K.sComb t))
        (K.impClosed (K.impClosed (φ.evalClosedStack K P) (ψ.evalClosedStack K P))
          (K.impClosed (φ.evalClosedStack K P) (χ.evalClosedStack K P))) := by
      rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]
      rintro _ ⟨u, hu, τ, hτ, rfl⟩
      refine K.orth_eComb_app_push ?_
      have hstu : K.orthSet (K.app (K.app K.sComb t) u)
          (K.impClosed (φ.evalClosedStack K P) (χ.evalClosedStack K P)) := by
        rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]
        rintro _ ⟨v, hv, π, hπ, rfl⟩
        refine K.orth_axS1 (K.orth_axS1 (K.orth_axS3 ?_))
        exact K.orthSet_app_of_orthSet_impClosed
          (K.orthSet_app_of_orthSet_impClosed ht hv)
          (K.orthSet_app_of_orthSet_impClosed hu hv) π hπ
      exact hstu τ hτ
    exact hEt σ hσ
  | axPeirce φ ψ =>
    exact K.orthSet_ccComb_impClosed (φ.evalClosedStack K P) (ψ.evalClosedStack K P)
  | mp _ _ ih₁ ih₂ =>
    exact K.orthSet_app_of_orthSet_impClosed ih₁ ih₂

end HilbertDeriv

private def counterAKS : AbstractKrivineStructure.{0, 0} where
  Term := Bool
  Stack := Fin 4
  pole := {p | ¬ (p.1 = false ∧ p.2 = 2)}
  push _ π := if π = 1 then 2 else 3
  app _ _ := true
  store _ := true
  qp := Set.univ
  qp_app _ _ := Set.mem_univ _
  kComb := false
  sComb := true
  ccComb := true
  kComb_mem_qp := Set.mem_univ _
  sComb_mem_qp := Set.mem_univ _
  ccComb_mem_qp := Set.mem_univ _
  axS1 {t _ _} _ h := Bool.noConfusion h.1
  axS2 {_ _ π} _ h := by
    have hPush : ∀ σ : Fin 4,
        (if (if σ = (1 : Fin 4) then (2 : Fin 4) else 3) = 1 then (2 : Fin 4) else 3) = 3 := by
      decide
    rw [hPush π] at h
    exact absurd h.2 (by decide)
  axS3 {t _ _ _} _ h := Bool.noConfusion h.1
  axS4 {t _} _ h := Bool.noConfusion h.1
  axS5 {t _ _} _ h := Bool.noConfusion h.1

/-- In an arbitrary abstract Krivine structure, raw `HilbertDeriv.evalTerm` (without `K.eComb`)
need not realize `HilbertPropForm.evalClosedStack`: on `counterAKS`, `K.kComb` fails to realize
`⊥ ⇒_⊥ (⊥ ⇒_⊥ ⊥)` because `⊥ ⇒_⊥ ⊥` contains a non-push stack `1`. -/
theorem exists_aks_not_orthSet_evalTerm_evalClosedStack :
    ∃ (K : AbstractKrivineStructure.{0, 0}) (P : Bool → K.ClosedStackSet)
      (φ : HilbertPropForm Bool) (d : HilbertDeriv φ),
      ¬ K.orthSet (d.evalTerm K) (φ.evalClosedStack K P) := by
  let P : Bool → counterAKS.ClosedStackSet := fun _ ↦ ⊥
  let φ : HilbertPropForm Bool := .imp (.var false) (.imp (.var true) (.var false))
  let d : HilbertDeriv φ := .axK (.var false) (.var true)
  refine ⟨counterAKS, P, φ, d, fun h ↦ ?_⟩
  have hFalseLeft : false ∈ counterAKS.leftOrth (P false) := by
    intro π hπ
    change π ∈ ((⊥ : counterAKS.ClosedStackSet) : Set counterAKS.Stack) at hπ
    rw [RealizabilityLattice.ClosedStackSet.coe_bot] at hπ
    exact hπ false (Set.mem_univ false)
  let s1 : counterAKS.Stack := (1 : Fin 4)
  let s2 : counterAKS.Stack := (2 : Fin 4)
  have hOneTwo : (1 : Fin 4) ≠ 2 := by decide
  have hOneClosed : s1 ∈ (counterAKS.impClosed (P true) (P false) : Set counterAKS.Stack) := by
    rw [PushRealizabilityLattice.coe_impClosed]
    intro t _ hbad
    exact absurd hbad.2 hOneTwo
  have hTwoMem : s2 ∈ (φ.evalClosedStack counterAKS P : Set counterAKS.Stack) := by
    rw [HilbertPropForm.evalClosedStack_imp, HilbertPropForm.evalClosedStack_imp]
    have hPush : counterAKS.push false s1 = s2 := rfl
    exact counterAKS.impRaw_subset_impClosed _ _ ⟨false, hFalseLeft, s1, hOneClosed, hPush⟩
  have hPole : counterAKS.orth (d.evalTerm counterAKS) s2 := h s2 hTwoMem
  exact hPole ⟨rfl, rfl⟩

end HilbertCalculus

namespace AbstractKrivineStructure

section EntailmentPreorder

variable (K : AbstractKrivineStructure.{u, v})

/-- Entailment relation `P ⊑ Q` on sets of stacks in an abstract Krivine structure: there exists
a quasi-proof `t ∈ K.qp` realizing `P ⇒ Q`. -/
def entail (P Q : Set K.Stack) : Prop :=
  ∃ t ∈ K.qp, K.orthSet t (K.impRaw P Q)

/-- Definitional unfolding of `AbstractKrivineStructure.entail`. -/
theorem entail_def (P Q : Set K.Stack) :
    K.entail P Q = (∃ t ∈ K.qp, K.orthSet t (K.impRaw P Q)) := rfl

/-- Characterization of `AbstractKrivineStructure.entail`. -/
@[simp, grind =]
theorem entail_iff {P Q : Set K.Stack} :
    K.entail P Q ↔ ∃ t ∈ K.qp, K.orthSet t (K.impRaw P Q) := Iff.rfl

/-- Entailment `P ⊑ Q` is equivalently witnessed by a quasi-proof realizing closed implication
`P ⇒_⊥ Q`. -/
theorem entail_iff_impClosed (P Q : Set K.Stack) :
    K.entail P Q ↔ ∃ t ∈ K.qp, K.orthSet t (K.impClosed P Q) := by
  simp only [entail_iff, RealizabilityLattice.orthSet_iff_mem_leftOrth,
    PushRealizabilityLattice.leftOrth_impClosed]

/-- Reflexivity of stack-set entailment, witnessed by `K.iComb`. -/
theorem entail_refl (P : Set K.Stack) : K.entail P P :=
  (K.entail_iff_impClosed P P).2 ⟨K.iComb, K.iComb_mem_qp, K.orthSet_iComb_impClosed P⟩

/-- Transitivity of stack-set entailment, witnessed by `K.bComb`. -/
theorem entail_trans {P Q R : Set K.Stack} (hPQ : K.entail P Q) (hQR : K.entail Q R) :
    K.entail P R := by
  rcases hPQ with ⟨t, htqp, ht⟩
  rcases hQR with ⟨u, huqp, hu⟩
  refine ⟨K.app (K.app K.bComb u) t, K.qp_app (K.qp_app K.bComb_mem_qp huqp) htqp, ?_⟩
  exact K.orthSet_app_of_orthSet_impRaw
    (K.orthSet_app_of_orthSet_impRaw (K.orthSet_bComb_impRaw P Q R) hu) ht

/-- Every stack set `P` entails its biorthogonal closure `K.closeStack P`, witnessed by
`K.iComb`. -/
theorem entail_self_closeStack (P : Set K.Stack) : K.entail P (K.closeStack P) := by
  refine ⟨K.iComb, K.iComb_mem_qp, ?_⟩
  have hImp : K.impRaw P (K.closeStack P) = K.impRaw (K.closeStack P) (K.closeStack P) := by
    rw [PushRealizabilityLattice.impRaw_def, PushRealizabilityLattice.impRaw_def,
      K.leftOrth_closeStack]
  rw [hImp, RealizabilityLattice.orthSet_iff_mem_leftOrth, ← K.leftOrth_impClosed]
  exact K.orthSet_iComb_impClosed (K.closeStack P)

/-- The biorthogonal closure `K.closeStack P` entails `P`, witnessed by `K.iComb`. -/
theorem entail_closeStack_self (P : Set K.Stack) : K.entail (K.closeStack P) P := by
  refine ⟨K.iComb, K.iComb_mem_qp, ?_⟩
  have hImp : K.impRaw (K.closeStack P) P = K.impRaw P P := by
    rw [PushRealizabilityLattice.impRaw_def, PushRealizabilityLattice.impRaw_def,
      K.leftOrth_closeStack]
  rw [hImp, RealizabilityLattice.orthSet_iff_mem_leftOrth, ← K.leftOrth_impClosed]
  exact K.orthSet_iComb_impClosed P

/-- Entailment between biorthogonal closures reduces to entailment between the underlying sets. -/
theorem entail_closeStack_iff {P Q : Set K.Stack} :
    K.entail (K.closeStack P) (K.closeStack Q) ↔ K.entail P Q :=
  ⟨fun h ↦ K.entail_trans (K.entail_self_closeStack P)
      (K.entail_trans h (K.entail_closeStack_self Q)),
    fun h ↦ K.entail_trans (K.entail_closeStack_self P)
      (K.entail_trans h (K.entail_self_closeStack Q))⟩

/-- Non-instance entailment preorder on `Set K.Stack` (kept non-instance to avoid colliding with
the set-inclusion `PartialOrder` on `Set K.Stack`). -/
@[instance_reducible]
def entailPreorder : Preorder (Set K.Stack) where
  le P Q := K.entail P Q
  lt P Q := K.entail P Q ∧ ¬ K.entail Q P
  le_refl P := K.entail_refl P
  le_trans _ _ _ hPQ hQR := K.entail_trans hPQ hQR
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Non-instance entailment preorder on `K.ClosedStackSet` (kept non-instance to avoid colliding
with the inclusion `PartialOrder` on `K.ClosedStackSet`). -/
@[instance_reducible]
def closedEntailPreorder : Preorder K.ClosedStackSet where
  le P Q := K.entail (P : Set K.Stack) (Q : Set K.Stack)
  lt P Q := K.entail (P : Set K.Stack) (Q : Set K.Stack) ∧
    ¬ K.entail (Q : Set K.Stack) (P : Set K.Stack)
  le_refl P := K.entail_refl (P : Set K.Stack)
  le_trans _ _ _ hPQ hQR := K.entail_trans hPQ hQR
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Characterization of the relation of `K.entailPreorder`. -/
theorem entailPreorder_le_iff (P Q : Set K.Stack) :
    K.entailPreorder.le P Q ↔ K.entail P Q := Iff.rfl

/-- Characterization of the relation of `K.closedEntailPreorder`. -/
theorem closedEntailPreorder_le_iff (P Q : K.ClosedStackSet) :
    K.closedEntailPreorder.le P Q ↔ K.entail (P : Set K.Stack) (Q : Set K.Stack) := Iff.rfl

/-- Canonical inclusion `K.ClosedStackSet →o Set K.Stack` for the entailment preorders. -/
def closedInclusionOrderHom :
    @OrderHom K.ClosedStackSet (Set K.Stack) K.closedEntailPreorder K.entailPreorder :=
  @OrderHom.mk K.ClosedStackSet (Set K.Stack) K.closedEntailPreorder K.entailPreorder
    (fun P ↦ (P : Set K.Stack)) (fun _ _ h ↦ h)

/-- Pointwise evaluation of `K.closedInclusionOrderHom`. -/
@[simp, grind =]
theorem closedInclusionOrderHom_apply (P : K.ClosedStackSet) :
    K.closedInclusionOrderHom P = (P : Set K.Stack) := rfl

/-- Biorthogonal closure `Set K.Stack →o K.ClosedStackSet` for the entailment preorders. -/
def closeStackOrderHom :
    @OrderHom (Set K.Stack) K.ClosedStackSet K.entailPreorder K.closedEntailPreorder :=
  @OrderHom.mk (Set K.Stack) K.ClosedStackSet K.entailPreorder K.closedEntailPreorder
    K.closeStack (fun _ _ h ↦ K.entail_closeStack_iff.2 h)

/-- Pointwise evaluation of `K.closeStackOrderHom`. -/
@[simp, grind =]
theorem closeStackOrderHom_apply (P : Set K.Stack) :
    K.closeStackOrderHom P = K.closeStack P := rfl

/-- The canonical inclusion `K.ClosedStackSet ↪ Set K.Stack` as an equivalence of entailment
preorders, with weak inverse `K.closeStackOrderHom`. -/
def closedInclusionEquiv :
    @PreorderEquivalence K.ClosedStackSet (Set K.Stack)
      K.closedEntailPreorder K.entailPreorder :=
  @PreorderEquivalence.mk K.ClosedStackSet (Set K.Stack)
    K.closedEntailPreorder K.entailPreorder
    K.closedInclusionOrderHom K.closeStackOrderHom
    ⟨fun P ↦ by
      change K.entail ((K.closeStack (P : Set K.Stack) : K.ClosedStackSet) : Set K.Stack) P
      simpa [RealizabilityLattice.closeStack_coe] using K.entail_refl (P : Set K.Stack),
     fun P ↦ by
      change K.entail (P : Set K.Stack)
        ((K.closeStack (P : Set K.Stack) : K.ClosedStackSet) : Set K.Stack)
      simpa [RealizabilityLattice.closeStack_coe] using K.entail_refl (P : Set K.Stack)⟩
    ⟨fun P ↦ K.entail_closeStack_self P, fun P ↦ K.entail_self_closeStack P⟩

/-- Forward map of `K.closedInclusionEquiv`. -/
@[simp, grind =]
theorem closedInclusionEquiv_toFun :
    @PreorderEquivalence.toFun K.ClosedStackSet (Set K.Stack)
      K.closedEntailPreorder K.entailPreorder K.closedInclusionEquiv =
      K.closedInclusionOrderHom := rfl

/-- Weak-inverse map of `K.closedInclusionEquiv`. -/
@[simp, grind =]
theorem closedInclusionEquiv_invFun :
    @PreorderEquivalence.invFun K.ClosedStackSet (Set K.Stack)
      K.closedEntailPreorder K.entailPreorder K.closedInclusionEquiv =
      K.closeStackOrderHom := rfl

/-- The canonical inclusion `K.closedInclusionOrderHom` is an equivalence of preorders. -/
theorem isPreorderEquiv_closedInclusion :
    @IsPreorderEquiv K.ClosedStackSet (Set K.Stack)
      K.closedEntailPreorder K.entailPreorder K.closedInclusionOrderHom :=
  @PreorderEquivalence.isPreorderEquiv K.ClosedStackSet (Set K.Stack)
    K.closedEntailPreorder K.entailPreorder K.closedInclusionEquiv

end EntailmentPreorder

section IndexedEntailment

variable (K : AbstractKrivineStructure.{u, v})

/-- Uniform entailment `φ ⊢ ψ` between `I`-indexed families of stack sets: there exists a
single quasi-proof `t ∈ K.qp` realizing `φ i ⇒ ψ i` for all `i : I`. -/
def funEntail {I : Type w} (φ ψ : I → Set K.Stack) : Prop :=
  ∃ t ∈ K.qp, ∀ i : I, K.orthSet t (K.impRaw (φ i) (ψ i))

/-- Definitional unfolding of `AbstractKrivineStructure.funEntail`. -/
theorem funEntail_def {I : Type w} (φ ψ : I → Set K.Stack) :
    K.funEntail φ ψ = (∃ t ∈ K.qp, ∀ i : I, K.orthSet t (K.impRaw (φ i) (ψ i))) := rfl

/-- Characterization of `AbstractKrivineStructure.funEntail`. -/
@[simp, grind =]
theorem funEntail_iff {I : Type w} {φ ψ : I → Set K.Stack} :
    K.funEntail φ ψ ↔ ∃ t ∈ K.qp, ∀ i : I, K.orthSet t (K.impRaw (φ i) (ψ i)) := Iff.rfl

/-- Uniform entailment is equivalently witnessed by a uniform realizer of closed implication
`φ i ⇒_⊥ ψ i`. -/
theorem funEntail_iff_impClosed {I : Type w} (φ ψ : I → Set K.Stack) :
    K.funEntail φ ψ ↔ ∃ t ∈ K.qp, ∀ i : I, K.orthSet t (K.impClosed (φ i) (ψ i)) := by
  simp only [funEntail_iff, RealizabilityLattice.orthSet_iff_mem_leftOrth,
    PushRealizabilityLattice.leftOrth_impClosed]

/-- Reflexivity of uniform entailment on `I → Set K.Stack`, witnessed by `K.iComb`. -/
theorem funEntail_refl {I : Type w} (φ : I → Set K.Stack) : K.funEntail φ φ :=
  (K.funEntail_iff_impClosed φ φ).2
    ⟨K.iComb, K.iComb_mem_qp, fun i ↦ K.orthSet_iComb_impClosed (φ i)⟩

/-- Transitivity of uniform entailment on `I → Set K.Stack`, witnessed by `K.bComb`. -/
theorem funEntail_trans {I : Type w} {φ ψ χ : I → Set K.Stack}
    (hφψ : K.funEntail φ ψ) (hψχ : K.funEntail ψ χ) : K.funEntail φ χ := by
  rcases hφψ with ⟨t, htqp, ht⟩
  rcases hψχ with ⟨u, huqp, hu⟩
  refine ⟨K.app (K.app K.bComb u) t, K.qp_app (K.qp_app K.bComb_mem_qp huqp) htqp, fun i ↦ ?_⟩
  exact K.orthSet_app_of_orthSet_impRaw
    (K.orthSet_app_of_orthSet_impRaw (K.orthSet_bComb_impRaw (φ i) (ψ i) (χ i)) (hu i))
    (ht i)

/-- Precomposition along any map `f : J → I` preserves uniform entailment. -/
theorem funEntail_comp {I : Type w} {J : Type w'} (f : J → I) {φ ψ : I → Set K.Stack}
    (h : K.funEntail φ ψ) : K.funEntail (φ ∘ f) (ψ ∘ f) := by
  rcases h with ⟨t, htqp, ht⟩
  exact ⟨t, htqp, fun j ↦ ht (f j)⟩

/-- Uniform entailment from `φ` to pointwise closure `fun i ↦ K.closeStack (φ i)`, witnessed by
`K.iComb`. -/
theorem funEntail_self_closeStack {I : Type w} (φ : I → Set K.Stack) :
    K.funEntail φ (fun i ↦ (K.closeStack (φ i) : Set K.Stack)) := by
  refine ⟨K.iComb, K.iComb_mem_qp, fun i ↦ ?_⟩
  have hImp : K.impRaw (φ i) (K.closeStack (φ i)) =
      K.impRaw (K.closeStack (φ i)) (K.closeStack (φ i)) := by
    rw [PushRealizabilityLattice.impRaw_def, PushRealizabilityLattice.impRaw_def,
      K.leftOrth_closeStack]
  rw [hImp, RealizabilityLattice.orthSet_iff_mem_leftOrth, ← K.leftOrth_impClosed]
  exact K.orthSet_iComb_impClosed (K.closeStack (φ i))

/-- Uniform entailment from pointwise closure `fun i ↦ K.closeStack (φ i)` to `φ`, witnessed by
`K.iComb`. -/
theorem funEntail_closeStack_self {I : Type w} (φ : I → Set K.Stack) :
    K.funEntail (fun i ↦ (K.closeStack (φ i) : Set K.Stack)) φ := by
  refine ⟨K.iComb, K.iComb_mem_qp, fun i ↦ ?_⟩
  have hImp : K.impRaw (K.closeStack (φ i)) (φ i) = K.impRaw (φ i) (φ i) := by
    rw [PushRealizabilityLattice.impRaw_def, PushRealizabilityLattice.impRaw_def,
      K.leftOrth_closeStack]
  rw [hImp, RealizabilityLattice.orthSet_iff_mem_leftOrth, ← K.leftOrth_impClosed]
  exact K.orthSet_iComb_impClosed (φ i)

/-- Non-instance uniform entailment preorder on `I → Set K.Stack`. -/
@[instance_reducible]
def funEntailPreorder (I : Type w) : Preorder (I → Set K.Stack) where
  le := K.funEntail
  lt φ ψ := K.funEntail φ ψ ∧ ¬ K.funEntail ψ φ
  le_refl := K.funEntail_refl
  le_trans _ _ _ := K.funEntail_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Non-instance uniform entailment preorder on `I → K.ClosedStackSet`. -/
@[instance_reducible]
def closedFunEntailPreorder (I : Type w) : Preorder (I → K.ClosedStackSet) where
  le φ ψ := K.funEntail (fun i ↦ (φ i : Set K.Stack)) (fun i ↦ (ψ i : Set K.Stack))
  lt φ ψ := K.funEntail (fun i ↦ (φ i : Set K.Stack)) (fun i ↦ (ψ i : Set K.Stack)) ∧
    ¬ K.funEntail (fun i ↦ (ψ i : Set K.Stack)) (fun i ↦ (φ i : Set K.Stack))
  le_refl _ := K.funEntail_refl _
  le_trans _ _ _ := K.funEntail_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- The indexed preorder `P(K)` over `Type w` assigning `(I → Set K.Stack, funEntail)` to each
index type `I` and precomposition to each function `f : J → I`. -/
def indexedPreorder : IndexedPreorder.{w, max w v} where
  fiber I := I → Set K.Stack
  instPreorder I := K.funEntailPreorder I
  reindex {I J} f := @OrderHom.mk (I → Set K.Stack) (J → Set K.Stack)
    (K.funEntailPreorder I) (K.funEntailPreorder J)
    (fun φ ↦ φ ∘ f) (fun _ _ h ↦ K.funEntail_comp f h)
  reindex_id _ := rfl
  reindex_comp _ _ := rfl

/-- Fiber type of `K.indexedPreorder` at `I`. -/
@[grind =]
theorem indexedPreorder_fiber (I : Type w) :
    K.indexedPreorder.{u, v, w}.fiber I = (I → Set K.Stack) := rfl

/-- Characterization of inequality in a fiber of `K.indexedPreorder`. -/
@[simp, grind =]
theorem indexedPreorder_le_iff {I : Type w} {φ ψ : K.indexedPreorder.{u, v, w}.fiber I} :
    φ ≤ ψ ↔ K.funEntail φ ψ := Iff.rfl

/-- Pointwise evaluation of reindexing in `K.indexedPreorder`. -/
@[simp, grind =]
theorem indexedPreorder_reindex_apply {I J : Type w} (f : J → I)
    (φ : K.indexedPreorder.{u, v, w}.fiber I) :
    K.indexedPreorder.{u, v, w}.reindex f φ = φ ∘ f := rfl

/-- The indexed preorder `P_⊥(K)` over `Type w` assigning `(I → K.ClosedStackSet, funEntail)` to
each index type `I` and precomposition to each function `f : J → I`. -/
def closedIndexedPreorder : IndexedPreorder.{w, max w v} where
  fiber I := I → K.ClosedStackSet
  instPreorder I := K.closedFunEntailPreorder I
  reindex {I J} f := @OrderHom.mk (I → K.ClosedStackSet) (J → K.ClosedStackSet)
    (K.closedFunEntailPreorder I) (K.closedFunEntailPreorder J)
    (fun φ ↦ φ ∘ f) (fun _ _ h ↦ K.funEntail_comp f h)
  reindex_id _ := rfl
  reindex_comp _ _ := rfl

/-- Fiber type of `K.closedIndexedPreorder` at `I`. -/
@[grind =]
theorem closedIndexedPreorder_fiber (I : Type w) :
    K.closedIndexedPreorder.{u, v, w}.fiber I = (I → K.ClosedStackSet) := rfl

/-- Characterization of inequality in a fiber of `K.closedIndexedPreorder`. -/
@[simp, grind =]
theorem closedIndexedPreorder_le_iff {I : Type w}
    {φ ψ : K.closedIndexedPreorder.{u, v, w}.fiber I} :
    φ ≤ ψ ↔ K.funEntail (fun i ↦ (φ i : Set K.Stack)) (fun i ↦ (ψ i : Set K.Stack)) := Iff.rfl

/-- Pointwise evaluation of reindexing in `K.closedIndexedPreorder`. -/
@[simp, grind =]
theorem closedIndexedPreorder_reindex_apply {I J : Type w} (f : J → I)
    (φ : K.closedIndexedPreorder.{u, v, w}.fiber I) :
    K.closedIndexedPreorder.{u, v, w}.reindex f φ = φ ∘ f := rfl

/-- Canonical inclusion `K.closedIndexedPreorder → K.indexedPreorder` as a strict indexed
monotone map. -/
def closedInclusionIndexedMap :
    IndexedMonotoneMap K.closedIndexedPreorder.{u, v, w} K.indexedPreorder.{u, v, w} where
  app I := @OrderHom.mk (K.closedIndexedPreorder.{u, v, w}.fiber I)
    (K.indexedPreorder.{u, v, w}.fiber I)
    (K.closedFunEntailPreorder I) (K.funEntailPreorder I)
    (fun φ i ↦ (φ i : Set K.Stack)) (fun _ _ h ↦ h)
  naturality _ _ := ⟨K.funEntail_refl _, K.funEntail_refl _⟩

/-- Componentwise evaluation of `K.closedInclusionIndexedMap`. -/
@[simp, grind =]
theorem closedInclusionIndexedMap_app_apply (I : Type w)
    (φ : K.closedIndexedPreorder.{u, v, w}.fiber I) :
    K.closedInclusionIndexedMap.app I φ = fun i ↦ (φ i : Set K.Stack) := rfl

/-- Pointwise biorthogonal closure `K.indexedPreorder → K.closedIndexedPreorder` as a strict
indexed monotone map. -/
def closeStackIndexedMap :
    IndexedMonotoneMap K.indexedPreorder.{u, v, w} K.closedIndexedPreorder.{u, v, w} where
  app I := @OrderHom.mk (K.indexedPreorder.{u, v, w}.fiber I)
    (K.closedIndexedPreorder.{u, v, w}.fiber I)
    (K.funEntailPreorder I) (K.closedFunEntailPreorder I)
    (fun φ i ↦ K.closeStack (φ i))
    (fun φ ψ h ↦ K.funEntail_trans (K.funEntail_closeStack_self φ)
      (K.funEntail_trans h (K.funEntail_self_closeStack ψ)))
  naturality _ _ := ⟨K.funEntail_refl _, K.funEntail_refl _⟩

/-- Componentwise evaluation of `K.closeStackIndexedMap`. -/
@[simp, grind =]
theorem closeStackIndexedMap_app_apply (I : Type w)
    (φ : K.indexedPreorder.{u, v, w}.fiber I) :
    K.closeStackIndexedMap.app I φ = fun i ↦ K.closeStack (φ i) := rfl

/-- Bundled equivalence of indexed preorders between `K.closedIndexedPreorder` and
`K.indexedPreorder`. -/
def closedInclusionIndexedEquiv :
    IndexedEquivalence K.closedIndexedPreorder.{u, v, w} K.indexedPreorder.{u, v, w} where
  toFun := K.closedInclusionIndexedMap
  invFun := K.closeStackIndexedMap
  left_inv := by
    refine ⟨fun I φ ↦ ?_, fun I φ ↦ ?_⟩
    · change K.funEntail (fun i ↦ ((K.closeStack (φ i) : K.ClosedStackSet) : Set K.Stack))
        (fun i ↦ (φ i : Set K.Stack))
      simpa only [RealizabilityLattice.closeStack_coe] using K.funEntail_refl _
    · change K.funEntail (fun i ↦ (φ i : Set K.Stack))
        (fun i ↦ ((K.closeStack (φ i) : K.ClosedStackSet) : Set K.Stack))
      simpa only [RealizabilityLattice.closeStack_coe] using K.funEntail_refl _
  right_inv :=
    ⟨fun I φ ↦ K.funEntail_closeStack_self φ, fun I φ ↦ K.funEntail_self_closeStack φ⟩

/-- Forward map of `K.closedInclusionIndexedEquiv`. -/
@[simp, grind =]
theorem closedInclusionIndexedEquiv_toFun :
    K.closedInclusionIndexedEquiv.{u, v, w}.toFun = K.closedInclusionIndexedMap := rfl

/-- Weak-inverse map of `K.closedInclusionIndexedEquiv`. -/
@[simp, grind =]
theorem closedInclusionIndexedEquiv_invFun :
    K.closedInclusionIndexedEquiv.{u, v, w}.invFun = K.closeStackIndexedMap := rfl

/-- The canonical inclusion `K.closedInclusionIndexedMap` is an equivalence of indexed preorders. -/
theorem isIndexedEquiv_closedInclusionIndexedMap :
    IsIndexedEquiv K.closedInclusionIndexedMap.{u, v, w} :=
  K.closedInclusionIndexedEquiv.isIndexedEquiv

end IndexedEntailment

section NonVacuity

/-- In `boolModel`, `Set.univ` entails `∅` because `Set.univ ⇒ ∅ = ∅`. -/
theorem boolModel_entail_univ_empty : boolModel.entail Set.univ ∅ := by
  refine ⟨true, rfl, ?_⟩
  rintro _ ⟨_, _, _, hπ, _⟩
  exact False.elim hπ

/-- In `boolModel`, `∅` does not entail `Set.univ`, showing the entailment preorder on
`Set boolModel.Stack` is nontrivial. -/
theorem not_boolModel_entail_empty_univ : ¬ boolModel.entail ∅ Set.univ := by
  rintro ⟨t, htqp, ht⟩
  cases t with
  | false => exact false_notMem_boolModel_qp htqp
  | true =>
    have hLeft : (true : boolModel.Term) ∈ boolModel.leftOrth (∅ : Set boolModel.Stack) :=
      fun _ h ↦ False.elim h
    exact not_boolModel_orth_true_false
      (ht false ⟨true, hLeft, false, Set.mem_univ false, rfl⟩)

/-- In `boolModel`, `⊥` does not entail `⊤` in `boolModel.closedEntailPreorder`. -/
theorem not_boolModel_closedEntail_bot_top :
    ¬ boolModel.closedEntailPreorder.le ⊥ ⊤ := by
  rintro ⟨t, htqp, ht⟩
  cases t with
  | false => exact false_notMem_boolModel_qp htqp
  | true =>
    have hLeft : (true : boolModel.Term) ∈
        boolModel.leftOrth ((⊥ : boolModel.ClosedStackSet) : Set boolModel.Stack) := by
      intro π hπ
      rw [RealizabilityLattice.ClosedStackSet.coe_bot] at hπ
      exact hπ true (Set.mem_univ true)
    refine not_boolModel_orth_true_false (ht false ⟨true, hLeft, false, ?_, rfl⟩)
    rw [RealizabilityLattice.ClosedStackSet.coe_top]
    exact Set.mem_univ false

/-- For any nonempty index type `I`, the constant `∅` predicate does not entail the constant
`Set.univ` predicate in `boolModel.indexedPreorder`. -/
theorem not_boolModel_indexedPreorder_le_bot_top {I : Type w} [Nonempty I] :
    ¬ @LE.le (boolModel.indexedPreorder.{0, 0, w}.fiber I) inferInstance
      (fun _ ↦ ∅) (fun _ ↦ Set.univ) := by
  change ¬ boolModel.funEntail (fun _ ↦ ∅) (fun _ ↦ Set.univ)
  rintro ⟨t, htqp, ht⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact not_boolModel_entail_empty_univ ⟨t, htqp, ht i₀⟩

/-- For any nonempty index type `I`, the constant `⊥` predicate does not entail the constant `⊤`
predicate in `boolModel.closedIndexedPreorder`. -/
theorem not_boolModel_closedIndexedPreorder_le_bot_top {I : Type w} [Nonempty I] :
    ¬ @LE.le (boolModel.closedIndexedPreorder.{0, 0, w}.fiber I) inferInstance
      (fun _ ↦ ⊥) (fun _ ↦ ⊤) := by
  change ¬ boolModel.funEntail
    (fun _ ↦ ((⊥ : boolModel.ClosedStackSet) : Set boolModel.Stack))
    (fun _ ↦ ((⊤ : boolModel.ClosedStackSet) : Set boolModel.Stack))
  rintro ⟨t, htqp, ht⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact not_boolModel_closedEntail_bot_top ⟨t, htqp, ht i₀⟩

end NonVacuity

end AbstractKrivineStructure

end Papers.arxiv_1410_5034
