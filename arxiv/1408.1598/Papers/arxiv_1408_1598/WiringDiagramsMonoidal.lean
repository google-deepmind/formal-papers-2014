module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.WiringDiagrams

/-!
# Symmetric Monoidal Structure on Wiring Diagrams

This module formalizes the symmetric monoidal structure `(WiringBox C, ⊕, 0)` on the category of
`C`-typed boxes and wiring diagrams, given by disjoint union of boxes and wiring diagrams with
monoidal unit the closed empty box `0`, together with lifting of typed port isomorphisms and
`@[simp]` component formulas for all monoidal and braiding structure morphisms.

## Main declarations

* `Papers.arxiv_1408_1598.WiringBox.empty`, `Papers.arxiv_1408_1598.WiringBox.sum`:
  the closed box `0 = (∅, ∅)` and the monoidal sum `X₁ ⊕ X₂` of boxes.
* `Papers.arxiv_1408_1598.WiringDiagram.sumFourEquiv`,
  `Papers.arxiv_1408_1598.WiringDiagram.sumFourIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.sumMap`: middle-four interchange isomorphism and
  monoidal product `Φ₁ ⊕ Φ₂` of wiring diagrams.
* `Papers.arxiv_1408_1598.WiringDiagram.ofTypedIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.isoOfTypedIso`: lifting pairs of typed isomorphisms
  `(X.input ≅ Y.input, Y.output ≅ X.output)` to wiring diagrams and box isomorphisms.
* `Papers.arxiv_1408_1598.WiringBox.instMonoidalCategoryStruct`,
  `Papers.arxiv_1408_1598.WiringBox.instMonoidalCategory`,
  `Papers.arxiv_1408_1598.WiringBox.instBraidedCategory`,
  `Papers.arxiv_1408_1598.WiringBox.instSymmetricCategory`: symmetric monoidal category
  structure on `(WiringBox C, ⊕, 0)`.
* `Papers.arxiv_1408_1598.WiringBox.tensorObj_eq`,
  `Papers.arxiv_1408_1598.WiringBox.tensorUnit_eq`,
  `Papers.arxiv_1408_1598.WiringBox.tensorHom_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.tensorHom_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.whiskerLeft_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.whiskerLeft_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.whiskerRight_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.whiskerRight_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.associator_hom_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.associator_hom_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.associator_inv_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.associator_inv_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.leftUnitor_hom_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.leftUnitor_hom_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.leftUnitor_inv_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.leftUnitor_inv_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.rightUnitor_hom_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.rightUnitor_hom_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.rightUnitor_inv_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.rightUnitor_inv_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.braiding_hom_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.braiding_hom_outMap`,
  `Papers.arxiv_1408_1598.WiringBox.braiding_inv_inMap`,
  `Papers.arxiv_1408_1598.WiringBox.braiding_inv_outMap`: `@[simp]` component characterizations.

## Source correspondence

Corresponds to Section 3.2 of `main.tex` (`arXiv:1408.1598`):

* Definition 3.8: `Papers.arxiv_1408_1598.WiringBox.empty`,
  `Papers.arxiv_1408_1598.WiringBox.sum`, `Papers.arxiv_1408_1598.WiringDiagram.sumMap`.
* Proposition 3.11: `Papers.arxiv_1408_1598.WiringBox.instMonoidalCategory`,
  `Papers.arxiv_1408_1598.WiringBox.instBraidedCategory`,
  `Papers.arxiv_1408_1598.WiringBox.instSymmetricCategory`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory BraidedCategory

universe u

/-! ### Section 3.2: Symmetric monoidal structure `(W_C, ⊕, 0)` -/

namespace WiringBox

variable {C : Type u}

/-- The closed box `0 = (∅, ∅)` with no input or output ports. -/
@[reducible]
def empty : WiringBox C :=
  ⟨TypedFinSet.empty, TypedFinSet.empty⟩

/-- The monoidal product `X₁ ⊕ X₂ = (X₁^in + X₂^in, X₁^out + X₂^out)` of two boxes. -/
@[reducible]
def sum (X₁ X₂ : WiringBox C) : WiringBox C :=
  ⟨X₁.input.sum X₂.input, X₁.output.sum X₂.output⟩

/-- Input ports of the closed box `empty`. -/
lemma empty_input : (empty (C := C)).input = TypedFinSet.empty := rfl

/-- Output ports of the closed box `empty`. -/
lemma empty_output : (empty (C := C)).output = TypedFinSet.empty := rfl

/-- Input ports of `X₁.sum X₂`. -/
lemma sum_input (X₁ X₂ : WiringBox C) : (X₁.sum X₂).input = X₁.input.sum X₂.input := rfl

/-- Output ports of `X₁.sum X₂`. -/
lemma sum_output (X₁ X₂ : WiringBox C) : (X₁.sum X₂).output = X₁.output.sum X₂.output := rfl

end WiringBox

namespace WiringDiagram

section Monoidal

variable {C : Type u}

/-- Underlying middle-four equivalence `(A ⊕ B) ⊕ (C' ⊕ D) ≃ (A ⊕ C') ⊕ (B ⊕ D)`. -/
def sumFourEquiv (A B C' D : Type*) : (A ⊕ B) ⊕ (C' ⊕ D) ≃ (A ⊕ C') ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr d) => .inr (.inr d)
  left_inv p := by rcases p with ((_ | _) | (_ | _)) <;> rfl
  right_inv p := by rcases p with ((_ | _) | (_ | _)) <;> rfl

@[simp]
lemma sumFourEquiv_inl_inl (A B C' D : Type*) (a : A) :
    sumFourEquiv A B C' D (.inl (.inl a)) = .inl (.inl a) := rfl

@[simp]
lemma sumFourEquiv_inl_inr (A B C' D : Type*) (b : B) :
    sumFourEquiv A B C' D (.inl (.inr b)) = .inr (.inl b) := rfl

@[simp]
lemma sumFourEquiv_inr_inl (A B C' D : Type*) (c : C') :
    sumFourEquiv A B C' D (.inr (.inl c)) = .inl (.inr c) := rfl

@[simp]
lemma sumFourEquiv_inr_inr (A B C' D : Type*) (d : D) :
    sumFourEquiv A B C' D (.inr (.inr d)) = .inr (.inr d) := rfl

@[simp]
lemma sumFourEquiv_symm_inl_inl (A B C' D : Type*) (a : A) :
    (sumFourEquiv A B C' D).symm (.inl (.inl a)) = .inl (.inl a) := rfl

@[simp]
lemma sumFourEquiv_symm_inl_inr (A B C' D : Type*) (c : C') :
    (sumFourEquiv A B C' D).symm (.inl (.inr c)) = .inr (.inl c) := rfl

@[simp]
lemma sumFourEquiv_symm_inr_inl (A B C' D : Type*) (b : B) :
    (sumFourEquiv A B C' D).symm (.inr (.inl b)) = .inl (.inr b) := rfl

@[simp]
lemma sumFourEquiv_symm_inr_inr (A B C' D : Type*) (d : D) :
    (sumFourEquiv A B C' D).symm (.inr (.inr d)) = .inr (.inr d) := rfl

/-- The canonical middle-four interchange isomorphism
`(A + B) + (C' + D) ≅ (A + C') + (B + D)` in `TypedFinSet C`. -/
def sumFourIso (A B C' D : TypedFinSet C) :
    (A.sum B).sum (C'.sum D) ≅ (A.sum C').sum (B.sum D) :=
  TypedFinSet.isoOfEquiv (sumFourEquiv A.carrier B.carrier C'.carrier D.carrier) fun p ↦ by
    rcases p with ((a | b) | (c | d)) <;> rfl

@[simp]
lemma sumFourIso_hom_toFun (A B C' D : TypedFinSet C) :
    (sumFourIso A B C' D).hom.toFun = sumFourEquiv A.carrier B.carrier C'.carrier D.carrier := rfl

@[simp]
lemma sumFourIso_inv_toFun (A B C' D : TypedFinSet C) :
    (sumFourIso A B C' D).inv.toFun =
      (sumFourEquiv A.carrier B.carrier C'.carrier D.carrier).symm := rfl

/-- Monoidal product `Φ₁ ⊕ Φ₂` of two wiring diagrams. -/
def sumMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    X₁.sum X₂ ⟶ Y₁.sum Y₂ where
  toIso :=
    sumFourIso X₁.input X₂.input Y₁.output Y₂.output ≪≫
      (Φ₁.toIso ⊗ᵢ Φ₂.toIso) ≪≫
        sumFourIso X₁.output Y₁.input X₂.output Y₂.input
  noPassingWires := by
    rintro (y₁ | y₂)
    · obtain ⟨x₁, hx₁⟩ := Φ₁.noPassingWires y₁
      refine ⟨Sum.inl x₁, ?_⟩
      change (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom.toFun
        (Sum.inl (Φ₁.toIso.hom.toFun (Sum.inr y₁))) = _
      rw [hx₁]; rfl
    · obtain ⟨x₂, hx₂⟩ := Φ₂.noPassingWires y₂
      refine ⟨Sum.inr x₂, ?_⟩
      change (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom.toFun
        (Sum.inr (Φ₂.toIso.hom.toFun (Sum.inr y₂))) = _
      rw [hx₂]; rfl

@[simp]
lemma sumMap_inMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (sumMap Φ₁ Φ₂).inMap =
      TypedFinSet.sumMap Φ₁.inMap Φ₂.inMap ≫
        (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom := by
  ext (a₁ | a₂) <;> rfl

@[simp]
lemma sumMap_outMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (sumMap Φ₁ Φ₂).outMap = TypedFinSet.sumMap Φ₁.outMap Φ₂.outMap := by
  ext (y₁ | y₂)
  · apply outMap_toFun_eq_of_eq_inl
    change (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom.toFun
      (Sum.inl (Φ₁.toIso.hom.toFun (Sum.inr y₁))) = _
    rw [← Φ₁.inl_outMapFun y₁]; rfl
  · apply outMap_toFun_eq_of_eq_inl
    change (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom.toFun
      (Sum.inr (Φ₂.toIso.hom.toFun (Sum.inr y₂))) = _
    rw [← Φ₂.inl_outMapFun y₂]; rfl

/-- Lift a pair of typed isomorphisms (covariant on inputs, contravariant on outputs) to a
wiring diagram. -/
def ofTypedIso {X Y : WiringBox C} (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    X ⟶ Y where
  toIso := (eIn ⊗ᵢ eOut) ≪≫ β_ Y.input X.output
  noPassingWires y := ⟨eOut.hom.toFun y, rfl⟩

@[simp]
theorem ofTypedIso_inMap {X Y : WiringBox C} (eIn : X.input ≅ Y.input)
    (eOut : Y.output ≅ X.output) :
    (ofTypedIso eIn eOut).inMap = eIn.hom ≫ TypedFinSet.inr X.output Y.input := by
  ext a; rfl

@[simp]
theorem ofTypedIso_outMap {X Y : WiringBox C} (eIn : X.input ≅ Y.input)
    (eOut : Y.output ≅ X.output) :
    (ofTypedIso eIn eOut).outMap = eOut.hom := by
  ext y; exact outMap_toFun_eq_of_eq_inl _ (x := eOut.hom.toFun y) rfl

@[simp]
lemma ofTypedIso_refl (X : WiringBox C) :
    ofTypedIso (Iso.refl X.input) (Iso.refl X.output) = 𝟙 X := by
  apply ext_components <;> simp

@[reassoc, simp]
lemma ofTypedIso_comp {X Y Z : WiringBox C}
    (eIn₁ : X.input ≅ Y.input) (eOut₁ : Y.output ≅ X.output)
    (eIn₂ : Y.input ≅ Z.input) (eOut₂ : Z.output ≅ Y.output) :
    ofTypedIso eIn₁ eOut₁ ≫ ofTypedIso eIn₂ eOut₂ =
      ofTypedIso (eIn₁ ≪≫ eIn₂) (eOut₂ ≪≫ eOut₁) := by
  apply ext_components
  · ext a; simp [compInMap_toFun]
  · simp

/-- Lift a pair of typed isomorphisms (covariant on inputs, contravariant on outputs) to an
isomorphism of wiring boxes. -/
def isoOfTypedIso {X Y : WiringBox C} (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    X ≅ Y where
  hom := ofTypedIso eIn eOut
  inv := ofTypedIso eIn.symm eOut.symm
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
lemma isoOfTypedIso_hom {X Y : WiringBox C}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    (isoOfTypedIso eIn eOut).hom = ofTypedIso eIn eOut := rfl

@[simp]
lemma isoOfTypedIso_inv {X Y : WiringBox C}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    (isoOfTypedIso eIn eOut).inv = ofTypedIso eIn.symm eOut.symm := rfl

@[simp]
lemma sumMap_ofTypedIso {X₁ X₂ Y₁ Y₂ : WiringBox C}
    (eIn₁ : X₁.input ≅ Y₁.input) (eOut₁ : Y₁.output ≅ X₁.output)
    (eIn₂ : X₂.input ≅ Y₂.input) (eOut₂ : Y₂.output ≅ X₂.output) :
    sumMap (ofTypedIso eIn₁ eOut₁) (ofTypedIso eIn₂ eOut₂) =
      ofTypedIso (eIn₁ ⊗ᵢ eIn₂) (eOut₁ ⊗ᵢ eOut₂) := by
  apply ext_components
  · ext (a₁ | a₂) <;> rfl
  · simp [TypedFinSet.tensorHom_eq_sumMap]

/-- Evaluation of `(sumMap Φ₁ Φ₂).inMap` on the left input summand. -/
lemma sumMap_inMap_inl {X₁ X₂ Y₁ Y₂ : WiringBox C}
    (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) (a₁ : X₁.input.carrier) :
    (sumMap Φ₁ Φ₂).inMap.toFun (Sum.inl a₁) =
      Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Φ₁.inMap.toFun a₁) := by
  rw [sumMap_inMap]
  simp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun, Sum.map_inl,
    sumFourIso_hom_toFun]
  cases Φ₁.inMap.toFun a₁ <;> rfl

/-- Evaluation of `(sumMap Φ₁ Φ₂).inMap` on the right input summand. -/
lemma sumMap_inMap_inr {X₁ X₂ Y₁ Y₂ : WiringBox C}
    (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) (a₂ : X₂.input.carrier) :
    (sumMap Φ₁ Φ₂).inMap.toFun (Sum.inr a₂) =
      Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) (Φ₂.inMap.toFun a₂) := by
  rw [sumMap_inMap]
  simp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun, Sum.map_inr,
    sumFourIso_hom_toFun]
  cases Φ₂.inMap.toFun a₂ <;> rfl

private lemma comp_ofTypedIso_inMap {X Y Z : WiringBox C} (Φ : X ⟶ Y)
    (eIn : Y.input ≅ Z.input) (eOut : Z.output ≅ Y.output) :
    (Φ ≫ ofTypedIso eIn eOut).inMap = Φ.inMap ≫ TypedFinSet.sumMap (𝟙 X.output) eIn.hom := by
  ext a
  simp only [comp_inMap, TypedFinSet.comp_toFun, Function.comp_apply, compInMap_toFun,
    TypedFinSet.sumMap_toFun, TypedFinSet.id_toFun]
  cases Φ.inMap.toFun a <;> simp

private lemma ofTypedIso_comp_inMap {X Y Z : WiringBox C}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) (Ψ : Y ⟶ Z) :
    (ofTypedIso eIn eOut ≫ Ψ).inMap =
      eIn.hom ≫ Ψ.inMap ≫ TypedFinSet.sumMap eOut.hom (𝟙 Z.input) := by
  ext a
  simp only [comp_inMap, TypedFinSet.comp_toFun, Function.comp_apply, compInMap_toFun,
    ofTypedIso_inMap, TypedFinSet.inr_toFun, ofTypedIso_outMap, TypedFinSet.sumMap_toFun,
    TypedFinSet.id_toFun]
  cases Ψ.inMap.toFun (eIn.hom.toFun a) <;> simp

end Monoidal

end WiringDiagram

namespace WiringBox

section MonoidalCategory

variable {C : Type u}

open WiringDiagram

/-- Monoidal category data on `WiringBox C` with `⊕` and the closed box `0`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (WiringBox C) where
  tensorObj := WiringBox.sum
  whiskerLeft X {_ _} Φ := WiringDiagram.sumMap (𝟙 X) Φ
  whiskerRight {_ _} Φ Y := WiringDiagram.sumMap Φ (𝟙 Y)
  tensorHom := WiringDiagram.sumMap
  tensorUnit := WiringBox.empty
  associator X Y Z :=
    isoOfTypedIso (α_ X.input Y.input Z.input) (α_ X.output Y.output Z.output).symm
  leftUnitor X := isoOfTypedIso (λ_ X.input) (λ_ X.output).symm
  rightUnitor X := isoOfTypedIso (ρ_ X.input) (ρ_ X.output).symm

/-- Monoidal category structure on `(WiringBox C, ⊕, 0)`. -/
instance instMonoidalCategory : MonoidalCategory (WiringBox C) where
  tensorHom_def Φ₁ Φ₂ := by
    apply ext_components
    · ext (a₁ | a₂)
      · change (sumMap Φ₁ Φ₂).inMap.toFun (Sum.inl a₁) = _
        simp only [MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.whiskerLeft,
          comp_inMap, compInMap_toFun, sumMap_inMap_inl]
        cases Φ₁.inMap.toFun a₁ <;> rfl
      · change (sumMap Φ₁ Φ₂).inMap.toFun (Sum.inr a₂) = _
        simp only [MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.whiskerLeft,
          comp_inMap, compInMap_toFun, sumMap_inMap_inr, id_inMap, TypedFinSet.inr_toFun,
          sumMap_outMap, id_outMap, TypedFinSet.sumMap_toFun, TypedFinSet.id_toFun, Sum.elim_inr,
          Function.comp_apply]
        cases Φ₂.inMap.toFun a₂ <;> rfl
    · simp only [MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.whiskerRight,
        MonoidalCategoryStruct.whiskerLeft, comp_outMap, sumMap_outMap, id_outMap,
        TypedFinSet.sumMap_comp_sumMap, Category.id_comp, Category.comp_id]
  id_tensorHom_id X Y := by
    apply ext_components
    · ext (a₁ | a₂) <;> rfl
    · change (sumMap (𝟙 X) (𝟙 Y)).outMap = WiringDiagram.outMap (𝟙 (sum X Y))
      rw [sumMap_outMap, id_outMap, id_outMap, id_outMap, TypedFinSet.sumMap_id]
  tensorHom_comp_tensorHom Φ₁ Φ₂ Ψ₁ Ψ₂ := by
    apply ext_components
    · ext (a₁ | a₂)
      · simp only [MonoidalCategoryStruct.tensorHom, comp_inMap, compInMap_toFun,
          sumMap_inMap_inl, sumMap_outMap, TypedFinSet.sumMap_toFun]
        cases Φ₁.inMap.toFun a₁ with
        | inl x₁ => rfl
        | inr y₁ =>
          dsimp only [Sum.elim_inr, Function.comp_apply]
          rw [sumMap_inMap_inl]
          cases Ψ₁.inMap.toFun y₁ <;> rfl
      · simp only [MonoidalCategoryStruct.tensorHom, comp_inMap, compInMap_toFun,
          sumMap_inMap_inr, sumMap_outMap, TypedFinSet.sumMap_toFun]
        cases Φ₂.inMap.toFun a₂ with
        | inl x₂ => rfl
        | inr y₂ =>
          dsimp only [Sum.elim_inr, Function.comp_apply]
          rw [sumMap_inMap_inr]
          cases Ψ₂.inMap.toFun y₂ <;> rfl
    · change (sumMap Φ₁ Φ₂ ≫ sumMap Ψ₁ Ψ₂).outMap = (sumMap (Φ₁ ≫ Ψ₁) (Φ₂ ≫ Ψ₂)).outMap
      rw [comp_outMap, sumMap_outMap, sumMap_outMap, sumMap_outMap, comp_outMap, comp_outMap,
        TypedFinSet.sumMap_comp_sumMap]
  whiskerLeft_id X Y := by
    apply ext_components
    · ext (a₁ | a₂) <;> rfl
    · change (sumMap (𝟙 X) (𝟙 Y)).outMap = WiringDiagram.outMap (𝟙 (sum X Y))
      rw [sumMap_outMap, id_outMap, id_outMap, id_outMap, TypedFinSet.sumMap_id]
  id_whiskerRight X Y := by
    apply ext_components
    · ext (a₁ | a₂) <;> rfl
    · change (sumMap (𝟙 X) (𝟙 Y)).outMap = WiringDiagram.outMap (𝟙 (sum X Y))
      rw [sumMap_outMap, id_outMap, id_outMap, id_outMap, TypedFinSet.sumMap_id]
  associator_naturality Φ₁ Φ₂ Φ₃ := by
    apply ext_components
    · change (_ ≫ ofTypedIso _ _).inMap = (ofTypedIso _ _ ≫ _).inMap
      rw [comp_ofTypedIso_inMap, ofTypedIso_comp_inMap]
      ext ((a₁ | a₂) | a₃)
      · simp only [MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.tensorObj,
          TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          TypedFinSet.id_toFun, TypedFinSet.associator_hom_toFun, Iso.symm_hom,
          TypedFinSet.associator_inv_toFun, Equiv.sumAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          Sum.elim_inl, sumMap_inMap, sumFourIso_hom_toFun, inMap_toFun]
        cases h₁ : Φ₁.toIso.hom.toFun (Sum.inl a₁) <;> simp [h₁]
      · simp only [MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.tensorObj,
          TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          TypedFinSet.id_toFun, TypedFinSet.associator_hom_toFun, Iso.symm_hom,
          TypedFinSet.associator_inv_toFun, Equiv.sumAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          Sum.elim_inl, Sum.elim_inr, sumMap_inMap, sumFourIso_hom_toFun, inMap_toFun]
        cases h₂ : Φ₂.toIso.hom.toFun (Sum.inl a₂) <;> simp [h₂]
      · simp only [MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.tensorObj,
          TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          TypedFinSet.id_toFun, TypedFinSet.associator_hom_toFun, Iso.symm_hom,
          TypedFinSet.associator_inv_toFun, Equiv.sumAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          Sum.elim_inr, sumMap_inMap, sumFourIso_hom_toFun, inMap_toFun]
        cases h₃ : Φ₃.toIso.hom.toFun (Sum.inl a₃) <;> simp [h₃]
    · change (_ ≫ ofTypedIso _ _).outMap = (ofTypedIso _ _ ≫ _).outMap
      rw [comp_outMap, comp_outMap, ofTypedIso_outMap, ofTypedIso_outMap]
      change _ ≫ (sumMap (sumMap Φ₁ Φ₂) Φ₃).outMap = (sumMap Φ₁ (sumMap Φ₂ Φ₃)).outMap ≫ _
      rw [sumMap_outMap, sumMap_outMap, sumMap_outMap, sumMap_outMap]
      ext (y₁ | (y₂ | y₃)) <;> rfl
  leftUnitor_naturality Φ := by
    apply ext_components
    · change (_ ≫ ofTypedIso _ _).inMap = (ofTypedIso _ _ ≫ _).inMap
      rw [comp_ofTypedIso_inMap, ofTypedIso_comp_inMap]
      ext (e | a)
      · exact e.elim
      · simp only [MonoidalCategoryStruct.whiskerLeft, TypedFinSet.comp_toFun, Function.comp_apply,
          TypedFinSet.sumMap_toFun, TypedFinSet.id_toFun, TypedFinSet.leftUnitor_hom_toFun,
          Iso.symm_hom, TypedFinSet.leftUnitor_inv_toFun, Equiv.emptySum, Equiv.sumEmpty,
          Equiv.sumComm, Equiv.trans_apply, Equiv.coe_fn_mk, Sum.swap_inr, Sum.elim_inl, id_eq,
          sumMap_inMap_inr]
        cases Φ.inMap.toFun a <;> simp
    · change (_ ≫ ofTypedIso _ _).outMap = (ofTypedIso _ _ ≫ _).outMap
      rw [comp_outMap, comp_outMap, ofTypedIso_outMap, ofTypedIso_outMap]
      change _ ≫ (sumMap (𝟙 empty) Φ).outMap = Φ.outMap ≫ _
      rw [sumMap_outMap, id_outMap]; ext y; rfl
  rightUnitor_naturality Φ := by
    apply ext_components
    · change (_ ≫ ofTypedIso _ _).inMap = (ofTypedIso _ _ ≫ _).inMap
      rw [comp_ofTypedIso_inMap, ofTypedIso_comp_inMap]
      ext (a | e)
      · simp only [MonoidalCategoryStruct.whiskerRight, TypedFinSet.comp_toFun,
          Function.comp_apply, TypedFinSet.sumMap_toFun, TypedFinSet.id_toFun,
          TypedFinSet.rightUnitor_hom_toFun, Iso.symm_hom, TypedFinSet.rightUnitor_inv_toFun,
          Equiv.sumEmpty, Equiv.coe_fn_mk, Sum.elim_inl, id_eq, sumMap_inMap_inl]
        cases Φ.inMap.toFun a <;> simp
      · exact e.elim
    · change (_ ≫ ofTypedIso _ _).outMap = (ofTypedIso _ _ ≫ _).outMap
      rw [comp_outMap, comp_outMap, ofTypedIso_outMap, ofTypedIso_outMap]
      change _ ≫ (sumMap Φ (𝟙 empty)).outMap = Φ.outMap ≫ _
      rw [sumMap_outMap, id_outMap]; ext y; rfl
  pentagon W X Y Z := by
    change sumMap (ofTypedIso _ _) (𝟙 Z) ≫ ofTypedIso _ _ ≫ sumMap (𝟙 W) (ofTypedIso _ _) =
      ofTypedIso _ _ ≫ ofTypedIso _ _
    rw [← ofTypedIso_refl Z, ← ofTypedIso_refl W, sumMap_ofTypedIso, sumMap_ofTypedIso,
      ofTypedIso_comp, ofTypedIso_comp, ofTypedIso_comp]
    congr 1 <;> [ext (((w | x) | y) | z) <;> rfl; ext (w | (x | (y | z))) <;> rfl]
  triangle X Y := by
    change ofTypedIso _ _ ≫ sumMap (𝟙 X) (ofTypedIso _ _) = sumMap (ofTypedIso _ _) (𝟙 Y)
    rw [← ofTypedIso_refl X, ← ofTypedIso_refl Y, sumMap_ofTypedIso, sumMap_ofTypedIso,
      ofTypedIso_comp]
    congr 1
    · ext ((x | e) | y)
      · rfl
      · exact e.elim
      · rfl
    · ext (x | y) <;> rfl

/-- Braided monoidal structure on `(WiringBox C, ⊕, 0)`. -/
instance instBraidedCategory : BraidedCategory (WiringBox C) where
  braiding X Y := isoOfTypedIso (β_ X.input Y.input) (β_ X.output Y.output).symm
  braiding_naturality_right X {_ _} Φ := by
    apply ext_components
    · change (_ ≫ ofTypedIso _ _).inMap = (ofTypedIso _ _ ≫ _).inMap
      rw [comp_ofTypedIso_inMap, ofTypedIso_comp_inMap]
      ext (a | b)
      · rfl
      · simp only [MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
          TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          TypedFinSet.id_toFun, TypedFinSet.braiding_hom_toFun, Equiv.sumComm_apply,
          Sum.swap_inr, sumMap_inMap_inr, sumMap_inMap_inl]
        cases Φ.inMap.toFun b <;> rfl
    · change (_ ≫ ofTypedIso _ _).outMap = (ofTypedIso _ _ ≫ _).outMap
      rw [comp_outMap, comp_outMap, ofTypedIso_outMap, ofTypedIso_outMap]
      change _ ≫ (sumMap (𝟙 X) Φ).outMap = (sumMap Φ (𝟙 X)).outMap ≫ _
      rw [sumMap_outMap, sumMap_outMap, id_outMap]; ext (y | x) <;> rfl
  braiding_naturality_left {_ _} Φ Z := by
    apply ext_components
    · change (_ ≫ ofTypedIso _ _).inMap = (ofTypedIso _ _ ≫ _).inMap
      rw [comp_ofTypedIso_inMap, ofTypedIso_comp_inMap]
      ext (a | c)
      · simp only [MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.whiskerLeft,
          TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          TypedFinSet.id_toFun, TypedFinSet.braiding_hom_toFun, Equiv.sumComm_apply,
          Sum.swap_inl, sumMap_inMap_inl, sumMap_inMap_inr]
        cases Φ.inMap.toFun a <;> rfl
      · rfl
    · change (_ ≫ ofTypedIso _ _).outMap = (ofTypedIso _ _ ≫ _).outMap
      rw [comp_outMap, comp_outMap, ofTypedIso_outMap, ofTypedIso_outMap]
      change _ ≫ (sumMap Φ (𝟙 Z)).outMap = (sumMap (𝟙 Z) Φ).outMap ≫ _
      rw [sumMap_outMap, sumMap_outMap, id_outMap]; ext (z | y) <;> rfl
  hexagon_forward X Y Z := by
    change ofTypedIso _ _ ≫ ofTypedIso _ _ ≫ ofTypedIso _ _ =
      sumMap (ofTypedIso _ _) (𝟙 Z) ≫ ofTypedIso _ _ ≫ sumMap (𝟙 Y) (ofTypedIso _ _)
    rw [← ofTypedIso_refl Z, ← ofTypedIso_refl Y, sumMap_ofTypedIso, sumMap_ofTypedIso,
      ofTypedIso_comp, ofTypedIso_comp, ofTypedIso_comp, ofTypedIso_comp]
    congr 1 <;> [ext ((x | y) | z) <;> rfl; ext (y | (z | x)) <;> rfl]
  hexagon_reverse X Y Z := by
    change ofTypedIso _ _ ≫ ofTypedIso _ _ ≫ ofTypedIso _ _ =
      sumMap (𝟙 X) (ofTypedIso _ _) ≫ ofTypedIso _ _ ≫ sumMap (ofTypedIso _ _) (𝟙 Y)
    rw [← ofTypedIso_refl X, ← ofTypedIso_refl Y, sumMap_ofTypedIso, sumMap_ofTypedIso,
      ofTypedIso_comp, ofTypedIso_comp, ofTypedIso_comp, ofTypedIso_comp]
    congr 1 <;> [ext (x | (y | z)) <;> rfl; ext ((z | x) | y) <;> rfl]

/-- Symmetric monoidal category structure on `(WiringBox C, ⊕, 0)`. -/
instance instSymmetricCategory : SymmetricCategory (WiringBox C) where
  symmetry X Y := by
    change ofTypedIso _ _ ≫ ofTypedIso _ _ = 𝟙 (X ⊗ Y)
    rw [ofTypedIso_comp]; apply ext_components <;> [ext (a | b) <;> rfl; ext (x | y) <;> rfl]

@[simp] theorem tensorObj_eq (X Y : WiringBox C) : X ⊗ Y = sum X Y := rfl
@[simp] theorem tensorUnit_eq : (𝟙_ (WiringBox C)) = empty (C := C) := rfl

/-- Tensor product of morphisms in `WiringBox C` coincides with `WiringDiagram.sumMap`. -/
theorem tensorHom_eq_sumMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    Φ₁ ⊗ₘ Φ₂ = sumMap Φ₁ Φ₂ := rfl

@[simp] theorem tensorHom_inMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (Φ₁ ⊗ₘ Φ₂).inMap = TypedFinSet.sumMap Φ₁.inMap Φ₂.inMap ≫
      (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom := sumMap_inMap Φ₁ Φ₂

@[simp] theorem tensorHom_outMap {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (Φ₁ ⊗ₘ Φ₂).outMap = TypedFinSet.sumMap Φ₁.outMap Φ₂.outMap := sumMap_outMap Φ₁ Φ₂

@[simp] theorem whiskerLeft_inMap (X : WiringBox C) {Y₁ Y₂ : WiringBox C} (Φ : Y₁ ⟶ Y₂) :
    (X ◁ Φ).inMap = TypedFinSet.sumMap (TypedFinSet.inr X.output X.input) Φ.inMap ≫
      (sumFourIso X.output X.input Y₁.output Y₂.input).hom := by
  change (sumMap (𝟙 X) Φ).inMap = _; rw [sumMap_inMap, id_inMap]

@[simp] theorem whiskerLeft_outMap (X : WiringBox C) {Y₁ Y₂ : WiringBox C} (Φ : Y₁ ⟶ Y₂) :
    (X ◁ Φ).outMap = TypedFinSet.sumMap (𝟙 X.output) Φ.outMap := by
  change (sumMap (𝟙 X) Φ).outMap = _; rw [sumMap_outMap, id_outMap]

@[simp] theorem whiskerRight_inMap {X₁ X₂ : WiringBox C} (Φ : X₁ ⟶ X₂) (Y : WiringBox C) :
    (Φ ▷ Y).inMap = TypedFinSet.sumMap Φ.inMap (TypedFinSet.inr Y.output Y.input) ≫
      (sumFourIso X₁.output X₂.input Y.output Y.input).hom := by
  change (sumMap Φ (𝟙 Y)).inMap = _; rw [sumMap_inMap, id_inMap]

@[simp] theorem whiskerRight_outMap {X₁ X₂ : WiringBox C} (Φ : X₁ ⟶ X₂) (Y : WiringBox C) :
    (Φ ▷ Y).outMap = TypedFinSet.sumMap Φ.outMap (𝟙 Y.output) := by
  change (sumMap Φ (𝟙 Y)).outMap = _; rw [sumMap_outMap, id_outMap]

@[simp] theorem associator_hom_inMap (X Y Z : WiringBox C) :
    (α_ X Y Z).hom.inMap = (α_ X.input Y.input Z.input).hom ≫
      TypedFinSet.inr ((X.output.sum Y.output).sum Z.output)
        (X.input.sum (Y.input.sum Z.input)) := by change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem associator_hom_outMap (X Y Z : WiringBox C) :
    (α_ X Y Z).hom.outMap = (α_ X.output Y.output Z.output).inv := by
  change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem associator_inv_inMap (X Y Z : WiringBox C) :
    (α_ X Y Z).inv.inMap = (α_ X.input Y.input Z.input).inv ≫
      TypedFinSet.inr (X.output.sum (Y.output.sum Z.output))
        ((X.input.sum Y.input).sum Z.input) := by change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem associator_inv_outMap (X Y Z : WiringBox C) :
    (α_ X Y Z).inv.outMap = (α_ X.output Y.output Z.output).hom := by
  change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem leftUnitor_hom_inMap (X : WiringBox C) :
    (λ_ X).hom.inMap = (λ_ X.input).hom ≫
      TypedFinSet.inr (empty.output.sum X.output) X.input := by
  change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem leftUnitor_hom_outMap (X : WiringBox C) :
    (λ_ X).hom.outMap = (λ_ X.output).inv := by change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem leftUnitor_inv_inMap (X : WiringBox C) :
    (λ_ X).inv.inMap = (λ_ X.input).inv ≫
      TypedFinSet.inr X.output (empty.input.sum X.input) := by
  change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem leftUnitor_inv_outMap (X : WiringBox C) :
    (λ_ X).inv.outMap = (λ_ X.output).hom := by change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem rightUnitor_hom_inMap (X : WiringBox C) :
    (ρ_ X).hom.inMap = (ρ_ X.input).hom ≫
      TypedFinSet.inr (X.output.sum empty.output) X.input := by
  change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem rightUnitor_hom_outMap (X : WiringBox C) :
    (ρ_ X).hom.outMap = (ρ_ X.output).inv := by change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem rightUnitor_inv_inMap (X : WiringBox C) :
    (ρ_ X).inv.inMap = (ρ_ X.input).inv ≫
      TypedFinSet.inr X.output (X.input.sum empty.input) := by
  change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem rightUnitor_inv_outMap (X : WiringBox C) :
    (ρ_ X).inv.outMap = (ρ_ X.output).hom := by change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem braiding_hom_inMap (X Y : WiringBox C) :
    (β_ X Y).hom.inMap = (β_ X.input Y.input).hom ≫
      TypedFinSet.inr (X.output.sum Y.output) (Y.input.sum X.input) := by
  change (ofTypedIso _ _).inMap = _; simp

@[simp] theorem braiding_hom_outMap (X Y : WiringBox C) :
    (β_ X Y).hom.outMap = (β_ X.output Y.output).inv := by
  change (ofTypedIso _ _).outMap = _; simp

@[simp] theorem braiding_inv_inMap (X Y : WiringBox C) :
    (β_ X Y).inv.inMap = (β_ Y.input X.input).hom ≫
      TypedFinSet.inr (Y.output.sum X.output) (X.input.sum Y.input) := by
  change (ofTypedIso _ _).inMap = _; rw [ofTypedIso_inMap]; ext (b | a) <;> rfl

@[simp] theorem braiding_inv_outMap (X Y : WiringBox C) :
    (β_ X Y).inv.outMap = (β_ Y.output X.output).inv := by
  change (ofTypedIso _ _).outMap = _; rw [ofTypedIso_outMap]; ext (x | y) <;> rfl

end MonoidalCategory

end WiringBox

end Papers.arxiv_1408_1598
